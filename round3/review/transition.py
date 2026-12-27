"""Read-only temporal screen for the 320 to 160 sample switch in ECHO III.

Use the uncompressed, one-thumbnail-per-state video.rgb, including the opening
at index 0. Optional --master takes the original uniform 160-sample directory.
"""
import argparse
import hashlib
import json
from pathlib import Path

import numpy as np

START, STOP = 126, 164
J = list(range(START, STOP + 1, 2))
BYTES = 108 * 192 * 3


def load(path, edition):
    with (path / 'steps.jsonl').open() as f:
        rows = [json.loads(next(f)) for _ in range(STOP//2 + 1)][START//2:]
    for j, row in zip(J, rows, strict=True):
        if (row['j'], row['frame'], row['repeat']) != (j, 119 + j//2, 1):
            raise ValueError(f'unexpected frame at step {j}')
        if edition and row['samples'] != (320 if j <= 144 else 160):
            raise ValueError(f'unexpected depth count at step {j}')
    with (path / 'video.rgb').open('rb') as f:
        f.seek(START//2 * BYTES)
        buf = f.read(len(J) * BYTES)
    # 20x reduction. Retain only full blocks between the two overlaid labels.
    pixels = np.frombuffer(buf, 'u1').reshape(len(J), 108, 192, 3)[:, 16:88]
    return pixels.copy(), [(r['grid'], r['t']) for r in rows]


def rms(x):
    return np.sqrt(np.mean(x*x, axis=(1, 2, 3)))


def tile_rms(d):
    return np.sqrt(np.mean((d*d).reshape(17, 6, 12, 16, 12, 3), axis=(2, 4, 5)))


def screen(frames, reference=None):
    x = frames.astype('f8')
    # Edges start at 128..160. Triples are centred on 128..162.
    d = x[2:-1] - x[1:-2]
    peak = abs(d).max(axis=3)
    tiles = tile_rms(d)
    curvature = x[2:] - 2*x[1:-1] + x[:-2]
    series = dict(rgb_rms=rms(d),
                  peak_p99=np.quantile(peak, .99, axis=(1, 2), method='inverted_cdf'),
                  strongest_tile_rms=tiles.max(axis=(1, 2)),
                  second_difference_rms=rms(curvature))
    result = {}
    for name, values in series.items():
        # Eight controls before and eight after. Exclude both straddling triples.
        controls = np.r_[values[:8], values[-8:]]
        if reference is not None:
            controls = np.array(reference[name]['controls'])
        target = values[8:-8]
        lo, hi = controls.min(), controls.max()
        result[name] = dict(target=target.tolist(), controls=controls.tolist(),
                            minimum=float(lo), maximum=float(hi),
                            flagged=bool(np.any((target < lo) | (target > hi))))
    return result


def explore(frames, old=None):
    """Post hoc checks. Use clean controls even for the synthetic flash."""
    x = frames.astype('f8')
    d = x[2:-1] - x[1:-2]
    means = d.mean(axis=(1, 2, 3))
    adjacent = np.r_[means[:8], means[-8:]]
    tiles = tile_rms(d)
    controls = np.r_[tiles[:8], tiles[-8:]]
    high, low = controls.max(axis=0), controls.min(axis=0)
    r, c = np.unravel_index(np.argmax(tiles[8] - high), high.shape)
    peak = abs(x[2:] - 2*x[1:-1] + x[:-2]).max(axis=(1, 2, 3))
    band = np.r_[peak[:8], peak[-8:]]
    out = dict(mean_rgb_change=float(means[8]), mean_rgb_controls=adjacent.tolist(),
               second_peak=peak[8:10].tolist(), second_band=[float(band.min()), float(band.max())],
               tiles_above=int((tiles[8] > high).sum()), tiles_below=int((tiles[8] < low).sum()),
               greatest_excess_xy=[int(12*c), int(16 + 12*r)], tile_rms=float(tiles[8,r,c]),
               tile_control_max=float(high[r,c]))
    if old is not None:
        base = old.astype('f8')
        uniform = base[2:-1] - base[1:-2]
        out.update(uniform_mean_rgb_change=float(uniform[8].mean()),
                   uniform_same_tile_rms=float(tile_rms(uniform)[8,r,c]),
                   step144_max_change=float(abs(x[9] - base[9]).max()))
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('edition', type=Path)
    ap.add_argument('--master', type=Path)
    args = ap.parse_args()
    frames, trace = load(args.edition, True)
    report = dict(roi_sha256=hashlib.sha256(frames).hexdigest(), edition=screen(frames))
    old = None
    if args.master:
        old, original = load(args.master, False)
        meta = json.loads((args.master / 'run.json').read_text())
        if meta['samples'] != 160 or 'repair' in meta or trace != original:
            raise ValueError('use the uniform 160-sample run with identical fields and times')
        i = J.index(146)
        if not np.array_equal(frames[i:], old[i:]):
            raise ValueError('160-sample images differ below the header')
        report['uniform160'] = screen(old)
        report['step144_rms_change'] = float(rms(frames[i-1:i].astype('f8') - old[i-1:i])[0])
    for name, substitute in [('duplicate', 144), ('skip', 148)]:
        changed = frames.copy()
        changed[J.index(146)] = frames[J.index(substitute)]
        report[name] = screen(changed, report['edition'])
        if not any(m['flagged'] for m in report[name].values()):
            raise ValueError(f'missed {name} control')
    report['posthoc'] = explore(frames, old)
    flash = frames.copy()
    if flash[:, 58-16, 40].any():
        raise ValueError('expected a black pixel throughout the test window')
    flash[J.index(146), 58-16, 40] = 255
    report['flash'] = screen(flash, report['edition'])
    report['flash_second_peak'] = explore(flash)['second_peak']
    print(json.dumps(report, indent=2, allow_nan=False))


if __name__ == '__main__':
    main()
