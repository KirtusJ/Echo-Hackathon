"""Sensitivity of the production display to depth count. Writes JSON to stdout.

Use the original production directory, optionally with --prefix pointing to
the 320-sample replay and --final to the selected output. The GL checks use no
labels. The splice checks use the pre-encode data. No MP4 is created or read.
"""
import argparse
import json
import sys
from pathlib import Path

import numpy as np
from PIL import Image

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from film import fingerprint, module_hashes
from physics import Pilot
from view import Fluid, Initial, View, context

W, H = 768, 432
STEPS = (32, 320, 512, 1536)
FOLLOWUP = (2, 4, 6, 8, 12, 16, 22, 48, 64, 96, 128, 192, 256, 384)
COUNTS = (160, 320, 640)


def check(ok, description):
    if not ok:
        raise ValueError(description)


def render(view, grid, count):
    view.fluid.volume.write(grid.tobytes(order='C'))
    view.ray['count'] = count
    rgba = view.draw()
    rgb = np.frombuffer(rgba, 'u1').reshape(H, W, 4)[..., :3]
    buf = view.raw.read(components=3, dtype='f4', alignment=1)
    # finish.frag flips the raw texture vertically.
    raw = np.frombuffer(buf, 'f4').reshape(H, W, 3)[::-1]
    error = view.c.error
    check(error == 'GL_NO_ERROR', error)
    check(np.isfinite(raw).all(), 'nonfinite raw ray')
    return raw, rgb


def difference(raw, rgb, ref, target, active):
    residual = raw.astype('f8') - ref
    denom = np.sum(np.square(ref, dtype='f8'))
    relative = float(np.sqrt(np.sum(residual**2) / denom)) if denom else None
    if not active.any():
        return dict(raw_rel_l2=relative, rgb_rmse=None, peak_p99=None)
    delta = rgb.astype('i2') - target
    peak = np.abs(delta).max(axis=-1)
    y, x = map(int, np.unravel_index(np.argmax(peak * active), peak.shape))
    return dict(raw_rel_l2=relative,
                rgb_rmse=float(np.sqrt(np.mean(np.square(delta[active], dtype='f8')))),
                peak_p99=int(np.quantile(peak[active], .99, method='inverted_cdf')),
                peak_gt15_pixels=int(np.count_nonzero((peak > 15) & active)),
                peak_max=int(peak[y, x]), xy=[x, y],
                rgb=rgb[y, x].tolist(), rgb_640=target[y, x].tolist())


def tint_test(raw, other):
    # This diagnostic concerns the net colour at one pixel, not a voxel sign.
    def bias(a):
        d, s = a[..., 0] - a[..., 2], a[..., 0] + a[..., 2]
        return d, (s >= .05) & (abs(d) >= .10*s)
    d1, ok1 = bias(raw)
    d2, ok2 = bias(other)
    mask = ok1 & ok2
    return dict(eligible=int(mask.sum()), opposite=int(((d1*d2 < 0) & mask).sum()))


def prefix_check(master, prefix):
    """Check candidate pre-encode splices f=152..192, not codec behaviour."""
    rows = {}
    with (master / 'steps.jsonl').open() as stream:
        for line in stream:
            row = json.loads(line)
            j = row['j']
            if j:
                check(j == 2*len(rows) + 2 and row['frame'] == 119 + j//2, 'frame index')
                rows[j] = row
            if j == 146:
                break
    size = 192 * 108 * 3
    # film.py records one thumbnail per distinct state, including one for
    # the entire opening card. The first dynamic state is index 1, frame 120.
    with (master / 'video.rgb').open('rb') as stream:
        original = stream.read(74 * size)
    base = np.frombuffer(original, 'u1').reshape(74, 108, 192, 3)[:, 16:88]
    receipts = []
    replay = []
    nonzero = {}
    for j in range(2, 145, 2):
        path = prefix / f'step-{j:04}'
        receipt = path.with_suffix('.json').read_bytes()
        receipts.append(receipt.replace(b'\r\n', b'\n'))
        meta = json.loads(receipt)
        check(meta['samples'] == 320 and all(meta[k] == rows[j][k] for k in ('j', 'grid', 't')),
              'refined source mismatch at step ' + str(j))
        data = path.with_suffix('.rgba').read_bytes()
        check(len(data) == 3840*2160*4 and fingerprint(data) == meta['rgba'], 'prefix RGBA')
        if j in (2, 4):
            rgb = np.frombuffer(data, 'u1').reshape(2160, 3840, 4)[308:1760, :, :3]
            nonzero[str(j)] = int(np.count_nonzero(rgb))
        thumb = path.with_suffix('.rgb').read_bytes()
        image = Image.frombytes('RGBA', (3840, 2160), data)
        check(thumb == image.reduce(20).convert('RGB').tobytes(), 'prefix RGB')
        if meta['rgba'] == rows[j]['rgba']:
            check(thumb == original[(j//2)*size:(j//2+1)*size], 'thumbnail alignment')
        replay.append(thumb)
    refined = np.frombuffer(b''.join(replay), 'u1').reshape(72, 108, 192, 3)[:, 16:88]

    def rms(a, b):
        return float(np.sqrt(np.mean((a.astype('f8') - b)**2)))

    trials = []
    for f in range(152, 193):
        i = f - 120
        old, new, after = base[i], refined[i-1], base[i+1]
        trials.append(dict(f=f, last_step=2*(f-120), depth=rms(old, new),
                           original=rms(old, after), splice=rms(new, after)))
    return dict(verified=len(replay), nonzero_rgb_bytes_rows_308_to_1759=nonzero,
                original_0_to_73_sha256=fingerprint(original),
                replay_rgb_sha256=fingerprint(b''.join(replay)),
                receipts_sha256_lf=fingerprint(b''.join(receipts)), candidates=trials)


def selected_cut(master, prefix, final):
    """Verify the chosen pre-encode sequence against both inputs."""
    info = json.loads((final / 'run.json').read_text())['repair']
    stop = info['through_step']
    f = info['splice_frame']
    check(info['samples'] == 320 and info['last_replaced_frame'] == f-1 and
          152 <= f <= 192 and stop == (f-120)*2, 'sample schedule')
    first, last = [[json.loads(line) for line in (p / 'steps.jsonl').read_text().splitlines()]
                   for p in (master, final)]
    expected = bytearray((master / 'video.rgb').read_bytes())
    size = 192*108*3
    check(len(first) == len(last) == 769 and len(expected) == size*769, 'trace size')
    for i, (a, b) in enumerate(zip(first, last)):
        j = 2*i
        check(a['j'] == j, 'original sequence')
        expected_row = dict(a, samples=160 if j else 0)
        if 0 < j <= stop:
            path = prefix / f'step-{j:04}'
            receipt = json.loads(path.with_suffix('.json').read_text())
            check(receipt['samples'] == 320 and all(receipt[k] == a[k] for k in ('j', 'grid', 't')),
                  'replay source')
            expected_row.update(samples=320, rgba=receipt['rgba'])
            expected[i*size:(i+1)*size] = path.with_suffix('.rgb').read_bytes()
        check(b == expected_row, 'selected metadata at step ' + str(j))
    check(expected == (final / 'video.rgb').read_bytes(), 'selected RGB sequence')
    for j in STEPS + FOLLOWUP:
        grid = np.load(final / f'field-{j:04}.npy', allow_pickle=False)
        check(fingerprint(grid) == last[j//2]['grid'], 'selected field at step ' + str(j))
    return dict(splice_frame=f, last_step_320=stop, verified_records=len(last),
                verified_fields=len(STEPS + FOLLOWUP), rgb_sha256=fingerprint(expected))


def probe(view, path, row):
    j = row['j']
    f = view.fluid
    grid = np.load(path, allow_pickle=False)
    check(grid.shape == (128,)*3 and grid.dtype == np.float32, 'field layout')
    check(fingerprint(grid) == row['grid'], 'saved grid digest')
    f.pilot = Pilot()
    for _ in range(j):
        f.pilot = f.pilot.turn()
    check(f.pilot.u == row['u'] and f.pilot.v == row['v'] and f.pilot.t == row['t'],
          'pilot mismatch')
    check(abs(f.initial.rms(f.pilot.u) - row['rms_ppm']) < 1e-9, 'gain mismatch')
    (raw, rgb), (middle, mid), (ref, target) = [render(view, grid, k) for k in COUNTS]
    negative, _ = render(view, -grid, COUNTS[0])
    active = np.maximum.reduce([a.max(axis=-1) for a in (rgb, mid, target)]) >= 32
    coarse = difference(raw, rgb, ref, target, active)
    fine = difference(middle, mid, ref, target, active)
    criteria = None
    if active.any() and coarse['raw_rel_l2'] is not None:
        criteria = dict(raw=coarse['raw_rel_l2'] <= .10, finished=coarse['rgb_rmse'] <= 5,
                        tail=coarse['peak_p99'] <= 15,
                        raw_improves=fine['raw_rel_l2'] < coarse['raw_rel_l2'],
                        finished_improves=fine['rgb_rmse'] < coarse['rgb_rmse'])
    result = dict(j=j, t=row['t'], grid=row['grid'], followup=j in FOLLOWUP,
                  active=int(active.sum()),
                  vs640_160=coarse, vs640_320=fine,
                  tint_160_vs_640=tint_test(raw, ref),
                  tint_160_vs_negated160=tint_test(raw, negative),
                  criteria=criteria, low_sensitivity=all(criteria.values()) if criteria else None)
    if j == 8:  # Post hoc trace of the net-tint reversal.
        result['witness'] = dict(xy=[37, 292], tint_320_vs_640=tint_test(middle, ref),
                                 rgb=[a[292, 37].tolist() for a in (rgb, mid, target)],
                                 raw=[a[292, 37].tolist() for a in (raw, middle, ref)])
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('run', type=Path)
    ap.add_argument('--prefix', type=Path)
    ap.add_argument('--final', type=Path)
    ap.add_argument('--subset', choices=('all', 'baseline', 'launch', 'endpoint', 'prefix', 'cut'),
                    default='all')
    args = ap.parse_args()
    if args.final and not args.prefix:
        ap.error('--final requires --prefix')
    if args.subset == 'cut':
        if not args.final:
            ap.error('--subset cut requires --prefix and --final')
        print(json.dumps(selected_cut(args.run, args.prefix, args.final), indent=2))
        return
    if args.subset == 'prefix':
        if not args.prefix:
            ap.error('--subset prefix requires --prefix')
        print(json.dumps(prefix_check(args.run, args.prefix), indent=2, allow_nan=False))
        return
    selected = dict(all=sorted(STEPS+FOLLOWUP), baseline=STEPS, launch=FOLLOWUP,
                    endpoint=(1536,))[args.subset]
    run = json.loads((args.run / 'run.json').read_text())
    check(run['samples'] == COUNTS[0] and module_hashes() == run['hashes'], 'source/count')
    check((run['width'], run['height']) == (5*W, 5*H), 'production dimensions')
    records = {}
    with (args.run / 'steps.jsonl').open() as stream:
        for line in stream:
            if args.subset != 'all' and not line.endswith('\n'):
                break
            row = json.loads(line)
            if row['j'] in selected:
                check(row['j'] not in records, 'duplicate checkpoint')
                records[row['j']] = row
    c = context()
    ini = Initial()
    check(fingerprint(ini.zeta) == run['zeta'], 'initial spectrum')
    view = View(Fluid(c, ini), W, H, COUNTS[0])
    rows = []
    for j in selected:
        path = args.run / f'field-{j:04}.npy'
        row = probe(view, path, records[j])
        rows.append(row)
        print(j, row['active'], *[(q['raw_rel_l2'], q['rgb_rmse'], q['peak_p99'])
                                  for q in (row['vs640_160'], row['vs640_320'])],
              file=sys.stderr, flush=True)
    result = dict(renderer=c.info['GL_RENDERER'], version=c.info['GL_VERSION'],
                  width=W, height=H, counts=COUNTS, subset=args.subset,
                  source_sha256_lf=run['hashes'], zeta=run['zeta'], observations=rows,
                  low_sensitivity=None if args.subset not in ('all', 'baseline') else
                  all(r['low_sensitivity'] for r in rows if not r['followup']))
    if args.prefix:
        result['prefix'] = prefix_check(args.run, args.prefix)
    if args.final:
        result['cut'] = selected_cut(args.run, args.prefix, args.final)
    print(json.dumps(result, indent=2, allow_nan=False))


if __name__ == '__main__':
    main()
