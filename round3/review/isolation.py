"""ECHO III issue 17. One context, serialized dispatches, two live solvers.

python -B review/isolation.py [--before PATH --after PATH] [--output PATH]
An exit of zero requires the historical failure, isolated equivalence across
versions and all repaired cases. This checks no movie frames or codec.
"""
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / 'src'
sys.dont_write_bytecode = True
sys.path.insert(0, str(SRC))
from physics import Initial, Pilot, PILOT_STEP

ISSUE = 'https://github.com/KirtusJ/Echo-Hackathon/issues/17'
BASELINE = '273b556bdc9cd47003e5cd46c796a88245a04e1e8b00b22e3db0401dedb31fc4'
TOL = 5e-5


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source_hash(path):
    return digest(path.read_bytes().replace(b'\r\n', b'\n'))


def load(path, tag):
    code = path.read_bytes().replace(b'\r\n', b'\n')
    fingerprint = digest(code)
    if (tag == 'baseline_device') != (fingerprint == BASELINE):
        raise ValueError('expected the published issue 17 source only for --before')
    spec = importlib.util.spec_from_file_location(tag, path)
    module = importlib.util.module_from_spec(spec)
    # Execute the exact bytes hashed above, independent of the bytecode cache.
    exec(compile(code, str(path), 'exec'), module.__dict__)
    if fingerprint != source_hash(path):
        raise RuntimeError('device source changed during import')
    module.loaded_sha256_lf = fingerprint
    # Both versions use the same unmodified shaders, even in an archive.
    module.BASE = SRC
    return module


def sync(c):
    c.finish()
    error = c.error
    if error != 'GL_NO_ERROR':
        raise RuntimeError(error)


def release(f):
    for obj in (f.rotation, f.fft, f.volume, f.spectrum, f.phase, f.data):
        obj.release()


def capture(f):
    return dict(rotor=f.phase.read(), fft=f.spectrum.read(), grid=f.volume.read())


def rotor(state):
    return np.frombuffer(state['rotor'], dtype='c8')


def grid(state):
    return np.frombuffer(state['grid'], dtype='f4')


def signed(state, ref, sign):
    y = grid(state).astype('f8')
    x = ref * sign
    mask = abs(x) > .01
    if not mask.any() or not np.isfinite(y).all():
        raise ValueError('empty reference mask or nonfinite grid')
    return dict(resolved=int(mask.sum()), wrong=int(((x*y <= 0) & mask).sum()),
                rel_l2=float(np.sqrt(np.sum((y-x)**2) / np.sum(x*x))),
                std_rel_error=float(abs(y.std()/x.std()-1)))


def accurate(metrics):
    return metrics['wrong'] == 0 and metrics['rel_l2'] < TOL


def isolated(mod, c, ini, sign, refs):
    f = mod.Fluid(c, ini)
    sync(c)
    rows = {}
    for j in range(1, 5):
        f.step(emit=j in refs)
        sync(c)
        state = capture(f)
        rows[j] = dict(sha256={k: digest(v) for k, v in state.items()})
        if j in refs:
            rows[j]['signed'] = signed(state, refs[j], sign)
    release(f)
    return rows


def interleaved(mod, c, seeds, polarity, order, refs, solo):
    # Keep construction order A then B even for BA call order.
    signs = dict(A=1, B=polarity)
    solvers = {}
    for key in 'AB':
        solvers[key] = mod.Fluid(c, seeds[signs[key]])
        sync(c)
    states = {k: capture(f) for k, f in solvers.items()}
    case = dict(seed_B=polarity, call_order=order, idle_mutations=[], steps={})
    ok = True
    for j in range(1, 5):
        for key in order:
            idle = 'B' if key == 'A' else 'A'
            solvers[key].step(emit=j in refs)
            sync(c)
            observed = capture(solvers[idle])
            changed = [k for k in observed if states[idle][k] != observed[k]]
            if changed:
                case['idle_mutations'].append(dict(j=j, caller=key, idle=idle, changed=changed))
                ok = False
            states[idle] = observed
            states[key] = capture(solvers[key])
            if j == 1 and key == order[0]:
                case['first_hidden_max_move'] = {
                    k: float(abs(rotor(s) - 1).max()) for k, s in states.items()}
        row = dict(rotor_gap=float(abs(rotor(states['A']) - rotor(states['B'])).max()))
        for key, state in states.items():
            sign = signs[key]
            expected = solo[sign][j]['sha256']
            actual = {k: digest(v) for k, v in state.items()}
            different = [k for k in state if actual[k] != expected[k]]
            result = dict(differs_from_isolated=different)
            ok &= not different
            if j in refs:
                result.update(grid_sha256=actual['grid'], signed=signed(state, refs[j], sign))
                ok &= accurate(result['signed'])
            row[key] = result
        if j in refs:
            a, b = grid(states['A']), grid(states['B'])
            row.update(equal=bool(np.array_equal(a, b)), opposite=bool(np.array_equal(a, -b)))
            ok &= row['equal'] == (polarity == 1) and row['opposite'] == (polarity == -1)
        case['steps'][j] = row
    # An idle scratch overwrite can be numerically invisible for equal seeds.
    # After the trajectory test, mark the idle solver's scratch only. The next
    # emission writes all Fourier bins before reading any of them.
    probe = {}
    for key in order:
        idle = 'B' if key == 'A' else 'A'
        buf = solvers[idle].spectrum
        marker = bytes([0x3f]) * buf.size
        buf.write(marker)
        sync(c)
        if buf.read() != marker:
            raise ValueError('scratch marker did not take')
        solvers[key].step()
        sync(c)
        probe[idle] = buf.read() == marker
    case['idle_fft_marker_survived'] = probe
    case['passed'] = bool(ok and all(probe.values()))
    for f in solvers.values():
        release(f)
    sync(c)
    return case


def exercise(mod, path, c, seeds, refs):
    fingerprint = mod.loaded_sha256_lf
    if fingerprint != source_hash(path):
        raise RuntimeError('device source changed before test')
    solo = {k: isolated(mod, c, v, k, refs) for k, v in seeds.items()}
    cases = []
    for s in (-1, 1):
        for order in ('AB', 'BA'):
            case = interleaved(mod, c, seeds, s, order, refs, solo)
            cases.append(case)
            print(mod.__name__, s, order, 'pass', case['passed'], file=sys.stderr, flush=True)
    if fingerprint != source_hash(path):
        raise RuntimeError('device source changed during test')
    return dict(device_sha256_lf=fingerprint, isolated=solo, cases=cases,
                isolated_accurate=all(accurate(solo[s][j]['signed']) for s in seeds for j in refs),
                all_cases_passed=all(x['passed'] for x in cases))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--before', type=Path, default=ROOT/'proof/baseline/device.py')
    ap.add_argument('--after', type=Path, default=SRC/'device.py')
    ap.add_argument('--output', type=Path)
    args = ap.parse_args()
    before, after = load(args.before, 'baseline_device'), load(args.after, 'fixed_device')
    c = before.context()
    initial = Initial()
    negative = copy.copy(initial)
    negative.zeta = -initial.zeta
    seeds = {1: initial, -1: negative}
    refs = {}
    pilot = Pilot()
    for j in range(1, 5):
        pilot = pilot.turn()
        if j in (2, 4):
            refs[j] = initial.reference(pilot.u).ravel()
    shared = {p: source_hash(SRC/p) for p in ('physics.py', 'modes.comp', 'fft.comp')}
    report = dict(issue=ISSUE, renderer=c.info['GL_RENDERER'], version=c.info['GL_VERSION'],
                  moderngl=before.gl.__version__, numpy=np.__version__, python=sys.version.split()[0],
                  shared_sha256_lf=shared, side=initial.n, cut=initial.cut, h=PILOT_STEP,
                  zeta_sha256=digest(initial.zeta), sign_cut_ppm=.01, relative_limit=TOL)
    a = report['before'] = exercise(before, args.before, c, seeds, refs)
    b = report['after'] = exercise(after, args.after, c, seeds, refs)
    sync(c)
    c.release()
    if (source_hash(args.before) != before.loaded_sha256_lf or
            source_hash(args.after) != after.loaded_sha256_lf or
            any(source_hash(SRC/p) != h for p, h in shared.items())):
        raise RuntimeError('source changed during regression')
    case = a['cases'][0]
    early = case['steps'][2]
    failed = (early['equal'] and not early['opposite'] and
              early['A']['signed']['wrong'] == early['A']['signed']['resolved'] and
              case['first_hidden_max_move']['A'] == 0 < case['first_hidden_max_move']['B'] and
              not case['idle_fft_marker_survived']['B'])
    same = a['isolated'] == b['isolated']
    ok = failed and same and a['isolated_accurate'] and b['all_cases_passed']
    report.update(gl_error='GL_NO_ERROR', reproduced=failed, isolated_unchanged=same, passed=ok)
    data = json.dumps(report, indent=2, allow_nan=False)
    if args.output:
        args.output.write_text(data+'\n', encoding='utf-8')
        print(report['renderer'], 'reproduced', failed, 'isolated unchanged', same, 'pass', ok)
    else:
        print(data)
    if not ok:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
