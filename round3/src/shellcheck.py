"""Independent real-space check of signed packet-only contrast at fixed grid sites.

Run python -B src/shellcheck.py from round3 on hardware supporting OpenGL 4.3.
stdout is the complete JSON record, including failed comparisons if any.
"""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

import moderngl
import numpy as np
import scipy
from scipy.special import roots_legendre

from physics import Initial, packets
from device import Fluid, context


# Freeze the independent radius law, times and grid convention before observation.
RADIUS = 2 * 299792.458 / (960000 * math.sqrt(3))
STEPS = (0, 1, 2, 16, 64, 192, 384, 768, 1152, 1536)
ORDERS = (32, 64, 96)
XYZ = np.array([
    [59, 68, 53], [76, 55, 47], [83, 39, 58], [90, 79, 78],
    [33, 126, 7], [11, 1, 113], [33, 0, 7], [0, 0, 0],
    [127, 12, 72], [64, 64, 64], [41, 28, 77], [93, 83, 20],
])
INDEX = tuple(XYZ.T[::-1])  # the OpenGL X coordinate runs fastest
SHIFTS = np.array(list(itertools.product((-1, 0, 1), repeat=3)))


def angles(order):
    """Gauss-Legendre for mu = cos(theta), periodic trapezoid for azimuth."""
    mu, w = roots_legendre(order)
    phi = np.arange(2 * order) * (math.pi / order)
    r = np.sqrt(1 - mu**2)
    unit = np.vstack([np.outer(r, np.cos(phi)).ravel(),
                      np.outer(r, np.sin(phi)).ravel(), np.repeat(mu, len(phi))])
    return unit, np.repeat(w / (2 * len(phi)), len(phi))


def real_space(data, rule, ell):
    """Evaluate -4 ell <n . grad zeta(x + ell*n)> without a grid or spectrum."""
    if ell == 0:
        return np.zeros(len(XYZ))
    unit, weight = rule
    amp, centre, width = map(np.asarray, zip(*data))
    cap = 10 * width.max(axis=1)
    invvar = width**-2
    result = []
    for x in XYZ / 128:
        total = 0.
        # Outside the 10-sigma cap the exponential is at most exp(-50).
        centres = centre + SHIFTS[:, None, :] - x
        dist = np.linalg.norm(centres, axis=-1)
        for m, j in zip(*np.where(np.abs(dist - ell) <= cap)):
            d = centres[m, j]
            # Only sample directions with |ell*n - d| <= cap[j].
            bound = (ell**2 + dist[m, j]**2 - cap[j]**2) / (2 * ell)
            take = np.flatnonzero(d @ unit >= bound)
            n = unit[:, take]
            delta = ell * n - d[:, None]
            slope = delta * invvar[j, :, None]
            g = amp[j] * np.exp(-.5 * (delta * slope).sum(axis=0))
            total += weight[take] @ (-g * (n * slope).sum(axis=0))
        result.append(-4 * ell * total)
    return np.array(result)


def observe(data):
    initial = Initial(rough=0, data=data)
    if (initial.n, initial.cut, len(data)) != (128, 44, 96):
        raise ValueError("Changed test fixture")
    c = context()
    meta = {k: c.info[k] for k in ("GL_RENDERER", "GL_VENDOR", "GL_VERSION")}
    fluid = Fluid(c, initial)
    gpu, pilot = [], []
    for i in range(STEPS[-1] + 1):
        if i:
            fluid.step(emit=i in STEPS)
        if i in STEPS:
            gpu.append(fluid.read()[INDEX].astype(float))
            pilot.append([fluid.pilot.u, fluid.pilot.v])
            if (error := c.error) != "GL_NO_ERROR":
                raise RuntimeError(error)
    c.release()
    # Secondary diagnostic only. This shares the production spectral projection.
    band = [initial.reference(math.sin(i * math.pi / 3072))[INDEX] for i in STEPS]
    return meta, np.array(gpu), np.array(pilot), np.array(band)


def peak(a):
    return float(np.max(np.abs(a)))


def main():
    names = ("device.py", "physics.py", "fft.comp", "modes.comp", "shellcheck.py")
    hashes = {k: hashlib.sha256(Path(__file__).with_name(k).read_bytes()
                                .replace(b"\r\n", b"\n")).hexdigest() for k in names}
    data = packets(301)
    meta, gpu, pilot, band = observe(data)
    u = np.sin(np.array(STEPS) * math.pi / 3072)
    fields = []
    for order in ORDERS:
        rule = angles(order)
        fields.append(np.array([real_space(data, rule, RADIUS * ui) for ui in u]))
    fine = fields[-1]
    clock = np.array([real_space(data, rule, RADIUS * ui**2) for ui in u])
    norm = np.linalg.norm(fine)
    if norm == 0:
        raise RuntimeError("Degenerate sample")
    rel = lambda d: float(np.linalg.norm(d) / norm)
    diff = gpu - fine
    worst = np.unravel_index(abs(diff).argmax(), diff.shape)
    metrics = {
        "pooled_relative_L2": rel(diff), "max_error_ppm": peak(diff),
        "peak_error_step_xyz": [STEPS[worst[0]], XYZ[worst[1]].tolist()],
        "refinement_max_change_ppm": [peak(a - b) for a, b in zip(fields, fields[1:])],
        "wrong_sign_relative_L2": rel(gpu + fine),
        "wrong_clock_relative_L2": rel(gpu - clock),
        "resolved_count_abs_gt_0.02_ppm": int((abs(fine) > .02).sum()),
        "wrong_sign_count_resolved": int(((fine * gpu <= 0) & (abs(fine) > .02)).sum()),
        "gpu_vs_cpu_band_max_ppm": peak(gpu - band),
        "cpu_band_vs_shell_max_ppm": peak(band - fine),
        "pilot_u_max_error": peak(pilot[:, 0] - u),
    }
    # Issue 12. A pooled check can overlook a half-strength launch.
    def ratios(responses):
        return [float(np.linalg.norm(yi-si)/np.linalg.norm(si))
                for yi,si in zip(responses[1:],fine[1:],strict=True)]
    relative=ratios(gpu)
    mutant=gpu.copy()
    mutant[1]*=.5
    metrics["per_step_relative_L2_nonzero"]=relative
    metrics["half_first_step_control_relative_L2"]=ratios(mutant)[0]
    metrics["half_first_step_control_pooled"]=rel(mutant-fine)
    checks = {
        "each_relative_below_1e-3": max(relative) < .001,
        "resolved_signs": metrics["wrong_sign_count_resolved"] == 0,
        "mutated_launch_rejected": ratios(mutant)[0] > .49,
        "relative_below_1e-3": metrics["pooled_relative_L2"] < 1e-3,
        "peak_below_0.02_ppm": peak(diff) < .02,
        "fine_change_below_1e-4_ppm": metrics["refinement_max_change_ppm"][-1] < 1e-4,
        "wrong_sign_above_0.1": metrics["wrong_sign_relative_L2"] > .1,
        "wrong_clock_above_0.1": metrics["wrong_clock_relative_L2"] > .1,
        "launch_zero": peak(gpu[0]) == 0,
    }
    rows = [dict(step=i, u=float(u[j]), t_seconds=float(u[j]**2),
                 pilot_uv=pilot[j].tolist(), gpu_ppm=gpu[j].tolist(),
                 shell_ppm=fine[j].tolist(), wrong_clock_ppm=clock[j].tolist(),
                 cpu_band_ppm=band[j].tolist(), max_error_ppm=peak(diff[j]))
            for j, i in enumerate(STEPS)]
    print(json.dumps(dict(
        fixture="96 packets, seed 301, rough=0, 128^3, |m| <= 44, 1536 repeated advances",
        source_sha256_lf=hashes, gl=meta, python=sys.version.split()[0],
        numpy=np.__version__, scipy=scipy.__version__, moderngl=moderngl.__version__,
        orders_mu_phi=[[p, 2*p] for p in ORDERS], voxels_xyz=XYZ.tolist(),
        metrics=metrics, checks=checks, rows=rows), indent=2, allow_nan=False))
    return 0 if all(checks.values()) else 1


if __name__ == "__main__":
    sys.exit(main())
