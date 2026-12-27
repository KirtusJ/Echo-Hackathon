"""CPU cross-check of ECHO III issues 13 and 16. No GPU or archive writes.
Use Python 3.14 with the production NumPy and run without -O.
"""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from hashlib import sha256
from math import comb, factorial, fsum, isqrt, pi, sin, sqrt
from pathlib import Path
import json
import sys

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from physics import Initial

if not __debug__:
    raise RuntimeError("Checks need Python assertions enabled.")

def digest(a):
    return sha256(a.tobytes()).hexdigest()


def certificate(z64, uploaded, projected):
    """Test Laurent powers directly. Negative powers use conjugates."""
    table_id = "6e342521bf6dad3a5b728b21d35b2c1c32ca4ec4d06af1dd887fd2b75c24ae1b"
    labels = [(x, y, z) for y, z in ((-1, 2), (0, 1), (2, 1)) for x in range(-43, 44)]
    assert len(set(labels)) == 261 and all(0 < sum(a*a for a in k) < 44**2 for k in labels)
    for grid in (z64, uploaded, projected):
        # Exact nearest-integer rounding after promoting each stored component.
        rows, errors = [], []
        for xyz in labels:
            v = complex(grid[xyz[::-1]])
            a, b = F(v.real), F(v.imag)
            p, q = round(a * 100000), round(b * 100000)
            rows.append((p, q))
            errors.append((a - F(p, 100000))**2 + (b - F(q, 100000))**2)
        assert digest(np.asarray(rows, dtype="<i8")) == table_id
        assert max(errors) < F(1, 100000)**2
        print("16", grid.dtype, "rounding error max ppm", sqrt(max(errors)))
    assert max(errors) == F(413112179849539013, 9223372036854775808000000000)
    scale = 100000 * 2**86
    coeff = {n: (-1 if n % 2 else 1) * comb(86, n + 43) for n in range(-43, 44)}
    assert sum(map(abs, coeff.values())) == 2**86 and sum(coeff.values()) == 0
    polys = []
    for row in (rows[:87], rows[87:174], rows[174:]):
        p = [(n, coeff[n]*a, coeff[n]*b) for n, (a, b) in enumerate(row, -43)]
        slope = F(sum(abs(n)*(abs(a)+abs(b)) for n,a,b in p), scale)
        assert slope < F(2, 5)
        print("16 slope ppm/radian", float(slope))
        polys.append(p)
    lowest = None
    for j in range(-128,129):
        den = 128**2+j*j
        cx, cy = 128**2-j*j, 256*j
        assert cx*cx+cy*cy == den**2
        u, v = 1, 0
        powers = {}
        for n in range(44):
            amp = den ** (43-n)
            powers[n], powers[-n] = (u*amp, v*amp), (u*amp, -v*amp)
            u,v = cx*u-cy*v, cy*u+cx*v
        for sign in (1,-1):
            best = 0
            for poly in polys:
                re = im = 0
                for n,a,b in poly:
                    c,d = powers[n]
                    s = sign if n % 2 else 1
                    re += s*(a*c-b*d)
                    im += s*(a*d+b*c)
                best = max(best, re*re+im*im)
            d2 = (scale*den**43)**2
            assert best * 1000**2 > d2 * 32**2
            val = F(best, d2)
            if lowest is None or val < lowest:
                lowest = val
    guard = F(32,1000) - F(2,5*128) - F(1,100000) - F(1,100)
    assert guard > F(18,1000)
    print("16 minimum sampled peak ppm",sqrt(lowest),"uniform floor ppm",float(guard))
    for width, limit in [(F(1,1000),3*10**207),(F(356635,2*10**13),7*10**615)]:
        bound = F(18,10**9) / ((F(22,7)*width)**86)
        assert bound > limit
        print("16 TV threshold",str(limit)[:1],"x10^",len(str(limit))-1,"ratio",float(bound/limit))
    assert bound / 356636 > 19*10**609


def high_precision_endpoint():
    """Independent kernel series at u=1, numerical only."""
    with localcontext() as ctx:
        ctx.prec = 115
        def atan_inv(n):
            return sum(Decimal((-1)**j)/(n**(2*j+1)*(2*j+1)) for j in range(110))
        p = 16*atan_inv(5) - 4*atan_inv(239)
        b2 = (4*p*Decimal("299792.458")/960000)**2/3
        value = Decimal(0)
        for j in range(41):
            q2 = b2*(2+4*j)
            term = Decimal(1)
            gain = Decimal(0)
            for m in range(1,160):
                term *= -q2/((2*m-1)*(2*m))
                gain -= term*(2*m)/(2*m+1)
            value += 8*(-1)**j*comb(40,j)*gain/(2**40)
        print("13 endpoint ppm",format(value,".12e"))
        assert Decimal("-1.809e-31") < value < Decimal("-1.808e-31")


def phase_test(seed, xyz, shell):
    # The perturbation is applied to the Hermitian average, not to a raw
    # slightly asymmetric pair. Real parts of paired syntheses agree.
    x,y,z = xyz.T
    a = seed[z,y,x].astype("c16")
    opposite = seed[-z,-y,-x].astype("c16")
    a = (a + opposite.conjugate()) / 2
    b = a.copy()
    touched = 0
    mismatch = 0
    scale = 10**27
    max_fraction = F(0)
    for j in range(41):
        pick = (shell==2+4*j) & (x%2==0) & (z>0)
        reverse = (shell==2+4*j) & (x%2==0) & (z<0)
        assert np.all(x[pick]%4 == 2*(j%2))
        assert np.all(a[pick].imag != 0)
        mismatch += int(np.count_nonzero(seed[z[pick],y[pick],x[pick]] != opposite[pick].conjugate()))
        touched += int(pick.sum())
        sign = (-1)**j
        d = F(2*sign*comb(40,j),2**40)
        avail = F(0)
        for w in a[pick]:
            re, im = F(float(w.real)), F(float(w.imag))
            r = isqrt(int((re*re+im*im)*scale**2))
            avail += F(r,scale)-sign*re
        frac = abs(d)/(2*avail)
        assert 0 < frac < F(935,1000)
        max_fraction = max(frac,max_fraction)
        # Each opposite pair is updated with the same interpolation rule.
        use = pick | reverse
        w = a[use]
        radius = np.abs(w)
        t = float(d)/(2*fsum(sign*np.abs(a[pick])-a[pick].real))
        re = w.real + t*(sign*radius-w.real)
        im = np.sqrt(np.maximum(0, (radius+re)*(radius-re)))
        b[use] = re + 1j*np.copysign(im, w.imag)
    print("13 raw selected pairs with imperfect conjugacy", mismatch)
    assert touched==546
    err = np.max(abs(np.abs(a)-np.abs(b)))
    assert err < 1e-15
    print("13", seed.dtype, "pairs",touched, "fraction upper",float(max_fraction),"max modulus error",err)
    u = sin(130*pi/3072)
    gain = 4*(np.sinc(2*seed_ell*u*np.sqrt(shell))-np.cos(2*pi*seed_ell*u*np.sqrt(shell)))
    arg = 1j**(x%4)
    for field in (a,b):
        out = field*gain
        print("13 origin, quarter, rms ppm", fsum(out.real), fsum((out*arg).real), sqrt(fsum(np.abs(out)**2)))
    gap = fsum(((b-a)*gain*arg).real)
    assert abs(gap-8.364753958235)<1e-10
    print("13 quarter gap ppm",gap)


def rank_mod_257(samples, frequencies):
    """Rows are frequencies. Root 9 has order 128 modulo 257."""
    powers = np.array([pow(9, e, 257) for e in range(128)], dtype=np.int32)
    mat = powers[(frequencies @ samples.T) % 128]
    rank = 0
    for col in range(mat.shape[1]):
        p = np.flatnonzero(mat[rank:,col])
        if not len(p):
            continue
        i = rank + p[0]
        mat[[rank, i]] = mat[[i, rank]]
        inv = pow(int(mat[rank,col]), -1, 257)
        row = (mat[rank,col:] * inv) % 257
        sub = mat[rank+1:,col:]
        sub[:] = (sub - sub[:,:1] * row) % 257
        rank += 1
        if rank == len(mat):
            break
    return rank


def spot_rank(xyz, shell):
    assert pow(9,64,257)==256 and pow(554,64,769)==768
    design = np.random.Generator(np.random.PCG64(301)).integers(0,128,(864,3),dtype=np.int64)
    assert digest(design.astype("u1")) == "2e955f6090585656e01cc0b3afe8d0ed139e892e25d64b20e7d0295dbd43b957"
    assert rank_mod_257(design,xyz[shell==1889]) == 864
    print("13 rank 864 on the largest shell only")
    # XYZ from src/film.py field_record. The 12 shell locations are
    # coordinates only, because that fixture omits the rough component.
    probes = [(59,68,52),(45,43,66),(76,55,54),(90,79,78),(108,46,15),(114,108,55)]
    panel = [tuple(k) for k in json.loads((ROOT/"proof/shell.json").read_text())["voxels_xyz"]]
    total = np.array(sorted(set(panel+probes)))
    assert len(panel)==12 and len(total)==17
    ranks = [0,0]
    idx = np.argsort(shell)
    for group in np.split(idx,np.flatnonzero(np.diff(shell[idx]))+1):
        for j,(nodes,limit) in enumerate(((total,16),(np.array(panel),11))):
            r = rank_mod_257(nodes,xyz[group])
            assert r == min(limit,len(group))
            ranks[j] += r
    print("13 ideal 17/12-site continuous ranks",ranks)
    assert ranks == [25720,17720]



def ancillary(shell):
    data = json.loads((ROOT/"review/trajectory.json").read_text())["rows"]
    assert [r["j"] for r in data] == list(range(2,1537,2))
    eligible = min(r["signs"] for r in data[:7])
    missing = max(128**3-r["signs"] for r in data[7:])
    peak = max(r["max_ppm"] for r in data)
    diameter = 128 * 4 * 299792.458 * sin(14*pi/3072) / 960000
    print("16 eligibility",eligible,missing,peak,"early light diameter",diameter)
    assert eligible>27 and missing<32**3 and peak<.000052 and diameter<3
    assert 3*sqrt(3)/8 > 2*299792.458/960000
    counts = np.bincount(shell)
    assert np.count_nonzero(counts)==1615 and counts.max()==counts[1889]==864
    high = int(counts[22**2:].sum())
    assert high==312242
    print("13 shells, high band, Chebyshev nullity",np.count_nonzero(counts),high,high-864*90)
    rem = 8*F(182,181)*50**180/factorial(180)
    assert high*rem**2 < F(15,10**21)**2
    print("13 interpolation bound",sqrt(high)*float(rem))
    freq = 2*pi*seed_ell*44
    lo,hi = freq*sin(20*pi/3072)/2,freq*sin(20*pi/3072)
    print("13 max omega, step-20 q",freq,lo,hi)
    assert freq<100 and 1<lo<=hi<sqrt(5)


if __name__=="__main__":
    print("Python",sys.version.split()[0],"NumPy",np.__version__)
    model = Initial()
    seed_ell = 2*299792.458/(960000*sqrt(3))
    seed = model.zeta
    receipt = json.loads((ROOT/"proof/readings.json").read_text())
    assert digest(seed) == json.loads((ROOT/"proof/run.json").read_text())["zeta"]
    raw = seed.astype("c8")
    assert digest(raw)==receipt["zeta_c8"]
    idx = (-np.arange(128))%128
    proj = (raw.astype("c16")+raw[np.ix_(idx,idx,idx)].conjugate())/2
    assert digest(proj)==receipt["projected_c16"]
    xyz = (np.argwhere(model.mask)[:,::-1]+64)%128-64
    shell = (xyz**2).sum(axis=1)
    assert len(shell)==356636
    certificate(seed,raw,proj)
    ds = [F(2*(-1)**j*comb(40,j),2**40) for j in range(41)]
    for m in range(41):
        total = sum(d*(2+4*j)**m for j,d in enumerate(ds))
        assert total == (2**41*factorial(40) if m==40 else 0)
    b2 = (4*F(31416,10000)*F(299792458,1000)/960000)**2/3
    bound = 8*(2*b2)**40*factorial(40)*F(82,81)/factorial(80)
    assert bound<F(28,10**31)
    print("13 uniform limit ppm",float(bound))
    phase_test(seed,xyz,shell)
    phase_test(raw,xyz,shell)
    high_precision_endpoint()
    ancillary(shell)
    spot_rank(xyz,shell)
