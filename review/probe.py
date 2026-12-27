"""Exact stress test of the ECHO four-setting readout. Standard Python only."""
from fractions import Fraction as F
from itertools import product
from math import isqrt, sqrt
from pathlib import Path
import json
import sys

PLANS = list(product((1, -1), repeat=4))
PAIRS = list(product((0, 1), repeat=2))


def word(k):
    """Return u,w,d representing (cos,sin) = (u, w sqrt(2))/d."""
    u, w, d = 1, 0, 1
    for _ in range(abs(k)):
        u, w, d = -u - 4*w, 2*u - w, 3*d
    assert u*u + 2*w*w == d*d
    return u, w if k >= 0 else -w, d


def nearest(p, q, d):
    """Round (p + q sqrt(2))/d to nearest, ties to even. Only q = 0 can tie."""
    if not q:
        return round(F(p, d))
    f = isqrt(8*q*q)
    floor_surd = f if q > 0 else -f-1
    return (2*p + d + floor_surd) // (2*d)


def outputs(m, k, N):
    """Compute all sixteen intensities before any correlation is formed."""
    r, _, D = word(m)
    c, s, d = word(k)
    rows = []
    for x, y in PAIRS:
        row = []
        t = -s if y else s
        for a, b in PAIRS:
            # Remove normalization from the identity/H row and signed rotation.
            l, h = (1, (-1)**a) if x else (1-a, a)
            u, w = (h*c, -l*t) if b else (l*c, h*t)
            # Add squared paths plus their interference at overlap r/D.
            row.append(nearest(N*D*(u*u + 2*w*w), N*2*u*w*r, (2 << x)*D*d*d))
        rows.append(row)
    return rows


def certify(rows, N):
    """Construct all 16 sign weights or check a separating inequality."""
    for a, b, c, d in rows:
        assert min(a,b,c,d) >= 0 and a+b == a+c == c+d == N//2
    A, C, B, E = (a-b-c+d for a,b,c,d in rows)
    assert A == C and E == -B
    if abs(A)+abs(B) > N:
        sa, sb = (1 if v >= 0 else -1 for v in (A,B))
        maximum = max(sa*l*(r+t) + sb*h*(r-t) for l,h,r,t in PLANS)
        assert sa*(A+C)+sb*(B-E) > maximum*N == 2*N
        return False
    weights = [N-abs(B)+A*l*r if r == t else abs(B)+B*h*r for l,h,r,t in PLANS]
    assert min(weights) >= 0 and sum(weights) == 8*N
    for (x,y), row in zip(PAIRS, rows):
        for (a,b), count in zip(PAIRS, row):
            mass = sum(w for p,w in zip(PLANS, weights)
                       if p[x] == (-1)**a and p[y+2] == (-1)**b)
            assert mass == 8*count
    return True


def cuts(bits):
    """Enumerate every minimal integer pair escaping the common-table bound."""
    L = 1 << (bits-2)
    critical = []
    for i in range(1, L+1):
        j = L + 1 - i
        u, w = 2*i-1, 2*j-1
        assert round(F(u,2)) + round(F(w,2)) == L
        for sign in (-1, 1):
            assert round(L + sign*F(u,2)) == L + sign*round(F(u,2))
        critical.append(F(w*w, 4*L*L-u*u))
    assert min(critical) == critical[-1] == F(1, (1 << bits)-1)
    return len(critical)


def test(m, k, bits):
    r, _, D = word(m)
    c, s, d = word(k)
    N = 1 << bits
    rows = outputs(m, k, N)
    valid = certify(rows, N)
    # Independently cross-check against the two analytic correlations.
    a, b = F(c*c-2*s*s, d*d), F(2*r*c*s, D*d*d)
    L = N//4
    A = round(L*a)
    B = nearest(0, L*b.numerator, b.denominator)
    assert [u-v-w+t for u,v,w,t in rows] == [4*A,4*A,4*B,-4*B]
    exact_violation = 2*b*b > (1-abs(a))**2
    assert valid or (exact_violation and (N-1)*r*r > D*D)
    return exact_violation, valid, F(2*(A+B), L), rows


def run():
    if not __debug__:
        raise RuntimeError("Run without -O so all checks execute.")
    total = sum(cuts(b) for b in range(3,17))
    sweep = []
    for m in (83,88):
        for bits in (8,9,10,11):
            cases = [test(m,k,bits) for k in range(-120,121)]
            sweep.append(dict(m=m, bits=bits, exactExclusions=sum(c[0] for c in cases),
                              reportedExclusions=sum(not c[1] for c in cases)))
    examples = []
    for m, k, bits in [(88,-23,b) for b in range(8,12)] + [(83,-120,8)]:
        violation, valid, score, rows = test(m,k,bits)
        assert violation
        r, _, D = word(m)
        c, s, d = word(k)
        assert c*c >= 2*s*s and r*c*s >= 0  # Ordinary CHSH orientation.
        # Floating point is used for display only.
        exact = 2*((c*c-2*s*s)/(d*d) + 2*sqrt(2)*(r/D)*(c/d)*(s/d))
        examples.append(dict(m=m, k=k, bits=bits, overlapApprox=r/D, scoreApprox=exact,
                             reportedScore=str(score), counts=rows, commonTable=valid))
    assert [r["commonTable"] for r in examples] == [True, False, True, False, False]
    # Two fractional bits violate the even-translation hypothesis.
    local = [[3,1,1,3]]*3 + [[1,3,3,1]]
    coarse = [[round(F(n,2)) for n in row] for row in local]
    assert certify(local,8) and not certify(coarse,4)
    return dict(method="Nearest multiples of 1/2^bits, ties to even, exact integer comparisons",
                order="Setting rows 00,01,10,11. Within each row counts for outputs 00,01,10,11.",
                cutsChecked=total, cutBitRange=[3,16], signedKRange=[-120,120],
                sweep=sweep, examples=examples, twoBitCounterexample=coarse)


if __name__ == "__main__":
    result = json.dumps(run(), indent=2) + "\n"
    if sys.argv[1:] == ["--write"]:
        Path(__file__).with_suffix(".json").write_text(result, encoding="utf-8")
    else:
        print(result, end="")
