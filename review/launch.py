"""Issue 6. Test every positive overlapping lag to depth 12 with integers.

Run python -B review/launch.py under Python 3.10+. No network or dependencies.
"""
import argparse
import json
from fractions import Fraction
from math import isqrt
from pathlib import Path

AXES = ((1, 0), (0, 1), (-1, 0), (0, -1))


def check(ok, data):
    if not ok:
        raise AssertionError(data)


def packed(train):
    """A bit per time slot in each of the four signed phase classes."""
    masks = [0] * 4
    for j, p in enumerate(train):
        check(p == AXES[j.bit_count() % 4], ("launch phase", j))
        masks[AXES.index(p)] |= 1 << j
    return masks


def correlation(masks, k):
    # R(k) = sum conj(u[j+k]) u[j]. Count differences of phase classes.
    counts = [0] * 4
    for late, mask in enumerate(masks):
        aligned = mask >> k
        for early, other in enumerate(masks):
            counts[(early - late) % 4] += (aligned & other).bit_count()
    return counts[0] - counts[2], counts[1] - counts[3]


def energy(train, k, p):
    """Add two pulses on the actual timeline, before dividing energy by N."""
    a, b = p
    out = train + [(0, 0)] * k
    for j, (x, y) in enumerate(train):
        c, d = out[j + k]
        out[j + k] = c + a*x - b*y, d + b*x + a*y
    return [x*x + y*y for x, y in out]


def check_columns(n, k, re, im):
    # The unnormalized real Gram matrix on quadratures 1,i at each origin
    # is N*I + K. Its trace-free part K squares to |R|^2*I.
    size, square = 1 << n, re*re + im*im
    check(0 < square <= (size - k)**2 < size**2, ("singular values", n, k))
    rows = ((0, 0, re, -im), (0, 0, im, re),
            (re, im, 0, 0), (-im, re, 0, 0))
    for i, row in enumerate(rows):
        for j, col in enumerate(rows):
            check(sum(a*b for a, b in zip(row, col)) == (square if i == j else 0),
                  ("Gram block", n, k, i, j))


def all_lags():
    train, previous, results = [(1, 0)], {}, []
    for n in range(13):
        size, masks, current = len(train), packed(train), {}
        for k in range(1, size):
            re, im = current[k] = correlation(masks, k)
            d = k & -k
            check(re % d == im % d == 0 and ((re + im) // d) % 2 == 1,
                  ("odd quotient", n, k))
            check(re*re + im*im >= d*d, ("lower bound", n, k))
            if k % 2 == 0:
                check((re, im) == tuple(2*x for x in previous[k // 2]), ("decimation", n, k))
            check_columns(n, k, re, im)
            # No fine phase dial required to exceed passivity. One of four
            # signed unit pairs has positive cross term Re(p * R).
            cross = [a*re - b*im for a, b in AXES]
            check(max(cross) > 0, ("no constructive quarter turn", n, k))
            if n <= 7:
                for p, c in zip(AXES, cross):
                    check(sum(energy(train, k, p)) == 2*size + 2*c, ("timeline", n, k, p))
        for k in (size, size + 1):
            check(correlation(masks, k) == (0, 0), ("disjoint", n, k))
            check(sum(energy(train, k, AXES[1])) == 2*size, ("disjoint energy", n, k))
        if n:
            k = size // 2
            check(current[k] == (0, -k), ("half sign", n))
            plus, minus = (energy(train, k, AXES[q]) for q in (1, 3))
            check(plus == [1]*k + [4]*k + [1]*k, ("half constructive", n))
            check(minus == [1]*k + [0]*k + [1]*k, ("half destructive", n))
            check(sum(plus[:k])*2 == size and sum(plus[k:])*2 == 5*size, "causal split")
            results.append({"depth": n, "overlapping_lags": len(current),
                            "half_R": list(current[k]),
                            "energies_plus_i_minus_i": [sum(plus)//size, sum(minus)//size]})
        # A blank-port split and a J turn on the delayed branch, with the
        # common factor 1/sqrt(2) carried symbolically at each level.
        train = train + [(-y, x) for x, y in train]
        previous = current
    return results


def floor_brackets():
    """Bound exact radicals by integer square roots, then check root crossings."""
    s = 10**15
    two, three, tail = (isqrt(t) for t in (2*s*s, 3*s*s, 5*s*s//2))
    lo, hi = (three - two - 1)//2, (three - two + 2)//2
    clo, chi = tail - two - 1, tail - two + 1
    check(0 < lo < hi < clo < chi < s//4, "bound order")
    # Both polynomials decrease strictly on (0,1/4).
    for a, b, poly in ((lo, hi, lambda x: 1 - 40*x*x + 16*x**4),
                       (clo, chi, lambda x: 1 - 36*x*x + 4*x**4)):
        check(poly(Fraction(a, s)) > 0 > poly(Fraction(b, s)), "radical bracket")
    return {"two_columns": [f"0.{x:015d}" for x in (lo, hi)],
            "causal_zero_prehistory": [f"0.{x:015d}" for x in (clo, chi)]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace review/launch.json")
    args = parser.parse_args()
    rows = all_lags()
    count = sum(row["overlapping_lags"] for row in rows)
    check(count == 8178, "coverage")
    result = {"overlapping_lags": count, "per_depth": rows,
              "absolute_error_floor_intervals": floor_brackets()}
    target = Path(__file__).with_suffix(".json")
    if args.write:
        target.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8", newline="\n")
    else:
        check(json.loads(target.read_text(encoding="utf-8")) == result, "receipt mismatch")
    print(f"PASS. {count} overlapping lags, constructive and destructive signs, both error floors.")


if __name__ == "__main__":
    main()
