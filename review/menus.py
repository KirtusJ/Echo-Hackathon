"""Exact reconstruction and negative controls for the geometry review."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "art" / "data"
N = 256


def profile(masks):
    replies = [tuple((i & m).bit_count() % 2 for m in masks) for i in range(8)]
    counts = Counter(sum(a != b for a,b in zip(x,y)) for x,y in combinations(replies,2))
    return {"masks": masks, "signatures": len(set(replies)), "pairs": dict(sorted(counts.items()))}


def menus():
    cases = [[1,2,4], [2,1,4], [3,2,4], [7], [1,2,4,3], [1,2,4,7],
             list(range(1,8)), [2,4,5,6], [2,3,4,5]]
    results = list(map(profile, cases))
    assert results[-1]["pairs"] == {2:24, 4:4}
    assert results[-2]["pairs"] == {1:4, 2:12, 3:12}
    assert all(sorted(m.bit_count() for m in q) == [1,1,2,2] for q in cases[-2:])
    all_four = [profile(q) for q in combinations(range(1,8),4)]
    assert all(r["signatures"] == 8 for r in all_four)
    classes = Counter(min(r["pairs"]) for r in all_four)
    assert classes == {1:28, 2:7}
    assert len({tuple(r["pairs"].items()) for r in all_four}) == 2
    return dict(examples=results, fourMaskCountsByMinimumDistance=dict(classes))


def trial(name):
    rows = {}
    for line in (DATA / (name+".txt")).read_text(encoding="utf-8").splitlines():
        if line.startswith("END "):
            continue
        tag, k, i, a, b = line.split()
        key = tag, int(k), int(i)
        assert key not in rows
        rows[key] = (int(a), int(b))
    apex = [rows["A",8,i] for i in range(N)]
    returns = {k:v for k,v in rows.items() if k[0] in ("R","D")}
    return rows, apex, returns


def histories(rows, leaves):
    links, words = [], []
    for i in range(N):
        chain = [rows["O",k,i >> (8-k)] for k in range(9)]
        assert chain[-1] == leaves[i]
        w = 0
        for (a,b), z in zip(chain, chain[1:]):
            dot = a*z[0] + b*z[1]
            assert z == ((a,b) if dot > 0 else (-b,a))
            w = 2*w + int(dot == 0)
        words.append(w)
        links.append(chain[1:])
    assert words == list(range(N))
    prefix_degree = [0]*N
    spectra = [Counter() for _ in range(4)]
    for i,j in combinations(range(N),2):
        disagree = sum(x != y for x,y in zip(links[i],links[j]))
        if disagree == 1:
            prefix_degree[i] += 1
            prefix_degree[j] += 1
        for counts, d in zip(spectra, ((words[i]^words[j]).bit_count(),disagree,i^j,j-i)):
            counts[d] += 1
    assert prefix_degree == [1+((x^(x>>1)) & 127).bit_count() for x in words]
    best = [0]*9
    for mask in range(N):
        depths = [j+1 for j in range(8) if mask>>j & 1]
        seen = {tuple(path[k-1] for k in depths) for path in links}
        expected = 1
        for p,q in zip([0]+depths,depths):
            expected *= min(4,q-p+1)
        assert len(seen) == expected
        best[len(depths)] = max(best[len(depths)], len(seen))
    return dict(endpointMultiplicities=sorted(Counter(leaves).values()),
                snapshotsByBudget=best, degreeRange=[min(prefix_degree),max(prefix_degree)],
                metricChecks={name:[len(c),c[1]] for name,c in zip(
                    ("bits","prefix","weighted","accumulator"),spectra)})


def collect(leaves):
    out = {}
    for k in reversed(range(8)):
        parents = []
        for i, ((a,b),(c,d)) in enumerate(zip(leaves[::2], leaves[1::2])):
            # Undo the quarter turn and retain both unnormalized outputs.
            out["R",k,i] = (a+d,b-c)
            out["D",k,i] = (a-d,b+c)
            parents.append(out["R",k,i])
        leaves = parents
    return out


def recover(output):
    """Use only the final signed root and signed details to recover input modes."""
    nodes = [output["R",0,0]]
    for k in range(8):
        level = []
        for i,(a,b) in enumerate(nodes):
            c,d = output["D",k,i]
            assert (a+c)%2 == (b+d)%2 == 0
            level.extend([((a+c)//2,(b+d)//2), ((d-b)//2,(a-c)//2)])
        nodes = level
    return nodes


def swapped(seq):
    out = seq.copy()
    out[1], out[2] = out[2], out[1]
    return out


def routing(clean, fault):
    for _,leaves,expected in (clean, fault):
        assert collect(leaves) == collect(swapped(leaves)) == expected
        assert recover(expected) == leaves
    data = json.loads((DATA/"probes.json").read_text())
    arcs = {(i,j) for i in range(N)
            for j in data["to"][data["first"][i]:data["first"][i+1]]}
    assert arcs == {(i,i^(1<<b)) for i in range(N) for b in range(8)}
    perm = swapped(list(range(N)))
    assert data["fromZero"] == [x.bit_count() for x in perm]
    changed = len(arcs ^ {(perm[i], perm[j]) for i,j in arcs})
    assert changed == 48
    leaves = clean[1]
    histories = [[v] for v in recover(clean[2])]
    collisions, detail = [], []
    for trial_bit in [None, 7, 0, 1, 2, 3, 4, 5]:
        if trial_bit is not None:
            marked = [(-a,-b) if i>>trial_bit & 1 else (a,b)
                      for i,(a,b) in enumerate(leaves)]
            received = recover(collect(marked))
            assert received == marked
            if trial_bit == 7:
                assert marked == fault[1]
            if trial_bit == 0:
                detail = [collect(xs)["D",6,0] for xs in (marked,swapped(marked))]
            for h,v in zip(histories,received):
                h.append(v)
        sizes = Counter(map(tuple,histories)).values()
        collisions.append(sum(m*(m-1)//2 for m in sizes))
    assert detail == [(0,0),(12,16)] and collisions[-1] == 0
    assert max(Counter(leaves).values()) == 72
    assert collisions == [8128,4032,1984,960,448,192,64,0]
    return dict(arcSymmetricDifference=changed, firstBitDetail=detail,
                order=["clean",7,0,1,2,3,4,5], invisibleTranspositions=collisions)


def timing(order, leaves):
    at = {x:t for t,x in enumerate(order)}
    spans = [abs(at[i]-at[j]) for i,j in combinations(order,2) if (i^j).bit_count()==1]
    delays = set()
    def visit(base, size, start):
        assert start == at[base]
        if size == 1:
            return start, leaves[base]
        half = size//2
        delay = at[base+half]-start
        assert delay > 0
        delays.add(delay)
        t0, (a,b) = visit(base, half, start)
        t1, (c,d) = visit(base+half, half, start+delay)
        assert t0 < t1 == at[base+size-1] and (a-d,b+c) == (0,0)
        return t1, (a+d,b-c)
    assert visit(0,N,0) == (255,(768,1024))
    return dict(edges=len(spans), maximum=max(spans), spanSum=sum(spans),
                squareSum=sum(x*x for x in spans), launchDelayCount=len(delays),
                rank42=at[42], rank43=at[43], finalSlot=255, blankDetails=255)


def memory(order):
    held = []
    for t in range(N-1):
        pairs = 1 + (held[-1] if held else 0)
        for stage in order:
            if not t & stage:
                break
            pairs -= 1
        held.append(pairs)
    assert sum(held)==sum((128>>i)*v for i,v in enumerate(order))
    return dict(peakPairs=max(held), pairSlots=sum(held))


def gates():
    tree = {x:x&(x-1) for x in range(1,N)}
    assert all((x^p).bit_count()==1 for x,p in tree.items())
    def ancestors(x):
        while x:
            yield x
            x = tree[x]
    assert len(set(ancestors(127)) ^ set(ancestors(255))) == 15
    closure = {tuple(sorted((x^shift,p^shift))) for x,p in tree.items()
               for shift in range(N//2)}
    assert closure == {(i,j) for i,j in combinations(range(N),2) if (i^j).bit_count()==1}
    return dict(activeTreeEdges=len(tree), translationClosureEdges=len(closure),
                distance127to255=15)


def masks_by_depth():
    result = []
    for n in range(1, 15):
        size = 1 << n
        largest = max(Counter(x.bit_count()%4 for x in range(size)).values())
        assert 4*largest > size
        bits = (largest-1).bit_length()
        assert bits == n-1
        # Keep the clean phase and every coordinate sign except bit zero.
        assert len({(x.bit_count()%4, x>>1) for x in range(size)}) == size
        result.append([n, largest, bits])
    return result


def run():
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    clean, fault = trial("clean"), trial("fault")
    inc = [1<<i for i in range(8)]
    hales = sorted(range(N),key=lambda x:(x.bit_count(),-x))
    return dict(menus=menus(), depthLargestAndExtraSigns=masks_by_depth(),
                histories=histories(clean[0],clean[1]),
                routing=routing(clean,fault), gates=gates(),
                binary=timing(list(range(N)),clean[1]), hales=timing(hales,clean[1]),
                ascending=memory(inc), descending=memory(inc[::-1]))


if __name__=="__main__":
    result = json.dumps(run(),indent=2) + "\n"
    if sys.argv[1:] == ["--write"]:
        HERE.joinpath("menus.json").write_text(result,encoding="utf-8")
    else:
        print(result,end="")
