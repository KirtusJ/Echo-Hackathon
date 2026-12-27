"""One-sample clock and bounded delay lines vs Echo.Delays, integer numerators only.

From echo-project, run python -B review/stream.py (Python 3.10+).
Use --write to replace this test's receipt after reviewing changed results.
"""
import argparse
import hashlib
import json
from fractions import Fraction
from heapq import heappop, heappush
from itertools import permutations
from pathlib import Path
from typing import NamedTuple

BASE = Path(__file__).resolve().parent
Z, ZERO = (3, 4), (0, 0)


def check(ok, what):
    if not ok:
        raise AssertionError(what)


def frame(p):
    x, y = p
    return [x, y, -x, -y]


def rotate(p, k):
    x, y = p
    return ((x, y), (-y, x), (-x, -y), (y, -x))[k % 4]


def powers(n):
    return tuple(1 << i for i in range(n))


def launch(waits, seed):
    """Heap events run in frame time. The last collector stage launches first."""
    n = len(waits)
    heap, layers, wire = [(0, 0, seed)], [{} for _ in range(n + 1)], []
    while heap:
        slot, level, (x, y) = heappop(heap)
        check(slot not in layers[level], "delay collision")
        layers[level][slot] = x, y
        if level == n:
            check(4 * slot == len(wire), "gap in arrival train")
            wire.extend(frame((x, y)))
        else:
            heappush(heap, (slot, level + 1, (x, y)))
            heappush(heap, (slot + waits[-1 - level], level + 1, (-y, x)))
    check(len(wire) == 4 << n, "wire length")
    return wire, layers


class Reader:
    """One scalar in, one scalar out. The observer logs gate events externally."""
    def __init__(self, waits, observe):
        check(tuple(sorted(waits)) == powers(len(waits)), "unpacked schedule")
        self.waits = waits
        self.lines = [[None] * w for w in waits]
        self.live = [0] * len(waits)
        self.peak = self.live.copy()
        self.observe = observe
        self.tick, self.head, self.tail = 0, 0, [0]

    def offer(self, sample):
        slot, phase = divmod(self.tick, 4)
        self.tick += 1
        if phase == 0:
            self.head = sample
        elif phase == 1:
            check(not self.tail, "output overlap")
            self.tail = frame(self.combine(slot, self.head, sample))
        return self.tail.pop(0)

    def combine(self, slot, x, y):
        # No stages is the identity even for extra frames after the window.
        if not self.waits:
            return x, y
        if slot >= 1 << len(self.waits):
            return ZERO
        for _ in range(slot.bit_count()):
            x, y = y, -x
        for row, w in enumerate(self.waits):
            # A pair reaches this row only after all earlier bits have been set.
            line = self.lines[row]
            index = slot % w
            if (slot & w) == 0:
                check(line[index] is None, "delay line overwrite")
                line[index] = slot, x, y
                self.live[row] += 1
                self.peak[row] = max(self.live[row], self.peak[row])
                return ZERO
            check(line[index] is not None, "missing early input")
            early, a, b = line[index]
            check(early + w == slot, "wrong waiting time")
            line[index] = None
            self.live[row] -= 1
            root, detail = (a + x, b + y), (a - x, b - y)
            self.observe(self.tick - 1, row, root, detail)
            x, y = root
        return x, y


def reference(waits, samples):
    """Offline local clocks. Evaluate receive at t+d, then collect on that train."""
    # Initial scale 1/sqrt(2)^n. Each receive increases the exponent by one.
    train = [rotate((samples[t], samples[t + 1]),
                    -sum(bool(t // 4 & w) for w in waits))
             for t in range(0, len(samples), 4)]
    gates, offset = {}, 0
    for row, delay in enumerate(waits):
        offset += delay
        slots = {0}
        for w in waits[row + 1:]:
            slots |= {a + w for a in slots}
        nxt = [ZERO] * (len(train) - delay)
        for a in slots:
            u, v = train[a], train[a + delay]
            nxt[a] = tuple(sum(c) for c in zip(u, v))
            diff = tuple(s - t for s, t in zip(u, v))
            gates[row, a + offset] = nxt[a], diff
        train = nxt
    out = [0] * (4 * offset + 1)
    for x, y in train:
        out.extend((x, y, -x, -y))
    return out, gates


class Trace(NamedTuple):
    gates: dict
    peak: list


def read(waits, wire):
    """Include two slots beyond the nominal window and the final drain tick."""
    size = 1 << len(waits)
    samples = wire + [0] * (4 * (size + 2) - len(wire))
    check(len(samples) == 4 * (size + 2), "test exceeds observation window")
    observed = {}

    def record(tick, row, root, detail):
        slot, phase = divmod(tick, 4)
        check(phase == 1 and (row, slot) not in observed, "incorrect firing tick")
        observed[row, slot] = root, detail

    reader = Reader(waits, record)
    out = [reader.offer(x) for x in samples + [0]]
    expected, gates = reference(waits, samples)
    check(out == expected, "serialReceiver differs from local-clock recurrence")
    check(observed == gates and len(gates) == size - 1, "collect event mismatch")
    check(not any(reader.live) and not reader.tail, "undrained buffer")
    return out, Trace(observed, reader.peak)


def pulse(size, p):
    # At the root divide by sqrt(2)^(2*n) = size. Ticks are zero based.
    return [0] * (4 * size - 3) + [size * x for x in frame(p)] + [0] * 8


def residuals(trace):
    return {k: d for k, (_, d) in trace.gates.items() if d != ZERO}


def oracle_text(n, cut, layers, wire, out, trace):
    """Express timed events in the local tree bases of signals/Oracle.lean."""
    rows = []

    def add(tag, k, i, p):
        rows.append(f"{tag} {k} {i} {p[0]} {p[1]}\n")

    for k, layer in enumerate(layers):
        for i in range(1 << k):
            add("O", k, i, layer[i << (n - k)])
    for i in range(1 << n):
        add("A", n, i, wire[4 * i:4 * i + 2])
    d, bad = ZERO, 0
    for r in range(n):
        k = n - 1 - r
        for i in range(1 << k):
            slot = ((i + 1) << (r + 1)) - 1
            root, detail = trace.gates[r, slot]
            # Exact.receive undoes J only on the merged branch. Its surviving
            # prefix still carries one J for each remaining right turn.
            d = rotate(detail, i.bit_count())
            add("R", k, i, rotate(root, i.bit_count()))
            add("D", k, i, d)
            bad += int(k > 0 and d != ZERO)
    a, b = out[(4 << n) - 3:(4 << n) - 1]
    rows.append(f"END {n} {cut} {a} {b} {d[0]} {d[1]} {bad}\n")
    return "".join(rows)


def check_oracles(oracle_dir):
    streams = json.loads((BASE / "replay.json").read_text(encoding="utf-8"))["streams"]
    hashes = {(s["n"], s["flip"]): s["sha256"] for s in streams}
    cases, ticks, gates, film = 0, 0, 0, {}
    for n in range(13):
        size, waits = 1 << n, powers(n)
        clean, layers = launch(waits, Z)
        for cut in range(1 + int(n > 0)):
            wire = clean if not cut else clean[:2 * size] + [-x for x in clean[2 * size:]]
            out, trace = read(waits, wire)
            check(out == pulse(size, ZERO if cut else Z), "wrong pulse or timing")
            scar = {(n - 1, size - 1): (3 * size, 4 * size)} if cut else {}
            check(residuals(trace) == scar, "detail mismatch")
            text = oracle_text(n, cut, layers, wire, out, trace)
            digest = hashlib.sha256(text.encode("ascii")).hexdigest()
            check(hashes[n, cut] == digest, f"oracle stream mismatch {n}-{cut}")
            if oracle_dir is not None:
                raw = (oracle_dir / f"{n}-{cut}.txt").read_text(encoding="ascii")
                check(raw == text, f"raw Lean trace mismatch {n}-{cut}")
            if n == 8:
                name = "fault" if cut else "clean"
                raw = (BASE.parent / "art" / "data" / f"{name}.txt").read_text(encoding="ascii")
                check(raw == text, f"film source mismatch {name}")
                film[name] = {"rows_including_END": len(text.splitlines()), "sha256": digest}
            cases += 1
            ticks += len(out)
            gates += len(trace.gates)
    return {"streams": cases, "ticks_including_silence": ticks, "gate_pairs": gates,
            "matched_depth8_files": film}


def check_orders():
    # d assigns delays to names. 'order' lists the named stages in recovery order.
    counts, peaks = {}, {}
    for n in (0, 1, 2, 3, 4, 8):
        d0, o0 = powers(n), tuple(range(n))
        if n == 8:
            assignments = (d0, d0[::-1], (32, 2, 8, 1, 128, 16, 4, 64))
            orders = (o0, o0[::-1], (4, 6, 2, 0, 5, 7, 1, 3))
        else:
            assignments, orders = tuple(permutations(d0)), tuple(permutations(o0))
        size, cases, distinct = 1 << n, 0, set()
        canonical, _ = launch(d0, Z)
        payload = [x for i in range(size) for x in frame((i * i + 2, 1 - 3 * i))]
        for d in assignments:
            for order in orders:
                waits = tuple(d[i] for i in order)
                distinct.add(waits)
                wire, _ = launch(waits, Z)
                check(wire == canonical, "permutation blind spot violated")
                out, trace = read(waits, wire)
                check(out == pulse(size, Z) and not residuals(trace), "order dependence")
                # A different payload at each slot exposes incorrect pairings.
                read(waits, payload)
                if n == 8 and d == d0:
                    peaks[",".join(map(str, waits))] = trace.peak
                cases += 1
        counts[str(n)] = {"assignment_order_pairs": cases, "distinct_wait_orders": len(distinct)}
    return {"cases_by_depth": counts, "peak_frames_by_wait_order_depth8": peaks}


def check_impulses():
    """Place a single unit numerator at each wire tick, including redundant taps."""
    cases = []
    for waits in ((), (1,), powers(8), (16, 64, 4, 1, 32, 128, 2, 8)):
        size = 1 << len(waits)
        visible, details = 0, 0
        for tick in range(4 * size):
            slot, phase = divmod(tick, 4)
            wire = [0] * (4 * size)
            wire[tick] = 1
            out, trace = read(waits, wire)
            expected, path = [0] * len(out), {}
            if phase < 2:
                # A single raw input travels to the root and to one detail
                # per row. At each row timing forces the collected bit to 1.
                delta = rotate((1, 0), phase - slot.bit_count())
                first = 4 * (size - 1) + 1
                expected[first:first + 4] = frame(delta)
                due = slot
                for row, w in enumerate(waits):
                    due |= w
                    sign = -1 if slot & w else 1
                    path[row, due] = tuple(sign * x for x in delta)
            check(out == expected and residuals(trace) == path, f"impulse {waits} tick {tick}")
            visible += int(any(out))
            details += len(path)
        cases.append({"waits": list(waits), "wire_ticks": 4 * size,
                      "visible_at_root": visible, "nonzero_detail_events": details})
    return cases


def controls():
    waits, size = powers(8), 256
    wire, _ = launch(waits, Z)
    out, trace = read(waits, wire)
    first = 4 * (size - 1) + 1
    ticks = [t for t, x in enumerate(out) if x]
    check(ticks == list(range(first, first + 4)), "output support")

    def defects(samples):
        # An external framing check, deliberately outside readSlot.
        return sum(samples[i:i + 4] != frame(samples[i:i + 2]) for i in range(0, 4 * size, 4))

    def report(samples):
        values, run = read(waits, samples)
        return {"return": [str(Fraction(x, size)) for x in values[first:first + 4]],
                "nonzero_details": len(residuals(run)), "malformed_frames": defects(samples)}

    corrupt = [x + int(i % 4 >= 2) for i, x in enumerate(wire)]
    y, altered = read(waits, corrupt)
    check(defects(corrupt) == size and out == y and trace.gates == altered.gates,
          "redundancy should be invisible to readSlot")
    late = wire[1:] + [0]
    y, altered = read(waits, late)
    check(y == pulse(size, (4, -3)) and not residuals(altered), "one-tick phase alias")
    rotated = [wire[i - i % 4 + (i + 1) % 4] for i in range(len(wire))]
    y2, altered2 = read(waits, rotated)
    check(y2 == y and altered2 == altered and defects(rotated) == 0,
          "frame-valid quarter turn should match a late reader")
    early = [0] + wire
    y, altered = read(waits, early)
    check(y != out and residuals(altered), "one-tick early control failed")
    frame_early = [0] * 4 + wire
    y, altered = read(waits, frame_early)
    check(y != out and residuals(altered) and defects(frame_early) == 0,
          "whole-frame shift control failed")
    # Each frame is valid in both inputs. At depth one a change in the
    # last second quadrature can affect the first returned scalar.
    short, _ = launch((1,), Z)
    other = short.copy()
    other[5] += 1
    other[7] -= 1
    u, _ = read((1,), short)
    v, _ = read((1,), other)
    check(short[:5] == other[:5] and u[:5] == v[:5] and (u[5], v[5]) == (6, 7),
          "missing dependence on the present tick")
    # collect [] is pass-through. A nonempty collector has a finite gate window.
    extra = frame((7, -2))
    passthrough, _ = read((), frame(Z) + extra)
    gated, _ = read((1,), short + extra)
    check(passthrough[5:9] == extra and gated == u, "out-of-window behavior")
    witness = [str(Fraction(x, 2)) for x in (u[5], v[5])]
    return {"clean": {"nonzero_ticks": ticks, **report(wire)},
            "both_redundant_samples_plus_one": report(corrupt),
            "reader_one_tick_late": report(late),
            "valid_frame_quarter_turn": report(rotated),
            "reader_one_tick_early": report(early),
            "reader_one_frame_early": report(frame_early),
            "loss_if_stopped_at_last_input_tick": str(Fraction(out[4 * size], size)),
            "depth1_same_through_tick4": {"return_at_tick5": witness}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace review/stream.json")
    parser.add_argument("--oracle-dir", type=Path, help="also compare raw Oracle.lean traces")
    args = parser.parse_args()
    result = {"oracle": check_oracles(args.oracle_dir), "orders": check_orders(),
              "impulses": check_impulses(), "controls": controls()}
    target = BASE / "stream.json"
    if args.write:
        target.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8", newline="\n")
    else:
        check(json.loads(target.read_text(encoding="utf-8")) == result, "receipt mismatch")
    print("PASS. Signed stream, bounded delay lines, absolute tick offsets and controls.")


if __name__ == "__main__":
    main()
