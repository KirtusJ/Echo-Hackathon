"""Fast local consistency check for the ECHO research release.
Python 3.10+, standard library only. Does not invoke any proof checker or decoder.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PDF = "887cc483d998ab1fc1ec9a80ef4acdada3a38dd83f964e69b6a247b8e4e38142"
SCREEN = "2f2e4ee2b6ad51fb67db840791beb3d1f51274b68f63313d1013a2dbd12bd9ea"
MASTER = "0fd14add15d220824cdf88f9a79090dc558bcc9267f140e876b8308f84b78a3a"


def check(test, label):
    if not test:
        raise ValueError(label)


def report(name):
    return json.loads((ROOT / "review" / (name + ".json")).read_bytes())


def file_hash(path):
    h = hashlib.sha256()
    with path.open("rb") as fp:
        for chunk in iter(lambda: fp.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def text_hash(path):
    return hashlib.sha256(path.read_bytes().replace(b"\r", b"")).hexdigest()


def kernel():
    receipt = report("kernel")
    sources = {p.relative_to(ROOT).with_suffix("").as_posix() for p in (ROOT / "Echo").glob("*.lean")}
    names = set()
    modules = set()
    for row in receipt["rows"]:
        mod = row["module"]
        path = ROOT / (mod + ".lean")
        check(mod not in modules, "duplicate module")
        check(text_hash(path) == row["sha256"], path)
        s = path.read_text(encoding="utf-8")
        imports = [m.replace(".", "/") for m in re.findall(r"^import (Echo\.[a-zA-Z]+)", s, re.M)]
        check(row["imports"] == imports and set(imports) <= modules, "imports of " + mod)
        if mod == "Echo":
            check(set(imports) == sources, "root coverage")
        check(len(re.findall("^#print axioms ", s, re.M)) == len(row["axioms"]), path)
        for item in row["axioms"]:
            check(set(item["uses"]) <= {"Classical.choice", "propext", "Quot.sound"}, item["name"])
            check(item["name"] not in names, "repeated theorem")
            names.add(item["name"])
        modules.add(mod)
    check(modules == sources | {"Echo"} and len(sources) == receipt["modules"] == 31, "library size")
    check(receipt["printed"] == len(names) == 316, "printed axiom checks")


def arithmetic():
    rows = report("receiver")["receipt"]
    ids = {row["id"] for row in rows}
    check(len(ids) == len(rows) == 60, "claim identity")
    check(sum(r["verdict"].startswith("PROVED ") for r in rows) == 49, "positive controls")
    check(sum(r["verdict"].startswith("REFUTED ") for r in rows) == 11, "negative controls")
    for row in rows:
        for key, ext in (("statement", ".spo1"), ("evidence", ".spe1")):
            path = ROOT / "claims" / (row["id"] + ext)
            check(file_hash(path) == row[key], path)
    check(report("receiver")["limit"].startswith("INCONCLUSIVE "), "search boundary")


def traces():
    replay = report("replay")
    check(len(replay["headless"]) == 37, "endpoint coverage")
    rows = replay["streams"]
    check(len(rows) == 25 and sum(r["rows"] for r in rows) == 81830, "trace coverage")
    for row in rows:
        check(row["rows"] == 5 * (2 ** row["n"]) - 3, "trace length")
        if row["n"] == 8:
            path = ROOT / "art" / "data" / ("fault.txt" if row["flip"] else "clean.txt")
            check(text_hash(path) == row["sha256"], path)
            check(len(path.read_bytes().splitlines()) == row["rows"] + 1, "END receipt")


def film(movie, digest, frame_report, time_report):
    native, motion = report(frame_report), report(time_report)
    check(file_hash(movie) == digest == native["sha256"] == motion["sha256"], movie)
    check(movie.stat().st_size == native["bytes"] == motion["bytes"], "movie size")
    check(native["ok"] and (native["width"], native["height"]) == (3840, 2160), "native readout")
    counts = [v for group in native["returnRejections"].values() for v in group.values()]
    check(len(counts) == 14 and all(v == 1 for v in counts), "terminal controls")
    check(motion["frames"] == motion["timing"]["packets"] == 4290, "motion grid")
    check(motion["timing"]["endSeconds"] == 143 and motion["paired"] == 631, "end")
    check(motion["spatial"]["strictBest"] > 0.9 * 631, "centered alignment")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--master", type=Path, help="also check a separately supplied master MP4")
    args = parser.parse_args()
    kernel()
    arithmetic()
    traces()
    check(file_hash(ROOT / "release" / "ECHO.pdf") == PDF, "release PDF")
    film(ROOT / "release" / "ECHO.mp4", SCREEN, "screen", "screen-reversal")
    if args.master is not None:
        film(args.master, MASTER, "encoded", "reversal")
    print("PASS. Release bytes, recorded proof inputs, import coverage, signed data and film receipts.")
    print("This checks consistency with the recorded run. See README.md for fresh computation.")
