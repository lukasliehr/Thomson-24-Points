#!/usr/bin/env python3
"""Unpack the data modules of the certificates and compare all Lean modules with the manifest.

    python3 Certificates/unpack.py            unpack every `*.lean.xz` below Certificates/, then check all modules
    python3 Certificates/unpack.py --check    only compare the modules with Certificates/MANIFEST.sha256
    python3 Certificates/unpack.py --clean    remove the unpacked modules again

A data module is stored as `Certificates/<folder>/<module>.lean.xz`, where `<module>` is the full name of a
module of the Lake libraries `T24` and `P24`. Lean needs the module `T24.Walk.W000` as the file
`LeanCode/T24/Walk/W000.lean`; this program writes these files. The folders below `Certificates/` only sort
the packed files.

`MANIFEST.sha256` lists the SHA-256 of every Lean module of the four libraries (`LeanCode/CAP`,
`LeanCode/CAPNumeral`, `LeanCode/P24`, `LeanCode/T24`), a data module in its unpacked form, with paths relative
to the root of the repository, in the format of `sha256sum`. The program needs Python 3 and its standard
library only. The option `--jobs N` sets the number of processes (default: all cores).
"""
import argparse
import hashlib
import lzma
import os
import sys
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
MANIFEST = os.path.join(HERE, "MANIFEST.sha256")
SOURCES = "LeanCode"


def read_manifest():
    digests = {}
    with open(MANIFEST, encoding="utf-8") as lines:
        for line in lines:
            line = line.rstrip("\n")
            if line:
                digest, path = line.split("  ", 1)
                digests[path] = digest
    return digests


def digest_of_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            block = f.read(1 << 20)
            if not block:
                return h.hexdigest()
            h.update(block)


def packed_modules():
    """Map `LeanCode/T24/Walk/W000.lean` to the path of `T24.Walk.W000.lean.xz` below Certificates/."""
    found = {}
    for folder, _, files in os.walk(HERE):
        for name in files:
            if name.endswith(".lean.xz"):
                module = SOURCES + "/" + name[: -len(".lean.xz")].replace(".", "/") + ".lean"
                if module in found:
                    raise SystemExit(f"two packed files for {module}")
                found[module] = os.path.join(folder, name)
    return found


def unpack_one(job):
    module, source, digest = job
    target = os.path.join(REPO, *module.split("/"))
    if os.path.exists(target) and digest_of_file(target) == digest:
        return module, "kept"
    with lzma.open(source, "rb") as f:
        data = f.read()
    if hashlib.sha256(data).hexdigest() != digest:
        return module, "MISMATCH"
    part = target + ".part"
    with open(part, "wb") as f:
        f.write(data)
    os.replace(part, target)
    return module, "unpacked"


def check_one(job):
    module, digest = job
    target = os.path.join(REPO, *module.split("/"))
    if not os.path.exists(target):
        return module, "MISSING"
    return module, "ok" if digest_of_file(target) == digest else "MISMATCH"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--check", action="store_true", help="only compare the modules with the manifest")
    parser.add_argument("--clean", action="store_true", help="remove the unpacked modules")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1, help="number of processes")
    args = parser.parse_args()

    manifest = read_manifest()
    packed = packed_modules()
    unknown = sorted(set(packed) - set(manifest))
    if unknown:
        print(f"FAILED: {len(unknown)} packed files are not in the manifest, e.g. {unknown[0]}", file=sys.stderr)
        return 1
    targets = {module: os.path.join(REPO, *module.split("/")) for module in packed}
    folders = {os.path.dirname(target) for target in targets.values()}

    if args.clean:
        removed = 0
        for module in sorted(packed):
            if os.path.exists(targets[module]):
                os.remove(targets[module])
                removed += 1
        for folder in folders:
            if os.path.isdir(folder) and not os.listdir(folder):
                os.rmdir(folder)
        print(f"removed {removed} unpacked modules")
        return 0

    bad = []
    with ProcessPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        if not args.check:
            for folder in folders:
                os.makedirs(folder, exist_ok=True)
            jobs = [(module, packed[module], manifest[module]) for module in sorted(packed)]
            counts = {}
            for done, (module, state) in enumerate(pool.map(unpack_one, jobs, chunksize=4), 1):
                counts[state] = counts.get(state, 0) + 1
                if state == "MISMATCH":
                    bad.append((module, state))
                if done % 100 == 0 or done == len(jobs):
                    print(f"  {done} of {len(jobs)} data modules", flush=True)
            print("data modules: " + ", ".join(f"{n} {state}" for state, n in sorted(counts.items())))
        agree = 0
        for module, state in pool.map(check_one, sorted(manifest.items()), chunksize=8):
            if state == "ok":
                agree += 1
            else:
                bad.append((module, state))
    print(f"modules of the manifest: {len(manifest)}; with the digest of the manifest: {agree}")
    for module, state in bad[:20]:
        print(f"  {state}: {module}", file=sys.stderr)
    if bad:
        print(f"FAILED: {len(bad)} modules are missing or differ from the manifest", file=sys.stderr)
        return 1
    print("all modules agree with the manifest")
    return 0


if __name__ == "__main__":
    sys.exit(main())
