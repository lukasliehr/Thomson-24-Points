"""Reconstruct the hull marks and account for every angular leaf in the transcripts.

This audit uses vertex-by-vertex permutation search instead of face propagation.
It checks coverage, not the underlying continuous inequalities.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
import hashlib
import json
import lzma
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "Certificates"
VERTICES = range(24)
EDGES = set(range(66))
GRAPHS = (CERT / "area/pass4.g6").read_text().splitlines()
STAGES = ("other", "single", "pairs", "corners", "rim", "opposites", "fixed", "free57")
LEAVES = (149, 203, 179, 32, 69, 6, 145, 317)


def load(name):
    return json.loads((CERT / "candidateD" / (name + ".json")).read_bytes())


def witnesses(name):
    return json.loads(lzma.decompress((CERT / "last" / (name + ".xz")).read_bytes()))


def adjacency(key):
    assert len(key) == 47 and key[0] == "W"
    bits = "".join(f"{ord(c) - 63:06b}" for c in key[1:])
    pairs = ((i, j) for j in VERTICES for i in range(j))
    edges = sorted(p for p, bit in zip(pairs, bits, strict=True) if bit == "1")
    assert len(edges) == 66
    neighbors = [set() for _ in VERTICES]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    assert all(len(neighbors[i] & neighbors[j]) == 2 for i, j in edges)
    return edges, neighbors


def automorphisms(n):
    # Every partial map preserves both adjacency and nonadjacency.
    color = [sorted(len(n[v]) for v in ns) for ns in n]
    choices = [{j for j in VERTICES if color[i] == color[j]} for i in VERTICES]
    def visit(p, left, possible):
        if not left:
            yield tuple(p[i] for i in VERTICES)
            return
        i = min(left, key=lambda a: len(possible[a]))
        rest = left - {i}
        for j in possible[i]:
            sub = {}
            for v in rest:
                sub[v] = possible[v] & n[j] if i in n[v] else possible[v] - n[j] - {j}
                if not sub[v]:
                    break
            else:
                yield from visit({**p, i: j}, rest, sub)
    return list(visit({}, set(VERTICES), choices))


def roots():
    assert len(GRAPHS) == 156 and len(set(GRAPHS)) == 156
    charts = {r["line"]: r for r in load("cuts")}
    assert sorted(charts) == [14, 37, 67, 88, 106, 132, 148]
    cases = {s: set() for s in STAGES}
    cases["other"] = {(i, -1, -1) for i in range(1, 157) if i not in charts}
    exclusive = {}
    totals = Counter()
    for i, r in charts.items():
        edges, n = adjacency(GRAPHS[i-1])
        assert r["g6"] == GRAPHS[i-1] and r["order"] == [list(e) for e in edges]
        assignments = [set(d["diagonals"]) for d in r["assignments"]]
        assert len(assignments) == (2 if i in (132, 148) else 1)
        common = EDGES - set.union(*assignments)
        assert common == set(r["C"])
        group = []
        for perm in automorphisms(n):
            acts = [edges.index(tuple(sorted((perm[u], perm[v])))) for u, v in edges]
            assert set(acts) == EDGES
            labels = [assignments.index({acts[e] for e in d}) for d in assignments]
            group.append((perm, acts, labels))
        assert group
        # Each submitted representative must cover a full orbit disjoint from the others.
        seen = set()
        for e, count in r["singles"]:
            image = {p[e] for _, p, _ in group}
            assert len(image) == count and seen.isdisjoint(image)
            seen.update(image)
            cases["single"].add((i, e, -1))
        assert seen == common
        totals["single"] += len(seen)
        first, second = assignments[0], assignments[-1]
        doubles = {frozenset(x) for x in product(first-second, second-first)}
        seen = set()
        for e, f, count in r["pairs"]:
            image = {frozenset((p[e], p[f])) for _, p, _ in group}
            assert len(image) == count and seen.isdisjoint(image)
            seen.update(image)
            cases["pairs"].add((i, e, f))
        assert seen == doubles
        totals["pairs"] += len(seen)
        for j, d in enumerate(assignments):
            assert len(d) == 6 and len({v for e in d for v in edges[e]}) == 12
            boundary = set()
            for e in d:
                u, v = edges[e]
                for h in n[u] & n[v]:
                    for w in (u, v):
                        boundary.add(edges.index(tuple(sorted((w, h)))))
                for v0 in edges[e]:
                    # The endpoint vertex is the primary mark after the assignment.
                    tag = min(((i, b[j], a[e], p[v0]) for p, a, b in group),
                              key=lambda q:(q[1],q[3],q[2]))
                    cases["corners"].add(tag)
                    totals["corners"] += 1
                if len(assignments) == 2:
                    cases["opposites"].add(min((i, b[j], a[e]) for _, a, b in group))
                    totals["opposites"] += 1
            assert len(boundary) == 24 and not d & boundary
            for e in EDGES-d:
                kind = "rim" if e in boundary else "fixed" if e in common else "free57"
                tag = min((i, b[j], a[e]) for _, a, b in group)
                cases[kind].add(tag)
                totals[kind] += 1
                if kind == "free57":
                    j0 = tag[1]
                    exclusive[tag] = assignments[j0] - assignments[1-j0]
    assert [len(cases[k]) for k in STAGES] == [149, 143, 9, 32, 64, 6, 96, 4]
    print("Physical marks before quotient",dict(totals))
    print("Roots", {s: len(cases[s]) for s in STAGES})
    return cases, exclusive


def addresses():
    cases, exclusive = roots()
    out = {}
    for kind in STAGES:
        data = witnesses(kind)
        result = set()
        if kind in ("corners", "opposites"):
            marks = load("flags")[1] if kind == "corners" else [
                a for a in load("diagonals") if a[0] in (132,148)]
            assert set(map(tuple,marks)) == cases[kind]
            for mark, record in zip(marks, data, strict=True):
                assert GRAPHS[mark[0]-1] == record["key"]
                result.add(str(mark if kind == "corners" else tuple(mark)))
        elif kind == "free57":
            switches = []
            def descend(mark, path, tree, above):
                if tree is None:
                    assert exclusive[mark] <= above
                    switches.append((mark,path))
                elif isinstance(tree, dict):
                    assert GRAPHS[mark[0]-1] == tree["key"]
                    result.add("%d/%d/%d/" % mark + path)
                else:
                    if len(tree) == 3:
                        edge, l, h = tree
                        cut = Fraction(".6")
                    else:
                        edge, value, l, h = tree
                        cut = Fraction(value)
                    assert edge in EDGES
                    descend(mark, path+"L", l, above)
                    descend(mark, path+"H", h, above | ({edge} if cut >= Fraction(".57") else set()))
            assert set(data) == {"%d/%d/%d" % mark for mark in cases[kind]}
            for mark in cases[kind]:
                descend(mark, "", data["%d/%d/%d" % mark], set())
            assert len(switches) == 6
            print("Justified assignment switches",len(switches))
        else:
            paths = defaultdict(list)
            axes = {}
            alphabet = "lh" if kind in ("other", "single", "pairs") else "LH"
            for row in data:
                indices, path, record = row[:-2], row[-2], row[-1]
                mark = tuple(indices if len(indices)==3 else indices[0])
                assert record["key"] == GRAPHS[mark[0]-1]
                label = ""
                for e, side in path:
                    assert e in EDGES and side in (0,1)
                    assert axes.setdefault((mark,label),e) == e
                    label += alphabet[side]
                paths[mark].append(label)
                result.add("%d/%d/%d/" % mark + label)
            assert set(paths) == cases[kind]
            # Prefix-free, with total dyadic mass one, is a complete binary tree.
            for labels in paths.values():
                labels.sort()
                assert not any(b.startswith(a) for a,b in zip(labels,labels[1:]))
                assert sum(Fraction(1,2**len(s)) for s in labels) == 1
        assert len(result)==LEAVES[STAGES.index(kind)]
        out[kind] = result
    print("PASS. All 1,100 angular comparisons accounted for.")
    return out


def transcript(path, expected):
    text = path.read_text()
    assert "Exit status 0" in text and "PASS. All essential comparisons" in text
    assert "Lower bound 223.346429715121538322" in text
    assert "Error norm below 0.733001" in text
    assert "Position radius 0.37, Gram radius 1.04" in text
    assert hashlib.sha256((CERT / "SHA256SUMS").read_bytes()).hexdigest() in text
    assert text.count("PASS crossing excluded") == 3
    assert "PASS. Ordered graph-specific comparisons." in text
    assert "PASS. All 64 completions" in text
    assert "6 switches 0 gaps []" in text
    assert text.count("Additional global inequality ") == 88
    # Cover all three input files through three shared sweeps of each.
    sweep = [tuple(map(int, row)) for row in re.findall(
        r"^PASS (\d+) accepted (\d+) unresolved (\d+)$", text, re.M)]
    assert len(sweep)==9
    start_sizes = (7126779,10257469,7411981)
    for i, size in enumerate(start_sizes):
        for count, closed, remaining in sweep[3*i:3*i+3]:
            assert size == count == closed + remaining
            size = remaining
    assert [sum(v[2] for v in sweep[i::3]) for i in range(3)] == [793100,63544,63399]
    count=63399
    for j,left in enumerate((61050,262,171,158,156)):
        assert f"PASS individual {j} closed {count-left} remaining {left} " in text
        count=left
    if "Thomson N=24, compact verification" in text:
        recorded=(ROOT / "Witnesses/archive.sha256").read_text().splitlines()
        for row in recorded:
            if row.endswith(".bin"):
                assert row.replace("area/pass","area/regen") in text
        print("PASS. Five regenerated factor streams match the archived SHA-256 values.")
    else:
        assert "Thomson N=24, direct verification" in text
    q=Fraction
    penalty=q(573,477803)
    target=q('223.347074052')
    B=q('223.346429715121538322')
    assert "coefficient 573/477803" in text
    assert 0<target-B<penalty*(q('.733001')-q(1,10**9))**2
    assert q('.733001')<q('1.04')
    assert 3*q('1.04')**2/8<1
    assert 16*q('.37')**2-q('.37')**4>2*q('1.04')**2
    assert B-target+penalty*(q('1.04')-q(1,10**9))**2>q('.00065276')
    print("PASS. Graph counts and rational localization inequalities match.")
    matches = re.findall(r"^(.+?) margin in billionths (\d+) univariate nodes (\d+) .*?face nodes (\d+)$",text,re.M)
    assert len(matches) == sum(LEAVES), len(matches)
    start, report = 0, {}
    for stage, count in zip(STAGES,LEAVES,strict=True):
        rows = matches[start:start+count]
        start += count
        assert {k for k,*_ in rows} == expected[stage]
        small = min(int(v) for _,v,_,_ in rows)
        assert small>0
        print(f"{stage:11} {count:3} leaves, minimum excess {small} billionths")
        for k,v,u,f in rows:
            assert int(u)>0 and int(f)>0
            report[stage,k] = v,u,f
    return report


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("logs", nargs="*", type=Path)
    reports = []
    trees = addresses()
    for log in cli.parse_args().logs:
        print(log.name)
        reports.append(transcript(log,trees))
    if reports:
        assert all(r == reports[0] for r in reports)
        print("PASS. All supplied angular reports agree.")
