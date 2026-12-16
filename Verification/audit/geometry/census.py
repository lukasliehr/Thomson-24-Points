"""Small-order comparison of two sphere-triangulation generation rules.

This is a supplementary audit through order 16. No native generator is invoked.
Only Python's standard library is needed.
"""

from collections import Counter
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Observed population sizes, including the octahedron. The second row also
# agrees with the unfiltered census.
ALL = (1, 1, 2, 4, 10, 25, 87, 313, 1357, 6244, 30926)
RESTRICTED = (1, 1, 2, 4, 9, 21, 65, 183, 608, 1978, 6748)


def link(graph, pole):
    """Traverse the induced neighbor cycle of a vertex."""
    ring = graph[pole]
    first = min(ring)
    path = [first, min(ring & graph[first])]
    while len(path) < len(ring):
        following, = (ring & graph[path[-1]]) - {path[-2]}
        path.append(following)
    assert set(path) == ring and path[0] in graph[path[-1]]
    assert all(len(graph[x] & ring) == 2 for x in ring)
    return path


def split(graph, pole, arc):
    """Retain the two arc endpoints at both halves of a split vertex."""
    new = len(graph)
    a, b = arc[0], arc[-1]
    moved = set(arc[1:-1])
    out = list(graph)
    out.append(set(arc) | {pole})
    out[pole] = (graph[pole] - moved) | {new}
    out[a] = graph[a] | {new}
    out[b] = graph[b] | {new}
    for x in moved:
        out[x] = (graph[x] - {pole}) | {new}
    return out


def general(graph):
    """Try every nonconsecutive pair of link vertices at every pole."""
    for pole in range(len(graph)):
        ring = link(graph, pole)
        d = len(ring)
        for i, j in combinations(range(d), 2):
            if 1 < j - i < d - 1:
                yield split(graph, pole, ring[i:j + 1])


def special(graph):
    """Try the two moves in the proof, with no pruning by automorphisms."""
    for i, neighbors in enumerate(graph):
        for j in neighbors:
            if j < i:
                continue
            u, v = graph[i] & graph[j]
            if max(len(graph[u]), len(graph[v])) > 6:
                continue
            new = len(graph)
            out = list(graph)
            out.append({u, v, i, j})
            out[u] = graph[u] | {new}
            out[v] = graph[v] | {new}
            out[i] = (graph[i] - {j}) | {new}
            out[j] = (graph[j] - {i}) | {new}
            yield out

    fours = {i for i in range(len(graph)) if len(graph[i]) == 4}
    for pole, neighbors in enumerate(graph):
        if len(neighbors) != 6:
            continue
        ring = link(graph, pole)
        for j in range(3):
            y, z = ring[j], ring[j + 3]
            if max(len(graph[y]), len(graph[z])) <= 6 and fours <= {y, z}:
                yield split(graph, pole, ring[j:j + 4])


def code(graph):
    """Return full adjacency rows after a deterministic rooted traversal.

    The degree colors only restrict the set of starts. All color ties are kept.
    No correctness property of a hash function or a traversal word is needed.
    """
    degrees = list(map(len, graph))
    colors = [(degrees[i], tuple(sorted(degrees[j] for j in ring)))
              for i, ring in enumerate(graph)]
    top = min(colors)

    def rooted(a, b, c):
        order = [a, b, c]
        marks = {a: 0, b: 1, c: 2}
        i = 0
        while len(order) < len(graph):
            p = order[i]
            i += 1
            q = next(v for v in order if v in graph[p])
            r = next(v for v in order if v in graph[p] & graph[q])
            for _ in range(degrees[p] - 2):
                v, = (graph[p] & graph[r]) - {q}
                if v not in marks:
                    marks[v] = len(order)
                    order.append(v)
                q, r = r, v
        return tuple(sum(1 << marks[v] for v in graph[u]) for u in order)

    def starts():
        for i, first in enumerate(colors):
            if first != top:
                continue
            second = min(colors[j] for j in graph[i])
            for j in graph[i]:
                if colors[j] != second:
                    continue
                common = graph[i] & graph[j]
                third = min(colors[k] for k in common)
                for k in common:
                    if colors[k] == third:
                        yield i, j, k

    return min(rooted(*root) for root in starts())


def audit(graph):
    """Check all inverse-move prerequisites and the two cycle-count formulas."""
    n = len(graph)
    d = list(map(len, graph))
    for i, ring in enumerate(graph):
        assert i not in ring and d[i] >= 4
        for j in ring:
            assert i in graph[j] and len(graph[i] & graph[j]) == 2
    assert sum(d) == 6*n - 12
    if max(d) > 7:
        return

    if min(d) == 4:
        def legal(u, v, p, q):
            r = len(graph[u] & graph[v]) == 3
            if r:
                assert min(d[p], d[q]) >= 5
            return r

        for i in range(n):
            if d[i] == 4:
                a, b, c, f = link(graph, i)
                # Evaluate both diagonals even when the first is admissible.
                assert any((legal(a, c, b, f), legal(b, f, a, c)))
    else:
        def good(i, j):
            x = graph[i] - graph[j] - {j}
            y = graph[j] - graph[i] - {i}
            return not any(graph[v] & y for v in x)

        assert any(d[i] == d[j] == 5 and good(i, j)
                   for i in range(n) for j in graph[i])

    common = [graph[i] & graph[j] for i, j in combinations(range(n), 2)
              if j not in graph[i]]
    twice_cycles = sum(v not in graph[u] for s in common for u, v in combinations(s, 2))
    choices = sum(len(s) * (len(s) - 1) // 2 for s in common)
    assert twice_cycles == choices - (3*n - 6)
    if twice_cycles == 2*d.count(4) and all(
            d[i] > 4 or min(d[j] for j in graph[i]) > 4 for i in range(n)):
        occ = Counter(map(len, common))
        assert occ[3] == 2*d.count(4) and max(occ) <= 3
        assert occ[2] == 3*n - 6 - 4*d.count(4)


def main():
    octahedron = [set(range(6)) - {x, x ^ 1} for x in range(6)]
    graphs = {code(octahedron): octahedron}
    print("order  all-splits  degrees-4-to-7", flush=True)
    print(f"{6:5d} {1:11d} {1:15d}", flush=True)
    for n in range(7, 17):
        short = {code(child) for graph in graphs.values()
                 if max(map(len, graph)) <= 7 for child in special(graph)}
        graphs = {code(child): child for graph in graphs.values()
                  for child in general(graph)}
        filtered = set()
        for key, graph in graphs.items():
            audit(graph)
            if max(map(len, graph)) <= 7:
                filtered.add(key)
        assert filtered == short, (n, len(filtered - short), len(short - filtered))
        assert len(graphs) == ALL[n-6] and len(filtered) == RESTRICTED[n-6]
        print(f"{n:5d} {len(graphs):11d} {len(filtered):15d}", flush=True)
    print("PASS. Both sets of full adjacency keys agree at each order through 16.")


if __name__ == "__main__":
    main()
