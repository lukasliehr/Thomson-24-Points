#!/usr/bin/env python3
"""Writes thomson-24-minimizer.svg: the minimizer for 24 points, rotating about a fourfold axis.

    python3 Visualization/make_svg.py

The picture is an animated SVG without scripts. It shows the configuration `X b c` of `Showcase.lean` with the
numbers `b₀`, `c₀` rounded to fifteen places. The configuration is mapped to itself by the rotation of 90
degrees about the axis through the centres of two opposite squares, so the animation only stores a turn of 90
degrees and repeats it: every point then stands where its image stood, and the picture is the same. Between the
stored positions the browser interpolates. The program uses the standard library of Python only. It follows the
program of the same name in the repository for 16 points.
"""
import itertools
import math
import os

# ---- the configuration ----------------------------------------------------------------------------
B, C = 0.512488305191310, 0.290468124012041   # `b₀`, `c₀` of Showcase.lean, rounded to fifteen places
u = 1 / math.sqrt(1 + B * B + C * C)
v, w = B * u, C * u
X0 = [(u, v, w), (u, -v, -w), (-u, v, -w), (-u, -v, w),                # the family `X` of Showcase.lean
      (u, -w, v), (u, w, -v), (-u, w, v), (-u, -w, -v),
      (v, u, -w), (-v, u, w), (v, -u, w), (-v, -u, -w),
      (v, w, u), (-v, -w, u), (v, -w, -u), (-v, w, -u),
      (w, u, v), (-w, u, -v), (-w, -u, v), (w, -u, -v),
      (-w, v, u), (w, -v, u), (w, v, -u), (-w, -v, -u)]
ENERGY = "223.347"                       # the minimal energy, rounded
N = len(X0)
assert N == 24
assert all(abs(math.hypot(*p) - 1) < 1e-15 for p in X0)
# the energy of these points is the minimal energy of the theorem, up to the rounding
assert abs(sum(1 / math.dist(p, q) for p, q in itertools.combinations(X0, 2)) - 223.34707405180511) < 1e-9


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def unit(a):
    n = math.sqrt(dot(a, a))
    return (a[0] / n, a[1] / n, a[2] / n)


def permutation(images):
    """The permutation of the points that a map of the configuration to itself induces, or None."""
    perm = []
    for q in images:
        j = min(range(N), key=lambda t: math.dist(q, X0[t]))
        if math.dist(q, X0[j]) > 1e-9:
            return None
        perm.append(j)
    return perm if sorted(perm) == list(range(N)) else None


def parity(s):
    """The sign of a permutation of 0, 1, 2."""
    return (s[1] - s[0]) * (s[2] - s[0]) * (s[2] - s[1]) // 2


# the 24 rotations of the cube, `IsCubeRotation` of Showcase.lean: a permutation of the coordinates and signs
# whose product is the sign of the permutation. They map the configuration to itself, and it is a single orbit
CUBE = [(s, e) for s in itertools.permutations(range(3)) for e in itertools.product((1, -1), repeat=3)
        if e[0] * e[1] * e[2] == parity(s)]
ROTATIONS = [permutation([tuple(e[k] * p[s[k]] for k in range(3)) for p in X0]) for s, e in CUBE]
assert all(perm is not None for perm in ROTATIONS) and len({tuple(perm) for perm in ROTATIONS}) == 24
assert all({perm[i] for perm in ROTATIONS} == set(range(N)) for i in range(N))
# no reflection in a plane through the centre maps the configuration to itself
for i, j in itertools.combinations(range(N), 2):
    nrm = unit(sub(X0[i], X0[j]))
    assert permutation([sub(p, tuple(2 * dot(nrm, p) * c for c in nrm)) for p in X0]) is None

# the axis: the third coordinate axis; the rotation of 90 degrees about it maps the configuration to itself
QUARTER_TURN = permutation([(-y, x, z) for x, y, z in X0])
assert QUARTER_TURN in ROTATIONS


def vertices(theta):
    """The 24 points after a rotation by `theta` about the axis, which is vertical."""
    c, s = math.cos(theta), math.sin(theta)
    return [(c * x - s * y, s * x + c * y, z) for x, y, z in X0]


FACES = []                               # the 38 faces of the convex hull, corners in cyclic order, outward orientation
for a, b, c in itertools.combinations(range(N), 3):
    nrm = cross(sub(X0[b], X0[a]), sub(X0[c], X0[a]))
    side = [dot(nrm, sub(p, X0[a])) for p in X0]
    if all(x < 1e-9 for x in side) or all(x > -1e-9 for x in side):
        corners = [q for q in range(N) if abs(side[q]) < 1e-9]
        if corners[:3] == [a, b, c]:     # every face once, also if it has more than three corners
            centre = unit(tuple(sum(X0[q][k] for q in corners) for k in range(3)))
            e1 = unit(sub(X0[a], tuple(dot(X0[a], centre) * t for t in centre)))
            e2 = cross(centre, e1)
            corners.sort(key=lambda q: math.atan2(dot(X0[q], e2), dot(X0[q], e1)))
            k = corners.index(a)
            FACES.append(tuple(corners[k:] + corners[:k]))
assert len(FACES) == 38
# they are the triangles and the squares of the lists `triangles` and `squares` of Showcase.lean
TRIANGLES = [(0, 4, 12), (0, 5, 8), (0, 8, 16), (0, 12, 16), (1, 4, 10), (1, 5, 14), (1, 10, 19), (1, 14, 19),
             (2, 6, 9), (2, 7, 15), (2, 9, 17), (2, 15, 17), (3, 6, 13), (3, 7, 11), (3, 11, 18), (3, 13, 18),
             (4, 10, 21), (4, 12, 21), (5, 8, 22), (5, 14, 22), (6, 9, 20), (6, 13, 20), (7, 11, 23), (7, 15, 23),
             (8, 17, 22), (9, 16, 20), (10, 18, 21), (11, 19, 23), (12, 16, 20), (13, 18, 21), (14, 19, 23),
             (15, 17, 22)]
SQUARES = [(0, 4, 1, 5), (2, 6, 3, 7), (8, 16, 9, 17), (10, 18, 11, 19), (12, 20, 13, 21), (14, 22, 15, 23)]
assert sorted(tuple(sorted(f)) for f in FACES if len(f) == 3) == TRIANGLES
assert sorted(min(f, f[:1] + f[:0:-1]) for f in FACES if len(f) == 4) == SQUARES

# the 60 edges
EDGES = sorted({tuple(sorted((f[k], f[(k + 1) % len(f)]))) for f in FACES for k in range(len(f))})
assert len(EDGES) == 60

# the list `edges` of Showcase.lean
PATTERN = [(0, 4), (0, 5), (0, 8), (0, 12), (0, 16), (1, 4), (1, 5), (1, 10), (1, 14), (1, 19), (2, 6), (2, 7),
           (2, 9), (2, 15), (2, 17), (3, 6), (3, 7), (3, 11), (3, 13), (3, 18), (4, 10), (4, 12), (4, 21), (5, 8),
           (5, 14), (5, 22), (6, 9), (6, 13), (6, 20), (7, 11), (7, 15), (7, 23), (8, 16), (8, 17), (8, 22),
           (9, 16), (9, 17), (9, 20), (10, 18), (10, 19), (10, 21), (11, 18), (11, 19), (11, 23), (12, 16),
           (12, 20), (12, 21), (13, 18), (13, 20), (13, 21), (14, 19), (14, 22), (14, 23), (15, 17), (15, 22),
           (15, 23), (16, 20), (17, 22), (18, 21), (19, 23)]
# the edges of the convex hull are these 60 pairs, the pairs of points with an inner product above 0.6: every point
# has five neighbours
assert EDGES == sorted(PATTERN)
assert all((dot(X0[i], X0[j]) > 0.6) == ((i, j) in PATTERN) for i, j in itertools.combinations(range(N), 2))
DEGREE = [sum(1 for e in EDGES if i in e) for i in range(N)]
assert all(DEGREE[i] == 5 for i in range(N))

# ---- the picture ----------------------------------------------------------------------------------
W, HEIGHT = 840, 440
CX, CY, RAD = 228, 212, 160              # the centre and the radius of the sphere in the picture
DIST = 6.0                               # the distance of the camera from the centre
ELEV = math.radians(19)                  # its elevation
START = math.radians(14)                 # the rotation of the first picture
BALL = 0.058                             # the radius of a point, in units of the sphere
STEPS = 18                               # stored positions per 90 degrees: every 5 degrees
DUR = "10.5s"                            # the time of a turn of 90 degrees

PAGE, INK, INK2, MUTED = "#f9f9f7", "#0b0b0b", "#52514e", "#6f6e69"
BLUE = "#2a78d6"
EDGE, FACE, TINT, RIM = "#6f6e68", "#6a7f9e", "#8794a8", "#5b6b84"
COLOR = {i: BLUE for i in range(N)}
GRAD = {BLUE: "b"}

FOCAL = RAD * math.sqrt(DIST * DIST - 1)                     # the sphere has the radius RAD
CAM = (math.cos(ELEV), 0.0, math.sin(ELEV))                  # the direction to the camera
RIGHT = (0.0, 1.0, 0.0)
UPV = (-math.sin(ELEV), 0.0, math.cos(ELEV))
LIGHT = (0.45, -0.55, 0.70)                                  # the direction to the light
LIGHT = tuple(c / math.sqrt(sum(x * x for x in LIGHT)) for c in LIGHT)


def smooth(x, lo, hi):
    t = min(1.0, max(0.0, (x - lo) / (hi - lo)))
    return t * t * (3 - 2 * t)


def project(p):
    """The place of a point in the picture, and the scale of lengths at this point."""
    s = FOCAL / (DIST - dot(p, CAM))
    return CX + s * dot(p, RIGHT), CY - s * dot(p, UPV), s


def frame(theta):
    """Everything that the picture shows for one rotation."""
    pts = vertices(theta)
    eye = tuple(DIST * c for c in CAM)
    xy = [project(p) for p in pts]
    # a point is in front if it lies on the side of the sphere that the camera sees
    front = [smooth(dot(p, CAM) - 1 / DIST, -0.035, 0.035) for p in pts]
    facing, shade = [], []
    for face in FACES:
        a, b, c = face[:3]
        n = unit(cross(sub(pts[b], pts[a]), sub(pts[c], pts[a])))
        assert all(dot(n, sub(q, pts[a])) < 1e-9 for q in pts), "the faces are not the convex hull"
        centre = tuple(sum(pts[i][k] for i in face) / len(face) for k in range(3))
        facing.append(dot(n, unit(sub(eye, centre))))
        shade.append(max(0.0, dot(n, LIGHT)))
    return pts, xy, front, facing, shade


FRAMES = [frame(START + j * (math.pi / 2) / STEPS) for j in range(STEPS + 1)]


def num(x, digits=1):
    s = f"{x:.{digits}f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def animate(attr, values):
    """An attribute with its first value, and the animation if the value changes."""
    if all(v == values[0] for v in values):
        return f' {attr}="{values[0]}"', ""
    return (f' {attr}="{values[0]}"',
            f'<animate attributeName="{attr}" dur="{DUR}" repeatCount="indefinite" values="{";".join(values)}"/>')


def element(tag, static, animated):
    attrs, anims = "", ""
    for attr, values in animated:
        a, b = animate(attr, values)
        attrs += a
        anims += b
    return f"<{tag}{static}{attrs}>{anims}</{tag}>" if anims else f"<{tag}{static}{attrs}/>"


def mix(color, other, t):
    a = [int(color[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(other[i:i + 2], 16) for i in (1, 3, 5)]
    return "#" + "".join(f"{round(x + (y - x) * t):02x}" for x, y in zip(a, b))


def faces():
    out = []
    for f, face in enumerate(FACES):
        pts = [" ".join(f"{num(fr[1][i][0])},{num(fr[1][i][1])}" for i in face) for fr in FRAMES]
        # a face that looks at the camera is shaded by the light, a face on the far side is faint
        op = [num(0.035 + smooth(fr[3][f], -0.04, 0.04) * (0.025 + 0.095 * fr[4][f]), 3) for fr in FRAMES]
        out.append(element("polygon", "", [("points", pts), ("fill-opacity", op)]))
    return out


def edges():
    out = []
    adjacent = {}
    for f, face in enumerate(FACES):
        for i in range(len(face)):
            adjacent.setdefault(frozenset((face[i], face[(i + 1) % len(face)])), []).append(f)
    for a, b in EDGES:
        fa = adjacent[frozenset((a, b))]
        assert len(fa) == 2
        ds, ops = [], []
        for pts, xy, front, facing, shade in FRAMES:
            (x1, y1, s1), (x2, y2, s2) = xy[a], xy[b]
            # the edge ends at the surfaces of its two points
            length = math.hypot(x2 - x1, y2 - y1)
            ux, uy = (x2 - x1) / length, (y2 - y1) / length
            t1, t2 = BALL * s1 * 0.92, BALL * s2 * 0.92
            ds.append(f"M{num(x1 + ux * t1)} {num(y1 + uy * t1)}L{num(x2 - ux * t2)} {num(y2 - uy * t2)}")
            # an edge is in front if one of its two faces looks at the camera
            vis = smooth(max(facing[fa[0]], facing[fa[1]]), -0.04, 0.04)
            ops.append(num(0.22 + 0.7 * vis, 2))
        out.append(element("path", "", [("d", ds), ("stroke-opacity", ops)]))
    return out


def points(layer):
    """The points of the far side (`layer` 0) or of the near side (`layer` 1).

    A point of the far side is drawn in a paler colour, as if seen through haze, and it is opaque. While
    a point passes the outline of the sphere, its near copy fades in over its far copy."""
    out = []
    for i in range(N):
        near = [fr[2][i] for fr in FRAMES]
        if layer:
            op = [num(v, 2) for v in near]
        else:
            op = ["1" if v < 0.98 else "0" for v in near]
        if all(v == "0" for v in op):
            continue
        cx = [num(fr[1][i][0]) for fr in FRAMES]
        cy = [num(fr[1][i][1]) for fr in FRAMES]
        r = [num(BALL * fr[1][i][2], 2) for fr in FRAMES]
        grad = GRAD[COLOR[i]] + ("" if layer else "f")
        out.append(element("circle", f' fill="url(#{grad})"', [("cx", cx), ("cy", cy), ("r", r), ("opacity", op)]))
    return out


HAZE = "#e7e8ea"                         # the colour towards which the far side fades


def gradient(name, color, haze=0.0):
    stops = [(0, mix(color, "#ffffff", 0.62)), (.45, color), (1, mix(color, "#000000", 0.38))]
    return (f'<radialGradient id="{name}" cx=".34" cy=".3" r=".8">'
            + "".join(f'<stop offset="{num(o, 2)}" stop-color="{mix(c, HAZE, haze)}"/>' for o, c in stops)
            + "</radialGradient>")


TX = 506                                 # the left edge of the text


def legend(y, color, text):
    return (f'<circle cx="{TX + 6}" cy="{y - 5}" r="5.5" fill="url(#{GRAD[color]})"/>'
            f'<text x="{TX + 23}" y="{y}">{text}</text>')


def check_loop():
    """After 90 degrees the picture is the first picture: every point stands where its image stood."""
    first, last = FRAMES[0], FRAMES[-1]
    tol = 1e-6
    turn = None
    for perm in (QUARTER_TURN, [QUARTER_TURN.index(i) for i in range(N)]):
        if all(abs(u - v) < tol for i in range(N) for u, v in zip(last[1][i], first[1][perm[i]])):
            turn = perm
    assert turn is not None
    for i in range(N):
        j = turn[i]
        assert COLOR[i] == COLOR[j]
        assert abs(last[2][i] - first[2][j]) < tol
    index = {frozenset(f): k for k, f in enumerate(FACES)}
    for f, face in enumerate(FACES):
        g = index[frozenset(turn[i] for i in face)]
        assert abs(last[3][f] - first[3][g]) < tol and abs(last[4][f] - first[4][g]) < tol
    assert {frozenset((turn[i], turn[j])) for i, j in EDGES} == {frozenset(e) for e in EDGES}


def svg():
    font = "Inter,system-ui,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif"
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HEIGHT}" width="{W}" height="{HEIGHT}" '
        f'font-family="{font}" role="img" aria-labelledby="t d">',
        '<title id="t">The minimizer for 24 points: a polyhedron with 32 triangular and 6 square faces</title>',
        '<desc id="d">Twenty-four points on the unit sphere, rotating about the axis through the centres of two '
        'opposite squares: the 24 images of one point under the rotations of a cube. '
        f'Its Coulomb energy {ENERGY} is the minimum for 24 points.</desc>',
        "<defs>",
        gradient("b", BLUE), gradient("bf", BLUE, 0.52),
        f'<radialGradient id="glass"><stop offset="0" stop-color="{TINT}" stop-opacity=".02"/>'
        f'<stop offset=".7" stop-color="{TINT}" stop-opacity=".05"/>'
        f'<stop offset=".92" stop-color="{RIM}" stop-opacity=".13"/>'
        f'<stop offset="1" stop-color="{RIM}" stop-opacity=".34"/></radialGradient>',
        '<radialGradient id="shine"><stop offset="0" stop-color="#fff" stop-opacity=".75"/>'
        '<stop offset=".5" stop-color="#fff" stop-opacity=".22"/>'
        '<stop offset="1" stop-color="#fff" stop-opacity="0"/></radialGradient>',
        '<radialGradient id="shadow"><stop offset="0" stop-color="#141a2a" stop-opacity=".19"/>'
        '<stop offset=".6" stop-color="#141a2a" stop-opacity=".06"/>'
        '<stop offset="1" stop-color="#141a2a" stop-opacity="0"/></radialGradient>',
        "</defs>",
        f'<rect x=".5" y=".5" width="{W - 1}" height="{HEIGHT - 1}" rx="14" fill="{PAGE}" stroke="{INK}" '
        'stroke-opacity=".1"/>',
        f'<ellipse cx="{CX}" cy="{CY + RAD + 25}" rx="{round(RAD * 0.8)}" ry="14" fill="url(#shadow)"/>',
        f'<circle cx="{CX}" cy="{CY}" r="{RAD}" fill="url(#glass)" stroke="{RIM}" stroke-opacity=".28"/>',
        "<g>", *points(0), "</g>",
        f'<g fill="{FACE}">', *faces(), "</g>",
        f'<g fill="none" stroke="{EDGE}" stroke-width="1.4" stroke-linecap="round">',
        *edges(), "</g>",
        "<g>", *points(1), "</g>",
        f'<ellipse cx="{CX - 64}" cy="{CY - 86}" rx="54" ry="29" transform="rotate(-38 {CX - 64} {CY - 86})" '
        'fill="url(#shine)"/>',
        # the text, in the manner of the page lukasliehr.github.io/energy-minimization
        f'<text x="{TX}" y="120" font-size="13" fill="{MUTED}">Thomson problem for 24 points</text>',
        f'<text font-size="23" font-weight="600" fill="{INK}" letter-spacing="-.35">'
        f'<tspan x="{TX}" y="152">Polyhedron with</tspan>'
        f'<tspan x="{TX}" y="180">32 triangles and 6 squares</tspan></text>',
        f'<g font-size="14" fill="{INK2}">',
        legend(224, BLUE, "One orbit of the 24 rotations of a cube"),
        "</g>",
        f'<line x1="{TX}" y1="252" x2="{W - 44}" y2="252" stroke="{INK}" stroke-opacity=".1"/>',
        f'<text x="{TX}" y="282" font-size="12" fill="{MUTED}">Minimal Coulomb energy</text>',
        f'<text x="{TX}" y="316" font-size="27" font-weight="600" fill="{INK}" letter-spacing="-.5">{ENERGY}</text>',
        "</svg>",
    ]
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "thomson-24-minimizer.svg")
    check_loop()
    text = svg()
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    print(path, len(text.encode()), "bytes")
