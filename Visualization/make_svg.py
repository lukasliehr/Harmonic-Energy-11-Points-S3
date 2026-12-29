#!/usr/bin/env python3
"""Writes five-points-three-pairs.svg: the minimizer for 11 points on the three-sphere.

    python3 Visualization/make_svg.py

The picture is an animated SVG without scripts. The minimizer has five points on the great sphere x4 = 0 and three pairs of points that the
reflection x4 -> -x4 exchanges. The picture shows the stereographic projection from the point (0,0,0,1) to the space x4 = 0: the great sphere
goes to the unit sphere, and the two points of a pair go to two points on one ray from the centre, one inside and one outside the unit sphere,
that the inversion in the sphere exchanges. The lines join the 21 pairs of points with an inner product above 0.2, the pairs of nearest
points. The animation is a turn about the axis that is nearly orthogonal to the three rays. The program uses the standard library of Python only.
"""
import math
import os

# ---- the configuration ----------------------------------------------------------------------------
FIXED = [(1.0, 0.0, 0.0), (0.204454030967, -0.572648350007, -0.793896981009), (0.037534199607, 0.999295343660, 0.0),
         (0.329635517510, 0.162161623544, 0.930077434112), (-0.802319025204, -0.018255183326, -0.596616233502)]
PAIRS = [(0.036946433900, -0.755382624726, 0.262788742166, 0.599144496991), (0.222436360676, 0.291555630657, -0.457910355427, 0.809836703338),
         (-0.639541758191, 0.181824347166, 0.425355742370, 0.614002230240)]
X = [p + (0.0,) for p in FIXED] + [(a, b, c, s * h) for a, b, c, h in PAIRS for s in (-1, 1)]
N = len(X)
assert N == 11 and all(abs(sum(t * t for t in x) - 1) < 1e-11 for x in X)
ENERGY = sum(1 / math.dist(X[i], X[j]) ** 2 for i in range(N) for j in range(i))
assert abs(ENERGY - 28.208956505018) < 1e-10
DOT = lambda x, y: sum(a * b for a, b in zip(x, y))
EDGES = [(i, j) for i in range(N) for j in range(i) if DOT(X[i], X[j]) > 0.2]
assert len(EDGES) == 21
Y = [tuple(t / (1 - x[3]) for t in x[:3]) for x in X]        # the stereographic projection


def frame():
    """An orthonormal basis whose last vector is nearly orthogonal to the three rays: the least eigenvector of the sum of their projections."""
    rays = [tuple(t / math.sqrt(1 - h * h) for t in (a, b, c)) for a, b, c, h in PAIRS]
    m = [[sum(r[i] * r[j] for r in rays) for j in range(3)] for i in range(3)]
    v = (0.3, 0.5, 0.8)
    for _ in range(4000):
        v = tuple(3 * v[i] - sum(m[i][j] * v[j] for j in range(3)) for i in range(3))
        n = math.sqrt(DOT(v, v))
        v = tuple(t / n for t in v)
    e = rays[0]
    e = tuple(e[i] - DOT(e, v) * v[i] for i in range(3))
    n = math.sqrt(DOT(e, e))
    e = tuple(t / n for t in e)
    return e, (v[1] * e[2] - v[2] * e[1], v[2] * e[0] - v[0] * e[2], v[0] * e[1] - v[1] * e[0]), v


BASIS = frame()
Z = [tuple(DOT(y, b) for b in BASIS) for y in Y]

# ---- the picture ----------------------------------------------------------------------------------
W, HEIGHT = 840, 440
CX, CY = 226, 206                        # the place of the centre of the sphere in the picture
UNIT = 63.0                              # the radius of the sphere in the picture
ELEV = math.radians(20)                  # the elevation of the camera
STEPS = 40                               # stored positions per turn: every 9 degrees
BALL = 7.4                               # the radius of a point in the picture
DUR = 40                                 # the time of a turn, in seconds
PAGE, INK, INK2, MUTED, HAZE = "#f9f9f7", "#0b0b0b", "#52514e", "#6f6e69", "#e3e5e9"
BLUE, GREEN = "#2a78d6", "#149a6b"       # the pairs, and the points on the great sphere
TURNS = [math.radians(12) + 2 * math.pi * k / STEPS for k in range(STEPS + 1)]


def place(p, turn):
    """The place in the picture of a point of the space after a rotation, and its depth towards the camera."""
    a, b, height = p
    right, depth = a * math.cos(turn) - b * math.sin(turn), a * math.sin(turn) + b * math.cos(turn)
    return CX + UNIT * right, CY - UNIT * (height * math.cos(ELEV) - depth * math.sin(ELEV)), depth * math.cos(ELEV) + height * math.sin(ELEV)


def num(x, digits=1):
    s = f"{x:.{digits}f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def mix(color, other, t):
    a, b = ([int(c[i:i + 2], 16) for i in (1, 3, 5)] for c in (color, other))
    return "#" + "".join(f"{round(x + (y - x) * t):02x}" for x, y in zip(a, b))


def animation(tag, attr, values, extra=""):
    return f'<{tag} attributeName="{attr}"{extra} dur="{DUR}s" repeatCount="indefinite" values="{";".join(values)}"/>'


def line(i, j):
    q = [(place(Z[i], turn), place(Z[j], turn)) for turn in TURNS]
    ds = [f"M{num(a[0])} {num(a[1])}L{num(b[0])} {num(b[1])}" for a, b in q]
    depth = [max(-1.0, min(1.0, (a[2] + b[2]) / 3)) for a, b in q]
    colors = [mix(INK2, HAZE, min(0.85, max(0.12, 0.5 - 0.5 * d))) for d in depth]
    return depth[0], f'<path d="{ds[0]}" stroke="{colors[0]}">' + animation("animate", "d", ds) + animation("animate", "stroke", colors) + "</path>"


def point(j):
    q = [place(Z[j], turn) for turn in TURNS]
    pos = [f"{num(x)} {num(y)}" for x, y, _ in q]
    depth = [max(-1.0, min(1.0, d / 2.2)) for _, _, d in q]
    rad, near = [num(BALL * (1 + 0.16 * d), 2) for d in depth], [num(min(1.0, max(0.0, 0.62 + 0.8 * d)), 2) for d in depth]
    g, r = "g" if j < 5 else "b", animation("animate", "r", rad)
    return (f'<g transform="translate({pos[0]})">' + animation("animateTransform", "transform", pos, ' type="translate"')
            + f'<circle r="{rad[0]}" fill="url(#{g}f)">{r}</circle><circle r="{rad[0]}" fill="url(#{g})" opacity="{near[0]}">{r}'
            + animation("animate", "opacity", near) + "</circle></g>")


def gradient(name, color, haze=0.0):
    stops = [(0, mix(color, "#ffffff", 0.62)), (.45, color), (1, mix(color, "#000000", 0.38))]
    return (f'<radialGradient id="{name}" cx=".34" cy=".3" r=".8">'
            + "".join(f'<stop offset="{num(o, 2)}" stop-color="{mix(c, HAZE, haze)}"/>' for o, c in stops) + "</radialGradient>")


TX = 462                                 # the left edge of the text


def row(y, balls, first, second):
    """A row of the legend: the unit circle with balls on it, or inside and outside of it, and two lines of text."""
    cx, r = TX + 28, 17
    return (f'<circle cx="{cx}" cy="{y}" r="{r}" fill="{INK2}" fill-opacity=".05" stroke="{INK2}" stroke-width="1.2" stroke-opacity=".5"/>'
            + "".join(f'<circle cx="{num(cx + r * s * math.cos(t))}" cy="{num(y - r * s * math.sin(t))}" r="4.4" fill="url(#{c})"/>' for s, t, c in balls)
            + f'<text x="{TX + 70}" y="{y - 3}" font-size="14" fill="{INK2}">{first}</text><text x="{TX + 70}" y="{y + 15}" font-size="12.5" fill="{MUTED}">{second}</text>')


def svg():
    font = "Inter,system-ui,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif"
    lines = [t for _, t in sorted((line(i, j) for i, j in EDGES), key=lambda z: z[0])]
    points = [point(j) for j in sorted(range(N), key=lambda j: place(Z[j], TURNS[0])[2])]
    circle = lambda h: (f'<ellipse cx="{CX}" cy="{num(CY - UNIT * h * math.cos(ELEV))}" rx="{num(UNIT * math.sqrt(1 - h * h))}" ry="{num(UNIT * math.sqrt(1 - h * h) * math.sin(ELEV))}" '
                        f'fill="none" stroke="{INK2}" stroke-width=".8" stroke-opacity=".22"/>')
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HEIGHT}" width="{W}" height="{HEIGHT}" font-family="{font}" role="img" aria-labelledby="t d">',
        '<title id="t">The minimizer for 11 points on the three-sphere: five points on a great sphere and three mirrored pairs</title>',
        '<desc id="d">Eleven points of the unit sphere of four-dimensional space in stereographic projection. Five points lie on the unit sphere of the space of the picture. '
        'Three pairs of points lie on three rays from its centre, one point inside and one outside the sphere. Lines join the 21 pairs of nearest points. '
        f'The harmonic energy {ENERGY:.4f}… of this configuration is the minimum for 11 points.</desc>',
        "<defs>", gradient("b", BLUE), gradient("g", GREEN), gradient("bf", BLUE, 0.5), gradient("gf", GREEN, 0.5),
        '<radialGradient id="ball" cx=".38" cy=".32" r=".8"><stop offset="0" stop-color="#f6f7f9"/><stop offset=".7" stop-color="#e9ecf1"/><stop offset="1" stop-color="#d9dde4"/></radialGradient>',
        '<radialGradient id="shadow"><stop offset="0" stop-color="#141a2a" stop-opacity=".15"/><stop offset=".6" stop-color="#141a2a" stop-opacity=".05"/>'
        '<stop offset="1" stop-color="#141a2a" stop-opacity="0"/></radialGradient>', "</defs>",
        f'<rect x=".5" y=".5" width="{W - 1}" height="{HEIGHT - 1}" rx="14" fill="{PAGE}" stroke="{INK}" stroke-opacity=".1"/>',
        f'<ellipse cx="{CX}" cy="336" rx="150" ry="10" fill="url(#shadow)"/>',
        f'<circle cx="{CX}" cy="{CY}" r="{num(UNIT)}" fill="url(#ball)" stroke="{INK2}" stroke-width=".9" stroke-opacity=".35"/>', *(circle(h) for h in (-0.55, 0.0, 0.55)),
        '<g fill="none" stroke-width="1.7" stroke-linecap="round">', *lines, "</g>", *points,
        f'<text x="{TX}" y="62" font-size="13" fill="{MUTED}">Harmonic energy of 11 points on S³</text>',
        f'<text font-size="21" font-weight="600" fill="{INK}" letter-spacing="-.35"><tspan x="{TX}" y="93">Five points on a great sphere</tspan>'
        f'<tspan x="{TX}" y="119">and three mirrored pairs</tspan></text>',
        row(172, [(1, math.radians(18 + 72 * k), "g") for k in range(5)], "Five points in the space x₄ = 0", "fixed by the reflection x₄ → −x₄"),
        row(238, [(s, math.radians(90 + 120 * k), "b") for k in range(3) for s in (0.5, 1.55)], "Three pairs of mirror images", "one point inside, one outside the sphere"),
        f'<text font-size="12.5" fill="{MUTED}"><tspan x="{TX}" y="288">Left: stereographic projection. The reflection becomes the</tspan>'
        f'<tspan x="{TX}" y="305">inversion in the sphere. The lines join the 21 pairs of</tspan><tspan x="{TX}" y="322">nearest points.</tspan></text>',
        f'<line x1="{TX}" y1="336" x2="{W - 44}" y2="336" stroke="{INK}" stroke-opacity=".1"/>',
        f'<text x="{TX}" y="363" font-size="12" fill="{MUTED}">Minimal harmonic energy</text>',
        f'<text x="{TX}" y="396" font-size="27" font-weight="600" fill="{INK}" letter-spacing="-.5">{math.floor(ENERGY * 1e7) / 1e7:.7f}…</text>', "</svg>"]
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "five-points-three-pairs.svg")
    text = svg()
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    xs = [place(z, t)[:2] for z in Z for t in TURNS]
    print(path, len(text.encode()), "bytes; points between x", num(min(x for x, _ in xs)), num(max(x for x, _ in xs)), "and y", num(min(y for _, y in xs)), num(max(y for _, y in xs)))
