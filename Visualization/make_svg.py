#!/usr/bin/env python3
"""Writes two-minimizers.svg: the two minimizers for 6 points on the three-sphere.

    python3 Visualization/make_svg.py

The picture is an animated SVG without scripts. It shows the configurations `A` and `B` of `Showcase.lean`
side by side, each in a stereographic projection of the three-sphere to three-dimensional space. A great
circle becomes a circle and a great two-sphere becomes a sphere. The projection changes the distances, so
the tetrahedron and the triangles do not look regular.

Left, `A`: the centre of the projection is the point `P = (-1, -1, -1, √3) / √6`, which has the same distance
from the point `(0, 0, 0, 1)` of the pair and from the great two-sphere `x₄ = 0` of the tetrahedron. Then this
two-sphere becomes the sphere with the centre `(0, 0, -1)` and the radius √2, and the six edges of the
tetrahedron become arcs of circles on it. The pair and the vertex `(1, 1, 1, 0) / √3` lie on the vertical axis:
the pair at the heights `1 ± √2`, outside and inside the sphere, and the vertex at the top of the sphere. The
thin line between the two points of the pair is a half of a great circle. A rotation of 120 degrees about the
axis maps the picture to itself. The camera looks down at an angle of 45 degrees, because the tetrahedron
lies on the upper part of the sphere.

Right, `B`: the centre of the projection is the point `P = (cos α, sin α, cos β, sin β) / √2`, which has the
same distance from the two great circles of the triangles. Then the two circles have the radius √2, their
centres are the points `(0, 0, ±1)`, and they lie in two orthogonal planes through the vertical axis, so they
are linked. For `α = β = π/3` a rotation of 180 degrees about the axis maps the picture to itself. The camera
looks down at an angle of 13 degrees.

So the animation only stores a turn of 120 degrees for `A` and a turn of 180 degrees for `B` and repeats them.
Between the stored positions the browser interpolates. The program uses the standard library of Python only.
"""
import math
import os

# ---- the two configurations -----------------------------------------------------------------------
A = ([(0.0, 0.0, 0.0, 1.0), (0.0, 0.0, 0.0, -1.0)]
     + [(x / math.sqrt(3), y / math.sqrt(3), z / math.sqrt(3), 0.0)
        for x, y, z in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))])
B = ([(math.cos(2 * math.pi * k / 3), math.sin(2 * math.pi * k / 3), 0.0, 0.0) for k in range(3)]
     + [(0.0, 0.0, math.cos(2 * math.pi * k / 3), math.sin(2 * math.pi * k / 3)) for k in range(3)])
N = 6
ENERGY = "13/2"
# the two parts of a configuration: the pair (0) and the tetrahedron (1) of A, the two triangles of B
PART_A, PART_B = [0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 1, 1]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


# both energies are 13/2; the inner products are -1 in the pair, -1/3 in the tetrahedron and -1/2 in a triangle,
# and the two parts of a configuration are orthogonal
for X, part, inner in ((A, PART_A, (-1, -1 / 3)), (B, PART_B, (-1 / 2, -1 / 2))):
    energy = sum(1 / sum((a - b) ** 2 for a, b in zip(X[i], X[j])) for i in range(N) for j in range(i + 1, N))
    assert abs(energy - 13 / 2) < 1e-12 and all(abs(dot(p, p) - 1) < 1e-12 for p in X)
    assert all(abs(dot(X[i], X[j]) - (inner[part[i]] if part[i] == part[j] else 0)) < 1e-12
               for i in range(N) for j in range(i + 1, N))

# ---- the stereographic projections ----------------------------------------------------------------
R2 = math.sqrt(0.5)
RADIUS = math.sqrt(2)                    # the radius of the sphere of A and of the two circles of B


def stereo(p, pole, frame):
    """The image of a point of the three-sphere under the stereographic projection with the centre `pole`, in
    the coordinates of `frame`: an orthonormal basis of the hyperplane orthogonal to `pole`, whose last vector
    is the vertical axis of the picture."""
    assert all(abs(dot(u, v) - (u is v)) < 1e-12 for u in (pole, *frame) for v in (pole, *frame))
    s = 1 - dot(p, pole)
    return tuple(dot(p, w) / s for w in frame)


def partners(image, angle):
    """The rotation by `angle` about the axis maps the picture to itself: the point i to the point partner[i]."""
    c, s = math.cos(angle), math.sin(angle)
    turned = [(c * q[0] - s * q[1], s * q[0] + c * q[1], q[2]) for q in image]
    partner = [min(range(N), key=lambda j: math.dist(t, image[j])) for t in turned]
    assert all(math.dist(t, image[j]) < 1e-9 for t, j in zip(turned, partner))
    return partner


# A: the centre of the projection lies in the middle between the point A[0] of the pair and the point -A[2] of
# the two-sphere of the tetrahedron; the axis passes through the pair and through the vertex A[2]
POLE_A = tuple(R2 * (e - v) for e, v in zip(A[0], A[2]))
FRAME_A = (tuple((3 * v + w) / math.sqrt(8) for v, w in zip(A[3], A[2])),
           tuple(math.sqrt(3 / 8) * (v - w) for v, w in zip(A[4], A[5])),
           tuple(R2 * (e + v) for e, v in zip(A[0], A[2])))
IMAGE_A = [stereo(p, POLE_A, FRAME_A) for p in A]
SPHERE = (0.0, 0.0, -1.0)                # the centre of the sphere, the image of the two-sphere of the tetrahedron
assert all(abs(math.dist(q, SPHERE) - RADIUS) < 1e-12 for q in IMAGE_A[2:])
# on the axis: the pair outside and inside the sphere, and one vertex of the tetrahedron at its top
assert all(math.dist(q, (0, 0, h)) < 1e-12 for q, h in zip(IMAGE_A, (1 + RADIUS, 1 - RADIUS, RADIUS - 1)))
PARTNER_A = partners(IMAGE_A, 2 * math.pi / 3)
assert PARTNER_A == [0, 1, 2, 4, 5, 3]
# the six edges of the tetrahedron, directed such that the rotation maps an edge to an edge with its direction
EDGES = [(2, 3), (2, 4), (2, 5), (3, 4), (4, 5), (5, 3)]
assert all((PARTNER_A[i], PARTNER_A[j]) in EDGES for i, j in EDGES)

# B: the centre of the projection has the same distance from the two great circles
ALPHA = BETA = math.pi / 3
POLE_B = (R2 * math.cos(ALPHA), R2 * math.sin(ALPHA), R2 * math.cos(BETA), R2 * math.sin(BETA))
FRAME_B = ((-math.sin(ALPHA), math.cos(ALPHA), 0.0, 0.0), (0.0, 0.0, -math.sin(BETA), math.cos(BETA)),
           (R2 * math.cos(ALPHA), R2 * math.sin(ALPHA), -R2 * math.cos(BETA), -R2 * math.sin(BETA)))
IMAGE_B = [stereo(p, POLE_B, FRAME_B) for p in B]
CENTRE = (1.0, -1.0)                     # the heights of the centres of the two circles
# the circle 0, of the first triangle, lies in the plane of the first vector of the frame and the axis; the
# circle 1, of the second triangle, in the plane of the second vector and the axis
CIRCLE = PART_B
for i, q in enumerate(IMAGE_B):
    c = CIRCLE[i]
    assert abs(q[1 - c]) < 1e-12 and abs(math.dist(q, (0, 0, CENTRE[c])) - RADIUS) < 1e-12
AXIS_POINT = [i for i in range(N) if abs(IMAGE_B[i][0]) < 1e-9 and abs(IMAGE_B[i][1]) < 1e-9]
assert AXIS_POINT == [2, 5]              # one vertex of each triangle lies on the axis
PARTNER_B = partners(IMAGE_B, math.pi)
assert all(CIRCLE[i] == CIRCLE[PARTNER_B[i]] for i in range(N))

# A half of a circle is a pair (circle, side): the points of the circle whose coordinate along the horizontal
# direction of its plane has the sign `side`.
HALVES = [(0, 1), (0, -1), (1, 1), (1, -1)]


def half_of(i):
    return CIRCLE[i], (1 if IMAGE_B[i][CIRCLE[i]] > 0 else -1)


def angle_of(i):
    """The point `i` of B has the horizontal coordinate `RADIUS sin t` and the height `CENTRE + RADIUS cos t`."""
    c = CIRCLE[i]
    return math.atan2(IMAGE_B[i][c], IMAGE_B[i][2] - CENTRE[c])


# ---- the picture ----------------------------------------------------------------------------------
W, HEIGHT = 840, 480
UNIT = 62.0                              # the length of a unit in the picture
# a view: the place of the origin in the picture, and the elevation of the camera; the lowest points of the two
# pictures have the same height
VIEW_A = (210, 254.6, math.radians(45))
VIEW_B = (630, 238, math.radians(13))
STEP = math.radians(5)                   # the rotation between two stored positions
SPEED = math.radians(7.5)                # the rotation in a second
TURN_A, TURN_B = 2 * math.pi / 3, math.pi    # the stored turns
START_A, START_B = math.radians(50), math.radians(22.5)    # the rotations of the first picture
BALL = 7.0                               # the radius of a point in the picture
KAPPA = 4 / 3 * (math.sqrt(2) - 1)       # the control points of a quarter of a circle

PAGE, INK, INK2, MUTED = "#f9f9f7", "#0b0b0b", "#52514e", "#6f6e69"
BLUE, GREEN = "#2a78d6", "#149a6b"
HAZE = "#e7e8ea"                         # the colour towards which the far side fades
COLOR = (BLUE, GREEN)                    # the two parts of a configuration
GRAD = ("b", "g")
DUR_A, DUR_B = round(TURN_A / SPEED), round(TURN_B / SPEED)    # the times of the stored turns, in seconds
THETAS_A = [START_A + j * STEP for j in range(round(TURN_A / STEP) + 1)]
THETAS_B = [START_B + j * STEP for j in range(round(TURN_B / STEP) + 1)]


def turn(v, theta):
    """A vector of space after the rotation by `theta` about the axis, as the triple (to the right, towards
    the camera, upwards)."""
    c, s = math.cos(theta), math.sin(theta)
    return c * v[0] - s * v[1], s * v[0] + c * v[1], v[2]


def screen(view, right, depth, height):
    """The place in the picture of a point; the projection has no perspective."""
    cx, cy, elev = view
    return cx + UNIT * right, cy - UNIT * (height * math.cos(elev) - depth * math.sin(elev))


def num(x, digits=1):
    s = f"{x:.{digits}f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def mix(color, other, t):
    a = [int(color[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(other[i:i + 2], 16) for i in (1, 3, 5)]
    return "#" + "".join(f"{round(x + (y - x) * t):02x}" for x, y in zip(a, b))


def animation(tag, attr, values, dur, extra=""):
    return (f'<{tag} attributeName="{attr}"{extra} dur="{dur}s" repeatCount="indefinite" '
            f'values="{";".join(values)}"/>')


def switched(inner, shown, events, dur):
    """A group that is visible while `shown` holds. The time runs from 0 to 1 during a stored turn; `events`
    are the times at which `shown` changes, and it is asked in the middle between two of them."""
    times = [0.0] + events
    states = [shown((s + t) / 2) for s, t in zip(times, events + [1.0])]
    if not any(states):
        return ""
    if all(states):
        return f"<g>{inner}</g>"
    values = ["1" if s else "0" for s in states]
    keys = ";".join(num(t, 4) for t in times)
    return (f'<g opacity="{values[0]}">'
            + animation("animate", "opacity", values, dur, f' calcMode="discrete" keyTimes="{keys}"')
            + inner + "</g>")


def fade(d):
    """The size and the share of the full colour of a point with the depth `d`, in units of the radius."""
    d = min(1.0, max(-1.0, d))
    return num(BALL * (1 + 0.09 * d), 2), num(min(1.0, max(0.0, 0.5 + 0.62 * d)), 2)


def ball(c, places, dur):
    """A moving point: a pale copy, and over it a copy in full colour that fades with the depth. A place is
    a triple (x, y, depth)."""
    pos = [f"{num(x)} {num(y)}" for x, y, _ in places]
    rad, near = zip(*(fade(d) for _, _, d in places))
    r = animation("animate", "r", rad, dur)
    return (f'<g transform="translate({pos[0]})">'
            + animation("animateTransform", "transform", pos, dur, ' type="translate"')
            + f'<circle r="{rad[0]}" fill="url(#{GRAD[c]}f)">{r}</circle>'
            + f'<circle r="{rad[0]}" fill="url(#{GRAD[c]})" opacity="{near[0]}">{r}'
            + animation("animate", "opacity", near, dur) + "</circle></g>")


def still(c, x, y, d=0.0):
    """A point on the axis: it does not move."""
    rad, near = fade(d)
    at = f'cx="{num(x)}" cy="{num(y)}" r="{rad}"'
    return f'<circle {at} fill="url(#{GRAD[c]}f)"/><circle {at} fill="url(#{GRAD[c]})" opacity="{near}"/>'


# ---- A: the sphere with the tetrahedron, and the pair ---------------------------------------------
def minus(a, b):
    return tuple(x - y for x, y in zip(a, b))


def cross(a, b):
    return a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]


def unit(a):
    return tuple(x / math.sqrt(dot(a, a)) for x in a)


def edge(i, j):
    """The image of the edge from A[i] to A[j] of the tetrahedron, the shortest arc of a great circle: an arc
    of a circle on the sphere. The circle has the centre `c` and the radius `r`, `e1` and `e2` are orthonormal
    vectors of its plane, and the arc consists of the points `c + r (cos t e1 + sin t e2)` with 0 ≤ t ≤ `end`."""
    p, q = IMAGE_A[i], IMAGE_A[j]
    m = stereo(unit(tuple(a + b for a, b in zip(A[i], A[j]))), POLE_A, FRAME_A)    # a point between them
    n = unit(cross(minus(m, p), minus(q, m)))
    c = tuple(s + dot(minus(p, SPHERE), n) * x for s, x in zip(SPHERE, n))
    r = math.dist(p, c)
    e1 = tuple(x / r for x in minus(p, c))
    e2 = cross(n, e1)
    middle, end = (math.atan2(dot(minus(x, c), e2), dot(minus(x, c), e1)) % (2 * math.pi) for x in (m, q))
    assert 0 < middle < end and abs(math.dist(q, c) - r) < 1e-12
    return c, r, e1, e2, end


def towards(v, theta):
    """The component of a vector towards the camera of A, after the rotation by `theta`."""
    _, depth, height = turn(v, theta)
    return depth * math.cos(VIEW_A[2]) + height * math.sin(VIEW_A[2])


def place_a(q, theta):
    """The place of a point of A, and its depth in units of the radius: positive in front of the centre of the
    sphere. A point of the sphere has a positive depth on the near side, which the camera sees, and a negative
    depth on the far side."""
    return (*screen(VIEW_A, *turn(q, theta)), towards(minus(q, SPHERE), theta) / RADIUS)


def edge_points(e, theta):
    """An edge as cubic curves, each over at most a quarter of its circle: the places of the control points.
    The picture of a circle under a projection without perspective is an affine image, and so are the control
    points of the curves."""
    c, r, e1, e2, end = e
    pieces = math.ceil(end / (math.pi / 2))
    k = 4 / 3 * math.tan(end / pieces / 4)

    def at(t, along=0.0):
        """The point with the angle `t`, moved by `along` radii in the direction of the tangent."""
        u, v = math.cos(t) - along * math.sin(t), math.sin(t) + along * math.cos(t)
        return screen(VIEW_A, *turn(tuple(a + r * (u * b1 + v * b2) for a, b1, b2 in zip(c, e1, e2)), theta))

    points = [at(0.0)]
    for j in range(pieces):
        s, t = end * j / pieces, end * (j + 1) / pieces
        points += [at(s, k), at(t, -k), at(t)]
    return points


def edge_length(e, theta, t, steps=64):
    """The length in the picture of an edge from its beginning to the point with the angle `t`, by the rule of
    Simpson."""
    c, r, e1, e2, end = e
    # the pictures of the two vectors of the plane of the circle: a view with the origin at the place (0, 0)
    (ux, uy), (vx, vy) = (screen((0, 0, VIEW_A[2]), *turn(x, theta)) for x in (e1, e2))
    speed = [r * math.hypot(-math.sin(x) * ux + math.cos(x) * vx, -math.sin(x) * uy + math.cos(x) * vy)
             for x in (t * k / steps for k in range(steps + 1))]
    return t / steps / 3 * (speed[0] + speed[-1] + 4 * sum(speed[1:-1:2]) + 2 * sum(speed[2:-1:2]))


def near_parts(e):
    """The patterns of dashes that show the part of an edge on the near side of the sphere, at the stored
    positions. The depth of the point with the angle `t` is `a + m cos(t - t0)`, so the near part of the circle
    of the edge is the arc of the angles between `t0 - w` and `t0 + w` with `cos w = -a / m`, and also the
    arcs that arise from it by full turns. The edge shows what lies of these arcs between its ends. A pattern
    lists for each of these arcs the gap before its part and the length of its part, along the edge in the
    picture. A part that is not there has the length zero and lies where it will appear: at an end of the
    edge or at its nearest point. So the browser interpolates between the patterns as between the positions.
    The dashes keep the distance BALL from the ends of the edge, so that no dash lies over a point of the far
    side; a point of the near side covers the ends of its edges."""
    c, r, e1, e2, end = e
    arcs, t0 = [], 0.0
    for th in THETAS_A:
        a, b, s = towards(minus(c, SPHERE), th), r * towards(e1, th), r * towards(e2, th)
        t0 += math.remainder(math.atan2(s, b) - t0, 2 * math.pi)    # the angle of the nearest point, without jumps
        arcs.append((t0, math.acos(max(-1.0, min(1.0, -a / math.hypot(b, s))))))

    def part(t0, w, k):
        return [min(end, max(0.0, t0 + 2 * math.pi * k + sign * w)) for sign in (-1, 1)]

    turns = [k for k in range(-3, 4) if any(part(t0, w, k)[0] < part(t0, w, k)[1] for t0, w in arcs)]
    patterns = []
    for th, (t0, w) in zip(THETAS_A, arcs):
        total = edge_length(e, th, end)
        cuts = [0.0] + [min(total - BALL, max(BALL, edge_length(e, th, t))) for k in turns for t in part(t0, w, k)]
        patterns.append([max(0.0, y - x) for x, y in zip(cuts, cuts[1:])])
    return patterns


def zeros_of(f, steps=720):
    """The zeros of a function on the interval from 0 to 1 at which it changes its sign."""
    found = []
    for k in range(steps):
        s, t = k / steps, (k + 1) / steps
        if (f(s) > 0) != (f(t) > 0):
            for _ in range(50):
                m = (s + t) / 2
                s, t = (m, t) if (f(s) > 0) == (f(m) > 0) else (s, m)
            found.append((s + t) / 2)
    return found


def side(name, sign):
    """The colours of the near side (sign = 1) and of the far side (sign = -1) of the sphere. A point of the
    sphere whose distance from the centre of the outline is `q` radii has the depth ±√(1 - q²), and the colour
    fades with the depth as on the circles of B."""
    x, y = screen(VIEW_A, *SPHERE)
    stops = "".join(f'<stop offset="{num(q, 2)}" stop-color="'
                    f'{mix(GREEN, HAZE, 0.62 * (1 - sign * math.sqrt(1 - q * q)) / 2)}"/>'
                    for q in (0, .4, .6, .75, .85, .93, .98, 1))
    return (f'<radialGradient id="{name}" gradientUnits="userSpaceOnUse" cx="{num(x)}" cy="{num(y)}" '
            f'r="{num(UNIT * RADIUS)}">{stops}</radialGradient>')


def body_a():
    """The picture of A, from the farthest layer to the nearest: the sphere, its far side, its inside, its
    near side, and what lies above it. An edge is drawn twice: completely in the colours of the far side, and
    over it in the colours of the near side with a pattern of dashes that only shows its near part."""
    far, near = "", ""
    for e in (edge(i, j) for i, j in EDGES):
        ds = []
        for th in THETAS_A:
            f = [f"{num(x)} {num(y)}" for x, y in edge_points(e, th)]
            ds.append(f"M{f[0]}" + "".join(f"C{f[k]} {f[k + 1]} {f[k + 2]}" for k in range(1, len(f), 3)))
        dashes = [" ".join(["0", *(num(x) for x in pattern), "9999"]) for pattern in near_parts(e)]
        d = animation("animate", "d", ds, DUR_A)
        far += f'<path d="{ds[0]}">{d}</path>'
        near += (f'<path d="{ds[0]}" stroke-dasharray="{dashes[0]}">{d}'
                 + animation("animate", "stroke-dasharray", dashes, DUR_A) + "</path>")
    far_balls, near_balls = [], []
    for i in (3, 4, 5):
        def depth(t, i=i):
            return place_a(IMAGE_A[i], START_A + t * TURN_A)[2]
        moving, events = ball(PART_A[i], [place_a(IMAGE_A[i], th) for th in THETAS_A], DUR_A), zeros_of(depth)
        far_balls.append(switched(moving, lambda t: depth(t) < 0, events, DUR_A))
        near_balls.append(switched(moving, lambda t: depth(t) > 0, events, DUR_A))
    x, y = screen(VIEW_A, *SPHERE)
    outer, inner, top = (place_a(q, 0.0) for q in IMAGE_A[:3])
    line = f'x1="{num(x)}" x2="{num(x)}" stroke="{BLUE}" stroke-width="1.6" stroke-opacity=".55"'
    parts = [
        f'<circle cx="{num(x)}" cy="{num(y)}" r="{num(UNIT * RADIUS)}" fill="url(#sphere)" stroke="{GREEN}" '
        'stroke-width="1.4" stroke-opacity=".4"/>',
        f'<g stroke="url(#far)">{far}</g>', *far_balls,
        f'<line {line} y1="{num(inner[1])}" y2="{num(top[1])}"/>', still(0, *inner),
        f'<g stroke="url(#near)" stroke-linecap="butt">{near}</g>', *near_balls,
        f'<line {line} y1="{num(top[1])}" y2="{num(outer[1])}"/>', still(1, *top), still(0, *outer),
    ]
    return [p for p in parts if p]


def near_set(pattern):
    """The ends of the dashes of a pattern, without the dashes of the length zero and without the cuts between
    two dashes that touch."""
    ends, x = [], 0.0
    for k, length in enumerate(pattern):
        if k % 2 == 1 and length > 1e-9:
            ends = ends[:-1] if ends and abs(ends[-1] - x) < 1e-9 else ends + [x]
            ends.append(x + length)
        x += length
    return ends


def check_loop_a():
    """After 120 degrees the picture of A is the first picture: every point and every edge stands where its
    partner stood."""
    first, last = THETAS_A[0], THETAS_A[-1]
    for i in range(N):
        assert math.dist(place_a(IMAGE_A[i], last), place_a(IMAGE_A[PARTNER_A[i]], first)) < 1e-9
    for i, j in EDGES:
        e, f = edge(i, j), edge(PARTNER_A[i], PARTNER_A[j])
        assert all(math.dist(p, q) < 1e-9 for p, q in zip(edge_points(e, last), edge_points(f, first)))
        ends = near_set(near_parts(e)[-1]), near_set(near_parts(f)[0])
        assert len(ends[0]) == len(ends[1]) and all(abs(x - y) < 1e-6 for x, y in zip(*ends))


# ---- B: the two linked circles --------------------------------------------------------------------
def horizontal(c, theta):
    """The horizontal unit vector of the plane of the circle `c` after a rotation by `theta`, as the pair
    (to the right, towards the camera)."""
    a = theta + c * math.pi / 2
    return math.cos(a), math.sin(a)


def place_b(c, t, theta):
    """The place of the point of the circle `c` with the angle `t`, and its depth in units of the radius."""
    hx, hd = horizontal(c, theta)
    s = RADIUS * math.sin(t)
    return (*screen(VIEW_B, s * hx, s * hd, CENTRE[c] + RADIUS * math.cos(t)), math.sin(t) * hd)


def depth_of(h, theta):
    """The depth of the middle of a half, in units of the radius: positive on the side of the camera."""
    c, side = HALVES[h]
    return side * horizontal(c, theta)[1]


def slot_of(h, theta):
    """The layer of a half. The circle that is seen more from the side is the outer one: its far half is drawn
    first (0) and its near half last (2). The two halves of the other circle are drawn in between (1). At a
    crossing of the two circles the order is then the order of the depths."""
    d = depth_of(h, theta)
    return 1 if abs(d) < R2 else (0 if d < 0 else 2)


# the layers change at the rotations 45, 135, ... degrees, in the middle between two stored positions; at these
# rotations the two halves that change their order do not meet in the picture
EVENTS = [k for k in range(1, 2 * len(THETAS_B) - 2) if abs(math.cos(2 * (START_B + k * STEP / 2))) < 1e-9]
assert EVENTS and all(k % 2 == 1 for k in EVENTS)


def layer_b(inner, shown):
    """A group that is visible while `shown` holds for the rotation."""
    return switched(inner, lambda t: shown(START_B + t * TURN_B), [k * STEP / 2 / TURN_B for k in EVENTS], DUR_B)


def half_path(h):
    """A half of a circle as two cubic curves, from its top to its bottom. The colour fades with the depth of
    the half."""
    c, side = HALVES[h]
    ctrl = [(0, 1), (KAPPA, 1), (1, KAPPA), (1, 0), (1, -KAPPA), (KAPPA, -1), (0, -1)]
    ds, colors = [], []
    for th in THETAS_B:
        hx, hd = horizontal(c, th)
        p = [screen(VIEW_B, side * RADIUS * u * hx, side * RADIUS * u * hd, CENTRE[c] + RADIUS * v) for u, v in ctrl]
        f = [f"{num(x)} {num(y)}" for x, y in p]
        ds.append(f"M{f[0]}C{f[1]} {f[2]} {f[3]}C{f[4]} {f[5]} {f[6]}")
        colors.append(mix(COLOR[c], HAZE, 0.62 * (1 - depth_of(h, th)) / 2))
    return (f'<path d="{ds[0]}" stroke="{colors[0]}">' + animation("animate", "d", ds, DUR_B)
            + animation("animate", "stroke", colors, DUR_B) + "</path>")


def axis_point(c):
    """The vertex on the axis of the triangle of the circle `c` does not move, and its depth is zero."""
    return still(c, *screen(VIEW_B, *IMAGE_B[AXIS_POINT[c]]))


def body_b():
    """The picture of B, from the farthest layer to the nearest."""
    halves = [half_path(h) + "".join(ball(CIRCLE[i], [place_b(CIRCLE[i], angle_of(i), th) for th in THETAS_B], DUR_B)
                                     for i in range(N) if i not in AXIS_POINT and half_of(i) == HALVES[h])
              for h in range(4)]
    parts = []
    for slot in range(3):
        for h in range(4):
            parts.append(layer_b(halves[h], lambda th, h=h, slot=slot: slot_of(h, th) == slot))
        if slot == 1:
            # while a circle is the inner one, the other circle may pass in front of its vertex on the axis
            parts += [layer_b(axis_point(c), lambda th, c=c: slot_of(2 * c, th) == 1) for c in (0, 1)]
    parts += [layer_b(axis_point(c), lambda th, c=c: slot_of(2 * c, th) != 1) for c in (0, 1)]
    return [p for p in parts if p]


def check_loop_b():
    """After 180 degrees the picture of B is the first picture: every half and every point stands where its
    partner stood."""
    first, last = THETAS_B[0], THETAS_B[-1]
    for h, (c, side) in enumerate(HALVES):
        g = HALVES.index((c, -side))
        assert abs(depth_of(h, last) - depth_of(g, first)) < 1e-9 and slot_of(h, last) == slot_of(g, first)
        assert all(abs(u - v) < 1e-9 for t in (0.3, 1.2, 2.5)
                   for u, v in zip(place_b(c, side * t, last), place_b(c, -side * t, first)))
    for i in range(N):
        if i not in AXIS_POINT:
            j = PARTNER_B[i]
            assert half_of(j) == (CIRCLE[i], -half_of(i)[1])
            assert all(abs(u - v) < 1e-9 for u, v in zip(place_b(CIRCLE[i], angle_of(i), last),
                                                         place_b(CIRCLE[j], angle_of(j), first)))


# ---- the file -------------------------------------------------------------------------------------
def gradient(name, color, haze=0.0):
    stops = [(0, mix(color, "#ffffff", 0.62)), (.45, color), (1, mix(color, "#000000", 0.38))]
    return (f'<radialGradient id="{name}" cx=".34" cy=".3" r=".8">'
            + "".join(f'<stop offset="{num(o, 2)}" stop-color="{mix(c, HAZE, haze)}"/>' for o, c in stops)
            + "</radialGradient>")


def label(cx, letter, first, second):
    """The two lines of text below a picture."""
    return (f'<text x="{cx}" y="{HEIGHT - 42}" font-size="14.5" fill="{INK2}">'
            f'<tspan font-weight="600" fill="{INK}">{letter}:</tspan> {first}</text>'
            f'<text x="{cx}" y="{HEIGHT - 22}" font-size="12.5" fill="{MUTED}">{second}</text>')


def svg():
    font = "Inter,system-ui,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif"
    ground = screen(VIEW_B, 0.0, 0.0, -1 - RADIUS)[1] + 21
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HEIGHT}" width="{W}" height="{HEIGHT}" '
        f'font-family="{font}" role="img" aria-labelledby="t d">',
        '<title id="t">The two minimizers for 6 points on the three-sphere: an antipodal pair with a regular '
        'tetrahedron, and two orthogonal equilateral triangles</title>',
        '<desc id="d">Two configurations of six points on the unit sphere of four-dimensional space, each in a '
        'stereographic projection that rotates about a vertical axis. Left, A: an antipodal pair and a regular '
        'tetrahedron. The tetrahedron lies on a great two-sphere, which appears as a sphere, and its six edges '
        'appear as arcs on this sphere. The two points of the pair lie on the axis, one inside the sphere and '
        'one above it. Right, B: two equilateral triangles on two orthogonal great circles, which appear as two '
        'linked circles with three points each. The projection changes the distances, so the tetrahedron and '
        f'the triangles do not look regular. Both configurations have the harmonic energy {ENERGY}, the minimum '
        'for 6 points.</desc>',
        "<defs>",
        gradient("b", BLUE), gradient("g", GREEN), gradient("bf", BLUE, 0.5), gradient("gf", GREEN, 0.5),
        side("near", 1), side("far", -1),
        '<radialGradient id="sphere" cx=".36" cy=".3" r=".76"><stop offset="0" stop-color="#ffffff"/>'
        f'<stop offset=".6" stop-color="{mix(GREEN, "#ffffff", 0.93)}"/>'
        f'<stop offset="1" stop-color="{mix(GREEN, HAZE, 0.8)}"/></radialGradient>',
        '<radialGradient id="shadow"><stop offset="0" stop-color="#141a2a" stop-opacity=".17"/>'
        '<stop offset=".6" stop-color="#141a2a" stop-opacity=".05"/>'
        '<stop offset="1" stop-color="#141a2a" stop-opacity="0"/></radialGradient>',
        "</defs>",
        f'<rect x=".5" y=".5" width="{W - 1}" height="{HEIGHT - 1}" rx="14" fill="{PAGE}" stroke="{INK}" '
        'stroke-opacity=".1"/>',
        *(f'<ellipse cx="{view[0]}" cy="{num(ground)}" rx="{round(UNIT * 1.2)}" ry="10" fill="url(#shadow)"/>'
          for view in (VIEW_A, VIEW_B)),
        '<g fill="none" stroke-width="3" stroke-linecap="round">',
        *body_a(), *body_b(), "</g>",
        f'<g text-anchor="middle"><text x="{W // 2}" y="46" font-size="21" font-weight="600" fill="{INK}" '
        f'letter-spacing="-.3">The two minimizers for 6 points on S³, energy {ENERGY}</text>',
        f'<text x="{W // 2}" y="68" font-size="13" fill="{MUTED}">Each in a stereographic projection of S³, '
        'which changes the distances.</text>',
        label(VIEW_A[0], "A", "antipodal pair + regular tetrahedron",
              "on a great two-sphere, the pair at its poles"),
        label(VIEW_B[0], "B", "two orthogonal equilateral triangles",
              "each on a great circle, the two circles linked"),
        "</g>",
        "</svg>",
    ]
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "two-minimizers.svg")
    check_loop_a()
    check_loop_b()
    text = svg()
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    print(path, len(text.encode()), "bytes")
