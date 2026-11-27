"""Rational examples for Lemmas 1 and 2. Run with python3 scripts/check_shear_bands.py."""

from fractions import Fraction as F
from itertools import product
from random import Random


def clip(x):
    return max(0, min(1, x))


def section(poly, line):
    """Intersect a convex polygon with a closed half-plane, in exact arithmetic."""
    result = []
    for p, q in zip(poly, poly[1:] + poly[:1]):
        a, b = line(*p), line(*q)
        if a >= 0:
            result.append(p)
        if a * b < 0:
            t = F(a, a - b)
            result.append(tuple(x + t * (y - x) for x, y in zip(p, q)))
    return result


def cross(p, q):
    return p[0] * q[1] - p[1] * q[0]


def area(poly):
    return abs(sum(cross(p, q) for p, q in zip(poly, poly[1:] + poly[:1]))) / F(2)


def rectangle(x0, x1, y0, y1):
    return [(F(x0), F(y0)), (F(x1), F(y0)), (F(x1), F(y1)), (F(x0), F(y1))]


def inside(poly, p):
    turns = [cross((q[0] - a[0], q[1] - a[1]), (p[0] - a[0], p[1] - a[1]))
             for a, q in zip(poly, poly[1:] + poly[:1])]
    return max(turns) <= 0 or min(turns) >= 0


def increments():
    # a = clip(u), b = clip(v - G(u)), G(u) = slope * clip(u), k=1.
    # The primary slopes are <= 1. A witness must have equal lengths and
    # both increments equal to length, so its interior is precisely this polygon.
    branches = [0, 0]
    for slope in (0, 4):
        def g(u):
            return slope * clip(u)

        def b(u, v):
            return clip(v - g(u))

        poly = rectangle(0, 1, -1, 6)
        poly = section(section(poly, lambda u, v: v - slope*u),
                       lambda u, v: slope*u + 1 - v)
        assert area(poly) == 1
        assert area(poly) <= 2 * (0 + 2 * 1) + 4 * slope   # T=0, J=1, S=slope
        assert area(poly) <= 2 * (slope + 2 * 1)           # reflected orientations

        for u0, v0 in product(range(-2, 7), range(-2, 22)):
            u, v = F(u0, 4), F(v0, 4)
            for alpha, beta in product((-1, 1), repeat=2):
                length = F(1, 8)
                witness = (alpha * (clip(u + alpha*length) - clip(u)) >= length
                           and beta * (b(u, v + beta*length) - b(u, v)) >= length)
                in_ramps = ((0 <= u < 1 if alpha == 1 else 0 < u <= 1)
                            and (0 <= v-g(u) < 1 if beta == 1 else 0 < v-g(u) <= 1))
                assert witness == in_ramps
            for h in (F(1, 4), F(1, 2), F(1)):
                if min(clip(u+h)-clip(u), b(u, v+h)-b(u, v)) < h:
                    continue
                # U(w,v+2h) >= u+h iff u+h-2b(u+h,v+2h) <= w.
                w = u - 2*b(u, v)
                if u + h - 2*b(u+h, v+2*h) <= w:
                    branches[0] += 1
                    assert clip(u+h)-clip(u) >= h
                else:
                    branches[1] += 1
                    # Test the whole s interval using all piecewise-linear knots.
                    knots = [v+h, v+2*h, g(u), g(u)+1, g(u+h), g(u+h)+1]
                    assert all(b(u,s)-b(u+h,s) >= h/2 for s in knots if v+h <= s <= v+2*h)
    assert min(branches) > 0
    print(f'Lemma 1: exact area 1 in four orientations, comparison branches {branches}')


def crossing_charts():
    # One crossing, all signs and orders; integrate the entire piecewise-affine chart.
    eta = F(1, 2)
    ramp = lambda t: clip(t + eta)
    good = 0
    for vertical_first, delta, gamma in product((False, True), (-1, 1), (-1, 1)):
        c = 1 + gamma * (not vertical_first)
        d = 1 - delta * vertical_first
        u0, v0 = -F(c, 2), F(d, 2)
        f = lambda v: -c*ramp(v-v0)
        g = lambda u: d*ramp(u-u0)
        a = lambda u, v: ramp(u-f(v))
        b = lambda u, v: ramp(v-g(u))
        pmap = lambda u, v: (u+b(u,v), v-a(u,v))
        assert f(v0) == u0 and g(u0) == v0
        xs, ys = [-6, u0-eta, u0+eta, 6], [-6, v0-eta, v0+eta, 6]
        total_t = total_s = jac = abs_det = 0
        images = []
        for xl, xr in zip(xs, xs[1:]):
            for yl, yr in zip(ys, ys[1:]):
                polys = [rectangle(xl, xr, yl, yr)]
                for front in (lambda u,v: u-f(v), lambda u,v: v-g(u)):
                    for edge in (-eta, eta):
                        cuts = [section(poly, lambda u,v: sign*(front(u,v)-edge))
                                for poly in polys for sign in (-1,1)]
                        polys = [poly for poly in cuts if area(poly)]
                for poly in polys:
                    u, v = [sum(vals)/len(poly) for vals in zip(*poly)]
                    au, bv = int(abs(u-f(v)) < eta), int(abs(v-g(u)) < eta)
                    av = au*c*(abs(v-v0) < eta)
                    bu = -bv*d*(abs(u-u0) < eta)
                    j = au*bv - av*bu
                    vol = area(poly)
                    total_t += av*vol
                    total_s -= bu*vol
                    jac += j*vol
                    image = [pmap(*q) for q in poly]
                    assert area(image) == vol * abs(1+bu-av+j)
                    abs_det += area(image)
                    if area(image):
                        images.append(image)
        assert (total_t, total_s, jac) == (c, d, 1)
        assert abs_det <= 12**2 + total_t + total_s + jac
        assert all(any(inside(poly, (F(x,2),F(y,2))) for poly in images)
                   for x,y in product(range(-5,6), repeat=2))

        def maximal(t, center, slope, level, fn):
            knots = [center-eta, center+eta]
            if slope:
                for value in (level-eta, level+eta):
                    frac = value / F(slope)
                    if 0 < frac < 1:
                        knots.append(center-eta+frac)
            return max(abs((fn(t)-fn(z))/(t-z)) for z in knots if z != t)

        for x,y in product(range(-11,12), repeat=2):
            u, v = F(x,3), F(y,3)
            if min(abs(u-f(v)), abs(v-g(u)), abs(u-u0), abs(v-v0)) <= eta:
                continue
            if max(maximal(u,u0,d,v,lambda z: b(z,v)),
                   maximal(v,v0,-c,u,lambda z: a(u,z))) >= F(1,4):
                continue
            px,py = pmap(u,v)
            xi = px if vertical_first else px + gamma*(py >= 0)
            yj = py + delta*(px >= 0) if vertical_first else py
            assert (a(u,v), b(u,v)) == (int(xi >= 0), int(yj >= 0))
            assert abs(u-f(v)) <= 2*abs(xi) and abs(v-g(u)) <= 2*abs(yj)
            good += 1
    assert good > 0
    print(f'Lemma 2 charts: 8 exact polygon decompositions, {good} margin checks')


def four_crossings():
    # In a sufficiently small configuration all ramps in the fixed point
    # equations are affine. Solve all eight unknowns simultaneously.
    cuts = [(0, F(0), F(1,16)), (1, -F(1,8), -F(1,4)),
            (0, F(1,8), -F(1,8)), (1, F(1,8), F(1,16))]
    rows, cols = [0,2], [1,3]
    pairs = list(product(rows,cols))
    c = {(i,j): abs(cuts[j][2]) + (cuts[j][2] if j<i else 0) for i,j in pairs}
    d = {(j,i): abs(cuts[i][2]) - (cuts[i][2] if i<j else 0) for i,j in pairs}

    def residual(values, ramp):
        u = dict(zip(pairs,values[:4]))
        v = dict(zip(pairs,values[4:]))
        f = [cuts[i][1]-sum(c[i,l]*ramp(v[i,j]-v[i,l]) for l in cols) for i,j in pairs]
        g = [cuts[j][1]+sum(d[j,l]*ramp(u[i,j]-u[l,j]) for l in rows) for i,j in pairs]
        return [b-a for a,b in zip(values,f+g)]

    affine = lambda x: (1+F(x))/2
    origin = residual([0]*8,affine)
    columns = [residual([int(j==i) for j in range(8)],affine) for i in range(8)]
    matrix = [[col[j]-origin[j] for col in columns]+[-origin[j]] for j in range(8)]
    for i in range(8):
        pivot = next(j for j in range(i,8) if matrix[j][i])
        matrix[i],matrix[pivot] = matrix[pivot],matrix[i]
        matrix[i] = [v/matrix[i][i] for v in matrix[i]]
        for j in range(8):
            if j != i:
                matrix[j] = [v-matrix[j][i]*w for v,w in zip(matrix[j],matrix[i])]
    centers = [row[-1] for row in matrix]
    assert residual(centers,lambda x: clip(affine(x))) == [0]*8
    u,v = dict(zip(pairs,centers[:4])),dict(zip(pairs,centers[4:]))
    # Check that fronts actually couple across indices in the transition region.
    assert any(0 < abs(v[i,1]-v[i,3]) < 1 for i in rows)
    assert any(0 < abs(u[0,j]-u[2,j]) < 1 for j in cols)
    print('Lemma 2 crossing equations: one coupled four-cut word solved over the rationals')


def trace(word, x, y):
    """Start coordinates are doubled integers; save doubled distances to cuts."""
    bands = [[], []]
    for axis, cut, shift in word:
        offset = (x if axis == 0 else y) - 2*cut
        bands[axis].append((abs(offset), abs(shift)))
        if offset >= 0:
            if axis == 0:
                y += 2*shift
            else:
                x += 2*shift
    return (x,y), bands


def has_witness(bands, c, max_d):
    # A witness can be enlarged to radii which are c times integer band masses.
    for d in range(1, max_d+1):
        e = c * sum(w for dist,w in bands[0] if dist <= 2*d)
        if e and d <= c * sum(w for dist,w in bands[1] if dist <= 2*e):
            return True
    return False


def plane_words():
    letters = [(axis, 0, shift) for axis,shift in product((0,1),(-1,1))]
    words = [w for n in range(1,5) for w in product(letters, repeat=n)]
    rng = Random(761)
    words += [tuple((rng.randrange(2), rng.randint(-3,3), rng.choice((-2,-1,1,2)))
                    for _ in range(7)) for _ in range(24)]
    maximum = {1: 0, 2: 0}
    for word in words:
        v,h = [sum(abs(s) for a,_,s in word if a == axis) for axis in (0,1)]
        if not v*h:
            assert not has_witness(trace(word,1,1)[1], 2, 2*h)
            continue
        for c in (1,2):
            # For integer c, jumps, shifts and cuts the witness test is constant
            # on each open unit square. These limits cover the full support.
            limits = []
            for axis, drift in ((0,h),(1,v)):
                cuts = [cut for a,cut,_ in word if a == axis]
                limits.append(range(min(cuts)-(c+1)*drift, max(cuts)+(c+1)*drift))
            count = sum(has_witness(trace(word,2*x+1,2*y+1)[1], c, c*h)
                        for x,y in product(*limits))
            k = 6*c
            assert count <= (37+48*k+16*k*k)*v*h
            if len(word) == 2:
                assert count == 4*c*c*v*h
            maximum[c] = max(maximum[c], F(count,v*h))
    print(f'Lemma 2 plane: {len(words)} words, full witness areas, max area/(VH) {maximum}')


def periodic():
    period = 32
    profiles = [(0, [35 + int(i < 5) for i in range(period)]),
                (1, [-37 + int(i >= 18) for i in range(period)]),
                (0, [int(7 <= i < 13) for i in range(period)]),
                (1, [-int(9 <= i < 20) for i in range(period)])]
    rad = 2*period + 1
    margin = rad + sum(max(map(abs,g)) for _,g in profiles) + 3
    trunc = []
    for axis,g in profiles:
        old = 0
        for cut in range(-margin, period+margin+1):
            value = g[cut % period] if cut < period+margin else 0
            if value != old:
                trunc.append((axis, cut, value-old))
            old = value
    var = [sum(abs(g[i]-g[i-1]) for a,g in profiles if a == axis for i in range(period))
           for axis in (0,1)]
    assert var == [4,4]
    # At c=2, d <= 8(1+2e/32) and e <= 8(1+2d/32), hence d,e <= 16.
    count = 0
    for i,j in product(range(period), repeat=2):
        x,y = 2*i+1,2*j+1
        out, plane = trace(trunc,x,y)
        bands = [[],[]]
        for axis,g in profiles:
            center = x if axis == 0 else y
            for cut in range(center//2-rad-1, center//2+rad+2):
                jump = abs(g[cut % period]-g[(cut-1) % period])
                diff = abs(center-2*cut)
                if jump and diff <= 2*rad:
                    bands[axis].append((diff,jump))
            vel = g[(center//2) % period]
            if axis == 0:
                y += 2*vel
            else:
                x += 2*vel
        assert out == (x,y)
        for axis in (0,1):
            assert sorted(bands[axis]) == sorted(b for b in plane[axis] if b[0] <= 2*rad)
        count += has_witness(bands, 2, 16)
    assert 0 < count <= 2917 * var[0] * var[1]
    print(f'Lemma 2 periodic: all {period**2} cells, full E_2 area {F(count,period**2)}')


if __name__ == '__main__':
    increments()
    crossing_charts()
    four_crossings()
    plane_words()
    periodic()
