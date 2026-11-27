"""Arithmetic and finite-model checks for RATE-PROOF.md and SHARP.md."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import hypot, isclose, log1p
from random import Random

from check_graphs import Graphs, small_words


def history(word, p, r):
    x, y = p, r
    cuts = {"V": [], "H": []}
    positions = [(x, y)]
    for axis, cut, jump in word:
        coordinate = x if axis == "V" else y
        cuts[axis].append((coordinate, cut, abs(jump)))
        if coordinate >= cut:
            if axis == "V":
                y += jump
            else:
                x += jump
        positions.append((x, y))
    return positions, cuts


def band(cuts, radius):
    return sum(mass for coordinate, cut, mass in cuts if abs(coordinate-cut) <= radius)


def margins(cuts, fronts):
    return all(2*abs(coord-cut) >= abs(margin) and (coord>=cut) == (margin>=0)
               for (coord, cut, _), margin in zip(cuts, fronts))


def check_graph_windows():
    random = Random(20261127)
    points = witnesses = 0
    thresholds = (Q(1,2), 1, 4, 36)
    for word in small_words():
        g = Graphs(word)
        for _ in range(48):
            u, v = (Q(random.randrange(-52,53),8) for _ in range(2))
            if g.stripped(u,v):
                continue
            aa, bb = g.data(u,v)
            p = u + sum((abs(jump)-jump)*b for (_,_,jump), b in zip(g.hs,bb))
            r = v - sum(s*a for s,a in zip(g.s,aa))
            _, cuts = history(word,p,r)
            if not margins(cuts["V"], [u-g.f(i,v) for i in range(g.v)]):
                continue
            if not margins(cuts["H"], [v-g.g(j,u) for j in range(g.h)]):
                continue
            points += 1
            a0, b0 = g.sums(u,v)
            for d,e in product((Q(1,2),1,2), repeat=2):
                a = band(cuts["V"],d)
                b = band(cuts["H"],e)
                a_left, a_right = g.sums(u-3*d,v)[0], g.sums(u+3*d,v)[0]
                b_left, b_right = g.sums(u,v-3*e)[1], g.sums(u,v+3*e)[1]
                assert a_right-a_left >= a and b_right-b_left >= b
                for c in thresholds:
                    if e<=c*a and d<=c*b:
                        witnesses += 1
                        assert 3*e <= 6*c*max(a0-a_left,a_right-a0)
                        assert 3*d <= 6*c*max(b0-b_left,b_right-b0)
    assert points and witnesses
    return points, witnesses


def check_collision_union():
    # In a lifted collision each coordinate vanishes at its own observation
    # time. The same radii must cover the two entire transverse histories.
    count = 0
    for word in list(small_words())[:10]:
        samples = [history(word,p,r) for p,r in product(range(-4,5),repeat=2)]
        for i,(one, cuts) in enumerate(samples):
            for other, _ in samples[:i]:
                diffs = list(zip(*[(x-xx,y-yy) for (x,y),(xx,yy) in zip(one,other)]))
                if not all(0 in component for component in diffs):
                    continue
                d,e = [sum(abs(b-a) for a,b in zip(c,c[1:])) for c in diffs]
                assert d>0 and e>0
                assert max(map(abs,diffs[0])) <= d and max(map(abs,diffs[1])) <= e
                assert e<=band(cuts["V"],d) and d<=band(cuts["H"],e)
                count += 1
    assert count
    return count


def whitney(k,a):
    # Compute the two zero-strain branches of the smooth flow on their
    # plateaus. Points tested are strictly interior to all relevant plateaus.
    eta = k*a
    left, right = Q(1,2)-3*eta/2, Q(1,2)-eta/2
    grid = 16*k
    good = 0
    for i in range(8):
        x = left + (right-left)*Q(2*i+1,16)
        xp = x+2*eta
        assert eta/4 < x < Q(1,2)-eta/4
        assert Q(1,2)+eta/4 < xp < 1-eta/4
        for j in range(grid):
            y = Q(2*j+1,2*grid)
            y1, y2 = y+a, y-a
            q = (x+k*y1)%1
            if y<=Q(1,16) or q<=Q(1,16):
                continue
            assert (xp+k*y2)%1==q and (xp,y2)!=(x,y1)
            assert y>Q(1,16) and (xp+k*y2)%1>Q(1,16)
            for elapsed in (0,Q(1,3),Q(3,4),1):
                assert (x, y+elapsed*a) != (xp, y-elapsed*a)
            good += 1
    # Each excluded phase interval occupies at most 1/16 of these points,
    # with at most one more grid point on its endpoint.
    assert good>=8*(grid*(1-Q(2,16))-2)
    return good


def check_graph_charts():
    # Both shears in the inverse chart are continuous, periodic, and
    # piecewise affine. The chord identity includes grid cells crossing kinks.
    def triangle(s):
        t = s%1
        return min(t, 1-t)

    leaf_count = 0
    for frequency in (1,3,7):
        def lift(x,y):
            x1 = x+triangle(frequency*y)/frequency
            y1 = y+triangle(2*x1)/2
            return x1,y1

        for horizontal, coordinate in product((False,True),range(12)):
            p = Q(coordinate,12)
            points = [lift(Q(i,31),p) if horizontal else lift(p,Q(i,31))
                      for i in range(32)]
            g = p*p-Q(1,3)
            total = tuple(sum(g*(end[j]-start[j]) for start,end in zip(points,points[1:]))
                          for j in range(2))
            assert total == ((g,0) if horizontal else (0,g))
            leaf_count += 1

    # A general mean-zero periodic Hamiltonian B=(P(x)P'(y),-P'(x)P(y))
    # with P(s)={s}(1-{s}). Integrate the transformed second component
    # exactly by splitting at the period boundary, using Simpson quadrature
    # for quadratic pieces with one-sided endpoint derivatives.
    def polynomial(t):
        return t*(1-t)

    projections = 0
    for frequency, ix in product((1,3,7),range(1,18)):
        x = Q(ix,19)
        phi = triangle(frequency*x)/frequency
        slope = 1 if (frequency*x)%1 < Q(1,2) else -1
        px, dx = polynomial(x), 1-2*x
        def second(t):
            return -dx*polynomial(t)-slope*px*(1-2*t)
        avg = 0
        for lo, hi in ((phi,1),(0,phi)):
            avg += (hi-lo)*(second(lo)+4*second((lo+hi)/2)+second(hi))/6
        assert avg == -dx*Q(1,6)
        # The conjugate field has zero divergence away from the kinks.
        for y in (Q(1,13),Q(4,13),Q(8,13)):
            t = (y+phi)%1
            tangential = dx*(1-2*t)-2*slope*px
            vertical = -dx*(1-2*t)+2*slope*px
            assert tangential+vertical == 0
        projections += 1
    return leaf_count, projections


def check_staircase_fibers():
    fibers = branches = 0
    for m, k in product((2, 3, 8, 17), (2**17, 3*2**17)):
        levels = [(Q(m-1, 2*m) - Q(j, m))/k for j in range(m)]
        cost = 2*Q(m-1, m*k)
        assert sum(levels) == 0
        assert sum(abs(levels[j]-levels[j-1]) for j in range(m)) == cost
        assert 4*cost < Q(1, 12000)  # pi < 4
        gamma = Q(1, 256*m)
        assert m*(Q(1, m)-2*gamma) == Q(127, 128)
        for t, y in product((Q(1, 8), Q(1, 2), Q(7, 8)), (0, Q(1, 4), Q(1, 2), Q(3, 4))):
            s = t/m
            # Exact values of sin(2*pi*y)/4 at the four quarter periods.
            first_shift = cost*{0: 0, Q(1, 4): Q(1, 4), Q(1, 2): 0, Q(3, 4): Q(-1, 4)}[y]
            initial = [(Q(j, m)+s-first_shift, y) for j in range(m)]
            observed = set()
            for j, (x, y0) in enumerate(initial):
                x += first_shift
                assert Q(j, m)+gamma < x < Q(j+1, m)-gamma
                observed.add((y0, (x+k*(y0+levels[j])) % 1))
            assert len(set(initial)) == m and len(observed) == 1
            fibers += 1
            branches += m
    return fibers, branches


def check_interrupted_intervals():
    # Step shears and a half turn, all on a torus of side 128. Work in
    # integer coordinates on the lift so that hits and band sums are exact.
    n = 128
    word = [
        ("V",21,6), ("H",30,8), ("T",22,24), ("H",41,-11),
        ("V",22,14), ("H",39,12), ("T",49,16), ("V",57,-15),
        ("H",46,13), ("V",62,11), ("H",37,-14), ("T",64,24),
        ("V",66,18), ("H",55,9), ("V",70,-17), ("H",52,15),
    ]

    def step(pos, op, reverse=False, delete_turns=False):
        x,y = pos
        axis, cut, size = op
        if axis=="T":
            if not delete_turns and cut<x%n<cut+size and cut<y%n<cut+size:
                return (x+2*cut+size-2*(x%n), y+2*cut+size-2*(y%n)), True
            return pos, False
        coordinate = x if axis=="V" else y
        jump = size if (coordinate-cut)%n<n//2 else -size
        if reverse:
            jump = -jump
        return ((x,y+jump) if axis=="V" else (x+jump,y)), False

    def trace(initial):
        history = [initial]
        hits = []
        for op in word:
            next_pos, hit = step(history[-1],op)
            hits.append(hit)
            history.append(next_pos)
        return history,hits

    def bandmass(history,start,end,d,e):
        v = h = 0
        for i in range(start,end):
            axis,cut,size = word[i]
            if axis=="T":
                continue
            x,y = history[i]
            coord, rad = (x,d) if axis=="V" else (y,e)
            lo,hi = coord-rad-cut,coord+rad-cut
            # The cuts of this periodic profile lie at cut + (n/2) Z.
            cnt = hi//(n//2) - ((lo-1)//(n//2))
            if axis=="V":
                v += 2*abs(size)*cnt
            else:
                h += 2*abs(size)*cnt
        return v,h

    rng = Random(1029)
    good = extended_past_hit = 0
    for _ in range(1000):
        z = (rng.randrange(10,85),rng.randrange(10,85))
        zp = (z[0]+rng.choice((-3,-1,1,3)), z[1]+rng.choice((-3,-1,1,3)))
        first,h1 = trace(z)
        second,h2 = trace(zp)
        hits = [a or b for a,b in zip(h1,h2)]
        for start in range(16):
            x0,y0 = (a-b for a,b in zip(first[start],second[start]))
            rad2 = max(1, x0*x0+y0*y0)
            d,e = abs(x0),abs(y0)
            for end in range(start+1,17):
                if hits[end-1]:
                    break
                x,y = (a-b for a,b in zip(first[end],second[end]))
                d,e = max(d,abs(x)),max(e,abs(y))
                if min(d*d,e*e)<4*rad2:
                    continue
                good += 1
                width = 1
                while start//width != (end-1)//width:
                    width *= 2
                a = (start//width)*width
                # A one-step shear cannot expand both coordinates twofold.
                assert width>=2
                mid = a+width//2
                assert start<mid<end
                reference = {mid:first[mid]}
                for i in range(mid-1,a-1,-1):
                    reference[i],_ = step(reference[i+1],word[i],True,True)
                for i in range(mid,a+width):
                    reference[i+1],_ = step(reference[i],word[i],False,True)
                assert all(reference[i]==first[i] for i in range(start,end+1))
                v,h = bandmass(reference,a,a+width,d,e)
                assert e<=2*v and d<=2*h
                if any(hits[a:start]) or any(hits[end:a+width]):
                    extended_past_hit += 1
                break
    assert good and extended_past_hit
    return good,extended_past_hit


def check_forced_paths():
    r = 2
    word = [("V",0,6), ("H",3,7), ("H",-1,-4),
            ("V",Q(-1,2),4), ("V",3,-7), ("H",0,6)]
    def step(pos,op,backward=False):
        x,y = pos
        axis,cut,jump = op
        if backward:
            jump = -jump
        if axis=="V":
            return x,y+jump*(x>=cut)
        return x+jump*(y>=cut),y

    count = sensitive = 0
    for ox,oy in product(range(-4,3),repeat=2):
        initial = Q(ox,4), Q(oy,4)
        actual = []
        for label in (0,1):
            path = [(initial[0]+label,initial[1]+label)]
            for i,op in enumerate(word):
                x,y = step(path[-1],op)
                noise = Q((-1)**(i+label),128)
                path.append((x+noise,y-noise))
            actual.append(path)
        assert 2*len(word)*Q(1,128) <= Q(r,12)
        first,second = actual
        if any(max(abs(p[j]-q[j]) for p,q in zip(first,second))<2*r for j in (0,1)):
            continue
        for mid in range(len(word)+1):
            ref = {mid:first[mid]}
            for i in range(mid-1,-1,-1):
                ref[i] = step(ref[i+1],word[i],True)
            for i in range(mid,len(word)):
                ref[i+1] = step(ref[i],word[i])
            widths = []
            for j in (0,1):
                slices = [[p[j],q[j],ref[i][j]] for i,(p,q) in enumerate(zip(first,second))]
                widths.append(max(max(s)-min(s) for s in slices))
            d,e = widths
            v = sum(abs(jump) for i,(axis,cut,jump) in enumerate(word)
                    if axis=="V" and abs(ref[i][0]-cut)<=d)
            h = sum(abs(jump) for i,(axis,cut,jump) in enumerate(word)
                    if axis=="H" and abs(ref[i][1]-cut)<=e)
            assert d<=Q(5*r,4)+2*h and e<=Q(5*r,4)+2*v
            assert 3*d<=16*h and 3*e<=16*v
            count += 1
            sensitive += any(max(abs(p[j]-ref[i][j]) for j in (0,1))>1
                             for i,p in enumerate(first))
    assert count and sensitive
    return count,sensitive


def check_localized_resets():
    r = Q(1, 2**30)
    directions = 0
    for i, j in product(range(-32, 33), repeat=2):
        if (i, j) == (0, 0):
            continue
        assert max((i + 8*j)**2, (17*i + 8*j)**2) > 4*(i*i + j*j)
        directions += 1

    # Both endpoints avoid the transition strips. Only plateau values
    # enter their motion, independent of the choice of smooth step.
    def plateau(coord, center, high):
        if coord < center - r/4:
            return 0
        assert coord > center + r/4
        return high

    pairs = 0
    for i, j in product(range(1, 16), repeat=2):
        x = -3*r/4 + i*r/64
        y = -r/4 + j*r/32
        left, right = (x, y), (x+r, y)
        for expected, pulse in (((r, 8*r), "V"), ((17*r, 8*r), "H")):
            def advance(pos):
                px, py = pos
                if pulse == "V":
                    return px, py + plateau(px, 0, 8*r)
                return px + plateau(py, 4*r, 16*r), py
            left, right = advance(left), advance(right)
            assert left == (x, y)
            assert (right[0] - left[0], right[1] - left[1]) == expected
        pairs += 1

    for exponent in range(5, 26):
        scale = Q(1, 2**exponent)
        observed = scale*r
        side = 64*observed
        assert observed < Q(1, 960*4096)
        assert side/120 <= observed < side/60
        assert 4096*side < scale/1000
        assert 4*4096*max(side, 6*observed) < scale
        assert 16*scale*scale*r > observed**2
        assert (17**2 + 8**2)*observed**2 < Q(1, 8)**2
        assert Q(3, 2)*observed + 2*side/128 < side/20
        assert scale*(3*r/4-r/2)*scale*(r/4+r/4) == observed**2/8
        assert 3*scale < Q(1, 4)
    return directions, pairs, 21


def check_local_charts():
    plateaus = anchors = 0
    for k in (32, 64, 128):
        # On either constant-slope strip a triangular primitive U(y)
        # agrees with its even mollification. Test the full range of G.
        for n in range(2*k):
            y = Q(2*n+1, 4*k)
            distance = min(y, 1-y, abs(y-Q(1, 2)))
            if distance <= Q(2, k):
                continue
            sign = 1 if y < Q(1, 2) else -1
            for amplitude in range(-4, 5):
                g = Q(amplitude, 4*k)
                yp = y + sign*g
                assert min(yp, 1-yp) == min(y, 1-y) + g
                assert min(yp, 1-yp, abs(yp-Q(1, 2))) >= Q(1, k)
                plateaus += 1

    # Transport midpoint labels in rotated, moving squares. The rational
    # rotation preserves area, so each lattice element has mass ell^2/n^2.
    n = 16
    for ell, time in product((Q(1, 4), Q(1, 16), Q(1, 128)), (0, Q(1, 3), 1)):
        center = (Q(1, 5) + time*Q(1, 11), Q(13, 16) + time*Q(1, 9))
        c, s = Q(3, 5), Q(4, 5)
        labels = set()
        for i, j in product(range(n), repeat=2):
            x, y = Q(i, n), Q(j, n)
            a, b = center[0]+ell*(c*x-s*y), center[1]+ell*(s*x+c*y)
            xhat, yhat = (a-center[0])/ell, (b-center[1])/ell
            phase = (c*xhat+s*yhat, -s*xhat+c*yhat)
            assert phase == (x, y)
            # Extend the midpoint backwards by an integer-valued grid
            # shear word, acting on the normalized unit torus.
            first = (phase[0] - (3 if j<n//2 else -1)*Q(1, n)) % 1
            second = (phase[1] - (2 if first<Q(1, 2) else -3)*Q(1, n)) % 1
            labels.add((first, second))
            anchors += 1
        assert len(labels) == n*n
        assert sum(x<Q(1, 4) and y<Q(1, 2) for x, y in labels)*ell**2/n**2 == ell**2/8
    return plateaus, anchors


def check_flux_samples():
    # Scale lengths by the side R. Use the corners farthest from the
    # second particle, whose position includes the transverse displacement.
    samples = 0
    for dx, dy, length in ((1, 0, 1), (3, 4, 5), (5, 12, 13), (-8, 15, 17)):
        ox, oy = Q(dx, length), Q(dy, length)
        for radius, transverse, i, j in product(
                (Q(1, 120), Q(1, 64), Q(1, 61)), range(-4, 5), (-1, 1), (-1, 1)):
            tangent_offset = i * radius / 4
            normal_offset = (Q(j, 4) - Q(transverse, 2)) * radius
            x = tangent_offset * ox - normal_offset * oy
            y = tangent_offset * oy + normal_offset * ox
            assert x*x + y*y < Q(1, 20)**2
            assert (abs(x) + Q(1, 128))**2 + (abs(y) + Q(1, 128))**2 < Q(13, 250)**2
            assert max(abs(x), abs(y)) + Q(1, 18) < Q(1, 6)
            samples += 1
    eps0 = Q(131, 40960)
    assert Q(13, 250)**4 < Q(7, 32)**4 * eps0
    assert 32 * eps0 < Q(1, 8)
    for level in range(16, 65):
        centers = {((Q(i, 9) + Q(j, 3)) * 2**level + Q(1, 2)) % 1
                   for i, j in product(range(3), repeat=2)}
        gaps = {(c + Q(1, 9)) % 1 for c in centers}
        assert len(centers) == 9 and gaps == centers
    return samples


def check_frequency_costs():
    cross_pairs = coefficients = 0
    for m in (2, 3, 8, 16):
        normals = [(j, 1) for j in range(m+1, 2*m+1)]
        normals += [(1, j) for j in range(m+1, 2*m+1)]
        frequencies = {(sign*x, sign*y) for x, y in normals for sign in (-1, 1)}
        assert len(frequencies) == 4*m
        squared_norm = Q(0)
        for x, y in normals:
            entries = (-x*y, -y*y, x*x, x*y)
            squared_norm += Q(sum(e*e for e in entries), 2*m*(x*x+y*y)**2)
        assert squared_norm == 1
        for (x, y), (u, v) in product(normals[:m], normals[m:]):
            sine_squared = Q((x*v-y*u)**2, (x*x+y*y)*(u*u+v*v))
            assert sine_squared >= Q(16, 25)
            cross_pairs += 1
    for depth in range(8, 24):
        order = 2**depth
        for exponent in range(depth-1):
            frequency = 2**(exponent+1)
            assert 1 - Q(frequency, order+1) > Q(1, 2)
            coefficients += 1
    return cross_pairs, coefficients


def check_triangular_grid():
    rng = Random(1729)
    triangles = quadratics = 0
    for m in (5, 8, 16):
        values = [[rng.randrange(-5, 6) for _ in range(m)] for _ in range(m)]

        def f(i, j):
            return values[i % m][j % m]

        def lower(i, j):
            return f(i+1, j)-f(i, j), f(i+1, j+1)-f(i+1, j)

        def upper(i, j):
            return f(i+1, j+1)-f(i, j+1), f(i, j+1)-f(i, j)

        for i, j in product(range(m), repeat=2):
            below_diag, above_diag = lower(i, j), upper(i, j)
            across_left, across_bottom = lower(i-1, j), upper(i, j-1)
            diag = tuple(u-v for u, v in zip(above_diag, below_diag))
            left = tuple(u-v for u, v in zip(above_diag, across_left))
            bottom = tuple(u-v for u, v in zip(below_diag, across_bottom))
            mixed = f(i+1, j+1)-f(i+1, j)-f(i, j+1)+f(i, j)
            assert diag == (mixed, -mixed)
            assert left == (f(i+1, j+1)-f(i, j+1)-f(i, j)+f(i-1, j), 0)
            assert bottom == (0, f(i+1, j+1)-f(i+1, j)-f(i, j)+f(i, j-1))
            triangles += 2
    for a, b, c in product(range(-4, 5), repeat=3):
        def twice_p(x, y):
            return a*x*x + 2*b*x*y + c*y*y

        mixed = twice_p(1, 1)-twice_p(1, 0)-twice_p(0, 1)+twice_p(0, 0)
        left = twice_p(1, 1)-twice_p(0, 1)-twice_p(0, 0)+twice_p(-1, 0)
        bottom = twice_p(1, 1)-twice_p(1, 0)-twice_p(0, 0)+twice_p(0, -1)
        assert (mixed, left, bottom) == (2*b, 2*(a+b), 2*(b+c))
        assert (2*abs(mixed)+abs(left)+abs(bottom))**2 <= 40*(a*a+2*b*b+c*c)
        quadratics += 1
    return triangles, quadratics


def check_disk_law_preparation():
    switched = windows = 0
    # Coordinates in units of half the cell side. Odd coordinates are centers.
    radius = 128
    for exponent in (10, 13, 18):
        period = radius * 2**exponent

        def selected(x, y):
            return (abs(x) < period//16 and abs(y-x) < period//8
                    and ((x-1)//2) % 4 in (0, 3))

        def move(x, y):
            return (-x, y-2*x) if selected(x, y) else (x, y)

        for level in range(2, exponent-5):
            for phase, sign, row in product(range(4), (-1, 1), (-1, 0, 1)):
                x = sign * (2**level * radius + 2*phase + 1)
                y = x + row * (period//32)
                px, py = move(x, y)
                assert move(px, py) == (x, y)
                for dy in (-64, 0, 62):
                    changed = 0
                    for dx in range(-64, 64, 2):
                        wx, wy = x+dx, y+dy
                        assert dx*dx+dy*dy < radius*radius
                        qx, qy = move(wx, wy)
                        assert move(qx, qy) == (wx, wy)
                        hx, hy = qx-px, qy-py
                        if selected(x, y) == selected(wx, wy):
                            assert px*qx > 0
                            continue
                        dg = (1 if qx > 0 else -1) - (1 if px > 0 else -1)
                        distance2 = hx*hx + hy*hy
                        assert distance2 > radius*radius
                        assert 8*abs(x)*hy*dg >= distance2
                        changed += 1
                    assert changed == 32
                    switched += changed
                    windows += 1
    return windows, switched


def check_transport_labels():
    # A six-point circle with metric ceil(log_2(1+4d)), d the circular distance.
    n = 6
    metric = [[(4*min(abs(i-j), n-abs(i-j))).bit_length() for j in range(n)]
              for i in range(n)]
    diameter = max(map(max, metric))
    pairs = [(i, j, metric[i][j]) for i in range(n) for j in range(i)]
    q = 2
    potentials = labels = 0
    for phi in product(range(diameter+1), repeat=n):
        if min(phi) or any(abs(phi[i]-phi[j]) > d for i, j, d in pairs):
            continue
        rounded = [v//q for v in phi]
        assert all(q*(abs(rounded[i]-rounded[j])-1) <= d for i, j, d in pairs)
        assert max(v-q*w for v, w in zip(phi, rounded)) < q
        potentials += 1
    for field in product(range((diameter+q-1)//q+1), repeat=n):
        if any(q*(abs(field[i]-field[j])-1) > d for i, j, d in pairs):
            continue
        envelope = [min(q*v+d for v, d in zip(field, row)) for row in metric]
        assert all(0 <= q*w-v <= q for v, w in zip(envelope, field))
        assert all(abs(envelope[i]-envelope[j]) <= d for i, j, d in pairs)
        labels += 1
    return potentials, labels


def check_transport_squares():
    certificates = 0
    for depth in (3, 4, 8, 16):
        eps = Q(1, 64**depth)
        radii = [Q(1, 64**j) for j in range(1, depth+1)]
        for r in radii:
            count = 1/(16*r)
            assert count.denominator == 1 and count*(r/8)**2 == r/1024
            assert min(16*r-r-r/8, 1-(count-1)*16*r-r-r/8) > 3*r
            for sx, sy, a in product((-1, 1), (-1, 1), (0, eps/16, eps/8)):
                x, y = (2+Q(sx, 8))*r, (1+Q(sy, 8))*r-2*a
                assert x*x+y*y < 9*r*r and y >= 5*r/8
                assert 2*y/(3*r*(eps+3*r)) > 1/(16*r)
                certificates += 1
            for s in radii:
                if s < r:
                    assert (1+3*r/eps)*(1+3*s/eps) < (1+15*r/(16*eps))**2
                    certificates += 1

    # Reoptimize both endpoints as unrestricted discrete assignment problems.
    # Sample both sides of the period seam and two points within every square.
    eps = Q(1, 64**3)
    positive, negative, scales = [], [], []
    for j in range(1, 4):
        r = Q(1, 64**j)
        for cy in (0, 1-16*r):
            for sign in (-1, 1):
                positive.append((-r+sign*r/32, cy+sign*r/32))
                negative.append((r-sign*r/48, cy+r+sign*r/48))
                scales.append(r)

    def optimal(amplitude):
        def cost(p, s):
            x = (p[0]-s[0]+Q(1, 2)) % 1-Q(1, 2)
            y = (p[1]-s[1]+2*amplitude+Q(1, 2)) % 1-Q(1, 2)
            return log1p(hypot(x, y)/float(eps))
        costs = [[cost(p, s) for s in negative] for p in positive]

        @lru_cache(maxsize=None)
        def assign(available):
            if not available:
                return 0.0
            i = len(positive)-bin(available).count("1")
            return min(costs[i][k]+assign(available^(1 << k))
                       for k in range(len(negative)) if available & (1 << k))

        unrestricted = assign((1 << len(negative))-1)
        local = sum(min(costs[i][i]+costs[i+1][i+1], costs[i][i+1]+costs[i+1][i])
                    for i in range(0, len(negative), 2))
        return unrestricted, local

    initial, local = optimal(0)
    assert isclose(initial, local, abs_tol=1e-12, rel_tol=0)
    for a in (eps/16, eps/8, 2*eps, Q(1, 256), Q(1, 4)):
        final, _ = optimal(a)
        if a <= eps/8:
            assert initial-final >= float(sum(a/(16*r) for r in scales))
        assert abs(initial-final) <= sum(log1p(3*a/r) for r in scales)+1e-12
    return certificates, len(positive)


def check_tree_transport():
    n = 8
    sides = (4, 2, 1)
    sources = [(0, 0), (0, 7), (1, 2), (3, 3)]
    sinks = [(7, 0), (7, 7), (5, 2), (3, 4)]
    points = sources+sinks
    signed = [(p, 1 if p in sources else -1) for p in points]
    totals = [0]*len(sides)
    for shift in product(range(n), repeat=2):
        def cell(p, side):
            return tuple(((x-t) % n)//side for x, t in zip(p, shift))
        ancestors = {p: [cell(p, side) for side in sides] for p in points}
        costs = [[sum(a != b for a, b in zip(ancestors[p], ancestors[q]))
                  for q in sinks] for p in sources]
        optimum = min(sum(costs[i][k] for i, k in enumerate(order))
                      for order in permutations(range(len(sinks))))
        flux = []
        for j in range(len(sides)):
            counts = {}
            for p, sign in signed:
                key = ancestors[p][j]
                counts[key] = counts.get(key, 0)+sign
            flux.append(sum(map(abs, counts.values())))
            totals[j] += flux[-1]
        assert sum(flux) == 2*optimum
    for j, side in enumerate(sides):
        average = 0
        for x, y in product(range(n), repeat=2):
            average += abs(sum(sign for (a, b), sign in signed
                               if (a-x) % n < side and (b-y) % n < side))
        assert Q(average, side**2) == Q(totals[j], n**2)
    assert totals == sorted(totals)
    return n**2


def check_square_pulse():
    # Integrate the absolute difference of two convolved columns exactly over
    # one vertical period, including zeros inside their affine pieces.
    s = Q(64)
    side, width, period = 4*s, s/8, 16*s

    def profile(y):
        y = abs((y+period/2) % period-period/2)
        return max(0, min(width, (side+width)/2-y))/side

    def column_norm(u, left, right):
        corners = {0, period}
        for center, sign, h in product((0, u), (-1, 1), (-width, width)):
            corners.add((center+sign*(side+h)/2) % period)
        corners = sorted(corners)
        values = [left*profile(y)-right*profile(y-u) for y in corners]
        total = 0
        for a, b, lo, hi in zip(values, values[1:], corners, corners[1:]):
            if a*b >= 0:
                total += (hi-lo)*(abs(a)+abs(b))/2
            else:
                total += (hi-lo)*(a*a+b*b)/(2*abs(a-b))
        return total

    count = 0
    for left, right in product((0, Q(1, 256), Q(1, 96), Q(1, 32)), repeat=2):
        initial = column_norm(s, left, right)
        for a in (s/128, s/16, s/8):
            loss = initial-column_norm(s-2*a, left, right)
            assert loss >= 0
            if left == right == Q(1, 32):
                assert s/period*loss == a/4096
            count += 1
    for base in (64, 128, 1024):
        sizes = [Q(1, 4*base**i) for i in range(1, 5)]
        for s in sizes:
            for fine in (t for t in sizes if t < s):
                assert (4*s/(16*fine)).denominator == 1
                assert (s+fine)*Q(17, 16) < 2*s
            for coarse in (t for t in sizes if t > s):
                assert (coarse*Q(15, 16)-s*Q(17, 16)) > 4*s
    return count


def check_scaled_color_preparation():
    """Count turns and check the exact lattice permutation at every refinement."""
    side = 128
    rows = list(range(side))
    height = side
    stages = 0
    while height >= 4:
        quarter = height // 4
        columns = side // quarter
        pairs = (side // height) * columns
        assert pairs == 4 * (side // height) ** 2
        assert pairs * height ** 2 == 4 * side ** 2
        for bottom in range(0, side, height):
            for j in range(quarter):
                a = bottom + quarter + j
                b = a + quarter
                rows[a], rows[b] = rows[b], rows[a]
        # A double-square half turn followed by the destination's half turn.
        for x in range(quarter):
            for y in range(2 * quarter):
                rx, ry = quarter - 1 - x, 2 * quarter - 1 - y
                target_base = quarter * (ry // quarter)
                tx = quarter - 1 - rx
                ty = target_base + quarter - 1 - (ry - target_base)
                assert (tx, ty) == (x, (y + quarter) % (2 * quarter))
        height //= 2
        assert all((initial < side // 2) == (y % height < height // 2)
                   for y, initial in enumerate(rows))
        stages += 1
    return stages


def check_scaled_periodic_pairs():
    """Compare lifted shift events and disk-neighbor colors in whole period cells."""
    period = 8
    turns = ((0, (0, 2, 8, 2, -1, -3, -6, -2)),
             (1, (3, 0, -4, -7, -2, 0, 8, 2)),
             (0, (1, -4, 6, 5, 0, -3, -5, 0)))

    def travel(point, reverse):
        pos = list(point)
        for axis, profile in (reversed(turns) if reverse else turns):
            pos[1 - axis] += (-1 if reverse else 1) * profile[pos[axis] % period]
        return tuple(pos)

    def events(x, y, dx, dy):
        first, second = (x, y), (x + dx, y + dy)
        a, b = travel(first, False), travel(second, False)
        # The lifted separation can cross several period cells.
        sx, sy = b[0] - a[0], b[1] - a[1]
        stretched = sx ** 2 + sy ** 2 > 4 * (dx ** 2 + dy ** 2)
        ca, cb = travel(first, True)[1] % period, travel(second, True)[1] % period
        return stretched, (ca < period // 2) != (cb < period // 2)

    offsets = [(x, y) for x in range(-2, 3) for y in range(-2, 3)
               if 0 < x*x + y*y <= 4]
    central = 4 * period
    max_travel = sum(max(map(abs, profile)) for _, profile in turns)
    assert central + 2 + max_travel < 2 * central
    for dx, dy in offsets:
        one_cell = [0, 0]
        all_cells = [0, 0]
        for x, y in product(range(-central, central), repeat=2):
            sample = events(x, y, dx, dy)
            for i in range(2):
                all_cells[i] += sample[i]
                if 0 <= x < period and 0 <= y < period:
                    one_cell[i] += sample[i]
            for endpoint in ((x, y), (x + dx, y + dy)):
                lifted = travel(endpoint, True)
                assert max(map(abs, lifted)) < 2 * central
                assert travel(lifted, False) == endpoint
        assert all_cells == [v * (2 * central // period) ** 2 for v in one_cell]
        assert min(one_cell) > 0
    return len(offsets)


def check_scalar_flux():
    """Test (30) on exact Fourier triads, including both nonzero error terms."""
    modes = ((1, 2), (3, -1), (7, 3), (29, 8), (38, -5), (71, 16),
             (90, -11), (117, 9), (161, -32), (360, 84), (670, 9),
             (1080, 15), (1570, -41), (2311, -17), (5010, 440))
    scalar = {}
    for i, (x, y) in enumerate(modes):
        scalar[x, y] = scalar[-x, -y] = Q(1 + i % 5, 7 + i)

    def multiplier(k, radius):
        energy = k[0]**2 + k[1]**2
        return max(0, min(1, Q(4*radius**2-energy, 3*radius**2)))

    def flux(first, second, omit_below=None):
        total = 0
        for (x, y), f in first.items():
            for (u, v), g in second.items():
                k = (-x-u, -y-v)
                # Velocity coefficient i k-perp beta(k), with beta real and even.
                beta = Q(1 + abs(5*k[0]+k[1]) % 7, 3 + abs(k[0]) + abs(k[1]))
                if omit_below is not None:
                    beta *= 1 - multiplier(k, omit_below)
                total += f*g*beta*(k[1]*u-k[0]*v)
        return total

    for r in (32, 64, 128):
        ratio = 16
        lo, mid, hi, smooth, smooth_mid, remainder = ({} for _ in range(6))
        for k, value in scalar.items():
            p = multiplier(k, r)**2
            lo[k] = value * multiplier(k, r//ratio)
            hi[k] = value * (1-multiplier(k, r*ratio))
            mid[k] = value - lo[k] - hi[k]
            smooth[k] = value * p
            smooth_mid[k] = mid[k] * p
            remainder[k] = value * (1-p)
        full = flux(scalar, smooth)
        middle = flux(mid, smooth_mid)
        low_cross = flux(remainder, lo)
        high_cross = flux(hi, smooth_mid)
        assert all(value != 0 for value in (full, middle, low_cross, high_cross))
        assert full == middle + low_cross + high_cross
        assert low_cross == flux(remainder, lo, r//4)
        assert high_cross == flux(hi, smooth_mid, r*ratio//4)
    return len(scalar), 3


def check_phase_shear():
    """Test the half-color encoding and transport column in (32) on Z_4^2."""
    points = list(product(range(4), repeat=2))
    roots = (1, 1j, -1, -1j)
    image = {}
    inverse = {}
    for x, y in points:
        j = (y + (0, 2, 1, -1)[x]) % 4
        endpoint = ((x + (1, 0, -1, 2)[j]) % 4, j)
        image[x, y] = endpoint
        inverse[endpoint] = x, y
    assert len(inverse) == len(points)
    tracer, sheared, color = {}, {}, {}
    for z, (x, y) in inverse.items():
        color[z] = int(y < 2)
        tracer[z] = roots[x]
        sheared[z] = roots[(x-color[z]) % 4]
    encoded = {z: sheared[z] * tracer[z].conjugate() for z in points}

    def square(z):
        return z.real**2 + z.imag**2

    for z, w in product(points, repeat=2):
        assert square(encoded[z]-encoded[w]) == 2 * abs(color[z]-color[w])
        assert square(encoded[z]-encoded[w]) <= 2 * (
            square(sheared[z]-sheared[w]) + square(tracer[z]-tracer[w]))
        a, b = inverse[z][0], inverse[w][0]
        separated = sum(((a-s) % 4 < 2) != ((b-s) % 4 < 2) for s in range(4))
        assert separated == 2 * min((a-b) % 4, (b-a) % 4)
    for k, l in points:
        coefficient = sum(tracer[x, y] * roots[(-k*x-l*y) % 4] for x, y in points)
        column = sum(roots[(x-k*z[0]-l*z[1]) % 4] for (x, _), z in image.items())
        assert column == coefficient
    return len(points)**2, len(points)


def check_stripe_phase():
    """One period of the alternating shear, with the two jumps averaged."""
    for n in (4, 8, 16, 32):
        cells = 4 * n**2
        step = [0] * (cells//2) + [Q(1, 2)] * (cells//2)
        shifts = [(step[i]+step[i-1])*Q(1, 2) for i in range(cells)]
        cost = n * sum(abs(s-shifts[i-1]) for i, s in enumerate(shifts))
        assert cost == n
        phases = {0: 1, Q(1, 4): -1j, Q(1, 2): -1}
        # Averaging leaves one transition cell at each jump.
        assert sum(phases[s] for s in shifts) == -2j
        tail = 1 - Q(4, cells**2)
        assert tail >= 1 - Q(8, n**2)**2
    return 4


def check_partial_quadratic():
    """Enumerate all partial assignments and check the mass derivative in (34)."""
    points = [(0, 0), (2, 1), (5, 3), (9, 0), (12, 6), (15, 5)]
    modulus = 17

    def squared_distance(first, second):
        shifts = [(x-y) % modulus for x, y in zip(first, second)]
        return sum(min(s, modulus-s)**2 for s in shifts)

    checked = 0
    for left in combinations(points, 3):
        right = set(points).difference(left)
        costs = [0]
        for count in range(1, 4):
            assignments = [
                [squared_distance(a, b) for a, b in zip(source, target)]
                for source in combinations(left, count)
                for target in permutations(right, count)
            ]
            best = min(map(sum, assignments))
            slope = best-costs[-1]
            if count > 1:
                assert slope >= costs[-1]-costs[-2]
            for lengths in assignments:
                if sum(lengths) == best:
                    assert max(lengths) <= slope
                    checked += 1
            costs.append(best)
    return checked


def check_long_chord_kernel():
    """Exact dyadic logarithms in (35), including the smallest allowed bin."""
    checked = 0
    for exponent in range(25):
        root_area = Q(1, 2**exponent)
        for shift in range(6):
            budget = 2**shift
            last_bin = exponent+shift+1
            # log_2(4 K^2 a^2 / s) for a=2^(-j), sqrt(s)=root_area.
            kernel = sum(2**j * 2*(last_bin-j) for j in range(last_bin+1))
            assert kernel == 4 * (2**last_bin-1) - 2 * last_bin
            assert 0 <= kernel * root_area < 8*budget
            checked += 1
    return checked


def check_partial_shear_windows():
    """Check the mass, length and sign bounds of the pulse following (37)."""
    p = Q(1, 16)
    p0 = 3*p/4
    retained = 0
    for levels in (4, 8, 16, 32):
        # Budget >= 1+log((2N+1) log 4096), an integer majorant.
        budget = 1 + (12*(2*levels+1)).bit_length()
        sizes = [Q(1, 4096**j) for j in range(1, levels+1)]
        epsilon = sizes[-1]**2/4096
        masses = [r/1024 for r in sizes]
        filler = p-p0-sum(masses)
        assert filler/16**2 > 12*(2*levels+1) * (p/2)*epsilon**2
        for i, (r, mass) in enumerate(zip(sizes, masses)):
            low, high = mass*r**2/5, 10*mass*r**2
            assert p0*epsilon**2+9*mass*r**2 <= high
            assert low > p*epsilon**2
            assert high / (mass/2) == 20*r**2 < (5*r)**2
            fine = 2*sum(masses[i+1:])
            assert mass/4-fine >= mass/5
            work = (mass/5)*(7*r/4) - fine*10*r
            assert work >= mass*r/4
            if r < Q(1, 10**6 * budget**2):
                assert budget*high/(p0+mass/4) < r**2
                assert (3*r)**4*budget**2 < low
                assert (mass/4) * 2*work/high >= Q(1, 81920)
                retained += 1
    return retained


if __name__ == "__main__":
    print("Initial parameters and two-sided witness bounds:", *check_graph_windows())
    print("Two-time lifted collision certificates:", check_collision_union())
    for k in (1,2,4,8,16,32,64):
        print("Whitney degree-one branches, k =", k, "accepted samples:",
              whitney(k,Q(1,8*k)))
    for n in (16,32,64,128):
        assert whitney(1,Q(1,n))
    print("Staircase observation fibers and branches:", *check_staircase_fibers())
    print("Closed-leaf and graph-projection identities:", *check_graph_charts())
    print("Midpoint extensions, total and extending past a hit:", *check_interrupted_intervals())
    print("Perturbed-path anchors, total and with amplified perturbations:", *check_forced_paths())
    print("Localized core reset directions, plateau pairs and scales:", *check_localized_resets())
    print("Curved-chart plateau values and moving-square anchors:", *check_local_charts())
    print("Flux sample containment and translated tree centers:", check_flux_samples())
    print("Oblique Fourier costs and Fejer annular coefficients:", *check_frequency_costs())
    print("Triangles and quadratic cost stencils:", *check_triangular_grid())
    print("Disk-law windows and tilted pairs:", *check_disk_law_preparation())
    print("Transport potentials and rounded labels:", *check_transport_labels())
    print("Transport square inequalities and points per assignment:", *check_transport_squares())
    print("Translated trees with optimum assignments and square averages:", check_tree_transport())
    print("Exact integrals of translated square profiles:", check_square_pulse())
    print("Exact color refinements in the simulated square:", check_scaled_color_preparation())
    print("Periodic lifts and inverse-color comparisons at fixed offsets:", check_scaled_periodic_pairs())
    print("Exact scalar energy flux, modes and thresholds:", *check_scalar_flux())
    print("Single-mode color encoding, pairs and coefficients:", *check_phase_shear())
    print("Alternating shear costs and high-frequency energies:", check_stripe_phase())
    print("Optimal partial quadratic assignments:", check_partial_quadratic())
    print("Dyadic long-chord kernels:", check_long_chord_kernel())
    print("Partial shear windows satisfying both length tests:", check_partial_shear_windows())
