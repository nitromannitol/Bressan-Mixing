"""Exact trajectories for Proposition 3. Run with python3 scripts/check_pair_stretch.py."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import ceil, floor


def difference(p, q):
    return tuple((b-a+F(1,2)) % 1-F(1,2) for a,b in zip(p,q))


def same(p, q):
    return difference(p,q) == (0,0)


def norm2(p):
    return sum(x*x for x in p)


def integer_square_root(n):
    """Floor of the square root of a nonnegative integer."""
    low, high = 0, n + 1
    while high - low > 1:
        mid = (low + high) // 2
        if mid * mid <= n:
            low = mid
        else:
            high = mid
    return low


def square_root(q):
    root = F(integer_square_root(q.numerator), integer_square_root(q.denominator))
    assert root*root == q, 'The small starting distances of these examples are rational.'
    return root


@dataclass(frozen=True)
class Shear:
    axis: int                       # transverse coordinate
    left: F
    right: F
    jump: F

    def cost(self):
        return 2*abs(self.jump)

    def move(self, p, fraction):
        x,y = p
        amount = fraction*self.jump if self.left <= p[self.axis] % 1 < self.right else 0
        return (x,y+amount) if self.axis == 0 else (x+amount,y)

    def band(self, center, r):
        return abs(self.jump)*sum(
            floor(center+r-edge)-ceil(center-r-edge)+1 for edge in (self.left,self.right)
        )


@dataclass(frozen=True)
class Turn:
    left: F
    bottom: F
    width: F
    height: F
    angle: int                      # 1, -1 quarter turns or 2 half turns

    def local(self, p):
        return (p[0]-self.left) % 1, (p[1]-self.bottom) % 1

    def hit(self, p):
        x,y = self.local(p)
        return 0 < x < self.width and 0 < y < self.height

    def move(self, p, sign):
        if not self.hit(p):
            return p
        x,y = self.local(p)
        u,v = x-self.width/2, y-self.height/2
        if self.angle == 2:
            a,b = -u,-v
        elif sign*self.angle == 1:
            a,b = -v,u
        else:
            a,b = v,-u
        return p[0]+a-u, p[1]+b-v


def clock(word):
    costs = [op.cost() if isinstance(op, Shear) else 0 for op in word]
    total = sum(costs)
    result = []
    t = F(0)
    for op, cost in zip(word, costs):
        length = F(1,2*len(word)) + cost/(2*total) if total else F(1,len(word))
        result.append((t,t+length,op))
        assert cost <= 2*total*length
        t += length
    assert t == 1
    return result


def pieces(slots, start, end):
    for a,b,op in slots:
        lo,hi = max(a,start), min(b,end)
        if lo < hi:
            yield lo,hi,b-a,op


def advance(slots, p, start, end, with_turns):
    sign = 1 if start <= end else -1
    lo, hi = sorted((start,end))
    for a,b,op in (slots if sign == 1 else reversed(slots)):
        if isinstance(op, Turn):
            if with_turns and lo < (a+b)/2 <= hi:
                p = op.move(p, sign)
        else:
            fraction = max(0, min(b,hi)-max(a,lo))/(b-a)
            p = op.move(p, sign*fraction)
    return p


def dyadic(start, end):
    a,b = F(0),F(1)
    while True:
        mid = (a+b)/2
        if end <= mid:
            b = mid
        elif start >= mid:
            a = mid
        else:
            return a,mid,b


def stop(slots, p, q, start, end, r):
    hits = [False,False]
    for lo,hi,length,op in pieces(slots,start,end):
        if isinstance(op, Turn):
            continue
        frac = (hi-lo)/length
        p1,q1 = op.move(p,frac),op.move(q,frac)
        axis = 1-op.axis
        old,new = q[axis]-p[axis],q1[axis]-p1[axis]
        if not hits[axis] and abs(new) >= 2*r:
            hits[axis] = True
            if all(hits):
                level = 2*r if new > 0 else -2*r
                return lo + (hi-lo)*(level-old)/(new-old), True
        p,q = p1,q1
    return end,False


def statistics(slots, p, q, start, end, radii):
    mx = [abs(y-x) for x,y in zip(p,q)]
    z_integral = F(0)
    for lo,hi,length,op in pieces(slots,start,end):
        if isinstance(op, Shear):
            frac = (hi-lo)/length
            z_integral += frac*sum(op.band(p[op.axis],r)/(2*r) for r in radii)
            p,q = op.move(p,frac),op.move(q,frac)
            mx = [max(m, abs(y-x)) for m,x,y in zip(mx,p,q)]
    return p,q,mx,z_integral


def bands(slots, label, start, end, xy_radius):
    mass = [F(0),F(0)]
    for lo,hi,length,op in pieces(slots,start,end):
        if isinstance(op, Shear):
            frac = (hi-lo)/length
            mass[op.axis] += frac*op.band(label[op.axis],xy_radius[op.axis])
            label = op.move(label,frac)
    return mass


def check_word(word, initial, eps, expected_stops, midpoint_turn=False):
    slots = clock(word)
    first, second = initial
    # Translate the pair by a common vector uniformly in an open square.
    # At every slot entrance both resulting squares lie strictly inside a
    # single decision region. All turns hitting them are common isometries.
    # Thus the two relative trajectories below hold for the full coupling.
    half_side = F(1,4096)
    mass = (2*half_side)**2
    radii = [F(1)]
    while radii[-1]/2 >= eps:
        radii.append(radii[-1]/2)
    hits = []
    turn_times = set()
    for a,b,op in slots:
        before = [advance(slots,p,0,a,True) for p in initial]
        if isinstance(op, Shear):
            tests = [(p[op.axis],edge) for p in before for edge in (op.left,op.right)]
        else:
            tests = [(p[axis],edge) for p in before
                     for axis,edges in enumerate(((op.left,op.left+op.width),
                                                  (op.bottom,op.bottom+op.height))) for edge in edges]
        assert all(min((u-v)%1,(v-u)%1) > half_side for u,v in tests)
        if isinstance(op, Turn):
            time = (a+b)/2
            turn_times.add(time)
            if any(op.hit(p) for p in before):
                hits.append(time)
                # On these two families every hit is common; test one-hit pairs below.
                assert all(op.hit(p) for p in before)
                assert norm2(difference(*before)) == norm2(difference(*(op.move(p,1) for p in before)))
        else:
            # Exact Fubini identity for Q, integrating on the constant intervals.
            for r in radii:
                knots = sorted({F(0), F(1), *((cut+s*r)%1 for cut in (op.left,op.right) for s in (-1,1))})
                integral = sum((y-x)*op.band((x+y)/2,r) for x,y in zip(knots,knots[1:]))
                assert integral == 2*r*op.cost()
    assigned = set()
    logs_product = F(1)
    sum_z = F(0)
    portions = 0
    winding = False
    for start,end in zip([F(0)]+hits,hits+[F(1)]):
        while start < end:
            p,q = (advance(slots,z,0,start,True) for z in initial)
            diff = difference(p,q)
            q = tuple(x+v for x,v in zip(p,diff))
            r2 = max(eps**2,norm2(diff))
            complete = False
            if r2 >= F(1,16):
                t = end
            else:
                r = square_root(r2)
                t,complete = stop(slots,p,q,start,end,r)
            p1,q1,xy,z = statistics(slots,p,q,start,t,radii)
            end2 = max(eps**2,norm2(difference(p1,q1)))
            assert end2 <= r2*(4+8*z)**2
            if r2 < F(1,16):
                assert min(xy) <= 2*r
                extent = min(R for R in radii if R >= 2*r)
                assert extent < 4*r
            if complete:
                assert min(xy) == 2*r and end2 >= 4*r2
                a,mid,b = dyadic(start,t)
                assert (a,b) not in assigned and start < mid < t
                assigned.add((a,b))
                at_mid = advance(slots,first,0,mid,True)
                label = advance(slots,at_mid,mid,a,False)
                assert same(advance(slots,label,a,start,False),p)
                assert same(advance(slots,label,a,t,False),p1)
                local = bands(slots,p,start,t,xy)
                whole = bands(slots,label,a,b,xy)
                assert xy[1] <= 2*local[0] <= 2*whole[0]
                assert xy[0] <= 2*local[1] <= 2*whole[1]
                cost = [sum(op.cost()*(hi-lo)/length
                            for lo,hi,length,op in pieces(slots,a,b)
                            if isinstance(op,Shear) and op.axis == axis) for axis in (0,1)]
                assert mass <= min(1,2917*cost[0]*cost[1])
                winding |= max(xy) > 1
            logs_product *= 4+8*z
            sum_z += z
            portions += 1
            assert t > start
            start = t
    assert len(assigned) == expected_stops
    assert portions <= 1+len(hits)+expected_stops
    assert any((a+b)/2 in turn_times for a,b in assigned) == midpoint_turn
    full_z = F(0)
    integrated_z = F(0)
    for a,b,op in slots:
        if isinstance(op, Shear):
            p = advance(slots, first, 0, a, True)
            center = p[op.axis]
            full_z += sum(op.band(center,r)/(2*r) for r in radii)
            # First endpoints fill the square of the same width about p.
            for r in radii:
                left, right = center-half_side, center+half_side
                knots = {left,right}
                for cut in (op.left,op.right):
                    for edge in (cut-r,cut+r):
                        knots.update(edge+i for i in range(ceil(left-edge),floor(right-edge)+1))
                points = sorted(knots)
                integrated_z += 2*half_side*sum((y-x)*op.band((x+y)/2,r)/(2*r)
                                                 for x,y in zip(points,points[1:]))
    assert sum_z == full_z
    final = [advance(slots,z,0,1,True) for z in initial]
    ratio2 = max(eps**2,norm2(difference(*final))) / max(eps**2,norm2(difference(*initial)))
    assert ratio2 <= logs_product**2
    sigma = sum(op.cost() for op in word if isinstance(op,Shear))
    rho = sum(max(op.width,op.height)**2 for op in word if isinstance(op,Turn))
    assert integrated_z <= len(radii)*sigma
    assert mass * portions <= mass + 2*rho + 220*sigma
    # Exponentiate the Jensen bound. Both sides are rational here because
    # the squared distance ratio and number of portions are constant.
    assert max(1,ratio2) <= (4+8*integrated_z/(mass*portions))**(2*portions)
    log4_ceiling = 0
    while 16**log4_ceiling < ratio2:
        log4_ceiling += 1
    assert mass*log4_ceiling <= mass + 220*(sigma+rho)  # log(5+2L) > log 4
    print(f'  {len(hits)} hits, {len(assigned)} completions, {portions} portions, squared ratio {ratio2}')
    return winding


def turns_on_cells():
    size = 16
    turn_shapes = [(1,1,5,2,2), (14,11,6,6,1), (7,4,16,16,-1)]
    for x,y,w,h,k in turn_shapes:
        op = Turn(F(x,size),F(y,size),F(w,size),F(h,size),k)
        centers = [(F(2*a+1,2*size),F(2*b+1,2*size)) for a,b in product(range(size),repeat=2)]
        count = 0
        for p in centers:
            if not op.hit(p):
                continue
            count += 1
            lp = op.local(p)
            tau = min(lp[0],op.width-lp[0],lp[1],op.height-lp[1])
            for offset in ((0,1),(1,0),(1,1),(-1,0),(3,-5)):
                q = tuple(z+F(i,size) for z,i in zip(p,offset))
                d0 = norm2(difference(p,q))
                d1 = norm2(difference(op.move(p,1),op.move(q,1)))
                if op.hit(q):
                    assert d0 == d1
                else:
                    assert d0 >= tau**2
                    # Certify d1/d0 <= (1+sqrt(2)*s/tau)^2 by rational squaring.
                    h0 = d1/d0-1-2*(max(w,h)/F(size)/tau)**2
                    assert h0 <= 0 or h0**2 <= 8*(max(w,h)/F(size)/tau)**2
        assert count == w*h <= max(w,h)**2
    print('Turn estimate: rectangle, wrapping square and full square on exact cells')


def bv_sampling():
    # Periodic tent with jumps at 1/2 and at the seam, tested at moving inputs.
    def g(x):
        x %= 1
        return min(x,1-x)/8 + F(x >= F(1,2),8)

    def sampled(x,n):
        return g(F(floor((x%1)*n),n))

    turn = Turn(F(3,4),F(3,4),F(1,4),F(1,4),-1)
    for n in (32,64,128,256):
        vals = [g(F(j,n)) for j in range(n)]
        assert sum(abs(vals[j]-vals[j-1]) for j in range(n)) <= F(3,8)
        count = 0
        for x,y in product((F(i,23) for i in range(1,23)), repeat=2):
            yy = y+g(x)
            if min(yy % F(1,2), (-yy) % F(1,2)) < F(2,n):
                continue
            xx = x+g(yy)
            pn = (x+sampled(y+sampled(x,n),n),y+sampled(x,n))
            if any(min((a-b)%1,(b-a)%1) < F(2,n) for a in (xx,yy) for b in (F(3,4),0)):
                continue
            err = difference(turn.move((xx,yy),1),turn.move(pn,1))
            assert max(map(abs,err)) <= F(1,2*n)
            count += 1
        assert count > 50
    print('BV sampling: two moving inputs and a turn, 4 meshes, exact variation and errors')


def main():
    eps = F(3,128)
    p,q = (F(1,4)-F(1,512),F(1,4)),(F(1,4)+F(1,512),F(1,4))
    remote = Turn(F(3,4),F(3,4),F(1,8),F(1,8),1)
    pre = Turn(F(0),F(1,8),F(1,2),F(1,2),2)
    v = Shear(0,F(1,4),F(1,2),F(1,16))
    h = Shear(1,F(9,32),F(1,2),F(1,16))
    print('Proposition 3, exact continuous-time examples:')
    assert not check_word([v,remote,h],(p,q),eps,1,True)
    for extra in (0,1):
        word = [pre, Shear(0,v.left,v.right,v.jump+extra), remote,
                Shear(1,h.left,h.right,F(79,256)), Shear(0,F(1,2),F(3,4),F(1,4)),
                Turn(F(0),F(0),F(1),F(1),2)]
        assert check_word(word,(pre.move(p,1),pre.move(q,1)),eps,2) == bool(extra)
    # Touching intervals, including dyadic endpoints.
    for i in range(17):
        for j in range(i+1,17):
            for k in range(j+1,17):
                assert dyadic(F(i,16),F(j,16)) != dyadic(F(j,16),F(k,16))
    turns_on_cells()
    bv_sampling()


if __name__ == '__main__':
    main()
