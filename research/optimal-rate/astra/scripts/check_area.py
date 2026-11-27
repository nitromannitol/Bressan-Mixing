"""Polygon and line checks of the analytic estimates with rational arithmetic."""
from fractions import Fraction as Q
from itertools import product

from check_graphs import Graphs, small_words


def area(poly):
    return sum(x*v-y*u for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1]))/2


def clip(poly, values, side):
    out = []
    for p, q, a, b in zip(poly,poly[1:]+poly[:1],values,values[1:]+values[:1]):
        if side*a >= 0:
            out.append(p)
        if a*b < 0:
            t = a/(a-b)
            out.append(tuple(x+t*(y-x) for x,y in zip(p,q)))
    return out


def partition(polys, func):
    out = []
    for poly in polys:
        values = [func(*p) for p in poly]
        if min(values)<0<max(values):
            out.extend(clip(poly,values,side) for side in (-1,1))
        else:
            out.append(poly)
    return out


def affine_gradient(poly, values):
    x0,y0 = poly[0]
    for i in range(1,len(poly)-1):
        dx,dy = poly[i][0]-x0,poly[i][1]-y0
        ex,ey = poly[i+1][0]-x0,poly[i+1][1]-y0
        det = dx*ey-dy*ex
        if det:
            b,c = values[i]-values[0],values[i+1]-values[0]
            ux,uy = (b*ey-c*dy)/det,(c*dx-b*ex)/det
            assert all(a-values[0] == ux*(x-x0)+uy*(y-y0) for a,(x,y) in zip(values,poly))
            return ux,uy
    raise AssertionError("Polygon has zero area")


def image_orientation(poly, target):
    """Signed covering multiplicity of a convex affine image, at an interior test point."""
    q,r = target
    crosses = [(u-x)*(r-y)-(v-y)*(q-x) for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1])]
    if min(crosses)>0:
        return 1
    if max(crosses)<0:
        return -1
    return 0


def integrate(g):
    eta = g.eta
    # All cross derivatives and pair determinants have bounded support here.
    limit = Q(4+max(abs(c) for _,c,_ in g.word)+2*(sum(g.s)+sum(g.t)))
    xx = sorted({-limit, limit} | {u+shift for u in g.U.values() for shift in (-eta,eta)})
    yy = sorted({-limit, limit} | {v+shift for v in g.W.values() for shift in (-eta,eta)})
    targets = [(Q(101*x+17,101),Q(103*y+29,103)) for x,y in product(range(-2,3),repeat=2)]
    degrees = [0]*len(targets)
    av = bu = determinant_mass = total = volume_error = Q(0)
    pair_mass = {key:Q(0) for key in g.pairs}
    num_polys = 0
    for x1,x2 in zip(xx,xx[1:]):
        for y1,y2 in zip(yy,yy[1:]):
            polys = [[(x1,y1),(x2,y1),(x2,y2),(x1,y2)]]
            for shift in (-eta,eta):
                for i in range(g.v):
                    polys = partition(polys,lambda u,v: u-g.f(i,v)-shift)
                for j in range(g.h):
                    polys = partition(polys,lambda u,v: v-g.g(j,u)-shift)
            for poly in polys:
                num_polys += 1
                ar = area(poly)
                assert ar>0
                total += ar
                data = [g.data(u,v) for u,v in poly]
                aa_grad = [affine_gradient(poly,[a[i] for a,b in data]) for i in range(g.v)]
                bb_grad = [affine_gradient(poly,[b[j] for a,b in data]) for j in range(g.h)]
                au,ay = (sum(s*x for s,x in zip(g.s,part)) for part in zip(*aa_grad))
                bx,by = (sum(t*x for t,x in zip(g.t,part)) for part in zip(*bb_grad))
                det = au*by-ay*bx
                assert min(au,ay,-bx,by,det)>=0
                av += ar*ay
                bu -= ar*bx
                determinant_mass += ar*det
                for i,j in g.pairs:
                    ax,ay_i = aa_grad[i]
                    bx_j,by_j = bb_grad[j]
                    pair_mass[i,j] += ar*(ax*by_j-ay_i*bx_j)
                mapped = [(u+sum(t*z for t,z in zip(g.t,b)), v-sum(s*z for s,z in zip(g.s,a)))
                          for (u,v),(a,b) in zip(poly,data)]
                jac = (1+bx)*(1-ay)+au*by
                assert jac == 1+bx-ay+det
                assert area(mapped) == ar*jac
                volume_error += abs(area(mapped)-ar)
                for k,target in enumerate(targets):
                    degrees[k] += image_orientation(mapped,target)
    assert total==4*limit*limit
    assert av==sum(g.s[i]*g.c[i,j] for i,j in g.pairs)
    assert bu==sum(g.t[j]*g.d[i,j] for i,j in g.pairs)
    assert all(value==1 for value in pair_mass.values())
    assert determinant_mass==sum(g.s)*sum(g.t)
    assert volume_error<=av+bu+determinant_mass
    assert degrees == [1]*len(targets)
    return num_polys


def inverse_level(g, w, s, k):
    """Invert u-k*B(u,s) by exact interpolation between its affine breakpoints."""
    # Each B_j changes branch when g_j(u)=s +/- eta.
    lo, hi = w-1, w+k*sum(g.t)+1
    knots = sorted({lo,hi} | {x+shift for x in g.U.values() for shift in (-g.eta,g.eta)
                             if lo<x+shift<hi})
    all_knots = set(knots)
    for a,b in zip(knots,knots[1:]):
        for j in range(g.h):
            ya,yb = g.g(j,a),g.g(j,b)
            for target in (s-g.eta,s+g.eta):
                if ya<target<yb:
                    all_knots.add(a+(b-a)*(target-ya)/(yb-ya))
    knots = sorted(all_knots)
    levels = [x-k*g.sums(x,s)[1] for x in knots]
    for a,b,ya,yb in zip(knots,knots[1:],levels,levels[1:]):
        if ya<=w<=yb:
            x = a+(b-a)*(w-ya)/(yb-ya)
            assert x-k*g.sums(x,s)[1]==w
            return x
    raise AssertionError("Inverse brackets")


class ReflectedSlices:
    """View the two aggregate functions in one of the four orientations."""
    def __init__(self, g, sx, sy):
        self.graphs, self.sx, self.sy = g,sx,sy
        self.interchanged = sx*sy < 0
        self.eta = g.eta
        self.h = g.v if self.interchanged else g.h
        self.t = g.s if self.interchanged else g.t
        self.U = ({(j,i):sy*w for (i,j),w in g.W.items()} if self.interchanged
                  else {k:sx*x for k,x in g.U.items()})

    def g(self,j,u):
        if self.interchanged:
            return self.sx*self.graphs.f(j,self.sy*u)
        return self.sy*self.graphs.g(j,self.sx*u)

    def sums(self,u,v):
        if self.interchanged:
            a,b = self.graphs.sums(self.sx*v,self.sy*u)
        else:
            a,b = self.graphs.sums(self.sx*u,self.sy*v)
        a = a if self.sx>0 else sum(self.graphs.s)-a
        b = b if self.sy>0 else sum(self.graphs.t)-b
        return (b,a) if self.interchanged else (a,b)


def coupled_witnesses(g):
    k = 6
    first = second = 0
    for u,v in product((Q(i,2) for i in range(-10,9)),(Q(i,2) for i in range(-6,13))):
        a,b = g.sums(u,v)
        for l,h in product((Q(1,2),Q(1),Q(2),Q(4)),repeat=2):
            if h>k*(g.sums(u+l,v)[0]-a) or l>k*(g.sums(u,v+h)[1]-b):
                continue
            w = u-2*k*b
            z = inverse_level(g,w,v+2*h,2*k)
            if z>=u+l:
                first += 1
                assert g.sums(z,v+2*h)[0]-a >= h/k
            else:
                second += 1
                for s in (v+h,v+3*h/2,v+2*h):
                    z1 = inverse_level(g,w,s,2*k)
                    assert z1<=z<u+l
                    assert g.sums(u,s)[1]-g.sums(u+l,s)[1] >= l/(2*k)
    return first, second


if __name__ == "__main__":
    polygons = directions = first = second = 0
    for index,word in enumerate(small_words()):
        if index>=5:
            break
        g = Graphs(word)
        polygons += integrate(g)
        if index<3:
            for sx,sy in product((-1,1),repeat=2):
                a,b = coupled_witnesses(ReflectedSlices(g,sx,sy))
                first += a
                second += b
                directions += 1
    assert first and second
    print("Exact integrals and signed coverage on",polygons,"polygons across five words.")
    print("Two alternatives in (13), exact witnesses across",directions,"orientations:",first,second)
