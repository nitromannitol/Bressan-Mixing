"""Exact rational checks of the graph construction and its certificates.

Continuation in the ramp width finds affine branches of (6) on the tested
words. All arithmetic, including the fixed point checks, takes place over Q.
"""

from fractions import Fraction as Q
from itertools import product
from random import Random

from check_core import endpoint


def ramp(x, eta):
    return min(1, max(0, (x + eta) / (2 * eta)))


def rational_solution(mat, rhs, proposal):
    """Row reduction, using proposal only for possible free coordinates."""
    n = len(mat)
    augmented = [row + [value] for row,value in zip(mat,rhs)]
    lead = 0
    pivots = []
    for col in range(n):
        pivot = next((i for i in range(lead,n) if augmented[i][col]), None)
        if pivot is None:
            continue
        augmented[lead], augmented[pivot] = augmented[pivot], augmented[lead]
        scale = augmented[lead][col]
        augmented[lead] = [x/scale for x in augmented[lead]]
        for i in range(n):
            if i != lead and augmented[i][col]:
                a = augmented[i][col]
                augmented[i] = [x-a*y for x,y in zip(augmented[i],augmented[lead])]
        pivots.append(col)
        lead += 1
    assert all(not augmented[i][-1] for i in range(lead,n))
    vals = list(proposal)
    free = sorted(set(range(n))-set(pivots))
    for i,col in enumerate(pivots):
        vals[col] = augmented[i][-1]-sum(augmented[i][j]*vals[j] for j in free)
    assert all(sum(a*x for a,x in zip(row,vals))==b for row,b in zip(mat,rhs))
    return vals


class Graphs:
    def __init__(self, word, eta=Q(1, 4)):
        self.word = word
        self.eta = eta
        self.vs = [(i, cut, sign) for i, (axis, cut, sign) in enumerate(word) if axis == "V"]
        self.hs = [(j, cut, sign) for j, (axis, cut, sign) in enumerate(word) if axis == "H"]
        self.v = len(self.vs)
        self.h = len(self.hs)
        self.pairs = list(product(range(self.v), range(self.h)))
        self.s = [abs(size) for _,_,size in self.vs]
        self.t = [abs(size) for _,_,size in self.hs]
        self.c = {(i, j): self.t[j]-self.hs[j][2]*(self.vs[i][0]<self.hs[j][0])
                  for i, j in self.pairs}
        self.d = {(i, j): self.s[i]-self.vs[i][2]*(self.vs[i][0]<self.hs[j][0])
                  for i, j in self.pairs}
        self.U, self.W = self.centers()
        for i, j in self.pairs:
            assert self.f(i, self.W[i,j]) == self.U[i,j]
            assert self.g(j, self.U[i,j]) == self.W[i,j]
        # Integral of the two cross derivatives in (7).
        assert -sum(self.f(i, 10**4) - self.f(i, -10**4) for i in range(self.v)) == sum(self.c.values())
        assert sum(self.g(j, 10**4) - self.g(j, -10**4) for j in range(self.h)) == sum(self.d.values())

    def f(self, i, v):
        return self.vs[i][1] - sum(self.c[i,j]*ramp(v-self.W[i,j], self.eta)
                                   for j in range(self.h))

    def g(self, j, u):
        return self.hs[j][1] + sum(self.d[i,j]*ramp(u-self.U[i,j], self.eta)
                                   for i in range(self.v))

    def centers(self):
        v, h, n = self.v, self.h, len(self.pairs)
        base = ([Q(self.vs[i][1]) for i,j in self.pairs]
                + [Q(self.hs[j][1]) for i,j in self.pairs])
        terms = [[] for _ in base]
        for i,j in self.pairs:
            p = i*h+j
            for jj in range(h):
                if self.c[i,jj]:
                    terms[p].append((-self.c[i,jj],n+p,n+i*h+jj))
            for ii in range(v):
                if self.d[ii,j]:
                    terms[n+p].append((self.d[ii,j],p,ii*h+j))

        def error(z, width):
            return max(abs(z[k]-base[k]-sum(a*ramp(z[i]-z[j],width) for a,i,j in row))
                       for k,row in enumerate(terms))

        center = base[:]
        for width in [Q(16),Q(8),Q(4),Q(2),Q(1),Q(1,2),self.eta]:
            for _ in range(50):
                old_error = error(center,width)
                if not old_error:
                    break
                mat = [[Q(i==j) for j in range(2*n)] for i in range(2*n)]
                rhs = base[:]
                for k,row in enumerate(terms):
                    for coefficient,i,j in row:
                        diff = center[i]-center[j]
                        if diff >= width:
                            rhs[k] += coefficient
                        elif diff > -width:
                            rhs[k] += Q(coefficient,2)
                            slope = Q(coefficient,2)/width
                            mat[k][i] -= slope
                            mat[k][j] += slope
                proposed = rational_solution(mat,rhs,center)
                # Dampen a branch change if the full update worsens the residual.
                for _ in range(20):
                    if error(proposed,width)<old_error:
                        break
                    proposed = [(x+y)/2 for x,y in zip(center,proposed)]
                else:
                    raise AssertionError("No decreasing branch update on this word")
                center = proposed
            assert error(center,width)==0
        return dict(zip(self.pairs,center[:n])),dict(zip(self.pairs,center[n:]))

    def data(self, u, v):
        aa = [ramp(u-self.f(i,v),self.eta) for i in range(self.v)]
        bb = [ramp(v-self.g(j,u),self.eta) for j in range(self.h)]
        return aa, bb

    def sums(self, u, v):
        aa, bb = self.data(u,v)
        return sum(s*a for s,a in zip(self.s,aa)),sum(t*b for t,b in zip(self.t,bb))

    def stripped(self, u, v):
        return (any(abs(v-w)<=self.eta for w in self.W.values())
                or any(abs(u-x)<=self.eta for x in self.U.values())
                or any(abs(u-self.f(i,v))<=self.eta for i in range(self.v))
                or any(abs(v-self.g(j,u))<=self.eta for j in range(self.h)))

    def check_point(self, u, v, stats):
        if self.stripped(u, v):
            return
        aa, bb = self.data(u,v)
        assert all(z in (0,1) for z in aa+bb)
        x = [u+sum(self.c[i,j]*bb[j] for j in range(self.h)) for i in range(self.v)]
        y = [v-sum(self.d[i,j]*aa[i] for i in range(self.v)) for j in range(self.h)]
        protected = True
        for i in range(self.v):
            line = self.f(i,v)
            bfront = [ramp(v-self.g(j,line),self.eta) for j in range(self.h)]
            assert line+sum(self.c[i,j]*bfront[j] for j in range(self.h)) == self.vs[i][1]
            mass = abs(sum(t*(b-z) for t,b,z in zip(self.t,bb,bfront)))
            assert abs((x[i]-self.vs[i][1])-(u-line)) <= 2*mass
            protected &= 4*mass < abs(u-line)
        for j in range(self.h):
            line = self.g(j,u)
            afront = [ramp(u-self.f(i,line),self.eta) for i in range(self.v)]
            assert line-sum(self.d[i,j]*afront[i] for i in range(self.v)) == self.hs[j][1]
            mass = abs(sum(s*(a-z) for s,a,z in zip(self.s,aa,afront)))
            assert abs((y[j]-self.hs[j][1])-(v-line)) <= 2*mass
            protected &= 4*mass < abs(v-line)
        stats[0] += 1
        margins = (all(a==(z>=cut) and 2*abs(z-cut)>=abs(u-self.f(i,v))
                       for i,(a,z,(_,cut,_)) in enumerate(zip(aa,x,self.vs)))
                   and all(b==(z>=cut) and 2*abs(z-cut)>=abs(v-self.g(j,u))
                           for j,(b,z,(_,cut,_)) in enumerate(zip(bb,y,self.hs))))
        if protected:
            stats[1] += 1
            assert margins
        if not margins:
            return
        alpha, beta = self.sums(u,v)
        q, r = u+beta, v-alpha
        p = q-sum(sign*b for b,(_,_,sign) in zip(bb,self.hs))
        assert endpoint(self.word,p,r)[0] == q

        # A local test of the order argument. Each witness is checked against
        # both two-sided increments at the specific radii from its decisions.
        for offset in range(-int(sum(self.t))-1, int(sum(self.t))+2):
            pp = p + Q(2*offset+1,2)
            if (endpoint(self.word,pp,r)[0]-q)*(pp-p)>0:
                continue
            stats[2] += 1
            xx, yy = pp, r
            ii = jj = dd = ee = 0
            for axis, cut, sign in self.word:
                if axis == "V":
                    bit = (xx>=cut)
                    ee += abs(sign)*(aa[ii]!=bit)
                    ii += 1
                    yy += sign*bit
                else:
                    bit = (yy>=cut)
                    dd += abs(sign)*(bb[jj]!=bit)
                    jj += 1
                    xx += sign*bit
            assert dd > 0 and ee > 0
            assert self.sums(u+3*dd,v)[0]-self.sums(u-3*dd,v)[0] >= ee
            assert self.sums(u,v+3*ee)[1]-self.sums(u,v-3*ee)[1] >= dd


def small_words():
    yield [("V",0,1),("H",0,1)]
    yield [("V",0,-1),("H",0,1)]
    yield [("V",0,-1)]+[("H",0,-1)]*2+[("V",-1,1)]*2+[("H",1,1)]
    yield [("H",Q(1,7),Q(-2,3)),("V",0,Q(4,3)),("H",Q(-1,5),Q(3,2)),("V",1,Q(-3,4))]
    rng = Random(1035)
    for length in range(4,11):
        for trial in range(2):
            yield [("VH"[(k+trial)%2],rng.randrange(-4,5),rng.choice([-1,1]))
                   for k in range(length)]


if __name__ == "__main__":
    rng = Random(1935)
    stats = [0,0,0]
    for index,word in enumerate(small_words()):
        graphs = Graphs(word)
        for _ in range(260):
            u = Q(rng.randrange(-80,81),9)
            v = Q(rng.randrange(-80,81),9)
            graphs.check_point(u,v,stats)
    assert min(stats)>0
    print(index+1, "exact fixed points verified, tests off strips / with margins / reversed pairs", stats)
