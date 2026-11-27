"""Exact finite-window, record and approximation checks for the periodic transfer."""
from fractions import Fraction as Q
from itertools import product
from random import Random

from check_core import counts, endpoint, mixed_box


def finite_word_checks():
    alphabet = list(product("VH", (0,2), (-1,1)))
    total = 0
    for length in range(5):
        for word in product(alphabet,repeat=length):
            total += 1
            v = sum(axis=="V" for axis, cut, sign in word)
            h = len(word)-v
            empty, excess = counts(word)
            signed = sum(s*t for i,(ax,_,s) in enumerate(word)
                         for bx,_,t in word[i+1:] if (ax,bx)==("V","H"))
            assert empty-excess == signed
            assert empty<=37*v*h and empty+excess<=75*v*h
            if v*h:
                qbox,rbox = mixed_box(word)
                q = qbox.start+(total%len(qbox))
                r = rbox.start+(total%len(rbox))
                # Complete enumeration of all decision-bit vectors in (3).
                hits = []
                for bits in product((0,1),repeat=length):
                    x, y = q-sum(s*b for (ax,_,s),b in zip(word,bits) if ax=="H"),r
                    p = x
                    for (ax,c,s),b in zip(word,bits):
                        if b!=((x if ax=="V" else y)>=c):
                            break
                        if ax=="V":
                            y += s*b
                        else:
                            x += s*b
                    else:
                        assert endpoint(word,p,r)==(q,y)
                        hits.append(p)
                direct = [p for p in range(q-h,q+h+1) if endpoint(word,p,r)[0]==q]
                assert sorted(hits)==direct
                frac_x,frac_y = Q(2,7),Q(3,11)
                for p in direct:
                    x,y = endpoint(word,p+frac_x,r+frac_y)
                    assert (x-frac_x,y-frac_y)==endpoint(word,p,r)
    print("Mixed equations, conservation and lattice bounds:",total,"words.")


def periodic_endpoint(profiles,n,x,y):
    for ax, table in profiles:
        if ax=="V":
            y += table[x%n]
        else:
            x += table[y%n]
    return x,y


def chop(profiles, n, low, high):
    word = []
    for ax, table in profiles:
        previous = 0
        for x in range(low,high+1):
            value = table[x%n] if x<high else 0
            if previous!=value:
                word.append((ax,x,value-previous))
            previous = value
    return word


def check_periodic():
    rng = Random(2112)
    jumps = forbidden = misses = 0
    for trial in range(80):
        n = rng.randint(5,13)
        profiles = []
        for j in range(2+trial%6):
            table = [0]*n
            for _ in range(rng.randint(1,3)):
                a,b = sorted(rng.sample(range(n+1),2))
                sign = rng.choice((-1,1))
                for k in range(a,b):
                    table[k] += sign
            profiles.append(("VH"[j%2],table))
        dx = sum(max(map(abs,t)) for ax,t in profiles if ax=="H")
        dy = sum(max(map(abs,t)) for ax,t in profiles if ax=="V")
        var = {ax:sum(abs(t[k]-t[k-1]) for bx,t in profiles if ax==bx for k in range(n))
               for ax in "VH"}
        m = 3*(1+dx+dy)
        periods = 2
        word = chop(profiles,n,-m,periods*n+m)
        # Displacement and tiling on a two-period target square.
        for ax in "VH":
            cost = sum(abs(s) for bx,c,s in word if ax==bx)
            sup_sum = dx if ax=="H" else dy
            assert cost <= ((periods*n+2*m+n-1)//n)*var[ax]+2*sup_sum
        unit_stats = []
        for r in range(n):
            pad = 2*dx+2*n+3
            arr = {p:periodic_endpoint(profiles,n,p,r)[0] for p in range(-pad,n+pad+1)}
            earlier = max(x for p,x in arr.items() if p<0)
            skipped = set()
            for p in range(n):
                skipped.update(q%n for q in range(earlier+1,arr[p]))
                earlier = max(earlier,arr[p])
            row_hits, row_bad = [], []
            for q in range(n):
                pre = [p for p in arr if arr[p]==q]
                ordered = [p for p in pre if all((t-p)*(val-q)>0 for t,val in arr.items() if t!=p)]
                row_hits.append(len(pre))
                row_bad.append(not ordered)
                for xoff,yoff in product((0,n),repeat=2):
                    for p in range(q-dx,q+dx+1):
                        got = endpoint(word,xoff+p,yoff+r)
                        x,y = periodic_endpoint(profiles,n,p,r)
                        assert got==(xoff+x,yoff+y)
            assert sum(row_hits)==n
            assert all(row_bad[q] for q in skipped)
            assert row_hits.count(0)==sum(abs(h-1) for h in row_hits)//2
            unit_stats.append((row_hits.count(0),sum(row_bad),len(skipped)))
        e,bad,rec = map(sum,zip(*unit_stats))
        misses += e
        forbidden += bad
        jumps += rec
        assert e<=37*var["V"]*var["H"] and rec<=bad<=2200*var["V"]*var["H"]
    assert 0 < jumps <= forbidden and misses>0
    print("80 periodic words, total misses / unordered levels / record gaps:",misses,forbidden,jumps)


def tent(x):
    x = x%1
    return min(x,1-x)


def lin_endpoint(p,r):
    return p+2*tent(r+2*tent(p))


def approximation():
    # Two continuous Lipschitz profiles with explicit breakpoints and exact
    # row-maximum variation, exercised also at folds and flat contacts.
    total_rows = 0
    for r in (Q(i,8) for i in range(8)):
        breaks = {Q(0),Q(1,2),Q(1)}
        for level in (Q(i,2) for i in range(5)):
            x = (level-r)/2
            if 0<x<Q(1,2):
                breaks.update((x,1-x))
        breaks = sorted(breaks)
        f = lambda x: lin_endpoint(x,r)
        initial_record = max(f(x)-1 for x in breaks)
        record, positive, total_variation = initial_record,Q(0),Q(0)
        for a,b in zip(breaks,breaks[1:]):
            fa,fb = f(a),f(b)
            end_record = max(record,fb)
            slope = (fb-fa)/(b-a)
            moving = (end_record-record)/slope if slope>0 else Q(0)
            positive += moving*max(0,slope-1)
            total_variation += (b-a-moving)+moving*abs(slope-1)
            record = end_record
        assert record==initial_record+1 and 2*positive==total_variation

        for n in (8,16,32,64):
            table = [2*tent(Q(i,n)) for i in range(n)]
            assert sum(abs(x-table[k-1]) for k,x in enumerate(table))==2
            step_y = lambda x: table[int(n*(x%1))]
            approx = lambda x: x+step_y(r+step_y(x))
            # All breakpoints of both the step and continuous row maps on a
            # mesh, including the left limits of the step map.
            nodes = sorted(set(breaks)|{Q(i,n) for i in range(n+1)})
            max_true = max(f(x)-1 for x in nodes)
            max_step = max(approx(a)+b-a-1 for a,b in zip(nodes,nodes[1:]))
            for a,b in zip(nodes,nodes[1:]):
                for p,x_step in [(a,approx(a)),(b,approx(a)+b-a)]:
                    assert abs(x_step-f(p))<=Q(6,n)
                    max_step = max(max_step,x_step)
                    max_true = max(max_true,f(p))
                    assert abs(max_step-max_true)<=Q(6,n)
        total_rows+=1
    print("Exact lift, running maximum and record variation checks on",total_rows,"continuous rows.")


def time_partition():
    # Lipschitz periodic shears with rational epoch boundaries. A time slab
    # straddling a switch exercises the local error of reordering its shears.
    epochs = [(0,Q(1,5),"H",2),(Q(1,5),Q(4,9),"V",-1),
              (Q(4,9),Q(5,7),"H",-1),(Q(5,7),1,"V",2)]
    def act(point,axis,amplitude):
        x,y=point
        return (x+amplitude*tent(y),y) if axis=="H" else (x,y+amplitude*tent(x))

    def dist(p,q):
        return max(abs(x-y) for x,y in zip(p,q))

    reordered = 0
    for x,y in product(range(4),repeat=2):
        initial = (Q(x,4)+Q(1,17),Q(y,4)+Q(1,19))
        true = initial
        for a,b,axis,speed in epochs:
            true = act(true,axis,(b-a)*speed)
        for n in (2,5,11,23):
            point = initial
            integrated_cost = {"V":0,"H":0}
            for i in range(n):
                exact = point
                charges = {"V":0,"H":0}
                for a,b,axis,speed in epochs:
                    dt = max(0,min(b,Q(i+1,n))-max(a,Q(i,n)))
                    exact = act(exact,axis,speed*dt)
                    charges[axis] += speed*dt
                for axis in "VH":
                    point = act(point,axis,charges[axis])
                    integrated_cost[axis] += abs(charges[axis])
                error = dist(exact,point)
                reordered += bool(error)
                assert error <= Q(4,n*n)
            for axis in "VH":
                assert integrated_cost[axis]<=sum((b-a)*abs(speed) for a,b,ax,speed in epochs if ax==axis)
            assert dist(point,true)<=Q(32,n)
    assert reordered>0
    print("Time approximation passed, including",reordered,"nonzero local splitting errors.")


if __name__ == "__main__":
    finite_word_checks()
    check_periodic()
    approximation()
    time_partition()
