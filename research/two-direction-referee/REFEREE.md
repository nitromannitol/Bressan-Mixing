# Referee report on *Turns and shifts in two directions*

**Verdict — correct with fixable gaps.** The argument using least fixed lists gives the two-direction area estimate, and the stopping argument converts it into the claimed lower bounds for exact stripes and for mixing up to scale $\varepsilon$. The main omissions are a measurability argument for the two-radius event and explicit conventions for charging intervals cut inside shifts. The repairs below preserve the proof and the stated dependence on $\kappa$.

## Line-by-line audit

### Lines 3–7 · Moves and statement

**Minor specification.** Define a strip by a circle interval, write its width separately from its sliding distance, and give the endpoint convention. A square turn acts by the quarter rotation on the projected square and fixes its complement, with a consistent convention on its boundary. The lower bounds use area-preserving bijections up to null sets. With the half-open strip convention in line 7, the floor difference represents membership for wrapping intervals as well. Under reflection $[a,b)$ becomes $(-b,-a]$ in the reflected lift. Relabel the two edges and use the ceiling difference, with the shift displacement signed in the new moving coordinate. A full-width strip can retain its two coincident periodic edge families at their nominal weights. In line 5, the area refers to the **physical image** of the least-list map, and the stopping test concerns accumulated relative travel in both coordinates.

### Lines 7–16 · Existence, least lists, and area

**Clarification at line 14.** Signed jumps cancel in the coefficient **row sums**, which are $9H$ and $9V$ at every test time. A weighted sum of signed jumps against unequal counts can be nonzero. Every coefficient is nonnegative, so the row sums give the claimed bounds on the whole box, with $C$ absorbing the parameters, edge offsets, and rounding. For integer lists in boxes with real radii $a,b$, compare the outputs to the real radii and use the integer points of the box. The two bounds for a fixed list, applied to its actual maximum magnitudes, give the $T=C$ bounds by substitution and division by $1-81VH$. Thus the bottom of a larger invariant box lies below every fixed list. Monotone iteration stabilizes there in finitely many steps and selects the globally least list. Conversely, a true lifted orbit gives a fixed list at the parameters obtained from its starting point and counts. These two directions also apply when one edge list is empty.

**Minor completeness point at line 16.** Translating the lift by $(m,n)$ adds $m$ to all vertical counts and $n$ to all horizontal counts, so the row sums give the claimed change of parameters. This is an order-preserving bijection of the fixed lists for the two parameter values and carries least lists to least lists. The period vectors $(1,-9V)$ and $(-9H,1)$ have determinant $1-81VH$. On a bounded fundamental parallelogram the boxes can be chosen uniformly, so finitely many horizontal and vertical threshold lines suffice to keep the update on those candidate lists constant on each open cell. On the lines themselves the map still has only finitely many translation vectors, so their image has area zero. On the cells the fixed-time maps are translations followed by projection to the torus. Injectivity modulo the parameter lattice makes their images disjoint and ensures that each retains its area after projection. The injectivity argument works at an intermediate time because each partial shift is invertible and commutes with integer translations in the lift.

### Line 18 · Area of the two-radius event

**Minor gap in measurability.** Write the sums as $V_z(a),H_z(b)$ at the chosen observation time. From any witness take $b'=2V_z(a)$ and $a'=2H_z(b')$. Then $b'\ge b$, $a'\ge a$, and $(a',b')$ is still a witness. For a finite word these new radii belong to countable sets of twice integer combinations of the finitely many edge weights, allowing repeated periodic copies. For each fixed radius the sums are Borel functions of $z$. This gives a countable union of Borel tests.

**The exclusion argument checks out.** The two one-sided count differences add to the count difference over the entire test displacement from $-2a$ to $2a$, which includes every copy at distance at most $a$. The downward choice in each coordinate is independent of the other coordinate's orientation. Evaluate the lowered lists at the parameters of the original orbit in the **chosen** orientation. The horizontal count reduction has weight at least $a/4$, so all $X$-tests decrease by at least $2a$, and the vertical reduction gives the corresponding $2b$ decrease in all $Y$-tests. Thus one update gives a list at or below the lowered list, which is strictly below the original in at least one entry. Downward iteration stays in a sufficiently large invariant box and produces a smaller fixed list. The observed point therefore lies outside that orientation's least-list image at the observation time. The union bound gives $4(81VH)$, including equality cases in the radius inequalities. When $81VH\ge 1$, the torus area already gives the required bound.

### Lines 20 and 31 · Restarts and dyadic charging

**Minor completeness point.** Make the time convention in line 31 part of the argument. Before each restart, the relative travel totals are continuous, nondecreasing, piecewise linear functions of cost time, with only the coordinate along the shift increasing during a split. Stop at the first time both totals reach or exceed the threshold. At a turn that hits a point, end the preceding gap on the pre-turn side and begin the next gap on the post-turn side. At a block midpoint use, for example, the post-turn position. Any intervening turn there fixes both points of a pair charged to that block. Each shift can trigger at most one restart because both travel totals reset and only one can increase during its remainder. The stop times are Borel, as one can compute the crossing on each shift from its remaining duration, the current totals, and the two strip membership tests.

For $M>0$, take closed dyadic subintervals of $[0,M]$. An interval of positive length has a smallest containing block, and the block's midpoint lies strictly inside the charged interval. If the midpoint were outside that interior, a closed child would contain the whole interval. The charged intervals have disjoint interiors for each pair. Following only the block's shifts from the physical midpoint positions reproduces the pair on the charged interval, with the appropriate one-sided positions at its endpoints. The map up to the **fixed** midpoint is area-preserving, so the marginal bound applies there.

**Justification for partial shifts.** Use closest coordinate lifts at the restart and keep those lifts through the interval. Their coordinate gaps are at most $r+P$ and $r+Q$ in absolute value, even if a gap wraps around the torus. A vertical shift on which the pair splits has at least one periodic edge copy between the two transverse lifts. A block fragment of that shift has the same transverse tests throughout, including at its start, and its displacement is at least the relative travel contributed by the overlap with the charged interval. The edge sum in the block therefore covers that contribution. Summing gives $V_z(r+P)\ge Q\ge(r+Q)/2$ and $H_z(r+Q)\ge P\ge(r+P)/2$. Each block costs at most its length $\ell$ in shifts, so the mass charged to it is at most $\min(1,81\ell^2)$. Splitting the geometric series at $2^j=9M$ bounds the integrated restart count by $36M$. Cutting at turn supports contributes at most $2\sum s^2$, and counting the initial interval gives an integrated interval count at most $m+38M$. The result also holds for $M=0$, when the restart count is zero.

### Lines 22–24 · Logarithmic budget and endpoints

**Clarification at line 22.** On a completed interval the last travel total to reach $r$ does so exactly, by continuity and the fact that a shift changes only one total. On an unfinished interval at least one total stays at most $r$. In either case the associated separation stays at most $2r$ throughout. Use a separate symbol $\delta$ for distance to the nearest strip edge in the weight integral. A split in the other coordinate requires $\delta\le 2r$, so its relative displacement is at most $2r$ times its contribution to $w$. This proves the stated bound on the ending distance. If an interval ends inside a shift, the weight is simply integrated over the portion it uses. The transverse coordinate is fixed during that shift, and the portions have disjoint interiors. With $\varepsilon<1/2$ the layer-cake identity gives the displayed bound on the mean, and hence $\int\sum w\,d\mu\le 2(1+L)M$.

For turns, read “just one turns” as exactly one point in the turn support. When both are in it, the lift's rotation acts by a signed coordinate permutation on differences and preserves the truncated maximum of circle distances. When the other point is outside, a closest lift of it must lie outside the square, so Euclidean depth $t$ implies an old truncated distance at least $t/\sqrt{2}$. The displacement is at most $s$ in Euclidean distance. Integrate the resulting log-gain bound over the lifted square using its four side distances and the two marginal bounds. This gives at most $8s^2(4\log 4-3\log 3)$. The log inequality in line 22 is the tangent bound at $w=L$. The interval increments and the separate turn increments telescope, with turns that fix the pair contributing zero.

**Valid endpoint argument at line 24.** State explicitly that the ball coupling starts with uniform $y$. Translation invariance makes $z$ uniform too, so restricting either coupling gives the required marginal bounds and lets the discrepancy probability be charged against the unrestricted second marginal. The mass is $1/4$ for stripes and at least $\kappa/8$ for balls. The initial truncated distance is $\varepsilon$, and the final vertical circle distance is at least $1/8$. Thus the left side of the budget is at least $m(L-\log 8)$. Subtracting $m\log(2+2L)$ leaves at least $mL/2$ for $L\ge16$, and the remaining right side is $O(M\log L)$. This gives both claims with absolute constants.

### Lines 28–32 · References and author check

**Editorial.** The earlier two-direction manuscript's area estimate is in §4. The references to §§2–3 explain the pair argument. The grid script's docstring names `RESULT2.md` and should identify the proof it accompanies here. I ran `python3 check_round2.py` and reproduced the reported 15 words, 60 maps, 101,535 starting cells, and 7,976 witnessed cells. The script groups cell-center orbits by parameter to check coverage and exclusion on the chosen finite grids. The independent check below iterates the update directly and includes starting points on the strip edges.

## Independent checks and reproduction

1. **Radius equality and explicit exclusion.** In units of $1/20$ on a torus of period 20, shift $[0,6)$ vertically by $+1$, then $[0,8)$ horizontally by $+1$. Start at $(2,1)$. The transverse tests are both 2, so $a=b=2$ counts exactly one edge in each direction, with the edge at the radius endpoint and both inequalities equalities. The two lists are both $(0,-1)$, giving parameters $(11,10)$ in the positive orientation. Subtracting 4 from each test gives the reduced lists $(-1,-1)$ and $(-1,-1)$. At the same parameters these lists predict tests $-7,-8$, which reproduce both reduced lists. This explicitly excludes the original orbit from the positive-orientation image.
2. **A restart inside a shift and on a dyadic boundary.** Set $h=\varepsilon=1/100$ and start the pair at $(0,0)$ and $(h,0)$. Shift the vertical strip $[0,h/2)$ up by $3h$, then the horizontal strip $[2h,4h)$ right by $3h$. Append a vertical shift of $[1/2,3/5)$ up by $2h$. The cost is $16h$, and the first restart is at time $8h$, after $h$ of the horizontal displacement. Its travel totals are $P=h,Q=3h$. Its block is $[0,8h]$, with midpoint $4h$ inside the vertical shift. The block contains only $h$ of horizontal displacement. With $a=2h,b=4h$ the edge sums for the first trajectory are $V_z(a)=6h$ and $H_z(b)=2h$, meeting both bounds. At the restart the points have the same horizontal coordinate, illustrating why line 5 should describe the stopping test in terms of travel.
3. **Exact fixed-point iteration at strip boundaries.** Run the following with Python 3. The test uses integer grid points, including strip endpoints, and sweeps all four orientations. The second word has wrapping strips and a negative displacement. A grid point's forward tests determine its parameters, then iteration from a certified lower box corner checks whether its list is least. Both strip displacements have unit magnitude, so the cell count predicted by the determinant is $n^2-324$. The output is `20 [76, 76, 76, 76]` and `19 [37, 37, 37, 37]`.

```python
from itertools import product


def check(n, left, right, bottom, top, dy, p, q):
    if p < 0:
        left, right = -right, -left
    if q < 0:
        bottom, top = -top, -bottom
    dy *= q

    def counts(x, lo, hi, sign):
        if sign == 1:
            return (x - lo) // n, (x - hi) // n
        return -((lo - x) // n), -((hi - x) // n)

    selected = 0
    for x, y in product(range(n), repeat=2):
        offset = (x - left) % n
        inside = (offset < right - left if p == 1
                  else 0 < offset <= right - left)
        a = counts(x, left, right, p)
        b = counts(y + dy * inside, bottom, top, q)
        u, v = x - 9 * sum(b), y - 9 * sum(a)
        margin = max(abs(u - left), abs(u - right),
                     abs(v - bottom), abs(v - top))
        k = 1 + (n + margin) // (n - 18)
        state = (-k,) * 4
        while True:
            a1, a2, b1, b2 = state
            test_x = u + 9 * (b1 + b2)
            test_y = v + 9 * (a1 + a2) + dy * (a1 - a2)
            updated = counts(test_x, left, right, p) + counts(test_y, bottom, top, q)
            if updated == state:
                break
            assert all(old <= new <= k for old, new in zip(state, updated))
            state = updated
        selected += state == a + b
    assert selected == n * n - 324
    return selected


for case in [(20, 0, 6, 0, 8, 1), (19, 16, 22, -3, 5, -1)]:
    print(case[0], [check(*case, p, q) for p, q in product((-1, 1), repeat=2)])
```

## Length and comparison

I estimate **four to five typeset pages** for a complete standalone proof of the strip theorem, including the statement, the area lemma, the stopping and budget estimates, and both endpoint arguments. Section 3 of the paper supplies the pair-distance strategy and the simpler one-direction budgeting argument. The earlier two-direction manuscript has nine pages in the supplied PDF, with §§2–4 spanning parts of pages 2–8. It also handles general bounded-variation profiles and rectangular half turns. [Section 3 of the paper](../../paper/bressan.tex) · [Earlier two-direction proof](../../proofs/turns-and-shears-two-directions.tex)

The new proof is **conceptually simpler for strip shifts**. Its main gain is a direct periodic area argument using a monotone integer update and the covolume of a parameter lattice. The earlier area argument uses ramped half-plane translations, crossing graphs, one-dimensional maximal estimates, and a periodic truncation limit. The two proofs share the pair and dyadic charging strategy. The simplification plausibly extends to finite periodic step profiles, since their signed jumps also sum to zero and their constant displacement can be included as known drift. The broader BV theorem requires an approximation step in addition to the argument assessed here.
