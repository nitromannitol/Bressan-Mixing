VERDICT: errors found

Line numbers refer to [paper-snapshot.tex](paper-snapshot.tex), and page numbers refer to [paper-snapshot.pdf](paper-snapshot.pdf). The proposed replacements are intended to be read together.

## 1. Appendix A runs each move for the wrong amount of time

Page 6, line 243, proof of Theorem 1.2. A smooth function of integral one supported in the actual time interval already advances the autonomous flow by one time unit. The extra factor of $N$ advances it by $N$ time units, in general changing the map and multiplying the stated variation bound by $N$.

**Current**

~~~tex
Let $b$ run the fields of Lemma~\ref{l.turn} for $\psi_1,\dots,\psi_N$ one after another, each during a time interval of length $\nf1N$ and multiplied by $N$ times a smooth function of integral one supported inside that interval.
~~~

**Replacement**

~~~tex
For $j=1,\dots,N$, let $v_j$ be the field of Lemma~\ref{l.turn} for $\psi_j$ and choose a nonnegative smooth function $\eta_j$ supported in $((j-1)/N,j/N)$ with $\int_0^1\eta_j(t)\,dt=1$. Set $b(t,x)=\sum_{j=1}^N\eta_j(t)v_j(x)$.
~~~

## 2. The recursion's domain and boundary conventions are missing

Pages 3–5, Proposition 1.3 and lines 163, 167, 172, 201, 203–204 and 207. As stated, $D$ may cross the torus seam, or the same $D$ may be presented using $a$ or $a+1$. The base-case shift to the fixed endpoint $1$ depends on that presentation. For instance, with $n=4$, $J=2$ and $D$ the first finest column, $a=0$ prescribes a suffix shift by $1/8$, whereas $a=1$ puts the start of the purported suffix past its end. Even with $a=0$, the closed endpoint $1$ projects to $0$. The shift then includes the seam fibre, and adjacent closed squares have conflicting boundary assignments. This affects the literal pointwise map identities. Appendix A uses regular Lagrangian flow maps, which determine the moves almost everywhere. Fixing the coordinate cut and using almost-everywhere identities works throughout the proof and still gives exact agreement on cells away from the boundaries. The opening should also say how the even construction covers the proposition's odd inputs.

**Current (p. 3, Proposition 1.3, line 138)**

~~~tex
There is a constant $C > 0$ such that, for all $n,J \in \N$, there exists a sequence of shifts and turns of total cost at most $C(n+J)$ that carries $A$ to $A_h$ for some $h\leq n^{-J}$.
~~~

**Replacement**

~~~tex
There is a constant $C>0$ such that, for all integers $n\geq1$ and $J\geq0$, there exists a sequence of shifts and quarter turns of total cost at most $C(n+J)$ that carries $A$ to $A_h$ up to a null set, for some $h\leq n^{-J}$.
~~~

**Current (p. 4, line 163)**

~~~tex
We may assume that $n$ is even, and we let $h_\mathrm{min}\coloneqq n^{-J}$. For every column $D=([a,a+w]\times\R)\bmod\Z^2$ whose width $w$ is one of $h_\mathrm{min},nh_\mathrm{min},\dots,1$, we define a sequence of moves $\refine(D)$, by recursion on $w$.
~~~

**Replacement**

~~~tex
For an input $n_0$ in Proposition~\ref{p.discrete}, take $n=2\lceil n_0/2\rceil$ and let $h_\mathrm{min}\coloneqq n^{-J}$. Use the coordinates $(x_1,x_2)\in[0,1)^2$ on $\T^2$, with the second coordinate read modulo one in every move. All map identities and agreements of sets in this proof are understood up to null sets. For $1/h$ a positive integer, recall that $A_h=\{(x_1,x_2):0\leq x_2\bmod h<h/2\}$ and $A=A_1$.

A shift down by $s$ sends $x_2$ to $x_2-s$ in its column and costs $2s$. A quarter turn about the center of a square of side $L$ costs $L^2$. Each primitive move fixes points off its support.

For each column $D=([a,a+w)\times\R)\bmod\Z^2$ with $0\leq a\leq 1-w$ and $w\in\{h_\mathrm{min},nh_\mathrm{min},\dots,1\}$, we define a sequence of moves $\refine(D)$ by recursion on $w$.
~~~

**Current and replacement (p. 4, lines 167 and 172)**

~~~tex
\refine(D)\coloneqq\text{the shift of }([a+\nf w2,1]\times\R)\bmod\Z^2\text{ down by }\nf{nw}2\,.
~~~

~~~tex
\refine(D)\coloneqq\text{the shift of }([a+\nf w2,1)\times\R)\bmod\Z^2\text{ down by }\nf{nw}2\,.
~~~

~~~tex
D_i\coloneqq([a+(i-1)\ell,a+i\ell]\times\R)\bmod\Z^2\,,\qquad i=1,\dots,n\,,\qquad\text{where }\ell\coloneqq\nf wn\,,
~~~

~~~tex
D_i\coloneqq([a+(i-1)\ell,a+i\ell)\times\R)\bmod\Z^2\,,\qquad i=1,\dots,n\,,\qquad\text{where }\ell\coloneqq\nf wn\,,
~~~

**Current (p. 4, lines 201 and 204)**

~~~tex
We show by induction on $w$ that every column $D$ of width $w=n^mh_\mathrm{min}\in\{h_\mathrm{min},nh_\mathrm{min},\dots,1\}$ has the following properties.
~~~

~~~tex
\item[(b)$_w$] $\refine(D)$ fixes every point to the left of $D$ and moves every point to the right of $D$ down by $\nf{nw}2$.
~~~

**Replacement, respectively**

~~~tex
We show by induction on $m=0,\dots,J$ that every such column $D$ of width $w=n^mh_\mathrm{min}$ has the following properties.
~~~

~~~tex
\item[(b)$_w$] $\refine(D)$ is the identity on $\{0\leq x_1<a\}$ and is translation down by $\nf{nw}2$ on $\{a+w\leq x_1<1\}$.
~~~

Line 203 can then stand under the new convention for agreement. The following replacement also makes the base cost and the $J=0$ case explicit. When $J=0$, the base shift runs on the right half of the coordinate square by an integer distance, so its map is the identity and its prescribed cost is $n$.

**Current (p. 5, line 207)**

~~~tex
Since $A=A_1$ and $n+23J\leq23(n+J)$, properties (a)$_1$ and (c)$_1$ for $D=\T^2$ prove Proposition~\ref{p.discrete}. Properties (a)$_w$--(c)$_w$ hold for $w=h_\mathrm{min}$ since $\nf{nh_\mathrm{min}}2$ is a multiple of $h_\mathrm{min}$. Let $w>h_\mathrm{min}$, assume (a)$_\ell$--(c)$_\ell$ for $\ell=\nf wn$, and let $D$ be a column of width $w$, with subcolumns $D_1,\dots,D_n$.
~~~

**Replacement**

~~~tex
For the whole torus take $a=0$ and $w=1$. Properties (a)$_1$ and (c)$_1$ give the target $h_\mathrm{min}=n^{-J}\leq n_0^{-J}$ and cost at most $n+23J\leq23(n_0+J)$, since $n\leq2n_0$. This proves Proposition~\ref{p.discrete}.

At $w=h_\mathrm{min}$ the single shift preserves $D$ and the pattern $A_{h_\mathrm{min}}$ there, because its distance $nh_\mathrm{min}/2$ is an integer multiple of $h_\mathrm{min}$. The shift fixes the indicated left region, translates the indicated right region, and costs $2(nw/2)=nw$. This gives (a)$_w$--(c)$_w$ for $m=0$. Let $w>h_\mathrm{min}$, assume (a)$_\ell$--(c)$_\ell$ for $\ell=\nf wn$, and let $D$ be a column of width $w$, with subcolumns $D_1,\dots,D_n$.
~~~

## 3. The last comparison needs a hypothesis on the input set

Page 6, line 226, comparison of (2.1) and (2.3). “Has the same effect” can assert equality of the maps, but (2.2) explicitly leaves one half-column untranslated where (2.3) would translate it. The two complete maps can differ even on $D$. For $n=4$, $J=1$, a point in the left half of $D_4$ just after $\refine(D_4)$ ends at two heights separated by $1/2$ under the two sequences. The replacement argument works for input sets agreeing with $A_w$ on $D$. State that and track the intermediate set as each block is replaced.

**Current**

~~~tex
It remains to show that~\eqref{e.recursion} has the same effect as~\eqref{e.direct}. For $k=n-1,\dots,2$, replace $\refine(D_k)\,\shift(D_{k-1})=\shift(D_{k-1})\,\refine(D_k)$ in~\eqref{e.direct} by $\swap(D_k)\,\refine(D_k)\,\swap(D_k)$. By~\eqref{e.exchange}, this changes only the left half of $D_{k+1}$, where the set is then $A_{h_\mathrm{min}}$ and the shift by $\nf w2$ has no effect. These replacements turn~\eqref{e.direct} into~\eqref{e.recursion}.
~~~

**Replacement**

~~~tex
Fix an input set that agrees with $A_w$ on $D$. In~\eqref{e.direct}, consider the blocks $\refine(D_k)\,\shift(D_{k-1})$ in the order $k=n-1,\dots,2$. At the input to each block in the direct sequence, the set already agrees with $A_{h_\mathrm{min}}$ on $D_{k+1}$. The two factors commute because $\refine(D_k)$ fixes the support of $\shift(D_{k-1})$ pointwise. By~\eqref{e.exchange}, replacing the block by $\swap(D_k)\,\refine(D_k)\,\swap(D_k)$ only removes the translation by $w/2$ on the left half of $D_{k+1}$. That half-column and its striped pattern are invariant under this translation, so the output set of the block is the same. Inductively the input to each subsequent replacement is therefore the same set as in the direct sequence. This transforms~\eqref{e.direct} into~\eqref{e.recursion} and proves (a)$_w$.
~~~

## 4. The Appendix A ball calculation uses a Euclidean area outside its range

Page 6, lines 243 and 245, final deduction from the stripe construction. The square flat torus has injectivity radius $1/2$. The range $M\geq1$ includes $\varepsilon>1/2$ and even $\varepsilon=1$, for which $\pi\varepsilon^2$ is incorrect. The theorem is immediate for $\varepsilon\geq1/2$ since the proportion lies in $[0,1]$. For the remaining radii the stated chord bound is valid and gives the result with the stated approximation error.

**Current (opening of line 243)**

~~~tex
Let $n\coloneqq\lceil2M\rceil$, so that $n^{-n}\leq\varepsilon^2$.
~~~

**Replacement**

~~~tex
If $\varepsilon\geq1/2$, take $b=0$, since the deviation of any proportion from $1/2$ is at most $1/2$. Assume henceforth that $\varepsilon<1/2$, and let $n\coloneqq\lceil2M\rceil$, so that $n^{-n}\leq\varepsilon^2$.
~~~

## 5. The products leave the application order implicit

Pages 4–5, line 187 and (2.3), lines 219–222. A decreasing order for the factors specifies their placement but leaves open which end acts first if juxtaposition is read as map composition. The proof and Figure 5 require chronological, left-to-right application. Appendix A uses ordinary function composition with $\circ$, so the distinction matters. Also, in the expanded (2.3), $D_{n-1}$ and the final $D_1$ already coincide for $n=2$. The intended product has exactly two blocks in that case.

**Current (line 187)**

~~~tex
with the product in decreasing order of $k$, and empty if $n=2$. Figure~\ref{f.formula} shows $\refine(\T^2)$ for $n=4$ and $J=1$.
~~~

**Replacement**

~~~tex
Throughout this proof juxtaposition means chronological concatenation. Thus $UV$ acts by $V\circ U$, and equalities of products refer to the resulting maps. Every product is applied in decreasing order of its index. The product in~\eqref{e.recursion} is empty if $n=2$. Figure~\ref{f.formula} shows $\refine(\T^2)$ for $n=4$ and $J=1$.
~~~

**Current ((2.3), inside the equation environment)**

~~~tex
\begin{split}
&\shift(D_n)\,\turn(D_n)\,\refine(D_n)\,\shift(D_{n-1})\,\turn(D_{n-1})\,\refine(D_{n-1})\\
&\qquad\cdots\shift(D_1)\,\turn(D_1)\,\refine(D_1)\,.
\end{split}
~~~

**Replacement**

~~~tex
\prod_{k=n}^{1}\bigl(\shift(D_k)\,\turn(D_k)\,\refine(D_k)\bigr)\,.
~~~

## 6. The swap definition includes the ends and does not specify its primitive turns

Page 4, lines 174–180, and p. 5, line 215. “On each of them” introduces $\swap(D_i)$ even at $i=1,n$, where Figure 4's $D_{i-1}$ or $D_{i+1}$ is undefined and the prescribed bands need not lie in $D$. The recursion only calls swaps for $2\leq i\leq n-1$. Section 1 and Lemma A.1 define and realize quarter turns, while the swap definition describes half turns. The $10\ell$ charge is correct if each half turn means two primitive quarter turns. In the proof of (2.2), “the shift by $\nf w2$” must mean the global vertical translation for the commutation claim. The shift supported on just one exchanged half does not commute with the swap. The replacement derives the swap geometry from the offsets and states the precise commutation.

**Current (lines 174–180)**

~~~tex
numbered from left to right, and we use the following moves on each of them:
\begin{itemize}
\item $\shift(D_i)$ moves the right half of $D_i$ down by $\nf w2$;
\item $\turn(D_i)$ turns each square of side $\ell$ in $D_i$ with lower edge $y\in\ell\Z$ by a quarter turn, counterclockwise if $y\bmod w<\nf w2$ and clockwise otherwise;
\item $\swap(D_i)$ turns each square of side $\ell$ with lower edge in $\ell\Z$ by a half turn in the columns of width $\ell$ whose left edges lie at $-\nf\ell2$, $\nf\ell2$, $0$, $-\nf\ell2$, $\nf\ell2$ from the left edge of $D_i$, in this order.
\end{itemize}
Figure~\ref{f.refine} shows $\shift(D_i)$ and $\turn(D_i)$, and Figure~\ref{f.swap} shows the effect of $\swap(D_i)$. We then let
~~~

**Replacement**

~~~tex
numbered from left to right. Within a collection of disjoint squares the turns commute and may be listed in increasing order of the height of their lower edges. We use the following sequences, with $w$ the width of the parent column $D$.
\begin{itemize}
\item For $1\leq i\leq n$, $\shift(D_i)$ shifts the right half of $D_i$ down by $\nf w2$.
\item For $1\leq i\leq n$, $\turn(D_i)$ turns each square of side $\ell$ in $D_i$ with lower-edge height $y=j\ell$, $j=0,\dots,1/\ell-1$, by a quarter turn. The turn is counterclockwise if $y\bmod w<\nf w2$ and clockwise otherwise.
\item For $2\leq i\leq n-1$, $\swap(D_i)$ visits the five columns of width $\ell$ with left edges at signed offsets $-\nf\ell2$, $\nf\ell2$, $0$, $-\nf\ell2$, $\nf\ell2$ from the left edge of $D_i$, in that chronological order. Positive offsets are to the right. In each visited column, rotate each square of side $\ell$ with lower-edge height $y=j\ell$, $j=0,\dots,1/\ell-1$, by two successive counterclockwise quarter turns.
\end{itemize}
Figure~\ref{f.refine} shows $\shift(D_i)$ and $\turn(D_i)$ over one period for $n=4$, and Figure~\ref{f.swap} shows the effect of $\swap(D_i)$. We then let
~~~

**Current (line 215)**

~~~tex
By~(b)$_\ell$, $\refine(D_k)$ fixes the right half of $D_{k-1}$, moves the left half of $D_{k+1}$ down by $\nf w2$, and keeps all other points off these two halves. The sequence $\swap(D_k)$ exchanges these two halves by half turns in rows of height $\ell$, which commute with the shift by $\nf w2$, and fixes all other points.
~~~

**Replacement**

~~~tex
In each row, the half turns at offsets $-\ell/2$ and $\ell/2$ act on disjoint squares. Their product exchanges the two neighboring half-columns with the two halves of $D_k$. The central half turn exchanges those latter halves. Applying the two outer half turns again therefore exchanges the right half of $D_{k-1}$ and the left half of $D_{k+1}$, reverses both coordinates within their half-squares, and fixes every other point. In particular, $\swap(D_k)$ is an involution.

By~(b)$_\ell$, $\refine(D_k)$ is the identity on the first of those neighboring halves and translates the second down by $w/2$. The two halves and their complement are invariant under $\refine(D_k)$. Since $w/2=(n/2)\ell$, global downward translation by $w/2$ carries rows to rows without changing the within-row coordinate. It therefore commutes with the rowwise exchange. Conjugation by $\swap(D_k)$ transfers the translation from the second half to the first half, gives the identity on the second half, and leaves $\refine(D_k)$ unchanged on their complement. This is~\eqref{e.exchange}.
~~~

## 7. Figure 5's black frames do not delimit the support of the next moves

Page 5, Figure 5 caption, line 198. The black frame at the end of row 2 locates $D_2$, but the next arrow is $\swap(D_2)$, which fixes $D_2$ and exchanges halves of its neighbors. The last group also includes $\refine(D_1)$, whose shift extends beyond the framed $D_1$. The dashed frames correctly show the two indicated suffixes. The panels and arrow labels agree with (2.1).

**Current**

~~~tex
\caption{The sequence $\refine(\T^2)$ for $n=4$ and $J=1$. Black frames mark the column $D_k$ on which the next moves act, and dashed frames mark the part of the torus that the next $\refine(D_k)$ moves down.}\label{f.formula}
~~~

**Replacement**

~~~tex
\caption{The sequence $\refine(\T^2)$ for $n=4$ and $J=1$. Black frames locate $D_4,D_3,D_2,D_1$ before their displayed quarter turns. Orange dashed frames show the regions shifted down in the displayed calls to $\refine(D_3)$ and $\refine(D_2)$.}\label{f.formula}
~~~

## 8. Section 1 describes a different sweep and omits its explicit shifts

Pages 2–3, lines 118–124. The printed $h_\mathrm{min}$ formula is undefined for $n=1$ and leaves its relation to the later $J$ implicit. The actual shift thresholds are the finest-column midpoints, spaced $h_\mathrm{min}$ apart. Each nonterminal call also uses two explicit shifts, for its two rightmost children. The sweeping shifts alone cost $n$. The explicit shifts cost $2J$ on the whole torus, so the total shift cost is $n+2J$, which need not be of order $n$.

**Current**

~~~tex
The key observation is that shifts at the smallest scale can carry over to replace shifts at all larger scales. To mix down to scale $\varepsilon^2$, choose an aspect ratio $n \in \N$. We mix down to the slightly smaller scale
\begin{equation*}
h_\mathrm{min} \coloneq \exp\left(\floor{\frac{\log \varepsilon^2}{\log n}}\log n\right)\,.
\end{equation*}
We move a vertical line $\{x_1=t\}$ from $t=1$ to $t=0$ in increments of $h_\mathrm{min}$. Each time the line moves left, we shift the column $\{t<x_1<1\}$ down by $\nf{n h_\mathrm{min}}{2}$. A set that stays to the right of the line while the line moves a distance $\ell$ therefore moves down by $\nf{n\ell}2$. This is precisely how far the direct attempt shifts the right half of a column of width $\ell$.

To exploit this, we use turns to move the right half of each $n$-adic column of width $\ell$ to the right of the line, and we return it once the line has moved a distance $\ell$. Figure~\ref{f.shared} shows the resulting multiscale construction, which we describe in detail in Section~\ref{s.stripes}. As in the direct attempt, turns incur constant cost at each step and the shifts cost a total of order $n$, so the total cost is of order
~~~

**Replacement**

~~~tex
The key observation is that shifts at the smallest scale can supply most of the shifts at larger scales. Choose an even integer $n\geq2$ and take $J=\lceil 2\log(1/\varepsilon)/\log n\rceil$ and $h_\mathrm{min}=n^{-J}\leq\varepsilon^2$.
The finest-scale shifts occur in order from right to left. At the midpoint $t$ of each finest column, shift the part of the torus with $t\leq x_1<1$ down by $nh_\mathrm{min}/2$. A set that stays in the shifted region during the $\ell/h_\mathrm{min}$ finest-scale shifts of a column of width $\ell$ thus receives a total downward shift of $n\ell/2$.

In each nonterminal call, the two rightmost subcolumns receive their preparatory shifts explicitly. For each remaining subcolumn, turns temporarily exchange its right half with the left half of the second subcolumn to its right. The intervening refinement of its immediate right neighbor supplies the shift of $n\ell/2$. Figure~\ref{f.shared} illustrates the multiscale construction, which we describe in detail in Section~\ref{s.stripes}. The finest-scale shifts cost $n$ in all, and the explicit shifts and turns cost a bounded amount per level. For small $\varepsilon$ the resulting cost is of order
~~~

## 9. Section 1 uses a stripe period outside the domain of its definition

Page 2, lines 104, 106 and 115–116. $A_{\varepsilon^2}$ is only defined when $1/\varepsilon^2$ is an integer. Repeated direct refinement at fixed $n$ produces period $n^{-J}$ and generally cannot attain $\varepsilon^2$ exactly. The direct budget is $(n+1)J$. Even when the unrounded step count happens to be integral, the stated total at line 115 misses a factor of two.

**Current (line 104)**

~~~tex
be the rows of period $h$, so $A_1=A$. To prove Theorem~\ref{t.main}, it suffices to carry $A$ to $A_{\varepsilon^2}$.
~~~

**Replacement**

~~~tex
be the rows of period $h$, so $A_1=A$. By Appendix~\ref{s.smooth}, to prove Theorem~\ref{t.main} it suffices to carry $A$ to $A_h$ for some $h\leq\varepsilon^2$ with $1/h$ an integer.
~~~

**Current (end of line 106)**

~~~tex
To reach $A_{\varepsilon^2}$, we need $J=2\log(1/\varepsilon)/\log n$ steps, and optimizing over $n$ gives a cost of order $\log(1/\varepsilon)$, which is exactly the rate in Bressan's conjecture.
~~~

**Replacement**

~~~tex
To reach a period at most $\varepsilon^2$, take $J=\lceil 2\log(1/\varepsilon)/\log n\rceil$ steps. Optimizing over even $n$ gives a cost of order $\log(1/\varepsilon)$ as $\varepsilon\to0$, which is the rate in Bressan's conjecture.
~~~

**Current (lines 115–116)**

~~~tex
In the construction above we think of the aspect ratio $n$ as a constant; indeed, the total cost is $(1+n) \log_n (1/\varepsilon)$, which grows as $n$ is taken larger, so to minimize cost we should choose $n$ to be small.
When $n$ is instead taken large, most of the cost corresponds to shift moves. If we could somehow ignore the cost of the shifts, we are left with $\log_n(1/\varepsilon)$ cost, which looks promising if we can choose $n$ to grow with $1/\varepsilon$.
~~~

**Replacement**

~~~tex
The total cost of the direct construction is $(1+n)J$. For small $\varepsilon$, the coefficient of $\log(1/\varepsilon)$ grows for large $n$, so the direct construction favors bounded $n$.
When $n$ is large, most of the cost comes from shifts. Without those shifts the cost would be $J$, which decreases as $n$ grows.
~~~

## 10. Appendix A conflates discrete cost and spatial variation

Page 6, lines 232 and 239. Mollification contracts the integrated spatial variation of the realizing fields. The bound of eight times the discrete move cost is the separate statement in Lemma A.1. The displayed equality for a shift's variation also fails for a shift of the whole torus, allowed by the Section 1 definition. Its velocity is constant then, so the variation is zero. Every shift used in Section 2 has proper support, and the upper bound suffices in both cases.

**Current (first sentence of line 232)**

~~~tex
We deduce Theorem~\ref{t.main} from Proposition~\ref{p.discrete} by the argument sketched in the introduction: each move is the flow of a divergence-free velocity field of bounded variation, and mollifying these fields in space gives a smooth field whose cost is no larger.
~~~

**Replacement**

~~~tex
We deduce Theorem~\ref{t.main} from Proposition~\ref{p.discrete} by realizing each move as the time-one flow of a divergence-free velocity field of bounded variation. Mollification in space does not increase the integrated spatial variation of the concatenated fields.
~~~

**Current (first sentence of line 239)**

~~~tex
For a shift of the column $([\alpha,\beta]\times\R)\bmod\Z^2$ by $s$, take $v(x)\coloneqq(0,\pm s\one_{[\alpha,\beta]}(x_1))$, whose flow is $x+tv(x)$, so that $|Dv|(\T^2)=2s$.
~~~

**Replacement**

~~~tex
For a shift of the column $([\alpha,\beta]\times\R)\bmod\Z^2$ by $s$, take $v(x)$ equal to $(0,\pm s)$ on the column and zero off it. Its flow is $x+tv(x)$ and $|Dv|(\T^2)\leq 2s$, with equality for a column of width strictly between zero and one.
~~~

## What I checked and how

- The base shift is at the midpoint, extends to the right boundary of the coordinate chart, preserves the input pattern on its own column since $nw/2=(n/2)h_\mathrm{min}$, and costs $nw$. At all higher levels the exterior on the left is fixed. Each of the $n$ child calls shifts the exterior on the right by $n\ell/2$, so the displacement is $n^2\ell/2=nw/2$. The other moves have support in the parent column.
- In the preparatory pair for (2.3), shifting the right half down by $w/2$ leaves occupancy on the left in the first $n/2$ squares of each period and on the right in the last $n/2$. Counterclockwise turns take a left half to the bottom, and clockwise turns take a right half to the bottom. This agrees with Figure 1 and yields $A_\ell$. Refinement then preserves the completed pattern in columns to the right because $w/2$ is a multiple of $h_\mathrm{min}$. Figure 4 shows the exchanged halves in their correct positions, and its half-turn and unchanged-middle claims agree with the five sweeps. For Figure 5, I compared all 64 cell colors in each of the nine rendered panels against the corresponding sequence prefix. All 576 matched.
- Each turn sequence costs $\ell$ because it uses $1/\ell$ quarter turns of cost $\ell^2$. Each swap costs $10\ell$, with two quarter turns per square in each of five sweeps. The explicit shifts cost $2w$ per nonterminal call. The extra cost at that call is $2w+n\ell+20(n-2)\ell=(23-40/n)w<23w$. The child budget is at most $n(n+23(m-1))\ell=(n+23(m-1))w$, so the stated bound holds. In fact these prescribed moves cost exactly $n+(23-40/n)J$ for the whole torus. At $n=2$, Step 2 has no indices, both (2.1) and (2.3) act on the two children with no swaps, and the cost is $n+3J$. For Appendix A, $n=\lceil2M\rceil$ gives $n\log n\geq2M\log M$ and $2n\leq6M$. For $\varepsilon<1/2$ the chord estimate and smoothing error give deviation at most $\varepsilon/(2\pi)+\varepsilon^2/\pi\leq\varepsilon$.
- [check.py](check.py) was implemented from Section 2. The inferred conventions were to cut at $x_1=0$, use nonwrapping columns, execute products left to right, omit boundaries by tracking cell centers, and expand each half turn into two counterclockwise quarter turns. The order within each collection of disjoint squares was chosen bottom to top. The primitive prices are those implied by the base shift and Step 1. Distances are charged as prescribed even when the resulting translation wraps or is the identity. No move coordinates or directions were taken from the figures.
- The checker uses a $2n^J$ by $2n^J$ grid. Every primitive move permutes whole cell interiors and sends centers to centers, so the occupancy check is exact on these cells. For every recursive column in each test it checks the bijection, (a)–(c), the comparison pattern in (2.3), and the swap geometry and (2.2) as cell permutations wherever applicable. The checks use integer arithmetic and rational costs. To print the primitive sequence as well, run `python3 -B check.py 4 1 --moves`.

Output of `python3 -B check.py`

~~~text
n= 2 J=0  grid=  2x2    moves=    1  cost=     2 <=   2  PASS
n= 2 J=1  grid=  4x4    moves=    8  cost=     5 <=  25  PASS
n= 2 J=2  grid=  8x8    moves=   30  cost=     8 <=  48  PASS
n= 2 J=5  grid= 64x64   moves= 1458  cost=    17 <= 117  PASS
n= 4 J=1  grid=  8x8    moves=  182  cost=    17 <=  27  PASS
n= 4 J=2  grid= 32x32   moves= 3018  cost=    30 <=  50  PASS
n= 4 J=3  grid=128x128  moves=48154  cost=    43 <=  73  PASS
n= 6 J=1  grid= 12x12   moves=  524  cost=  67/3 <=  29  PASS
n= 6 J=2  grid= 72x72   moves=19142  cost= 116/3 <=  52  PASS
n= 8 J=2  grid=128x128  moves=66642  cost=    44 <=  54  PASS
~~~
