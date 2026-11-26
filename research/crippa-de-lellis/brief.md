# How fast must the Crippa–De Lellis constant degenerate as p decreases to 1?

## Setting

On the torus $\mathbb T^2=(\mathbb R/\mathbb Z)^2$ let $A_1=\{(x,y):0\le y<1/2\}$. For a smooth velocity field $b$ on $[0,1]\times\mathbb T^2$ let $X_t$ be its flow. For $0<\kappa<1/2$, a set $E$ is $\kappa$-mixed at scale $\varepsilon$ if every disk $K$ of radius $\varepsilon$ satisfies $\kappa|K|\le|K\cap E|\le(1-\kappa)|K|$. The flow has compression constant $\kappa'\in(0,1]$ if $\kappa'|\Omega|\le|X_t(\Omega)|\le|\Omega|/\kappa'$ for all measurable $\Omega$ and all $t$. Write $L=\log(1/\varepsilon)$.

Crippa and De Lellis (2008, Theorem 6.2; `refs/crippa-de-lellis.pdf`, Section 6) proved the following. For $p>1$ there is $c(\kappa,\kappa',p)>0$ such that, whenever $X_1(A_1)$ is $\kappa$-mixed at scale $\varepsilon<1/4$,
$$\int_0^1\|D_xb(t,\cdot)\|_{L^p(\mathbb T^2)}\,dt\ \ge\ c(\kappa,\kappa',p)\,L.$$
Let $c^*(\kappa,\kappa',p)$ be the best such constant. Fix $\kappa=1/4$ and $\kappa'=1$ unless you say otherwise.

## What is known

1. **Upper bound $c^*(p)\le C/\log(1/(p-1))$.** The paper `refs/sweeping-parallel-bands.pdf` constructs, for every small $\varepsilon$, smooth area-preserving flows that mix $A_1$ at scale $\varepsilon$ with $\int_0^1\|D_xb\|_{L^1}\,dt\le CL/\log L$. The note `refs/stronger-gradient-norms.md` smooths the same construction so that also $\sup|D_xb|\le\varepsilon^{-K}$ for an absolute $K$. For $p=1+\theta$, Hölder's inequality at each time gives $\|D_xb\|_{L^p}\le\|D_xb\|_{L^1}^{1/p}\|D_xb\|_{L^\infty}^{1-1/p}$. Jensen's inequality in time then gives $\int_0^1\|D_xb\|_{L^p}\,dt\le\varepsilon^{-K\theta}(1+CL/\log L)$. Choosing $L=1/\theta$ gives $c^*(1+\theta)\le C/\log(1/\theta)$. Check this argument first.
2. **Uniform upper bound $c^*(p)\le C$.** For each $p$ (Alberti, Crippa and Mazzucato 2019): there are flows with $\|\nabla u(t)\|_{L^p}$ bounded uniformly in time that mix exponentially fast; compressing time gives cost $O(L)$.
3. **Lower bound $c^*(p)\gtrsim p-1$.** This comes from the Crippa–De Lellis proof. The constant comes from the strong $L^p$ bound for the maximal function, which degenerates like $1/(p-1)$. Restricting the maximal function to scales between $\varepsilon$ and $1$ gives $\int_0^1\|D_xb\|_{L^p}\,dt\gtrsim\max((p-1)L,1)$. Check this too, and make the dependence on $p$ in their argument precise.
4. **At $p=1$.** The cost must tend to infinity as $\varepsilon\to0$ (a compactness argument). The paper gives $O(L/\log L)$. We know no explicit lower bound that grows like a power of $L$.
5. **Limits of the construction.** The construction carries $A_1$ to horizontal stripes of period $h=B^{-J}$ at cost $C(B+J)$, using two kinds of moves:
   - half turns of rectangles with sides $s_1,s_2$, each costing $O(\max(s_1,s_2)^2)$;
   - vertical translations of vertical strips, where a translation by $s$ costs $2|s|$, so a shear costs the total variation of its displacement profile.

   Within this family $\log(1/h)\le J\log B$ and the cost is at least $c(B+J)$, so it cannot beat $L/\log L$. Rectangle half turns alone cost about the logarithm of the least perimeter: see `refs/rectangle-rearrangements-and-mixing.pdf`, whose main theorem gives $D_\delta(F)\asymp\log(1+P(F))$ up to changing the area allowance. For stripes of period $h$ that is $\asymp\log(1/h)$. Shears are what make the gain possible.

## Questions, in order of priority

- **Q1. A discrete model.** Consider finite compositions of the two kinds of moves in item 5, on the torus, carrying $A_1$ to a set within area $\delta$ of a set that is $\kappa$-mixed at scale $\varepsilon$ (or simply to the stripes $A_h$). Prove a lower bound on the total cost of order $L/\log L$, or any bound growing faster than $1$, e.g. $L^\alpha$. Or find a cheaper composition. Bressan's own lemma (`refs/bressan-2003.pdf`, Section 1) is the one-dimensional analogue with block exchanges.
- **Q2. The constant as $p\downarrow1$.** Improve the lower bound $c^*(p)\gtrsim p-1$: ideally to $c/\log(1/(p-1))$, which would be sharp, or to $(p-1)^\alpha$ with $\alpha<1$, or to $1/\log^k(1/(p-1))$. Equivalently, bound $\int_0^1\|D_xb\|_{L^{1+1/L}}\,dt$ below by $cL/\log L$ or by $L^\alpha$.
- **Q3. The other direction.** Find flows whose $L^1$ cost is $o(L/\log L)$, or which give $c^*(p)=o(1/\log(1/(p-1)))$.

## Main goal: is the Crippa–De Lellis dependence on $p$ sharp?

This takes priority over the questions above. Decide whether the dependence on $p$ in the theorem of Crippa and De Lellis is sharp as $p\downarrow1$. Their proof gives $c^*(p)\gtrsim p-1$; item 3 asks you to confirm this. Write $p=1+\theta$. Either of the following settles the question.

- **Show it is sharp:** $c^*(1+\theta)\le C\theta$. For each small $\theta$, construct flows that mix $A_1$ at some scale $\varepsilon$ with $\int_0^1\|D_xb\|_{L^{1+\theta}}\,dt\le C\theta\log(1/\varepsilon)$. Since $\|\cdot\|_{L^1}\le\|\cdot\|_{L^{1+\theta}}$ on the torus and the $L^1$ cost tends to infinity, such scales must satisfy $\log(1/\varepsilon)\gg1/\theta$.
  - At such a scale the $L^1$ cost must be at most $C\theta L$.
  - Also, the $L^{1+\theta}$ norm of the gradient must stay comparable to its $L^1$ norm, so the gradient cannot concentrate on sets of tiny area.
  - The construction in `refs/sweeping-parallel-bands.tex` fails the second requirement. Its shears have jumps that must be sharp below the finest period $h$, and its $L^{1+\theta}$ cost exceeds its $L^1$ cost by a factor of about $e^{c\theta L}$.
  - A construction that keeps the $L^1$ cost near $L/\log L$ while spreading the gradient, or a different mechanism, would be needed.
- **Show it is not sharp:** prove $c^*(1+\theta)\ge\omega(\theta)$ for some $\omega(\theta)\gg\theta$. The best possible would be $\omega(\theta)=c/\log(1/\theta)$, which together with item 1 would determine $c^*$ up to constants. Any improvement of the exponent, such as $\theta^{\alpha}$ with $\alpha<1$, would already show that their dependence on $p$ is not sharp.

The discrete model in Q1 is a tool for either direction. Record partial results in either direction precisely in `research.md`.

## How to work

Develop ideas and proofs independently. Record in `research.md`, as you go, every precise claim, every complete argument and every unresolved step, with the date and time. Give enough detail for an independent reader to check each step. Keep three things clearly apart: proved statements, heuristics, and numerical evidence. Test proposed inequalities on explicit examples, starting with the construction in `refs/sweeping-parallel-bands.tex`, shears, and rotations. If an idea fails, record the counterexample and move on. Continue after intermediate results. A supervisor will read `research.md` and check your arguments.

## The referee

An independent referee checks every section of `research.md` marked [PROVED] and writes its verdicts to `referee.md` in this directory. Read `referee.md` whenever it changes. If it reports a gap or an error in one of your claims, fix the argument or withdraw the claim, and record the correction in `research.md` with the date. Do not edit `referee.md`.
