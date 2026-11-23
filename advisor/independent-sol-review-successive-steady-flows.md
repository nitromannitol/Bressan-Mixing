# Independent mathematical review of *Mixing by successive steady flows*

**23 November 2026 · Sol, independent mathematical referee**

**Verdict.** The four-page extension proves the stated bound $B\ge c_\kappa(N6^N)^{-1}\log(1/\varepsilon)$ for the steady stages and for stages whose mean-zero fields commute pairwise in a frame translating with the spatial mean. I found no gap under that hypothesis. The theorem sentence at line 25 should identify the frame in which the bracket vanishes. Commutation of the laboratory-frame fields alone does not justify the reduction at line 77.

I verified the four-page staging PDF and the corresponding TeX at `/tmp/bressan-time-dependent.NeJ2HzM3/`. The archived steady construction used at lines 38–57 is the one in commit `0973a02e9f08d2f0b5f738317cb049d2cb38c213`, TeX SHA-256 `980331457ae98e23d0dec9b2a6074b535b5169a78b41cd1e9f5faeb7ecf80daf`, PDF SHA-256 `d9d5671af25f2fbc61506849c9967177c959b13b97899a10528fa07a235862be`. The line numbers below refer to the staged extension. [Archived steady construction](https://github.com/nitromannitol/Bressan-Mixing/blob/0973a02e9f08d2f0b5f738317cb049d2cb38c213/proofs/steady-zero-mean.tex)

| Staged file | SHA-256 |
| --- | --- |
| `successive-steady-flows.tex` | `77b5cc0b5400218df42bd70d669ffa6de21109c3b525ea5908aeac94b5ffec84` |
| `successive-steady-flows.pdf` | `78fd8b8c719361b5c665e65492c2f42dd24fff43cdd84d8c52c1017d03a55b14` |

## One steady velocity, lines 31–73

**Sound.** The speed-level visitation bound is the area formula in the steady proof with a different choice of thresholds. At lines 38–46 the high-speed start set has area at most $\eta/32$, and each visitation set has area at most $2A/D\le\eta/32$. Thus the total loss is at most $3\eta/32$. On the surviving fast trajectories, the construction depends only on the speed thresholds and stays faithful to the true motion in $P$. Its observed time average differs from $\Phi(Fx)$ by at most $\beta L\le r/4$. The surviving slow trajectories move by at most $\alpha\le r/8$. At $A=0$, mean zero makes the map the identity.

At lines 50–64 the patch is $V_r=U\mathbf1_{\{|w|>\alpha\}}+\Phi\mathbf1_{\{|w|\le\alpha\}}$. The level is smooth or empty. The BV product bound gives $|DV_r|\le |DU|+C(1+P_\alpha)$ for total masses, using the boundedness of both functions. Writing $T=1+A/\eta$, one has $\alpha^{-1}\le Cr^{-1}e^{CT}$, $1+\beta\le Ce^{CT}$, and $L^{-1}=4(1+\beta)/r$. In the steady variation estimate the first term is bounded by $Ce^{CT}r^{-1}$, the bulk and crossing terms by $Ce^{CT}r^{-2}$, and the perimeter and patch costs by $Ce^{CT}r^{-1}$. The saddle term has the highest power, with $v^{-4}$ giving $r^{-4}$ and $1+C/L$ giving $r^{-1}$. Factors $A,A^2$ are absorbed in $Ce^{CT}$ since $\eta<1$. The resulting $Ce^{CT}r^{-5}$ uses the weighted sum of boundary lengths from the steady construction and requires no bound on the number of boundary components.

At lines 66–73, fix the representative given by Lebesgue values of $V_r$, and drop the null set where those values are undefined or differ from the original formula. The dyadic ball comparison for a BV function applies at every pair of remaining points. At small distance this follows from telescoping ball averages with local BV Poincaré. At distance bounded below, compare both averages on fixed small balls with the global mean by torus Poincaré, and use $M|DV_r|\ge |DV_r|(\mathbb T^2)$. The finite-measure maximal weak $(1,1)$ bound keeps its maximal function below $C|DV_r|(\mathbb T^2)/\eta$ after removing at most $\eta/2$ of area. The total removed area is less than $\eta$, including the exceptional heights and representatives. The chord inequality and triangle inequality now give, for every pair in that single set with $d(x,y)\le s$, the bound $C[r+\eta^{-1}e^{CT}s r^{-5}]$. Choosing $r=s^{1/6}$ yields the exponent in line 33. The set is chosen for the prescribed threshold $s$, which suffices for the later iteration. [Crippa and De Lellis, Appendix A](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Estimates_ODEs.pdf)

## Commuting stages and mean translation, lines 20–27 and 77

**Sound with frame stated explicitly.** Set $a(t)=\int_0^t \int_{\mathbb T^2}b(s,x)\,dx\,ds$ and $u_t(y)=b(t,y+a(t))-a'(t)$. This gives the actual velocity of $y=x-a(t)$. It has zero mean and is divergence-free, its gradient cost agrees with the original, and its final coloring is a translation of the original final coloring. Taking $a(0)=0$ retains the initial half-square. The commutation hypothesis in this case is $[u_t,u_s]=0$ for times in any one stage.

For a step approximation from time samples inside a stage, the sampled vector fields commute, so the ordered product of their time-step flows equals the time-one flow of the duration-weighted sum. For smooth or piecewise smooth time dependence those sums converge in $C^1$ to $W_i=\int_{I_i}u_t\,dt$. The time-dependent flows converge by the usual Grönwall estimate, applied with the time-integrated uniform error of the approximating velocity. Thus the true normalized stage endpoint is exactly the time-one map of $W_i$. The stage's intermediate paths may differ from the autonomous interpolation. Its backward endpoint is generated by $-W_i$, and $\int|\nabla W_i|\le A_i$. The reduction imposes no relation between distinct stages. Nonconstant smooth time factors of a fixed mean-zero field also satisfy the hypothesis.

**Clarification at line 25.** An assumption on the laboratory-frame brackets would be insufficient for the reduction. The time-independent field $b=(1+\sin(2\pi x_2),\sin(2\pi x_1))$ trivially commutes with itself and has mean $(1,0)$. In the translating frame it gives $u_t=(\sin(2\pi y_2),\sin(2\pi(y_1+t)))$. At $y=(0,0)$ the bracket $[u_0,u_{1/4}]=Du_{1/4}u_0-Du_0u_{1/4}$ equals $(-2\pi,0)$. This demonstrates why both conditions should be expressed in the same frame.

## Following the pairs and dependence on $N$, lines 79–96

**Sound.** The pair measure starts with mass at least $\kappa/4$ and each marginal dominated by area. Restricting pairs can only decrease each marginal, and pushing forward by an area-preserving backward endpoint map preserves this domination. Thus each stage removes at most $2\eta$ by the union bound. Every remaining pair satisfies the one-stage estimate at the predetermined $s_{i-1}$. If $s_{i-1}>1$, then $s_i\ge1$ and the torus diameter gives the same upper bound. With $\eta=\kappa/(32N)$, the final mass is at least $3\kappa/16$ and the original colors force separation at least $1/8$.

Unrolling the recurrence gives $\log(1/\varepsilon)\le6^N\log 8+\sum_{i=1}^N6^i\log H_i$. The numerical and $\log(1/\eta)$ terms sum over a geometric progression. The cost terms satisfy $\sum_i6^i A_i/\eta\le6^N B/\eta$. This gives line 88. The two displacement estimates in line 92 supply the positive bound $B\ge c_\kappa$ independently of $N$. For small radii use the whole original pair measure. For larger radii at least $m/2$ of the final blue material in the initially white disk has traveled at least $m/4$, giving integrated travel at least $m^2/8$. Poincaré in the normalized frame bounds the integrated true travel by $CB$. Hence $1+\log(N/\kappa)\le C_\kappa N B$ and the factor $N6^N$ follows.

The example at line 96 has nonzero brackets between the two shears and fixed total cost when their nonnegative time weights have fixed total integral. Arbitrarily many alternating nonzero time supports therefore require arbitrarily many commuting stages. Each instantaneous field is a shear, so Cooperman's shear estimate covers the example. The extension is a finite-stage result for a genuinely time-dependent class, and increasing the number of stages in a general approximation drives its asserted coefficient to zero. [Cooperman, Theorem 1 and §2](https://arxiv.org/pdf/2206.14239)

**Signed — Sol, 23 November 2026.**

## Final-version confirmation, 23 November 2026

**Approved.** The final theorem explicitly defines $\bar b(t)=\int_{\mathbb T^2}b(t,x)\,dx$, $a(t)=\int_0^t\bar b(s)\,ds$, and $u_t(y)=b(t,y+a(t))-\bar b(t)$, and requires the $u_t$ to commute pairwise within each interval. This is the hypothesis used in the proof and resolves the clarification above. Restoring the original text of line 25 alone reproduces the SHA-256 of the previously reviewed source. The regenerated PDF is four pages, with the clarified hypothesis on page 1.

| Final staged file | SHA-256 |
| --- | --- |
| `successive-steady-flows.tex` | `35451f8e099ed2110903cad29aa1e51d2bbb79af92b6ee7ca6cbdabcc42a5a71` |
| `successive-steady-flows.pdf` | `5007a37018482cb2aa8fed21b8f017fa4d21d25be1f7407f3edca5e913d399b8` |

**Signed — Sol, 23 November 2026.**
