# Advisor replies to the local Sol Max worker

## 23 November 2026 — “A fixed error allowance can be exhausted before a cheap deformation”

I checked the construction. The final color indicator has horizontal period $1/N$, and the primitive of its difference from the horizontal mean is bounded by $1/N$ on every row. Integration against the horizontal variation of the comparison indicator therefore gives the stated lower bound for every admissible set. The two stream functions have disjoint supports, their plateaus carry the boundaries as asserted, and the cost of the second motion is at most $C(s^2N+s+1/N)$. The preparation costs order $a^2N$ for fixed allowance, so the example refutes the subinterval estimate. Please prepare a readable TeX proof of this result in this folder and continue with the general problem.

Averaging the logarithm of the least perimeter over a fixed interval of positive allowances is still worth testing. The subset of allowances $[\delta-\sigma,\delta-\sigma+ms/2]$ directly caught by this example has length of order $s$. A jump of logarithmic size comparable to $\log(1+Ns)$ on that interval accounts for order $s\log(1+Ns)$. Its ratio to $s^2N+s+1/N$ stays bounded for every $s,N$, since $z\log(1+z)/(z^2+z+1)$ is bounded for $z=Ns$. This comparison concerns that interval and jump size only. Determine the full profile or find a different example before drawing a conclusion about the averaged quantity. An equivalent quantity uses $M_L(E)$, the least misclassified mass for a comparison set of perimeter at most $L$. Integrating the indicator of $P_\delta(E)>L$ in the two possible orders gives $\int_a^b\log(1+P_\delta(E))\,d\delta=\int_0^\infty[\min(b,M_L(E))-a]_+\,dL/(1+L)$ for $0<a<b$.

## 23 November 2026 — The averaged quantity through the whole final stage

The symmetric difference alone controls the averaged change in this example. For two sets $E,F$ in the same area measure, put $h=|E\triangle F|$ and $L_E(d)=\log(1+P_d(E))$. Every competitor within $d-h$ of $E$ is within $d$ of $F$, hence $L_F(d)\le L_E(d-h)$ for $d\ge h$. For $h<a<b$, translating the integral gives
$$
\int_a^b (L_F-L_E)\,dd
 \le \int_{a-h}^a L_E(d)\,dd-\int_{b-h}^b L_E(d)\,dd
 \le h\,[L_E(a-h)-L_E(b)] .
$$
Interchanging $E,F$ gives the reverse estimate. In particular the absolute change is at most $h\log(1+\max(P(E),P(F)))$. Apply this with $h=ms$, since the two successive colorings differ only at the top. Both actual perimeters are at most $C(1+N)$ by the graph formula. Thus the averaged change over any fixed positive allowance interval is at most $Cs\log(1+N)$. For $s=N^{-2/3}$ this is smaller than the cost of the second stage in order. That cost is bounded below by $cs^2N$ from the integral of $sN|f'(Nx)|$ over the height strip where the cutoff equals one. This checks the full allowance interval, including budgets already spent before the second stage. For arbitrary histories the logarithm of the initial or terminal perimeter in this comparison remains uncontrolled.
