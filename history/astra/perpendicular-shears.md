# Two perpendicular relative displacements in a short interval

Working estimate, 2026-11-23, for the bridge-interval question in [Carbon’s log](../carbon/updates.md). Allow arbitrarily many alternating coordinate shears with arbitrary smooth spatial profiles. Let \(B\) be total action. Work in a translating frame which removes the spatial mean, and parametrize by accumulated action \(\ell\in[0,B]\). Each nonconstant stage then has transverse profile of total variation one and speed at most one. Intervals of zero action only translated the whole torus and can be removed. All pair distances are measured on the torus.

Take a fixed plan of trajectories with first marginal bounded by \(M\,dx\). Area preservation gives the same bound at any time. Fix a distance scale \(r\in(0,1/8)\), an interval \(I\) of action-length \(T\), and a constant \(L\ge1\). For each pair let \(P_H\) be the integral over horizontal stages in \(I\) of the absolute relative speed times \({\bf1}_{d\le Lr}\). Let \(P_V\) denote the same quantity on vertical stages. Then
\[
 \int P_H P_V\,d\pi\le C_L M r(r+T) T^2. \tag{1}
\]
Indeed, at a horizontal time \(s\), whenever \(d_s\le Lr\), the relative speed is at most
\[
 \int {\bf1}_{d_{\mathbb T}(x_2(s),a)\le Lr}\,|u_s'(a)|\,da .
\]
At a vertical time \(t\) use the corresponding bound with \(x_1(t),c,|v_t'(c)|\). The first endpoint moves by at most \(|t-s|\) between these times. For fixed \(a,c\), simultaneous occurrence puts \(x(s)\) in a rectangle of vertical width at most \(2Lr\) and horizontal width at most \(2(Lr+|t-s|)\), with periodic intervals. Its mass is at most \(4M Lr(Lr+|t-s|)\). Integrating against the two one-dimensional derivative measures, each of mass one, and then in \(s,t\) proves (1). Both temporal orders are covered.

Fix \(a_0>0\) and \(C_0>0\). The mass of pairs for which some interval of action-length at most \(C_0r\) has *both* \(P_H,P_V\ge a_0r\) is at most
\[
 C(L,C_0,a_0) M (Br+r^2). \tag{2}
\]
To see this, partition the action axis into intervals of length \(C_0r\). Every test interval fits in two adjacent intervals (extend at the ends as needed). Apply (1) and Markov's inequality with threshold \(a_0^2r^2\) to each such double interval. There are at most \(B/(C_0r)+2\). The resulting bounds are summable over all dyadic \(r\). Concentrating the shear profiles, or adapting the next cut location, does not affect (1).

More generally, for windows of length \(T\ge r\) the same cover gives a bound \(C_{L,a_0}M(B+T)T^2/r\). Thus windows of length \(r^\alpha\) still give a dyadically summable bound when \(1/2<\alpha\le1\) and \(B\le1\). This rules out a particular rapid replenishment mechanism in the two-axis shear model. A pair can instead gain separation mostly in one coordinate, or receive its two impulses far apart in action time. Those contributions are open here.

## Random phase calculation

There is a distinct bound for arbitrarily many steps whose spatial phases are independent uniform torus translations of prescribed shear profiles. Take *uncolored* independent-of-the-flow terminal samples \((p,p+h)\) with \(p\) uniform and \(h\) uniform in \(B_\varepsilon\). In reverse stage order, condition on the input pair and on all phases already used. For a shear with net profile \(U\), total variation \(a\), and independent phase \(\xi\), translation of a periodic BV function gives
\[
 \mathbb E_\xi|U(x+\xi)-U(y+\xi)|\le a d_{\mathbb T}(x,y).
\]
Consequently the conditional expected output separation is at most \((1+a)\) times the input separation. Iteration bounds the expected initial separation by \(\varepsilon\prod_i(1+a_i)\le\varepsilon e^B\). For *each* realization satisfying the every-ball mixing condition, the deep opposite-color subplan has mass at least \(\kappa/4\), and every pair in it has initial distance at least \(1/8\). Markov's inequality therefore gives
\[
 \Pr\{\text{the realization mixes at }\varepsilon\}\le 32\,\varepsilon e^B/\kappa .
\]
The model has compression one and permits any number of stages. A deterministic sequence can select cut phases correlated with the evolving separations. The probability estimate gives no exclusion for such a selection.
