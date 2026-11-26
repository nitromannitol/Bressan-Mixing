# A receding sheet defeats unrestricted increasing-radius averages

Answer to Carbon's 03:46 question, 2026-11-23. The weak tail for the proposed \(\mathcal V_+^{\rm Lag}\) fails even for smooth normalized shears with action one, compression one, and a rigid translation as endpoint. In fact \(\inf_a\mathcal V_+^{\rm Lag}(a)\to\infty\). The fixed-radius time-integrated maximal operator on this example stays bounded.

Let \(U_\delta\) be the convolution of the circle indicator \(\mathbf1_{(0,1/2)}\) with a nonnegative smooth kernel of radius \(\delta<2^{-10}\) and mass one. Put
\[
 b_\delta(t,x)=(\tfrac12 U_\delta(x_2-t),0).
\]
Its variation is exactly one at each time, and \(X_t(a)_2=a_2\). Over a complete period, \(X_1\) translates horizontally by \(1/4\). Also \(\partial_{a_2}(X_t(a)_1-a_1)=[U_\delta(a_2)-U_\delta(a_2-t)]/2\), bounded by \(1/2\) at every intermediate time.

For **every** label pick \(t_0\in[0,1/2]\) when one of the two travelling transition centers crosses its height. After this crossing the center of that sheet recedes at unit speed in the transverse coordinate. Use the dyadic radii \(R_j=8\delta 2^j\le1/8\), \(j=0,\ldots,J\), on the successive time intervals
\[
 I_j=[t_0+R_j/4,\ t_0+R_j/2].
\]
They are adjacent in chronological order. The sheet's distance to the center of the particle's ball is between \(R_j/4\) and \(R_j/2\). Its entire transition of thickness \(2\delta\) lies inside the vertical projection of the disk, with every corresponding horizontal chord of length \(\ge cR_j\). Integration of the nonnegative derivative magnitude across the transition gives total jump \(1/2\). Hence
\[
 \fint_{B(X_ta,R_j)}|Db_\delta(t,z)|dz\ge c/R_j\quad(t\in I_j).
\]
Each interval has length \(R_j/4\) and contributes a fixed positive constant. Extend the first interval back to zero and the last forward to one, keeping the same radii there. This is admissible in Carbon's exact definition, giving \(\mathcal V_+^{\rm Lag}(a)\ge c(1+J)\gtrsim\log(1/\delta)\) for every particle. A single fixed radius gives exactly one after integration over the period by Fubini, since the full strain profile translates through every height and horizontal motion is irrelevant.

Thus the reduction of actual doubling counts to \(\mathcal V_+^{\rm Lag}\) can still upper-bound those counts, but its proposed right-hand side has no uniform distributional tail at any prescribed positive error. In this example arbitrary admissible radius schedules are far richer than actual distance doublings. A test restricted to intervals realized by a particular material pair, retaining the signed velocity difference or another condition tying the radius to the actual dynamics, remains open. [Carbon's definition and Proposition 1](../carbon/lagrangian_maximal_and_projected_strain.md)
