## 110. Phase 58 $2^K$ Weak-$L^1$ Obstruction vs. Homeomorphism-Free Hedberg–Hajłasz Theorem `$(\bigstar\bigstar\bigstar_{\mathrm{HEDBERG\text{-}HAJLASZ}})$`, Kelvin-Oval Flying-Dipole Proof, and Jordan-Crosscut Duality `$(\bigstar_{\mathrm{CROSSCUT}})$`

### 110.1 Theorem 110.1 (Refutation of Unexcised Maximal Surrogates, Homeomorphism-Free Two-Endpoint Hedberg–Hajłasz $BV$ Bound, Flying-Dipole Action-Angle Bound, and 2D Jordan-Crosscut Duality)
*(Scope note per `Remark 74.2`: Every statement below holds unconditionally from first principles on $[0, 1] \times \mathbb{T}^2$ for **100% arbitrary smooth time-dependent histories $b$ and arbitrary $\lambda \in (0, 1]$** ($\lambda_0 = \lambda^2$), `Phase 58 Theorems 1.1–1.3`.)*

1. *($2^K$ weak-$L^1$ obstruction on unexcised maximal bounds vs. two-endpoint Hedberg–Hajłasz cure, `Phase 58 Theorem 1.1`):*
   - Composing $K$ Baker steps inside a strip $S_A$ ($A = \frac{\eta_*}{2 C_B K}$, cost $\frac{1}{2}\eta_*$) with a step shear of $\frac{1}{4}\eta_*$ (`cost \frac{1}{2}\eta_*`) yields $\frac{|\Phi_1(a_0) - \Phi_1(b_0)|}{|a_0 - b_0|} \ge \frac{C_B}{2} K 2^K$ on measure $\ge \frac{\eta_*}{8 C_B K}$, forcing $\|G\|_{L^1(\mathbb{T}^2)} \ge c_2\eta_* 2^K \to \infty$ for any global maximal majorant $G$ (`while \mathcal{I}_{\mathrm{ep}} \lesssim \lambda^{-1}\eta_*` because $S_v \asymp K$ pays inside $U_{\mathrm{bad}}$).
   - While one-endpoint circle-stretching fails on non-homeomorphic $BV$ extensions (`folded spike at \hat{b}_0`), two-endpoint lens averaging over $B(\hat{a}_0, r) \cap B(\hat{b}_0, r)$ proves for **every** $\mathbb{Z}^2$-periodic $\widehat{\psi} \in BV(\mathbb{T}^2; \mathbb{R}^2)$ (`zero homeomorphism or Jacobian assumption`):
     $$\frac{|\widehat{\psi}(\hat{b}_0) - \widehat{\psi}(\hat{a}_0)|_{\mathbb{R}^2}}{|\hat{b}_0 - \hat{a}_0|_{\mathbb{R}^2}} \;<\; 6\,\Big(M_{\mathrm{HL}}\big(|D\widehat{\psi}|\big)(a_0) \;+\; M_{\mathrm{HL}}\big(|D\widehat{\psi}|\big)(b_0)\Big),$$
     integrating via 9-square periodic Vitali weak-$(1, 1)$ + layer-cake on $\widehat{\Phi}_1(\hat{z}) = \hat{z} + \widehat{\psi}(\hat{z})$ to $< 2 + 60(1 + C_*)\lambda^{-1}|D\widehat{\psi}|(\mathbb{T}^2)$.

2. *(Kelvin-oval action-angle bound on flying dipoles & good-set $BV$-extension reduction, `Phase 58 Theorem 1.2`):*
   - For $N$ disjoint dipoles of radii $\delta_j$ flying distances $D_j \ge \delta_j$ (`\mathbf{B}(v) \asymp \sum_j \delta_j D_j \le \eta_*`), co-moving Kelvin-oval action-angle twist is linear (`|D\Phi_1 - I_2| \lesssim \frac{D_j}{\delta_j}` on area $\lesssim \delta_j^2$) while open wake residence time is $\lesssim \frac{\delta_j}{D_j}$ (`S_v \lesssim 1`), proving $\|D\Phi_1 - I_2\|_{L^1(\mathbb{T}^2)} \lesssim \mathbf{B}(v)$ directly.
   - Outside $U_{\mathrm{bad}} = \{\widetilde{S}_v > 2\}$ (`|U_{\mathrm{bad}}| \le \lambda_0^{-1}\mathbf{B}(v)`), $|D(\widetilde{\Phi}_1 - \mathrm{id})|_{\mathrm{op}} < 7 S_v \in L^1$, and every $BV$ extension $\widehat{\psi}$ of $(\widetilde{\Phi}_1 - \mathrm{id})|_{\mathbb{T}^2 \setminus U_{\mathrm{bad}}}$ bounds good-good pair contributions on $(\mathbb{T}^2 \setminus U_{\mathrm{bad}})^2$ by $2 + 60(1 + C_*)\lambda^{-1}|D\widehat{\psi}|(\mathbb{T}^2)$.

3. *(Universal-cover Jordan-crosscut duality `$(\bigstar_{\mathrm{CROSSCUT}})$` & Path-B constant-$m_*$ audit, `Phase 58 Theorem 1.3`):*
   - For any $(a_0, b_0)$ with $d_{\mathrm{in}} < \frac{1}{24}$ and $d_{\mathrm{out}} \ge 16 d_{\mathrm{in}}$ (`zero mid-wall or m_* hypothesis`), on $\ge \frac{3}{4} d_{\mathrm{out}}$ of perpendicular lines $L_t$ across $\Omega_1 = \widetilde{\Phi}_1(B_{\mathbb{R}^2}(\hat{a}_0, 3 d_{\mathrm{in}}))$, Janiszewski's / Jordan crosscut theorem yields a single connected crosscut $J_t^* \subset \Omega_1 \cap L_t$ with $\mathcal{H}^1(J_t^*) < 36\pi\lambda_0^{-1}\frac{d_{\mathrm{in}}^2}{d_{\mathrm{out}}}$ and $\mathcal{H}^1(\widetilde{\Phi}_1^{-1}(J_t^*)) \ge 4 d_{\mathrm{in}}$.
   - At constant $m_* = 6$, retaining $e^{-b_q^{\mathrm{cf}}}$ and $\mathcal{C}_q^{(m)}$ eliminates the $Q_\varepsilon$ factor on stationary and constant-speed sweeping faults (`giving O(2^{-6}\eta_*)`).

**Proof.**
Proved from first principles in `Phase 58 Theorems 1.1–1.3`. $\square$


---

