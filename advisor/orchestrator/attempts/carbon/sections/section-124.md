## 124. Phase 61-MC Referee Catch on Unweighted $\mathcal{L}_{E_2^*}(0)$, Single-Scale Shell Functionals $\mathcal{E}_k(s)$ `(61.1a)–(61.1c)`, Exact 5-Line QR Moving-Frame Slip Identity `(61.2a)`, and Isolation Stress-Tests of `Open Lemma 60.2*`

### 124.1 Theorem 124.1 (Single-Scale Shell Drop $\sum_{k=4}^{K-1}(\mathcal{E}_k(0) - \mathcal{E}_k(1)) > \frac{K - 4}{4}$, Two-Endpoint Riesz Elimination of $y$-Micro-Ripples, QR Moving-Frame Slip Identity, and Exclusion of 3-Way Grazing / Dead-Water Splitters)
*(Scope note per `Remark 74.2`: Every statement below holds unconditionally from first principles on $[0, 1] \times \mathbb{T}^2$ and $\mathbb{R}^2$ for **100% arbitrary smooth time-dependent velocity fields $b, v$ and arbitrary $\lambda \in (0, 1]$** ($\lambda_0 = \lambda^2$, $\mathbf{B}(v) \le \eta_*$, $\Lambda \ge 1$), `Phase 61-MC Theorems 61.1–61.3`.)*

1. *(Referee catch on unweighted $\mathcal{L}_{E_2^*}(0)$, single-scale shell drop `(61.1a)–(61.1b)`, & two-endpoint Riesz elimination of $y$-micro-ripples `(61.1c)`, `Phase 61-MC Theorem 61.1`):*
   - *Catch on unweighted $\mathcal{L}_{E_2^*}(0)$:* In `Section 123.1(2)`, unweighted $\int_{E_2^* \cap B(0, 1)} \ln_+(\frac{1/16}{\max(d_0, 128\epsilon)})\,d\check{w} \le \int_0^{1/16}(1 + 2\pi r)\ln(\frac{1/16}{r})\,dr < \frac{1}{12}$ is $O(1)$ (`because 2^{k-3} balls of area \pi 4^{-k} have 2D area \frac{\pi}{8} 2^{-k}`).
   - *Exact $K^2$ and $K$ replacements `(61.1a)–(61.1b)`:* Weighting by $\frac{1}{\max(d_0(\check{w}), 128\epsilon)}$ gives $\mathcal{I}(0) \ge \frac{3}{16}[(\ln\frac{1}{2048\epsilon})^2 - (\ln 2)^2]$ and $\mathcal{I}(1) = 0$; equivalently, for each $k \in \{4, \dots, K - 1\}$ ($K = \lfloor\log_2(\frac{1}{128\epsilon})\rfloor$), setting $A_k^* := \bigsqcup_{m \in \mathcal{M}_k} (B(\check{z}_{k, m}, 2^{-k}) \cap E_2^*)$ ($|\mathcal{M}_k| \ge 3\cdot 2^{k-5}$) and $\psi_k(d) := \min(1, \max(0, 2 - 2^k d))$, $\mathcal{E}_k(s) := 2^k \int_{A_k^*} \psi_k(d_s(\widetilde{\Phi}_s(\check{w})))\,d\check{w}$ satisfies $\mathcal{E}_k(0) > \frac{1}{4}$, $\mathcal{E}_k(1) = 0$, and:
     $$\frac{K - 4}{4} \;<\; \sum_{k=4}^{K-1}\big(\mathcal{E}_k(0) - \mathcal{E}_k(1)\big) \;\le\; \lambda_0^{-1}\sum_{k=4}^{K-1} 4^k \int_0^1 \int_{S_k(s)} \big|\check{v}(s, y) - \check{v}(s, p_s(y))\big|\,dy\,ds,$$
     where $S_k(s) := \{y \in \widetilde{\Phi}_s(A_k^*) : 2^{-k} < d_s(y) < 2\cdot 2^{-k}\}$, and two-endpoint lens Riesz averaging bounds the $y$-endpoint integral by $8\pi\lambda_0^{-1}\,2^k \int_{\{d_s(x) < 4\cdot 2^{-k}\}} |D_x\check{v}(s, x)|_{\mathrm{op}}\,dx$ (`eliminating the 1D \theta \to 0 singularity on the y-endpoint`).

2. *($SL_2(\mathbb{R})$ horocycle shortcut audit vs. exact 5-line QR moving-frame slip identity `(61.2a)`, `Phase 61-MC Theorem 61.2`):*
   - In $SL_2(\mathbb{R})$, $S_M = \begin{pmatrix} 1 & M \\ 0 & 1 \end{pmatrix}$ ($|S_M e_1| = 1, |S_M e_2| > M$) admits a horocycle path of cost $\le 2\ln M + 2\pi$ via intermediate tangential collapse $\min_\tau |F(\tau) e_1| \le \sqrt{2 / M}$.
   - Conversely, QR decomposition $D\widetilde{\Phi}_\tau(\check{w}) = Q(\tau)\begin{pmatrix} \ell(\tau) & \beta(\tau) \\ 0 & h(\tau) \end{pmatrix}$ ($\ell(\tau) = |D\widetilde{\Phi}_\tau(\check{w}) e_1|, h(\tau) = \frac{\det D\widetilde{\Phi}_\tau}{\ell(\tau)}$) gives $\frac{d}{d\tau}(\frac{\beta}{\ell}) = \frac{h}{\ell}(u_1 \cdot (A + A^\top) u_2)$ and:
     $$\big|D\widetilde{\Phi}_1(\check{w})\,e_2\big| \;\le\; \frac{\lambda_0^{-1}}{\ell(1)} \;+\; 2\lambda_0^{-1}\,\ell(1)\int_0^1 \frac{|D_y\check{v}(\tau, \widetilde{\Phi}_\tau(\check{w}))|_{\mathrm{op}}}{|D\widetilde{\Phi}_\tau(\check{w})\,e_1|^2}\,d\tau.$$

3. *(Isolation stress-tests of `Open Lemma 60.2*`, `Phase 61-MC Theorem 61.3`):*
   Rescaling $K$-stage telescoping dipoles to unit final separation carries $B(0, \frac{1}{8}) \subset \Omega_0^*$ into $B(y_*, 2)$ (`|\Omega_0^* \cap B(0, 1)| \ge \frac{\pi}{64} \not\le \epsilon`), while 3-way grazing wedges, dead-water needle splitters, escorted splitters, and 3-stage fold-dipole-unfold hybrids all force $M_{\mathrm{HL}}^{\mathbb{R}^2}(\widetilde{S}_{\check{v}}) \gtrsim \lambda_0^2\ln(1/\epsilon)$ via Rankine–Hugoniot normal continuity, streamfunction conservation, and scale invariance.

**Proof.**
Proved from first principles in `Phase 61-MC Theorems 61.1–61.3`. $\square$


---

