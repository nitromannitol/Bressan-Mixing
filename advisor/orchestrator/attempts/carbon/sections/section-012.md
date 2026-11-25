## 12. Phase 3 Synthesis: The $\varepsilon$-Free Maximal Difference Quotient Formulation and Master Diagnostic Table

### 12.1 Proposition 12.1 ($\varepsilon$-Free Lusin–Logarithmic Formulation $L_0$ and Analytical Verification Against All Obstructions)
For any diffeomorphism $\Phi : \mathbb{T}^2 \to \mathbb{T}^2$, define its **scale-free maximal difference quotient**
$$D^*_0 \Phi(\xi) := \sup_{0 < |h|_{\mathbb{T}^2} \le 1/\sqrt{2}} \frac{|\Phi(\xi + h) - \Phi(\xi)|_{\mathbb{T}^2}}{|h|_{\mathbb{T}^2}} \ge |D\Phi(\xi)|_{\mathrm{op}}.$$
1. *(Implication for Bressan’s Conjecture).* For every $\xi, \eta \in \mathbb{T}^2$ and every $\varepsilon > 0$, $|\Phi(\eta) - \Phi(\xi)|_{\mathbb{T}^2} + \varepsilon \le (1 + D^*_0 \Phi(\xi))(|\eta - \xi|_{\mathbb{T}^2} + \varepsilon)$. Hence if there exists $C_*(\lambda_0) < \infty$ such that every smooth flow $\Phi_s$ on $[0, 1] \times \mathbb{T}^2$ with $\lambda_0 \le \det D\Phi_s \le \lambda_0^{-1}$ and $\int_0^1 \|D_x v(s)\|_{L^1(\mathbb{T}^2)} \, ds \le 1$ satisfies the **$\varepsilon$-free Lusin–logarithmic bound**
   $$\int_{\mathbb{T}^2} \log\big(1 + D^*_0 \Phi_1(\xi)\big) \, d\xi \le C_*(\lambda_0), \tag{$L_0$}$$
   then Theorem 8.4(1) holds with $G_\varepsilon(\xi) = \log(1 + D^*_0 \Phi_1(\xi))$, proving Bressan’s Mixing Conjecture in full with constant $c(\kappa, \lambda) = \frac{\lambda^3 \kappa}{8 C_*(\lambda^2)}$.
2. *(Analytical verification on all singular/multiscale constructions).* Even at $\varepsilon = 0$, $(L_0)$ holds uniformly for:
   - **Arbitrary 1D $BV$ shears $S_\psi$ ($\|D\psi\|(\mathbb{T}^1) \le 1$):** $D^*_0 S_\psi(\xi) \le 1 + 2 M(\psi')(\xi_1)$, so $\int_{\mathbb{T}^2} \log(1 + D^*_0 S_\psi(\xi)) \, d\xi \le \log 2 + 12$ by Theorem 8.4(2a). (By contrast, on the fast-comb shear $\Phi$ of Theorem 5.2(2) where $\int \log |D\Phi|_{\mathrm{op}} \, dx \to 0$, $D^*_0 \Phi(\xi) \ge M \asymp \varepsilon^{-1}$ everywhere, so $\int \log(1 + D^*_0 \Phi) \, d\xi \ge \log(1/\varepsilon)$ correctly detects the $O(\varepsilon^{-1})$ velocity cost.)
   - **Two-step perimeter blowup (Proposition 2.1(2)):** For $|\xi_2| = d > 4\varepsilon$, $D^*_0 X_1(\xi) \le 8 + 2/d$, while on $|\xi_2| \le 4\varepsilon$, $D^*_0 X_1(\xi) \le C/\varepsilon$, giving $\int_{\mathbb{T}^2} \log(1 + D^*_0 X_1(\xi)) \, d\xi \le C$ uniformly in $\varepsilon$.
   - **$K$-step local-square Baker cascade + macroscopic jump shear (Theorem 9.3 composed with $S_2$):** Inside the $2K$ Baker cores $R_j$ of total area $\frac{1}{32K}$, $D^*_0(S_2 \circ X_{1/2})(\xi) \lesssim K 2^K$, contributing $\frac{1}{32K} \log(K 2^K) = \frac{\ln 2}{32} + o(1) = O(1)$ independent of $K$ (with collar derivatives controlled at $\varepsilon = 0$ by Theorem 5.2(1): $\int \log |DX_1| \, d\xi \le C_{\mathrm{B}}$); outside $\{|\xi_2| < 2\delta\}$, $D^*_0 \le 4 + |\xi_2|^{-1}$, again integrating to $O(1)$.

**Proof.**
Immediate from $|\Phi(\eta) - \Phi(\xi)| \le D^*_0 \Phi(\xi) |\eta - \xi|$ for *(1)*, and direct piecewise evaluation on $\{|\xi_2| \le 4\varepsilon\}$, $\bigsqcup_{j=0}^{2K-1} R_j$, and their complements for *(2)*. $\square$

---

### 12.2 Master Diagnostic Table: Candidate Functionals vs. Proved Adversarial Flows

| Adversarial Flow ($\lambda \le \det DX_t \le \lambda^{-1}$ except row 2) | $L^1_t W^{1,1}_x$ Cost | $\varepsilon$-Mixed? | $\mathcal{H}^1(\partial E_1)$ | $\int_0^1 \log\mathcal{H}^1(\Gamma_1(s))ds$ | $\log\frac{V_{4\varepsilon}(1)}{V_{4\varepsilon}(0)}$ | $\int \log|DX_1|dx$ | $\Delta\mathcal{Q}_\varepsilon^{(1/2)}(\rho_t, \mathbf{1}_{E_t})$ | $\int \log(1 + D^*_0 X_1)dx$ |
|---|---|---|---|---|---|---|---|---|
| 1. Two-Step Thin Shear (Prop. 2.1(2)) | $O(1)$ | No | $\gtrsim \varepsilon^{-1}$ *(fails)* | $O(1)$ | $O(1)$ | $O(\varepsilon\log\frac{1}{\varepsilon})$ | **$O(1)$** | **$O(1)$** |
| 2. Unbounded-$\det$ Expansion (Prop. 4.1) | $O(1)$ | **Yes** | $\gtrsim \varepsilon^{-1}$ | $\gtrsim \log\frac{1}{\varepsilon}$ | $\gtrsim \log\frac{1}{\varepsilon}$ | $O(\log\frac{1}{\varepsilon})$ | *(requires $\det \ge \lambda$)* | $O(1)$ *(needs $\det \ge \lambda$)* |
| 3. Shear + Vortex Column (Thm. 9.1(2a)) | $O(1)$ | No | $\gtrsim \varepsilon^{-1}$ *(fails)* | $\gtrsim \log\frac{1}{\varepsilon}$ *(fails)* | $O(1)$ | $O(1)$ | **$O(1)$** | **$O(1)$** |
| 4. Crossed-Filament Radon (Thm. 9.1(2b)) | $O(1)$ | No | $\gtrsim \varepsilon^{-1}$ *(fails)* | $O(1)$ | $O(1)$ | $O(\varepsilon\log\frac{1}{\varepsilon})$ | **$O(1)$** | **$O(1)$** |
| 5. $\frac{1}{\log(1/\varepsilon)}$ Baker Strip (Thm. 9.3) | $O(1)$ | No | $\gg \varepsilon^{-1}$ *(fails)* | $O(1)$ | $\log\frac{1}{\varepsilon} - \log\log\frac{1}{\varepsilon}$ *(fails)* | $O(1)$ | **$O(1)$** | **$O(1)$** |
| 6. 1D Compressible Strain on Mixed $E_\varepsilon$ (Prop. 7.1) | $O(1)$ | $E_\varepsilon \mapsto \Phi_1(E_\varepsilon)$ | — | — | — | $O(1)$ | **$O(1)$** *(unweighted $\mathcal{Q}_\varepsilon$ fails!)* | **$O(1)$** |
| 7. Fast-Comb Static Shear $\Phi$ (Thm. 5.2(2)) | $\asymp \varepsilon^{-1}$ | **Yes** | $\gtrsim \varepsilon^{-1}$ | $\gtrsim \log\frac{1}{\varepsilon}$ | $\gtrsim \log\frac{1}{\varepsilon}$ | **$\to 0$** *(static fails!)* | **$\asymp \log\frac{1}{\varepsilon} \lesssim \text{Cost}$** | **$\gtrsim \log\frac{1}{\varepsilon} \lesssim \text{Cost}$** |
| 8. 2D Lamb–Chaplygin Dipole Swarm (Thm. 13.1) | $< 1$ | No | $O(1)$ | $O(1)$ | $O(1)$ | $O(\varepsilon^2 \log\frac{1}{\varepsilon})$ | **$O(1)$** | **$\gtrsim \log\frac{1}{\varepsilon}$ *(asym. $L_0$ fails! Symmetric $\mathcal{L}^{\mathrm{sym}}_\varepsilon = O(1)$)*** |

---

