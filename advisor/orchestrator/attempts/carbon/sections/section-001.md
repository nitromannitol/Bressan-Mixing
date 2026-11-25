# Independent Research on Bressan’s Mixing Conjecture

## 1. Problem Statement and Equivalent Reformulations

Let $\mathbb{T}^2 = \mathbb{R}^2 / \mathbb{Z}^2$ be the flat unit torus with Lebesgue measure $|\cdot|$, and let
$$E_0 = \{(x_1, x_2) \in \mathbb{T}^2 : 0 < x_2 < 1/2\}.$$
Let $b : [0, 1] \times \mathbb{T}^2 \to \mathbb{R}^2$ be a smooth time-dependent velocity field generating the flow $X_t : \mathbb{T}^2 \to \mathbb{T}^2$:
$$\partial_t X_t(x) = b(t, X_t(x)), \qquad X_0(x) = x.$$
Fix parameters $0 < \lambda \le 1$, $0 < \kappa < 1/2$, and $0 < \varepsilon < 1/4$. Assume:
1. **Uniform near-incompressibility:** For all $(t, x) \in [0, 1] \times \mathbb{T}^2$,
   $$\lambda \le \det D X_t(x) \le \lambda^{-1}.$$
2. **Scale-$\varepsilon$ geometric mixing at $t=1$:** Setting $E_1 = X_1(E_0)$, every Euclidean disk $B(z, \varepsilon) \subset \mathbb{T}^2$ of radius $\varepsilon$ satisfies
   $$\kappa |B(z, \varepsilon)| \le |B(z, \varepsilon) \cap E_1| \le (1 - \kappa) |B(z, \varepsilon)|.$$

**Goal (Bressan’s Mixing Conjecture).** Prove that there exists $c(\kappa, \lambda) > 0$ such that for all sufficiently small $\varepsilon > 0$,
$$\int_0^1 \int_{\mathbb{T}^2} |D_x b(t, x)| \, dx \, dt \ge c(\kappa, \lambda) \log(1/\varepsilon).$$
Here $|D_x b|$ denotes the Euclidean (Frobenius or operator; all matrix norms on $\mathbb{R}^{2\times 2}$ are equivalent up to universal constants, with $|A|_{\mathrm{op}} \le |A|_{\mathrm{F}} \le \sqrt{2}|A|_{\mathrm{op}}$) norm of the spatial Jacobian matrix $D_x b(t, x)$.

### 1.1 Time-Reversal Symmetry
Define the backward-from-$t=1$ flow $\Psi_s(z) := X_{1-s}(X_1^{-1}(z))$ for $s \in [0, 1]$. Differentiating $X_{1-s}(x)$ at $x = X_1^{-1}(z)$ gives
$$\partial_s \Psi_s(z) = -b(1 - s, \Psi_s(z)), \qquad \Psi_0(z) = z, \qquad \Psi_1(z) = X_1^{-1}(z).$$
Thus $\Psi_s$ is the forward flow of $\tilde{b}(s, z) := -b(1 - s, z)$, which satisfies:
- $\int_0^1 \int_{\mathbb{T}^2} |D_z \tilde{b}(s, z)| \, dz \, ds = \int_0^1 \int_{\mathbb{T}^2} |D_x b(t, x)| \, dx \, dt$,
- $\det D\Psi_s(z) = \frac{\det DX_{1-s}(X_1^{-1}(z))}{\det DX_1(X_1^{-1}(z))} \in [\lambda^2, \lambda^{-2}]$ for all $(s, z) \in [0, 1] \times \mathbb{T}^2$,
- $\Psi_1(E_1) = E_0$ ("unmixing" an $\varepsilon$-mixed set $E_1$ back to the strip $E_0$).

---

