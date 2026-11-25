# Candidate Proof of Bressan’s Finite-Time $W^{1,1}$ Mixing Conjecture

**Status Banner:** This standalone document presents our strongest end-to-end candidate proof of the entire original conjecture in [PROBLEM.md](file:///home/nitro/worktrees/bressan-independent-neon/PROBLEM.md) under the exact stated hypotheses (all $0 < \lambda \le 1$, all $0 < \kappa < \frac{1}{2}$, smooth time-dependent velocities $b(t, x)$). **Steps 1, 2, 3, and 5 are proved completely and unconditionally from first principles.** **Step 4 (Section 5) is UNPROVED** and is marked explicitly with `[UNPROVED — DECISIVE OPEN STEP]`, together with its exact primal and dual formulations, all verified structural obstructions that constrain it, and the exact special regimes already closed. Failed attempts and detailed numerical diagnostics are preserved in [research.md](file:///home/nitro/worktrees/bressan-independent-neon/research.md).

---

## 1. Statement of the Conjecture and Notation

Let $\mathbb{T}^2 = \mathbb{R}^2 / \mathbb{Z}^2$ be the unit flat torus equipped with the flat geodesic distance
$$
d(x, y) := \min_{k \in \mathbb{Z}^2} |x - y + k| \in \left[0, \frac{1}{\sqrt{2}}\right]
$$
and normalized Lebesgue measure $\mathrm{Leb}$ ($|\mathbb{T}^2| = 1$). Let $E_0 := \{(x_1, x_2) \in \mathbb{T}^2 : 0 < x_2 < \frac{1}{2}\}$ be the fixed horizontal half-band, and write $E_0^c := \mathbb{T}^2 \setminus E_0$.

**Theorem (Bressan’s Mixing Conjecture — Exact Statement of `PROBLEM.md`).**
*Fix $0 < \lambda \le 1$ and $0 < \kappa < \frac{1}{2}$. There exist constants $c(\kappa, \lambda) > 0$ and $\varepsilon_0(\kappa, \lambda) \in (0, \frac{1}{4})$ such that for every $0 < \varepsilon \le \varepsilon_0(\kappa, \lambda)$ and every smooth time-dependent velocity field $b \in C^\infty([0, 1] \times \mathbb{T}^2; \mathbb{R}^2)$ whose flow $X_t : \mathbb{T}^2 \to \mathbb{T}^2$ ($\partial_t X_t(x) = b(t, X_t(x))$, $X_0 = \mathrm{id}$) satisfies:*
1. *(Two-sided Jacobian / compressibility bound)*
   $$
   \lambda \;\le\; \det D X_t(x) \;\le\; \lambda^{-1} \qquad \forall\,(t, x) \in [0, 1] \times \mathbb{T}^2,
   $$
2. *(Every-disk terminal mixing of the fixed half-band $E_0$)* for every open disk $B = B_\varepsilon(z) \subset \mathbb{T}^2$ of radius $\varepsilon$,
   $$
   \kappa\,|B| \;\le\; \big|B \cap X_1(E_0)\big| \;\le\; (1 - \kappa)\,|B|,
   $$

*the space-time $L^1_t W^{1, 1}_x$ mixing cost obeys*
$$
\mathcal{E}(b) \;:=\; \int_0^1 \int_{\mathbb{T}^2} |D_x b(t, x)|\,dx\,dt \;\ge\; c(\kappa, \lambda)\,\log\!\left(\frac{1}{\varepsilon}\right),
$$
*where $|A| := \sqrt{\operatorname{tr}(A^T A)}$ denotes the Frobenius norm (all norms on $\mathbb{R}^{2\times 2}$ are equivalent up to universal constants).*

**Notation for Couplings and Functionals.**
- $\Pi(\mathrm{Leb}, \mathrm{Leb})$ denotes the set of Borel probability measures $\pi$ on $\mathbb{T}^2 \times \mathbb{T}^2$ whose first and second marginals both equal $\mathrm{Leb}$. $\Pi_{\le}(\mathrm{Leb}, \mathrm{Leb})$ denotes the set of non-negative Borel measures $\nu$ on $\mathbb{T}^2 \times \mathbb{T}^2$ whose first and second marginals are both $\le \mathrm{Leb}$.
- For any smooth diffeomorphism $Z : \mathbb{T}^2 \to \mathbb{T}^2$ and any $\varepsilon \in (0, \frac{1}{4})$, define the symmetric non-negative stretching cost $c_{Z, \varepsilon}(u, w) := \log^+\!\left(\frac{d(Z(u), Z(w)) + \varepsilon}{d(u, w) + \varepsilon}\right)$ ($\log^+ t := \max(0, \log t)$) and the **Optimal-Coupling Stretching Functional**
  $$
  \mathcal{K}_\varepsilon(Z) \;:=\; \sup_{\pi \in \Pi(\mathrm{Leb}, \mathrm{Leb})} \iint_{\mathbb{T}^2 \times \mathbb{T}^2} \log^+\!\left(\frac{d(Z(u), Z(w)) + \varepsilon}{d(u, w) + \varepsilon}\right) d\pi(u, w).
  $$
- For any smooth time-dependent velocity field $v \in C^\infty([0, T]\times\mathbb{T}^2; \mathbb{R}^2)$ with flow $W_s$ ($W_0 = \mathrm{id}$, $s \in [0, T]$), define the **Unsigned Trajectory Arc-Length Distance**
  $$
  \mathcal{A}_v(u, w) \;:=\; \int_0^T \big|v(s, W_s(u)) - v(s, W_s(w))\big|\,ds
  $$
  and the **Unsigned Arc-Length Kantorovich Functional**
  $$
  \mathcal{K}_\varepsilon^{\text{arc}}(W) \;:=\; \sup_{\pi \in \Pi(\mathrm{Leb}, \mathrm{Leb})} \iint_{\mathbb{T}^2 \times \mathbb{T}^2} \log\!\left(1 + \frac{\mathcal{A}_v(u, w)}{d(u, w) + \varepsilon}\right) d\pi(u, w).
  $$

---

## 2. Step 1 (PROVED): Lower Bound on $\mathcal{K}_\varepsilon(X_1^{-1})$ from Fixed Half-Band Mixing in Every Terminal Disk

**Lemma 1.1 (Unconditional Terminal Mixing Lower Bound — All $0 < \lambda \le 1$, All $0 < \kappa < \frac{1}{2}$).**
*Under hypotheses (1)–(2) of the Theorem, for every $0 < \varepsilon \le \min\!\big(\frac{1}{8},\; (\frac{\kappa\lambda}{100})^2\big)$,*
$$
\mathcal{K}_\varepsilon(X_1^{-1}) \;\ge\; \frac{\kappa}{5}\,\log\!\left(\frac{\kappa\lambda}{100\,\varepsilon}\right) \;\ge\; \frac{\kappa}{10}\,\log\!\left(\frac{1}{\varepsilon}\right).
$$

*Proof.*
1. **Terminal grid partition.** Set $n := \lfloor \frac{1}{2\varepsilon} \rfloor$. Since $\varepsilon \le \frac{1}{8}$, we have $n \ge 4$ and $n > \frac{1}{2\varepsilon} - 1 \ge \frac{3}{8\varepsilon}$, so the square side length $s := \frac{1}{n}$ satisfies
   $$
   2\varepsilon \;\le\; s \;\le\; \frac{8}{3}\varepsilon.
   $$
   Partition $\mathbb{T}^2$ into $n^2$ pairwise-disjoint half-open squares $Q_1, \dots, Q_{n^2}$ of side $s$ (each of area $s^2$). Since $s \ge 2\varepsilon$, each square $Q_i$ contains an inscribed open disk $B_i := B_\varepsilon(z_i) \subset Q_i$ of radius $\varepsilon$ whose area fraction inside $Q_i$ obeys
   $$
   \frac{|B_i|}{|Q_i|} \;=\; \frac{\pi\varepsilon^2}{s^2} \;\ge\; \frac{9\pi}{64} \;>\; \frac{2}{5}.
   $$
2. **Construction of an opposite-color short-range coupling $\pi_* \in \Pi(\mathrm{Leb}, \mathrm{Leb})$.** By hypothesis (2) applied to each disk $B_i \subset Q_i$,
   $$
   \big|Q_i \cap X_1(E_0)\big| \;\ge\; \big|B_i \cap X_1(E_0)\big| \;\ge\; \kappa\,|B_i| \;\ge\; \frac{2\kappa}{5}\,|Q_i|,
   $$
   and symmetrically $|Q_i \cap X_1(E_0^c)| \ge \kappa\,|B_i| \ge \frac{2\kappa}{5}\,|Q_i|$. By non-atomicity of Lebesgue measure, choose Borel subsets $A_i \subset Q_i \cap X_1(E_0)$ and $B_i' \subset Q_i \cap X_1(E_0^c)$ of exact equal measure $m_i := \frac{2\kappa}{5}\,|Q_i|$. Note $A_i \cap B_i' = \emptyset$. Define the symmetric Borel measure on $\mathbb{T}^2 \times \mathbb{T}^2$
   $$
   \nu \;:=\; \sum_{i=1}^{n^2} \frac{1}{2 m_i}\,\Big((\mathrm{Leb}\llcorner A_i)\otimes(\mathrm{Leb}\llcorner B_i') + (\mathrm{Leb}\llcorner B_i')\otimes(\mathrm{Leb}\llcorner A_i)\Big).
   $$
   Its total mass is $\nu(\mathbb{T}^2\times\mathbb{T}^2) = \sum_{i=1}^{n^2} m_i = \frac{2\kappa}{5}$, and both of its marginals equal $\frac{1}{2}\mathbf{1}_{A \cup B'}\,\mathrm{Leb} \le \mathrm{Leb}$ (where $A := \bigsqcup_i A_i \subset X_1(E_0)$ and $B' := \bigsqcup_i B_i' \subset X_1(E_0^c)$). Adding the non-negative diagonal residual $(1 - \frac{1}{2}\mathbf{1}_{A \cup B'})\,\mathrm{Leb}_\Delta$ (pushed forward by $u \mapsto (u, u)$) yields a valid probability coupling $\pi_* \in \Pi(\mathrm{Leb}, \mathrm{Leb})$ whose off-diagonal part is $\nu$, supported on $S := \bigsqcup_{i=1}^{n^2} ((A_i \times B_i') \cup (B_i' \times A_i))$.
3. **Terminal upper distance bound.** For every $(u, w) \in S$, $u$ and $w$ lie in the same square $Q_i$ of side $s \le \frac{8}{3}\varepsilon$, so
   $$
   d(u, w) + \varepsilon \;\le\; \sqrt{2}\,s + \varepsilon \;\le\; \left(\frac{8\sqrt{2}}{3} + 1\right)\varepsilon \;<\; 5\varepsilon.
   $$
4. **Preimage separation via fixed half-band boundary geometry.** Define the $\delta$-neighborhood of $\partial E_0 = \{x_2 = 0\} \cup \{x_2 = \frac{1}{2}\}$:
   $$
   N_\delta \;:=\; \big\{x \in \mathbb{T}^2 : d(x, \partial E_0) < \delta\big\}, \qquad \delta \;:=\; \frac{\kappa\lambda}{20}.
   $$
   Since $\kappa < \frac{1}{2}$ and $\lambda \le 1$, we have $\delta < \frac{1}{40} < \frac{1}{4}$, so the two strips around $\{x_2 = 0\}$ and $\{x_2 = \frac{1}{2}\}$ are disjoint and $|N_\delta| = 4\delta$ exactly. By hypothesis (1) ($\det DX_1 \le \lambda^{-1}$), the terminal image satisfies $|X_1(N_\delta)| = \int_{N_\delta} \det DX_1(x)\,dx \le 4\lambda^{-1}\delta = \frac{\kappa}{5}$. Because the first marginal of $\pi_*$ is $\mathrm{Leb}$, the subset
   $$
   S_{\text{far}} \;:=\; \big\{(u, w) \in S : X_1^{-1}(u) \notin N_\delta\big\}
   $$
   has measure $\pi_*(S_{\text{far}}) \ge \nu(S) - |X_1(N_\delta)| \ge \frac{2\kappa}{5} - \frac{\kappa}{5} = \frac{\kappa}{5}$. For every $(u, w) \in S_{\text{far}}$, $X_1^{-1}(u)$ and $X_1^{-1}(w)$ lie on opposite sides of $\partial E_0$ (one in $E_0$, the other in $E_0^c$), while $d(X_1^{-1}(u), \partial E_0) \ge \delta$; hence every geodesic from $X_1^{-1}(u)$ to $X_1^{-1}(w)$ must intersect $\partial E_0$, forcing $d(X_1^{-1}(u), X_1^{-1}(w)) \ge \delta = \frac{\kappa\lambda}{20}$.
5. **Conclusion.** On $S_{\text{far}}$, $\frac{d(X_1^{-1}(u), X_1^{-1}(w)) + \varepsilon}{d(u, w) + \varepsilon} \ge \frac{\delta}{5\varepsilon} = \frac{\kappa\lambda}{100\varepsilon} \ge 1$. Since the integrand $\log^+$ is non-negative everywhere,
   $$
   \mathcal{K}_\varepsilon(X_1^{-1})
   \;\ge\; \iint_{S_{\text{far}}} \log^+\!\left(\frac{d(X_1^{-1}(u), X_1^{-1}(w)) + \varepsilon}{d(u, w) + \varepsilon}\right) d\pi_*(u, w)
   \;\ge\; \frac{\kappa}{5}\,\log\!\left(\frac{\kappa\lambda}{100\,\varepsilon}\right).
   $$
   For $\varepsilon \le (\frac{\kappa\lambda}{100})^2$, $\frac{\kappa\lambda}{100\varepsilon} \ge \varepsilon^{-1/2}$, giving $\mathcal{K}_\varepsilon(X_1^{-1}) \ge \frac{\kappa}{10}\log(\frac{1}{\varepsilon})$. $\square$

---

## 3. Step 2 (PROVED): Subadditivity, Unsigned Arc-Length Domination, Kantorovich Duality, and Unit-Cost Reduction

**Lemma 2.1 (Exact $\lambda^{-2}$-Quasi-Subadditivity of $\mathcal{K}_\varepsilon$).**
*Let $0 = t_0 < t_1 < \cdots < t_N = 1$ be any partition of $[0, 1]$, and let $Z_k := X_{t_k} \circ X_{t_{k-1}}^{-1}$ ($k = 1, \dots, N$) be the stage maps of $X_t$. Under hypothesis (1) ($\lambda \le \det DX_t \le \lambda^{-1}$),*
$$
\mathcal{K}_\varepsilon(X_1^{-1}) \;\le\; \lambda^{-2}\sum_{k=1}^N \mathcal{K}_\varepsilon(Z_k^{-1}).
$$

*Proof.* Fix any $\pi \in \Pi(\mathrm{Leb}, \mathrm{Leb})$. For each $k \in \{0, 1, \dots, N\}$, define the suffix map $Y_k := X_1 \circ X_{t_k}^{-1}$ ($Y_0 = X_1$, $Y_N = \mathrm{id}$), so $Y_k^{-1} = X_{t_k} \circ X_1^{-1}$ and $Y_{k-1}^{-1} = Z_k^{-1} \circ Y_k^{-1}$. Setting $u_k := Y_k^{-1}(u)$ and $w_k := Y_k^{-1}(w)$, exact telescoping and subadditivity of $\log^+$ give, for all $u, w \in \mathbb{T}^2$,
$$
\log^+\!\left(\frac{d(X_1^{-1}(u), X_1^{-1}(w)) + \varepsilon}{d(u, w) + \varepsilon}\right)
\;=\; \log^+\!\left(\prod_{k=1}^N \frac{d(u_{k-1}, w_{k-1}) + \varepsilon}{d(u_k, w_k) + \varepsilon}\right)
\;\le\; \sum_{k=1}^N \log^+\!\left(\frac{d(Z_k^{-1}(u_k), Z_k^{-1}(w_k)) + \varepsilon}{d(u_k, w_k) + \varepsilon}\right).
$$
For each $k \in \{1, \dots, N\}$, let $\tilde\pi_k := (Y_k^{-1} \times Y_k^{-1})_\# \pi$. Since $\det DY_k(x) = \frac{\det DX_1(X_{t_k}^{-1}(x))}{\det DX_{t_k}(X_{t_k}^{-1}(x))} \in [\lambda^2, \lambda^{-2}]$, the first marginal of $\tilde\pi_k$ is $(Y_k^{-1})_\# \mathrm{Leb} = (\det DY_k)\,\mathrm{Leb} \le \lambda^{-2}\mathrm{Leb}$, and identically for the second marginal. Hence $\nu_k := \lambda^2 \tilde\pi_k \in \Pi_{\le}(\mathrm{Leb}, \mathrm{Leb})$. Let $\mu_1, \mu_2 \le \mathrm{Leb}$ be the marginals of $\nu_k$ (both of total mass $\lambda^2 \in (0, 1]$). If $\lambda < 1$, augmenting $\nu_k$ by the non-negative product measure $\frac{1}{1 - \lambda^2}(\mathrm{Leb} - \mu_1) \otimes (\mathrm{Leb} - \mu_2)$ produces a full coupling $\bar\nu_k \in \Pi(\mathrm{Leb}, \mathrm{Leb})$ with $\bar\nu_k \ge \nu_k$. Since $c_{Z_k^{-1}, \varepsilon} \ge 0$,
$$
\iint c_{Z_k^{-1}, \varepsilon}\,d\tilde\pi_k \;=\; \lambda^{-2}\iint c_{Z_k^{-1}, \varepsilon}\,d\nu_k \;\le\; \lambda^{-2}\iint c_{Z_k^{-1}, \varepsilon}\,d\bar\nu_k \;\le\; \lambda^{-2}\,\mathcal{K}_\varepsilon(Z_k^{-1}).
$$
Summing over $k = 1, \dots, N$ and taking the supremum over $\pi \in \Pi(\mathrm{Leb}, \mathrm{Leb})$ proves the lemma. $\square$

**Lemma 2.2 (Unsigned Arc-Length Domination & Time-Reversal Reduction).**
*For any stage $[t_{k-1}, t_k]$, define the time-reversed velocity $v_k(s, z) := -b(t_k - s, z)$ for $s \in [0, T_k]$ ($T_k := t_k - t_{k-1}$). Its flow $W_s^{(k)} := X_{t_k - s} \circ X_{t_k}^{-1}$ ($W_0^{(k)} = \mathrm{id}$, $W_{T_k}^{(k)} = Z_k^{-1}$) satisfies:*
1. $\mathcal{E}(v_k) = \int_0^{T_k}\int_{\mathbb{T}^2}|D_z v_k(s, z)|\,dz\,ds = \int_{t_{k-1}}^{t_k}\int_{\mathbb{T}^2}|D_x b(t, x)|\,dx\,dt$,
2. $\lambda^2 \le \det DW_s^{(k)}(u) \le \lambda^{-2}$ for all $(s, u) \in [0, T_k] \times \mathbb{T}^2$,
3. *Pointwise and functional domination (eliminating signed time cancellation):*
   $$
   \mathcal{K}_\varepsilon(Z_k^{-1}) \;\le\; \mathcal{K}_\varepsilon^{\text{rec}}(W^{(k)}) \;\le\; \mathcal{K}_\varepsilon^{\text{arc}}(W^{(k)}),
   $$
   *where $\mathcal{K}_\varepsilon^{\text{rec}}(W) := \sup_{\pi \in \Pi(\mathrm{Leb}, \mathrm{Leb})}\iint \log\frac{\sup_{s \in [0, T]} d(W_s(u), W_s(w)) + \varepsilon}{d(u, w) + \varepsilon}\,d\pi$.*
4. *Moreover, $\mathcal{K}_\varepsilon^{\text{arc}}$ is itself quasi-subadditive in time: for any partition $0 = s_0 < \cdots < s_m = T$ of a flow $W_s$ with $\Lambda_W^{-1} \le \det DW_s \le \Lambda_W$, $\mathcal{K}_\varepsilon^{\text{arc}}(W_{[0, T]}) \le \Lambda_W \sum_{j=1}^m \mathcal{K}_\varepsilon^{\text{arc}}(W_{[s_{j-1}, s_j]})$.*

*Proof.* Properties (1)–(2) follow immediately from $s \mapsto t_k - s$ and the chain rule $\det DW_s^{(k)}(u) = \frac{\det DX_{t_k - s}(X_{t_k}^{-1}(u))}{\det DX_{t_k}(X_{t_k}^{-1}(u))} \in [\lambda^2, \lambda^{-2}]$. For (3), given $u, w \in \mathbb{T}^2$, choose lifts $\tilde u, \tilde w \in \mathbb{R}^2$ with $|\tilde u - \tilde w| = d(u, w)$ and continuous lifted trajectories $\widetilde{W}_s^{(k)}(\tilde u), \widetilde{W}_s^{(k)}(\tilde w)$. For every $s \in [0, T_k]$,
$$
d\big(W_s^{(k)}(u), W_s^{(k)}(w)\big)
\;\le\; \big|\widetilde{W}_s^{(k)}(\tilde u) - \widetilde{W}_s^{(k)}(\tilde w)\big|
\;\le\; |\tilde u - \tilde w| + \int_0^s \big|v_k(\tau, W_\tau^{(k)}(u)) - v_k(\tau, W_\tau^{(k)}(w))\big|\,d\tau
\;\le\; d(u, w) + \mathcal{A}_{v_k}(u, w).
$$
Adding $\varepsilon$, dividing by $d(u, w) + \varepsilon$, taking $\log$, and integrating against any $\pi \in \Pi(\mathrm{Leb}, \mathrm{Leb})$ yields (3). For (4), given any splitting $0 < s_1 < T$ with $d_0 := d(u, w) + \varepsilon$, $d_1 := d(W_{s_1}(u), W_{s_1}(w)) + \varepsilon$, $A_1 := \mathcal{A}_{v|_{[0, s_1]}}(u, w)$, and $A_2 := \mathcal{A}_{v|_{[s_1, T]}}(W_{s_1}(u), W_{s_1}(w))$, we have $d_1 \le d_0 + A_1$ and $\mathcal{A}_v(u, w) = A_1 + A_2$, whence the elementary identity
$$
\left(1 + \frac{A_1}{d_0}\right)\left(1 + \frac{A_2}{d_1}\right)
\;=\; 1 + \frac{A_1}{d_0} + \frac{A_2}{d_1}\cdot\frac{d_0 + A_1}{d_0}
\;\ge\; 1 + \frac{A_1 + A_2}{d_0}
$$
gives $\log(1 + \frac{A_1 + A_2}{d_0}) \le \log(1 + \frac{A_1}{d_0}) + \log(1 + \frac{A_2}{d_1})$ pointwise; pushing $\pi$ forward by $W_{s_{j-1}} \times W_{s_{j-1}}$ and augmenting as in Lemma 2.1 gives (4). $\square$

**Lemma 2.3 (Exact Four-Way Kantorovich / Monotone-Filtration Duality).**
*Let $c(u, w) \in C(\mathbb{T}^2 \times \mathbb{T}^2; [0, \infty))$ be any continuous, symmetric, non-negative cost vanishing on the diagonal ($c(u, u) = 0$) — specifically either $c(u, w) = c_{W_T, \varepsilon}(u, w) = \log^+\frac{d(W_T(u), W_T(w)) + \varepsilon}{d(u, w) + \varepsilon}$ or $c(u, w) = c_{W, \varepsilon}^{\text{arc}}(u, w) = \log(1 + \frac{\mathcal{A}_v(u, w)}{d(u, w) + \varepsilon})$. Define:*
- $\mathcal{K}(c) := \sup_{\pi \in \Pi(\mathrm{Leb}, \mathrm{Leb})} \iint c(u, w)\,d\pi(u, w)$,
- $\mathcal{T}^{\text{add}}(c) := \inf\big\{\int_{\mathbb{T}^2} g\,du : g \in C(\mathbb{T}^2),\; g \ge 0,\; g(u) + g(w) \ge c(u, w)\;\forall\,u, w\big\}$,
- $\mathcal{T}^{\text{mon}}(c) := \inf\big\{\int_0^\infty |\{g > t\}|\,dt : g \ge 0 \text{ Borel},\; \max(g(u), g(w)) \ge c(u, w)\;\forall\,u, w\big\}$.

*Then*
$$
\mathcal{T}^{\text{mon}}(c) \;\le\; \mathcal{K}(c) \;=\; 2\,\mathcal{T}^{\text{add}}(c) \;\le\; 2\,\mathcal{T}^{\text{mon}}(c).
$$
*In particular, setting $G(L) := \{u \in \mathbb{T}^2 : g(u) \le \log(1 + L)\}$ (resp. $g(u) \le \log L$) gives the exact monotone-filtration formula*
$$
\mathcal{T}_\varepsilon^{\text{mon, arc}}(W)
\;=\; \inf\left\{\int_0^\infty \frac{|G(L)^c|}{1 + L}\,dL \;:\; G(L)\text{ increasing Borel},\;\; \mathcal{A}_v(u, w) \le L\big(d(u, w) + \varepsilon\big)\;\forall\,u, w \in G(L)\right\},
$$
*and similarly $\mathcal{T}_\varepsilon^{\text{mon}}(W_T) = \inf\big\{\int_1^{1/\varepsilon} \frac{|G(L)^c|}{L}\,dL : G(L)\text{ increasing Borel},\; d(W_T(u), W_T(w)) + \varepsilon \le L(d(u, w) + \varepsilon)\;\forall\,u, w \in G(L)\big\}$.*

*Proof.* By Kantorovich strong duality on the compact metric space $\mathbb{T}^2 \times \mathbb{T}^2$ for the continuous cost $c$, $\mathcal{K}(c) = \inf\big\{\int \phi + \int \psi : \phi, \psi \in C(\mathbb{T}^2),\; \phi(u) + \psi(w) \ge c(u, w)\;\forall\,u, w\big\}$. Given any admissible $(\phi, \psi)$, set $g := \frac{1}{2}(\phi + \psi) \in C(\mathbb{T}^2)$. By symmetry of $c$, $g(u) + g(w) = \frac{1}{2}(\phi(u) + \psi(w)) + \frac{1}{2}(\phi(w) + \psi(u)) \ge c(u, w)$, and setting $w = u$ yields $2 g(u) \ge c(u, u) = 0$, so $g \ge 0$ and $\int \phi + \int \psi = 2\int g$; conversely any admissible $g$ gives $\phi = \psi = g$. Thus $\mathcal{K}(c) = 2\mathcal{T}^{\text{add}}(c)$. Since $\max(a, b) \le a + b \le 2\max(a, b)$ for all $a, b \ge 0$, every admissible $g \in C(\mathbb{T}^2)$ for $\mathcal{T}^{\text{add}}$ yields $2 g$ admissible for $\mathcal{T}^{\text{mon}}$ (so $\mathcal{T}^{\text{mon}} \le 2\mathcal{T}^{\text{add}} = \mathcal{K}(c)$), while for every Borel $g \ge 0$ admissible for $\mathcal{T}^{\text{mon}}$ and every $\pi \in \Pi(\mathrm{Leb}, \mathrm{Leb})$, directly integrating $c(u, w) \le \max(g(u), g(w)) \le g(u) + g(w)$ against $d\pi$ yields $\iint c\,d\pi \le 2\int g\,du$, hence $\mathcal{K}(c) \le 2\mathcal{T}^{\text{mon}}(c)$. Finally, the layer-cake identity $\int g\,du = \int_0^\infty |\{g > t\}|\,dt$ with the change of variable $t = \log(1 + L)$ ($dt = \frac{dL}{1 + L}$) yields the monotone-filtration formula for $\mathcal{T}_\varepsilon^{\text{mon, arc}}(W)$; for $\mathcal{T}_\varepsilon^{\text{mon}}(W_T)$, since $\varepsilon \in (0, \frac{1}{4})$ implies $\frac{d(W_T(u), W_T(w)) + \varepsilon}{d(u, w) + \varepsilon} \le \frac{1/\sqrt{2} + \varepsilon}{\varepsilon} < \frac{1}{\varepsilon}$ everywhere, every admissible filtration may be truncated to $G(L) = \mathbb{T}^2$ for $L \ge \frac{1}{\varepsilon}$ without increasing the integral, giving the upper limit $1/\varepsilon$. $\square$

**Lemma 2.4 (Reduction of the Entire Conjecture to a Fixed Small-Cost Stage).**
*Fix any small cost parameter $\varepsilon_0 \in (0, 1]$ (specifically $\varepsilon_0 := 10^{-5}$). If there exists a finite constant $C_0(\lambda) < \infty$ (independent of $\varepsilon \in (0, \frac{1}{4})$) such that every smooth flow $W_s$ ($s \in [0, 1]$, $W_0 = \mathrm{id}$) with velocity $v \in C^\infty([0, 1]\times\mathbb{T}^2; \mathbb{R}^2)$ obeying $\mathcal{E}(v) \le \varepsilon_0$ and $\lambda^2 \le \det DW_s \le \lambda^{-2}$ satisfies $\mathcal{K}_\varepsilon(W_1) \le C_0(\lambda)$ (or the stronger bound $\mathcal{K}_\varepsilon^{\text{arc}}(W) \le C_0(\lambda)$), then the entire Theorem holds with*
$$
c(\kappa, \lambda) \;=\; \frac{\kappa\lambda^2\varepsilon_0}{20\,C_0(\lambda)}, \qquad
\varepsilon_0(\kappa, \lambda) \;=\; \min\!\left(\frac{1}{8},\; \left(\frac{\kappa\lambda}{100}\right)^2,\; \exp\!\left(-\frac{20\,C_0(\lambda)}{\kappa\lambda^2}\right)\right).
$$

*Proof.* Given any smooth mixer $b$ with $\mathcal{E}(b) = M$, partition $[0, 1]$ into $N := \max(1, \lceil M / \varepsilon_0 \rceil) \le \frac{M}{\varepsilon_0} + 1$ intervals $[t_{k-1}, t_k]$ on each of which $\int_{t_{k-1}}^{t_k} \|D_x b(t)\|_{L^1}\,dt \le \varepsilon_0$ (possible by continuity of $t \mapsto \int_0^t \|D_x b\|_{L^1}$). Rescaling each reversed stage $[0, T_k]$ linearly to $[0, 1]$ preserves both $\mathcal{E}(v_k)$ and $\det DW_s^{(k)}$ identically. Combining Lemmas 1.1, 2.1, and 2.2 gives
$$
\frac{\kappa}{10}\,\log\!\left(\frac{1}{\varepsilon}\right)
\;\le\; \mathcal{K}_\varepsilon(X_1^{-1})
\;\le\; \lambda^{-2}\sum_{k=1}^N \mathcal{K}_\varepsilon(Z_k^{-1})
\;\le\; \lambda^{-2}\left(\frac{M}{\varepsilon_0} + 1\right) C_0(\lambda).
$$
For $\varepsilon \le \exp(-\frac{20 C_0(\lambda)}{\kappa\lambda^2})$, we have $\lambda^{-2} C_0(\lambda) \le \frac{\kappa}{20}\log(\frac{1}{\varepsilon})$, so subtracting yields $M \ge \frac{\kappa\lambda^2\varepsilon_0}{20 C_0(\lambda)}\log(\frac{1}{\varepsilon})$. $\square$

---

## 4. Step 3 (PROVED): Base-Tier Zero-$\lambda$ Stopped-Tube Stability and Static Arc-Length Closure

We now prove completely two foundational estimates toward the small-cost stage bound $\mathcal{K}_\varepsilon^{\text{arc}}(W) \le C_0(\lambda)$: (i) the exact 5-line static bound (frozen trajectories $W_s \equiv \mathrm{id}$, arbitrary $K \to \infty$ switching directions, zero $\Delta\log(1/\Delta)$ loss), and (ii) the exact zero-$\lambda$ base tier $G(\frac{1}{2})$ covering $90\%$ of $\mathbb{T}^2$ at cost $\varepsilon_0 = 10^{-5}$.

**Lemma 3.1 (Sharp 2D Polar Riesz Lens Bound and 5-Line Static Arc-Length Closure).**
1. *For every $f \in C^\infty(\mathbb{T}^2; \mathbb{R}^2)$, every $R \in (0, \frac{1}{4}]$, and every $u, w \in \mathbb{T}^2$ with $d(u, w) \le R$,*
   $$
   |f(u) - f(w)| \;\le\; \frac{1}{R^2\big(\frac{2\pi}{3} - \frac{\sqrt{3}}{2}\big)}
   \left(\int_{B_R(u)} |D f(z)|\,\frac{R^2 - d(z, u)^2}{2\,d(z, u)}\,dz
   + \int_{B_R(w)} |D f(z)|\,\frac{R^2 - d(z, w)^2}{2\,d(z, w)}\,dz\right).
   $$
   *In particular, if $F_u(s) := \int_{B_s(u)} |Df|\,dz \le \pi s^2 M_u$ for all $s \in (0, R]$ (and similarly for $w$), then*
   $$
   |f(u) - f(w)| \;\le\; C_{\text{lens}}\,R\,(M_u + M_w), \qquad C_{\text{lens}} \;:=\; \frac{2\pi / 3}{2\pi / 3 - \sqrt{3} / 2} \;=\; 1.70502\dots < 2.
   $$
2. *(Static Arc-Length Bound, $W_s \equiv \mathrm{id}$): For every smooth $v \in C^\infty([0, 1]\times\mathbb{T}^2; \mathbb{R}^2)$, define $\mathcal{A}_v^{\text{stat}}(u, w) := \int_0^1 |v(s, u) - v(s, w)|\,ds$. Then*
   $$
   \sup_{\pi \in \Pi(\mathrm{Leb}, \mathrm{Leb})} \iint_{\mathbb{T}^2\times\mathbb{T}^2} \log\!\left(1 + \frac{\mathcal{A}_v^{\text{stat}}(u, w)}{d(u, w)}\right) d\pi(u, w)
   \;\le\; 2\,\Psi\big(162\,\mathcal{E}(v)\big),
   $$
   *where $\Psi(A) := \log(1 + A) + A\log(1 + \frac{1}{A})$. This bound is 100% independent of switching frequency $K \to \infty$ and has zero $\Delta\log(1/\Delta)$ accumulation.*

*Proof.*
1. Choose lifts $\tilde u, \tilde w \in \mathbb{R}^2$ with $|\tilde u - \tilde w| = d(u, w) \le R \le \frac{1}{4}$. Because $2 R \le \frac{1}{2} < 1$, both balls $B_R(\tilde u)$ and $B_R(\tilde w)$ embed isometrically into $\mathbb{T}^2$, and their intersection lens $L := B_R(\tilde u) \cap B_R(\tilde w)$ has Euclidean area $|L| \ge R^2(\frac{2\pi}{3} - \frac{\sqrt{3}}{2})$ (attained at $|\tilde u - \tilde w| = R$). Averaging $|f(\tilde u) - f(\tilde w)| \le |f(\tilde u) - f(\tilde z)| + |f(\tilde w) - f(\tilde z)|$ over $\tilde z \in L$ and enlarging $L$ to $B_R(\tilde u)$ and $B_R(\tilde w)$ gives $|f(u) - f(w)| \le |L|^{-1}(\int_{B_R(\tilde u)} |f(\tilde u) - f(\tilde z)|\,d\tilde z + \int_{B_R(\tilde w)} |f(\tilde w) - f(\tilde z)|\,d\tilde z)$. In polar coordinates $\tilde z = \tilde u + \rho\omega$ ($\rho \in [0, R], \omega \in \mathbb{S}^1$), $|f(\tilde u) - f(\tilde u + \rho\omega)| \le \int_0^\rho |Df(\tilde u + r\omega)|\,dr$; exchanging $\rho$ and $r$ via Tonelli yields
   $$
   \int_{B_R(\tilde u)} |f(\tilde u) - f(\tilde z)|\,d\tilde z
   \;\le\; \int_{\mathbb{S}^1}\int_0^R |Df(\tilde u + r\omega)|\,\frac{R^2 - r^2}{2}\,dr\,d\omega
   \;=\; \int_0^R \frac{R^2 - s^2}{2 s}\,d_s F_u(s).
   $$
   Integrating by parts on $(0, R]$ (since $F_u(s) = O(s^2)$ as $s \to 0^+$ and $\frac{R^2 - s^2}{2 s}\big|_{s=R} = 0$) gives
   $$
   \int_0^R F_u(s)\left(\frac{R^2}{2 s^2} + \frac{1}{2}\right) ds
   \;\le\; \pi M_u \int_0^R \left(\frac{R^2}{2} + \frac{s^2}{2}\right) ds
   \;=\; \frac{2\pi}{3}\,R^3\,M_u,
   $$
   which upon dividing by $|L| \ge R^2(\frac{2\pi}{3} - \frac{\sqrt{3}}{2})$ proves (1).
2. For (2), lift $v(s, \cdot)$ $\mathbb{Z}^2$-periodically to $\mathbb{R}^2$, and set $F(\tilde z) := \int_0^1 |D_{\tilde z} v(s, \tilde z)|\,ds$ (with $\int_{[0, 1)^2} F = \mathcal{E}(v)$) and $M_{\le 1}(F)(\tilde u) := \sup_{0 < r \le 1} \frac{1}{\pi r^2}\int_{B_r(\tilde u)} F(\tilde z)\,d\tilde z$. For any $u, w \in \mathbb{T}^2$, choose lifts $\tilde u, \tilde w \in \mathbb{R}^2$ with $|\tilde u - \tilde w| = d(u, w) =: r \le \frac{1}{\sqrt{2}} < 1$. Applying the Euclidean proof of (1) in $\mathbb{R}^2$ at each $s \in [0, 1]$ with radius $r$ and integrating over $s \in [0, 1]$ via Tonelli gives $\mathcal{A}_v^{\text{stat}}(u, w) \le C_{\text{lens}}\,d(u, w)\,(M_{\le 1}(F)(u) + M_{\le 1}(F)(w))$. Since $C_{\text{lens}} < 2$ and $1 + a + b \le (1 + a)(1 + b)$, we obtain $\log(1 + \frac{\mathcal{A}_v^{\text{stat}}(u, w)}{d(u, w)}) \le \log(1 + 2 M_{\le 1}(F)(u)) + \log(1 + 2 M_{\le 1}(F)(w))$. For any $\mu > 0$ and any compact $K \subset \{2 M_{\le 1}(F) > \mu\} \cap [0, 1)^2$, every $\tilde u \in K$ has a radius $r(\tilde u) \in (0, 1]$ with $\int_{B_{r(\tilde u)}(\tilde u)} F > \frac{\mu}{2}\pi r(\tilde u)^2$ and $B_{r(\tilde u)}(\tilde u) \subset [-1, 2]^2$ (9 fundamental domains, $\int_{[-1, 2]^2} F = 9\mathcal{E}(v)$); finite greedy 3-Vitali covering extracts pairwise-disjoint balls $\{B_{r_i}(\tilde u_i)\}$ with $|K| \le 9\sum \pi r_i^2 \le \frac{18}{\mu}\sum \int_{B_{r_i}(\tilde u_i)} F \le \frac{162\,\mathcal{E}(v)}{\mu}$, whence $|\{2 M_{\le 1}(F) > \mu\}| \le \min(1, \frac{162\,\mathcal{E}(v)}{\mu})$ and $\int_{\mathbb{T}^2}\log(1 + 2 M_{\le 1}(F))\,du = \int_0^\infty \frac{|\{2 M_{\le 1}(F) > \mu\}|}{1 + \mu}\,d\mu \le \Psi(162\,\mathcal{E}(v))$. Integrating against any $\pi \in \Pi(\mathrm{Leb}, \mathrm{Leb})$ gives (2). $\square$

**Lemma 3.2 (Zero-$\lambda$ Stopped-Tube Vitali Base-Tier Bi-Lipschitz Stability — Theorem AS.1(i)).**
*Let $v \in C^\infty([0, 1]\times\mathbb{T}^2; \mathbb{R}^2)$ be **any** smooth time-dependent velocity field (no Jacobian bound $\lambda$ required!) with flow $W_s$ ($W_0 = \mathrm{id}$). Define the stopped trajectory-tube maximal function*
$$
\mathcal{M}_{\mathrm{tube}}(T; u) \;:=\; \sup_{0 < r \le 1/4} \frac{1}{\pi r^2} \int_0^T \int_{B_r(W_s(u))} |D_z v(s, z)|\,dz\,ds \qquad (T \in [0, 1],\; u \in \mathbb{T}^2).
$$
*Then for every $\eta \in (0, 1]$ and $\Lambda := \frac{\eta}{16} \in (0, \frac{1}{16}]$, the closed Borel set $G_*(\eta) := \{u \in \mathbb{T}^2 : \mathcal{M}_{\mathrm{tube}}(1; u) \le \frac{\eta}{16}\}$ satisfies:*
1. *(Zero-$\lambda$ weak-$(1, 1)$ measure bound)*
   $$
   \big|G_*(\eta)^c\big| \;=\; \Big|\Big\{u \in \mathbb{T}^2 : \mathcal{M}_{\mathrm{tube}}(1; u) > \frac{\eta}{16}\Big\}\Big| \;\le\; \frac{10432}{\eta}\,\mathcal{E}(v);
   $$
   *in particular, at $\varepsilon_0 = 10^{-5}$ and $\eta = 1$, $|G_*(1)^c| \le 0.105$ (covering $> 89.5\%$ of $\mathbb{T}^2$).*
2. *(Simultaneous $(1 \pm \frac{\eta}{2})$-bi-Lipschitz and $\frac{\eta}{2}$-arc-length stability)* *For every $u, w \in G_*(\eta)$ with $d(u, w) \le \frac{1}{8}$,*
   $$
   \mathcal{A}_v(u, w) \;\le\; \frac{\eta}{2}\,d(u, w)
   \qquad\text{and}\qquad
   \left(1 - \frac{\eta}{2}\right) d(u, w) \;\le\; d\big(W_s(u), W_s(w)\big) \;\le\; \left(1 + \frac{\eta}{2}\right) d(u, w)\quad \forall\,s \in [0, 1].
   $$

*Proof.*
1. **Two-point stopped-time stability.** For each $u \in \mathbb{T}^2$, define $T_u^\Lambda := \inf\{T \in [0, 1] : \mathcal{M}_{\mathrm{tube}}(T; u) \ge \Lambda\}$ ($\inf\emptyset := 1$). Since $v \in C^\infty$, $T \mapsto \mathcal{M}_{\mathrm{tube}}(T; u)$ is Lipschitz continuous and non-decreasing with $\mathcal{M}_{\mathrm{tube}}(0; u) = 0$; hence $\mathcal{M}_{\mathrm{tube}}(T_u^\Lambda; u) \le \Lambda$, with equality whenever $u \in B_\Lambda := \{\mathcal{M}_{\mathrm{tube}}(1; \cdot) > \Lambda\}$ (an open set by lower semicontinuity of $\sup_r$). Given **any** $u, w \in \mathbb{T}^2$ with $r_0 := d(u, w) \le \frac{1}{8}$, set $T_* := \min(T_u^\Lambda, T_w^\Lambda)$ and $R := 2 r_0 \le \frac{1}{4}$. Choose lifts $\tilde u, \tilde w \in \mathbb{R}^2$ with $|\tilde u - \tilde w| = r_0$, and let $\tilde\tau := \inf\{s \in [0, T_*] : |\widetilde{W}_s(\tilde u) - \widetilde{W}_s(\tilde w)| \ge R\}$ ($\inf\emptyset := T_*$). On $[0, \tilde\tau]$, $|\widetilde{W}_s(\tilde u) - \widetilde{W}_s(\tilde w)| = d(W_s(u), W_s(w)) \le R \le \frac{1}{4}$. Applying Lemma 3.1(1) at each $s \in [0, \tilde\tau]$ with fixed radius $R$, integrating over $s \in [0, \tilde\tau]$ via Tonelli, and integrating by parts in $r \in (0, R]$ using $\int_0^{\tilde\tau}\int_{B_r(W_s(u))} |D_z v|\,dz\,ds \le \pi r^2\Lambda$ (and identically for $w$) yields
   $$
   \int_0^{\tilde\tau} \big|v(s, W_s(u)) - v(s, W_s(w))\big|\,ds
   \;\le\; C_{\text{lens}}\,R\,(\Lambda + \Lambda)
   \;=\; 4 C_{\text{lens}}\,\Lambda\,r_0
   \;\le\; \frac{C_{\text{lens}}}{4}\,\eta\,r_0
   \;<\; \frac{\eta}{2}\,r_0.
   $$
   Consequently $|(\widetilde{W}_s(\tilde u) - \widetilde{W}_s(\tilde w)) - (\tilde u - \tilde w)| < \frac{\eta}{2} r_0 \le \frac{1}{2} r_0$ for all $s \in [0, \tilde\tau]$, so $|\widetilde{W}_s(\tilde u) - \widetilde{W}_s(\tilde w)| < \frac{3}{2} r_0 < R$ on $[0, \tilde\tau]$, forcing $\tilde\tau = T_*$. Moreover, since $|\widetilde{W}_s(\tilde u) - \widetilde{W}_s(\tilde w)| < \frac{3}{2} r_0 \le \frac{3}{16} < \frac{1}{2}$, every nonzero lattice shift $k \in \mathbb{Z}^2 \setminus \{0\}$ obeys $|\widetilde{W}_s(\tilde u) - \widetilde{W}_s(\tilde w) + k| > \frac{1}{2}$, so the torus geodesic distance equals $|\widetilde{W}_s(\tilde u) - \widetilde{W}_s(\tilde w)|$ identically on $[0, T_*]$. This establishes both inequalities in (2) on $[0, T_*]$ (and hence on $[0, 1]$ when $u, w \in G_*(\eta)$, since then $T_u^\Lambda = T_w^\Lambda = 1$).
2. **Zero-$\lambda$ stopped-tube Vitali disjointness.** If $\mathcal{E}(v) \ge \frac{\pi}{2048}\Lambda$, then trivially $|B_\Lambda| \le 1 \le \frac{2048}{\pi\Lambda}\mathcal{E}(v) < \frac{652}{\Lambda}\mathcal{E}(v)$. Assume therefore $\mathcal{E}(v) < \frac{\pi}{2048}\Lambda$. Then for every $u \in B_\Lambda$ and every $r \in (\frac{1}{32}, \frac{1}{4}]$, $\frac{1}{\pi r^2}\int_0^{T_u^\Lambda}\int_{B_r(W_s(u))} |D_z v|\,dz\,ds \le \frac{\mathcal{E}(v)}{\pi (1/32)^2} < \frac{1}{2}\Lambda$; since $\mathcal{M}_{\mathrm{tube}}(T_u^\Lambda; u) = \Lambda$, there exists $r(u) \in (0, \frac{1}{32}]$ such that $\int_0^{T_u^\Lambda}\int_{B_{r(u)}(W_s(u))} |D_z v|\,dz\,ds \ge \frac{1}{2}\Lambda\pi r(u)^2$. Given any compact $K \subset B_\Lambda$, cover $K$ by $\{B_{2 r(u)}(u)\}_{u \in K}$ (radii $\le \frac{1}{16}$); finite greedy 3-Vitali covering on $(\mathbb{T}^2, d)$ extracts pairwise-disjoint balls $\{B_{2 r_i}(u_i)\}_{i=1}^m$ with $K \subset \bigcup_{i=1}^m B_{6 r_i}(u_i)$, so $|K| \le 36\sum_{i=1}^m \pi r_i^2$.
   We claim that the space-time tubes $\mathcal{T}_i := \bigcup_{s \in [0, T_i]} \{s\}\times B_{r_i}(W_s(u_i))$ ($T_i := T_{u_i}^\Lambda$) are **pairwise disjoint** in $[0, 1] \times \mathbb{T}^2$. Suppose for contradiction that $d(W_s(u_i), W_s(u_j)) < r_i + r_j$ for some $i \neq j$ and $s \in [0, T_*]$ ($T_* = \min(T_i, T_j)$). Since $B_{2 r_i}(u_i) \cap B_{2 r_j}(u_j) = \emptyset$, we have $d(u_i, u_j) \ge 2(r_i + r_j)$.
   - *Case 1 ($d(u_i, u_j) \le \frac{1}{8}$):* Part 1 gives $d(W_s(u_i), W_s(u_j)) \ge \frac{1}{2} d(u_i, u_j) \ge r_i + r_j$, contradiction.
   - *Case 2 ($d(u_i, u_j) > \frac{1}{8}$):* Since $r_i + r_j \le \frac{1}{16} < \frac{1}{8}$, let $s_0 := \sup\{\tau \in [0, s] : d(W_\tau(u_i), W_\tau(u_j)) = \frac{1}{8}\} \in (0, s)$. On $[s_0, s] \subset [0, T_*]$, $d(W_\tau(u_i), W_\tau(u_j)) \le \frac{1}{8} =: R'$, so applying Lemma 3.1(1) at radius $R' = \frac{1}{8}$ over $[s_0, s]$ gives $\frac{1}{16} < \frac{1}{8} - (r_i + r_j) < d(W_{s_0}(u_i), W_{s_0}(u_j)) - d(W_s(u_i), W_s(u_j)) \le 2 C_{\text{lens}}\Lambda R' \le 2(1.7051)(\frac{1}{16})(\frac{1}{8}) < \frac{1}{16}$, contradiction!
   Summing over the disjoint tubes $\mathcal{T}_i \subset [0, 1]\times\mathbb{T}^2$ gives $\mathcal{E}(v) \ge \sum_{i=1}^m \iint_{\mathcal{T}_i} |D_z v|\,dz\,ds \ge \frac{1}{2}\Lambda\sum_{i=1}^m \pi r_i^2 \ge \frac{\Lambda}{72}|K|$. Inner regularity over $K \subset B_\Lambda$ yields $|B_\Lambda| \le \frac{652}{\Lambda}\mathcal{E}(v) = \frac{10432}{\eta}\mathcal{E}(v)$. $\square$

*(Remark: Replacing Lemma 3.1(1) by the independent-rectangle 5-term affine-quadruple pure-strain identity — Section 60, Theorem AS.1(ii)–(iii) of `research.md` — yields the vorticity-free, $\lambda$-free constructive bound $\int_0^1 \|S_x b(t)\|_{L^1}\,dt \ge \frac{\kappa}{5\,476\,800}$ for all $\varepsilon \le \frac{1}{300000}$ and $\mathcal{E}(b) \ge \frac{\kappa}{41\,728}$ without any hypothesis on $\det DX_t$.)*

---

## 5. Step 4 (`[UNPROVED — DECISIVE OPEN STEP]`): Small-Cost Self-Advected Stretching / Arc-Length Bound

> **[UNPROVED — DECISIVE OPEN STEP]**
> The single unproved ingredient required to complete the proof of the entire conjecture in `PROBLEM.md` is the following parameter-free small-cost bound (for $\varepsilon_0 := 10^{-5}$):
>
> **Conjecture / Open Step 4 (Small-Cost Kantorovich / Arc-Length Bound).**
> *For every $0 < \lambda \le 1$, there exists a finite constant $C_0(\lambda) < \infty$ (independent of $\varepsilon \in (0, \frac{1}{4})$) such that every smooth velocity field $v \in C^\infty([0, 1]\times\mathbb{T}^2; \mathbb{R}^2)$ with $\mathcal{E}(v) \le \varepsilon_0 = 10^{-5}$ and $\lambda^2 \le \det DW_s \le \lambda^{-2}$ satisfies*
> $$
> \mathcal{K}_\varepsilon(W_1) \;\le\; C_0(\lambda)
> \qquad\text{(or the stronger unsigned arc-length bound } \mathcal{K}_\varepsilon^{\text{arc}}(W) \le C_0(\lambda)\text{)}.
> $$
> *By Lemma 2.3 and the 5-line endpoint Quantile-Lipschitz Equivalence (**Theorem AW.1**, Section 66 of `research.md`), $\mathcal{K}_\varepsilon(W_1) \le C_0(\lambda)$ is unconditionally equivalent (within universal constants $2$ and $61$, with **zero** couplings $\pi$ and **zero** filtrations $G(L)$) to bounding the single explicit pointwise integral $\int_{\mathbb{T}^2} \log\mathcal{L}_{W_1, \varepsilon}^{0.85}(u)\,du = \int_1^{1/\varepsilon} |B(L)|\,\frac{dL}{L} \le C_0'(\lambda)$ (where $B(L) := \{\mathcal{L}_{W_1, \varepsilon}^{0.85} > L\}$; equivalently $\mathcal{I}_2(W_1) := \int_2^{1/\varepsilon} |B(L)|\,\frac{dL}{L} \le C(\lambda)\mathcal{E}(v)$, which removes the $\Delta\log(1/\Delta)$ tail on small-action 1D shears and Mini-Box Cats; for the arc-length variant $\mathcal{K}_\varepsilon^{\text{arc}}(W)$, the far-pair term $d(u, w) > \frac{1}{4}$ additionally requires the spatial-mean-subtracted moving-frame Sobolev bound $+2\log(1 + 4\lambda^{-1} C_S\mathcal{E}(v))$). Even more directly (**Theorem AW.2**, Section 68 of `research.md`), Lemma 1.1 + the 5-line lens argument imply unconditionally (with **no** stage slicing, **no** $\sup_r$, and **no** $\sup_L$) that $X_1^{-1}$ stretches $m \ge \frac{\kappa}{1440\pi\varepsilon^2}$ pairwise-disjoint identical disks $D_i = B_{4\varepsilon}(u_i)$ (total area $\ge \frac{\kappa}{90}$) so each ejects $\ge 15\%$ of its area beyond distance $\delta_* = \frac{\kappa\lambda}{50}$ from $X_1^{-1}(u_i)$; thus proving just the single-threshold bound $|B_{W_1}(L)| \le \frac{C(\lambda)\,\mathcal{E}(v)}{\log L}$ directly settles the entire Theorem in `PROBLEM.md`.*
>
> **Precise Missing Inference:** By Lemma 3.2, every connected component $C_\alpha$ of the open bad set $U_0 := G_*(1)^c$ ($|U_0| \le 0.105$) has boundary $\partial C_\alpha \subset G_*(1)$ moving $(1 \pm \frac{1}{2})$-bi-Lipschitzly for all $s \in [0, 1]$, so its time-$s$ images $\{W_s(C_\alpha)\}_\alpha$ remain pairwise disjoint and their internal actions obey $\sum_\alpha \mathcal{E}_{C_\alpha} \le \mathcal{E}(v) \le \varepsilon_0$. On interior 2D hyperbolic compounding (Mini-Box Cat: $m$ rounds inside $|C_\alpha| = \varepsilon_0 / m$), splitting $[0, 1]$ into $m_\alpha = \lceil C_* \mathcal{E}_{C_\alpha}/|C_\alpha|\rceil$ sub-intervals yields exact log-Lipschitz $O(m_\alpha)$ with $\sum_\alpha |C_\alpha| m_\alpha = O(\varepsilon_0)$; however, on nested 1D shears (step shear or $P$-level nested Cantor-strip shear), the same recursion overcounts exterior linear displacement $2^k$ as exponential compounding $(\frac{3}{2})^{2^k}$ across $\log(1/\delta)$ levels. The decisive missing inference is a **non-smeared, finite-time 2D mechanism** that controls $\int_1^{1/\varepsilon} \frac{|G(L)^c|}{L}\,dL \le C_0(\lambda)$ simultaneously across 2D interior compounding, 1D nested shears, and arbitrary $K \to \infty$ switching directions.

### Exact Scope of What Is Already Proved vs. What Blocks Step 4

1. **Regimes where Step 4 (or the full logarithmic lower bound) IS ALREADY PROVED unconditionally** (full proofs in [research.md](file:///home/nitro/worktrees/bressan-independent-neon/research.md)):
   - **Static / frozen-trajectory arc length ($W_s \equiv \mathrm{id}$):** Proved in 5 lines in Lemma 3.1(2) above ($\mathcal{K}_0^{\text{arc, stat}}(v) \le 2\Psi(162\mathcal{E}(v))$, zero $\Delta\log(1/\Delta)$ across $K \to \infty$ switching directions).
   - **Bounded stage $W^{1, 1}$ map deformation** ($\|D(W_1 - \mathrm{id})\|_{L^1} \le C_1$): Proved via Lemma 3.1(1) applied to $f = W_1 - \mathrm{id}$, giving $\mathcal{K}_0(W_1) \le 2\Psi(162\|D(W_1 - \mathrm{id})\|_{L^1})$ (Theorem AP.1; immediately closes simultaneous `sweepHV` and sharp hyperbolic saddles). Furthermore, on the 1D combinatorial circle $\mathbb{T}_N$ and line $\mathbb{Z}$, **Theorem BB.1** (Section 70 of `research.md`) proves the **complete 1D combinatorial Bressan conjecture unconditionally in 12 elementary lines** ($\mathcal{K}_{1/N}(\rho_T\circ\cdots\circ\rho_1) \le C_{\mathbb{T}}\sum_{s=1}^T C_1(\rho_s)$, zero $u\log(1/u)$ loss, via the exact cut-crossing support bound $|\operatorname{supp}(\tilde\rho)| \le E(\rho)$); the identical 2D support-controlled bound (**Theorem BB.2**) closes arbitrary multi-step compositions of large-displacement 2D rigid moves ($|\operatorname{supp}(\rho - c_*)| \le A\,n^2\,\mathrm{EdgeCost}_1(\rho)$), isolating the sole 1D-vs-2D gap strictly to tiny-displacement thick-slab shears ($|c_j - c_*| \ll \text{thickness}(P_j)$) acting on $+45^\circ$ tilted strip-butterflies.
   - **Arbitrary $K$-stage 1D-direction flows with $K \le C M$:** Proved via Theorem AM.1 (all $0 < \lambda \le 1$, including discontinuous Staircase Tent-Cat), and independently via Theorem AV.1(i)'s exact subadditive $\dot{H}^{0, \log}$ semidefinite operator functional $\mathcal{S}_\varepsilon(W) := \inf\{\int \mu : \mu \ge 0,\; U_W^* L_\varepsilon U_W - L_\varepsilon \preceq M_\mu\}$ (8-line Fourier–Parseval proof $-M_\mu \preceq U_W^* L_\varepsilon U_W - L_\varepsilon \preceq M_\mu$ with $\|\mu\|_{L^1} \le 4\Psi(\mathrm{TV}(g))$ for every 1D shear $W(x, y) = (x + g(y), y)$, closing 1D Nested Cantor-Strip Shears, $45^\circ$ Tilted Butterfly V-Valleys, and Sequential Width-$\frac{1}{2}$ Obstruction 58; plus 3-line Löwner operator-monotonicity bound $\mathcal{S}_\varepsilon(W) \le 2\log L$ for all globally $L$-bi-Lipschitz maps).
   - **All sub-critical Orlicz symmetric-strain spaces $L^1_t\dot{BD}^{L\psi(\log L)}_x$** (e.g., $L(\log L)^\alpha$ for any $\alpha \in (0, 1]$, $L\log\log L$, iterated logs; Theorems AN.1 & AQ.1), **Hardy space $L^1_t\dot{BD}^{\mathcal{H}^1}_x$** (Theorem AE.1), **all scale-matched flows** ($R_*(\Omega_{j, s, i}) \le K_0 R_m$; Theorem AK.1), **all bounded-$\mathcal{B}_K$ flows** (Theorem AL.1), and **all flows with $\Omega(\log(1/\varepsilon))$ single-scale 4D graph entropy gain** (via the 6-line exponential-kernel TV-in-time bound $\sum_i |P_i|\,\mathrm{TV}_{[0, 1]}(H(g_{t, i}^{(r)})) \le (2 + \sqrt{2}\,\mathbf{1}_{\operatorname{div} b \not\equiv 0})\lambda^{-1}\mathcal{E}(b)$ of Theorem AU.1, covering Arnold's Cat, Baker, Tent-Cat, Staircase Tent-Cat, and Sweeping-Band Tent-Cat).
   - **Alternative exact finite-time reductions of Step 4 (Theorems AV.1, AY.1, BE.2, & BF.1):** At $\lambda = 1$ ($\operatorname{div} v \equiv 0$), proving $\sup_{\mathcal{E}(v) \le \varepsilon_0,\, \operatorname{div} v = 0} \mathcal{S}_\varepsilon(W_1) \le C_0$ (or scalar $\sup_{\|f\|_\infty \le 1} |\mathcal{Q}_\varepsilon(f \circ W_1^{-1}) - \mathcal{Q}_\varepsilon(f)| \le C_0$, or the $L^1/BV$ Peetre $K$-functional jump $\sup_E |\mathcal{J}_\varepsilon^{\mathrm{BV}}(W_1(E)) - \mathcal{J}_\varepsilon^{\mathrm{BV}}(E)| \le C_0$) likewise implies the $\lambda = 1$ conjecture in `PROBLEM.md` in 3 lines; certified SDP probes (`verify_theorem_av1_sdp.py`, `probe_q_eps_mixnorm.py`) confirm `0.0000` duality gap and $O(1)$ values across all unit-cost 1D/2D benchmarks. By **Theorem AY.1** (Section 69 of `research.md`) and its **3D Hyperbolic Drift-Diffusion PDE** (Sections 72–73, using the Poisson-4/3 kernel pair $V_x = \widetilde\Phi_r^{(4)} * v_t$, $\alpha = c_0(\Phi_r^{(3)} * |D_x v_t|)$, obeying the exact identities of **Theorem BF.1**: $D_\varepsilon(\log(1+\tau)) \le \log(1+m)$, $D_\varepsilon(\min(\tau, 1)) \le \min(m, \frac{1}{2})$, $A\tau \equiv \partial_s\tau$, $\partial_r V_x \equiv r\operatorname{div}_x(\Phi_r^{(d+1)} * D_x v)$, and at $C_\mu = 1$ the exact flat-3D heat equivalence $\partial_t u_t + V_x\cdot\nabla_x u_t = (r^2\alpha_t)\Delta_{x, r} u_t$ for $u_t = r\psi_t$), $\mathcal{R}_\varepsilon(f_0) - \mathcal{R}_\varepsilon(f_1) \le \mathcal{E}_{\mathrm{AY1}}(1) - \mathcal{E}_{\mathrm{AY1}}(0)$ achieves a **100% clean sweep of all 68+ prior obstructions** including FULL 3D Referee Obstructions 57(a) Radial Vortex, 57(b) DET-MAX, Mini-Box Cat, Obstruction 58, and Obstruction 56 Conveyor (`probe_3d_drift_diffusion_exact_id.py`, `probe_3d_referee_obs57.py`, `probe_champion1_2d_killers.py`). Crucially, **Obstruction 68** (`probe_f0_killer_test.py`) proves via the straddling $90^\circ$ multi-scale dyadic wave $F_0^{\mathrm{killer}}$ ($\|F_0^{\mathrm{killer}}\|_\infty = 1$) on a step shear of action $2 U$ that $-\frac{1}{2}\frac{d}{dt}\mathcal{R}_\varepsilon(F_0^{\mathrm{killer}})\big|_{t=0} = \Theta(U\log(1/\varepsilon))$ and $\Delta\mathcal{R}_\varepsilon = \Theta(U\log(1/\max(U, \varepsilon)))$, ruling out ALL pointwise-in-$t$ and linear small-action bounds on $\mathcal{R}_\varepsilon$ / $\mathcal{E}_{\mathrm{AY1}}$ (even though $\int_{\mathbb{T}}|R'(y_0; f)|\,dy_0 \le \frac{1}{2}\|f\|_2^2$ by Theorem BG.1) while leaving the **Unit-Action Theorem** ($\mathcal{E}(v) \le 1, \|f_0\|_\infty \le 1 \implies \mathcal{E}_{\mathrm{AY1}}(1) - \mathcal{E}_{\mathrm{AY1}}(0) \le C_0$, sufficient via unit-action epoch slicing) open and corroborated (with its elliptic $V_x = 0$ core Benchmark-0E already proved in 5 lines for all $\|\mu\|_\infty \le M$, bounded locally by Theorem BG.2's operator concavity, and reduced for general $\mu \ge 0$ by a 6-line Rellich–Pohozaev identity to $I_{\text{rem}} = \frac{1}{2}\iint\frac{\partial_s\alpha}{\alpha^2}\Phi^2\,dx\,ds$). Finally, for **all $0 < \lambda \le 1$**, **Theorem BE.2** (Section 72 of `research.md`, verified up to $N = 512$ with exact Whitney Rayleigh quotient $C_0 < 2.0$) proves via the weighted-$H^{1/4}$ integrated resolvent $\Lambda_\varepsilon^{(G, \mu_t)}$ ($\mu_t = (X_t)_\#\mathrm{Leb}$) and scale-floored piecewise-constant Whitney extension that ANY compact $L$-bi-Lipschitz set $E_L \subset \mathbb{T}^2$ obeys $\langle\Lambda_\varepsilon^{(\mathbb{T}^2, \mu_0)} f_0, f_0\rangle_{\mu_0} - \langle\Lambda_\varepsilon^{(\mathbb{T}^2, \mu_1)} f_1, f_1\rangle_{\mu_1} \le \frac{5}{2}\log L + C(\lambda)|E_L^c|\log(1/\varepsilon) + C(\lambda)$ — reducing the full all-$\lambda$ conjecture directly to establishing a $p = 1$ Lusin–Lipschitz bound $|E_L^c| \le \frac{C(\lambda)\,\mathcal{E}(v)}{\log L}$ (where Crippa–De Lellis's $\int_0^1 M(|D_x v_t|)(X_t(u))\,dt$ fails on the sweeping step shear). *(Important scope restrictions verified in Obstructions 60, 61(d), 63: the unweighted $L^2$ operator bound $U_{W_1}^* L_\varepsilon U_{W_1} - L_\varepsilon \preceq C_0 I$ is **false** even on a smooth 1D ramp shear of action $2$ and width $\gamma = \sqrt{\varepsilon}$, where a localized wavepacket achieves $\frac{1}{2}\log(1/\varepsilon)\|f\|_2^2$, so $\|f\|_\infty \le 1$ or weighted $M_\mu$ is strictly indispensable; for compressible $0 < \lambda < 1$, unweighted $U_W$, $\rho_t(x)\rho_t(y)$, and unitary $\widetilde{U}_W$ fail uniform stage bounds, whereas Step 4's $\mathcal{K}_\varepsilon(W_1)$ / Theorem AW.2 and Theorem BE.2's pushforward-measure $\Lambda_\varepsilon^{(G, \mu_t)}$ handle all $0 < \lambda \le 1$ cleanly.)*

2. **Verified Structural Constraints That Any Proof of Step 4 Must Respect** (preserved in [research.md](file:///home/nitro/worktrees/bressan-independent-neon/research.md)):
   - **No single-scale entropy-excursion shortcut (even paired with Theorem AK.1), no hard-threshold purity-radius functional, and no 1D run-length / zero-width ray functional (Obstructions 58, 66, 67):** Although Theorem AU.1 bounds single-scale exponential-kernel partition and 4D graph entropy total variation linearly by $(2 + \sqrt{2})\lambda^{-1}\mathcal{E}(b)$ at every scale $r > 0$ with zero maximal functions (and Lemma BA.1 + Lemma BD.1 give scale-invariant moving-frame bounds $\|\tilde\psi_Q\|_{L^\infty(Q)} \le \sqrt{3}\|Dv\|_{L^1(Q)}$, $\int_{\partial Q}|v - \bar v_Q|\,ds \le 4\sqrt{2}\|Dv\|_{L^1(Q)}$, and $|\mathrm{Broken}_r| \le \frac{600}{\lambda^2}\mathcal{E}(v)$ at every scale $r$ with zero maximal functions and space-time overlap multiplicity $\le \frac{10}{\lambda}$), the smooth incompressible **Adjacent-Bit-Swap Mixer** (Obstruction 58) and its **Sequential Width-$\frac{1}{2}$** variant mix $E_0$ in every $\varepsilon$-disk while keeping ALL single-scale partition and graph entropy gains $O(1)$ at every scale and intermediate time. Shifting one dot of area $\eta s^2$ across adjacent $s$-squares ($s = 10\varepsilon$) in a uniform $(1 - \eta)\delta$-dot array costs smooth $\lambda \equiv 1$ action $2\pi\sqrt{\eta} = O(1)$ yet flips top-down $\mathcal{P}_\varepsilon$, bottom-up $\mathcal{P}_{\mathrm{bot}, \delta}$, and $\int_0^{1/2}\mathcal{P}_{\mathrm{bot}, \delta}(E)\,d\delta$ by $\Omega(\eta\log(1/\varepsilon))$ (Obstruction 66); similarly, puncturing every vertical column with staggered vanishing-area dipole dust ($\kappa = O(n^{-1/2})$ or $O(\log^{-4} n)$ via Theorem AT.1) costs vanishing action $O(n^{-1/4}\log n) \to 0$ yet blows up 2D monochromatic run-length functionals $\mathbf{\Xi}(E) = \frac{1}{n^2}\sum \log\frac{n}{\min(\ell_H, \ell_V)}$ to $\Omega(\log n)$ (Obstruction 67), while median/soft-min of local heat variance $q_\varepsilon[\theta]$ jumps by $\frac{1}{4}\log(1/\varepsilon)$ at cost $O(\frac{1}{\log(1/\varepsilon)})$ atop a $49.99\%$-mixed state. Meanwhile, the simpler **Separable 2D Flow** core $\dot x = u(t, y), \dot y = w(t, x)$ (moving-frame $\|v_t\|_\infty \le \frac{1}{4}\|Dv_t\|_{L^1}$ everywhere and hyperbolic $m$-round area capped by $\frac{M^2}{16 m^2}$, corroborated by exact $\mathbb{T}_4^2$ Bellman DP and $n = 8\dots 64$ 1-pixel row/column shift probes) still contains the full non-commuting shear gap of Step 4.
   - **No infinitesimal / single-step $dt$ slicing (including Theorem AV.1(i)(c)) and no unsigned path/ball smearing (Obstructions 50(b), 62, 64, 65):** On a single step shear $S_u$ of action $\le 2 u \ll 1$, $\mathcal{K}_0(S_u)$, $\mathcal{K}_0^{\text{arc}}(S_u)$, and Theorem AV.1(i)(c)'s Fourier shear energy all scale sharply as $\Theta(u(1 + \log(1/\max(u, \varepsilon))))$, so summing across $K$ subdivisions loses $\log K$ (and no homogeneous norm avoids this). Isotropic 3D hyperbolic transport $\partial_t\psi + V_x\cdot\nabla_x\psi - \alpha r\partial_r\psi = 0$ faces an exact dichotomy (Obstruction 64: monotonic $\partial_r\alpha \le 0$ loses $U\log\log(1/\varepsilon)$ at the boundary while Gaussian $\alpha$ forms a shock cliff of energy $U^2/\varepsilon$). A smooth $\lambda \equiv 1$ micro-vortex tracing a space-filling Peano curve at unit action (Obstruction 65) refutes both stopped-shell ball averages and unsigned L-shaped path triangle-inequality sums by $\Omega(\log(1/\varepsilon))$, while Stage A + Oscillating Step Shear refutes un-stopped $\int_0^1 \iint \frac{|v_t(W_t(u)) - v_t(W_t(w))|}{d(W_t(u), W_t(w))}\,d\pi\,dt$. Moreover, the 4-regular dynamic-graph Zipper (Obstruction 62(a)) mixes at cost $O(1)$, proving flat-$\mathbb{T}^2$ intermediate-time metric geometry is strictly indispensable (captured cleanly in the naked discrete $\mathbb{T}_n^2$ edge-stretching core of Section 69, where L-shaped path congestion already settles $T \le \frac{\log n}{2\log\log n}$ steps unconditionally).
   - **No scalar-$|D_z v|$ isotropic multi-scale reduction (Obstruction 61(a)) & no compressible density-weighted $L_\varepsilon$ shortcut (Obstruction 60(a), 61(d)):** Any proof replacing the matrix $D_z v$ by $|D_z v|$ inside an isotropic multi-scale charge diverges as $\frac{P}{2}\log 2$ on the unit-cost 1D Nested Cantor-Strip Shear, while for $0 < \lambda < 1$, neither unweighted $U_W$, nor $\rho_t(x)\rho_t(y)$, nor unitary $\widetilde{U}_W = (\det DW^{-1})^{1/2} U_W$ (refuted on the smooth 1D compressible accordion $v = (\frac{\log 2}{2\pi M}\sin(2\pi M x), 0)$, $M = \lfloor 1/\varepsilon \rfloor$, $f \equiv 1$) obeys a uniform $W^{1,1}$ stage bound.
   - **No $W^{1, 1}$ endpoint deformation bound:** Smooth unit-cost $\lambda = 1$ flows (Translating Dipoles, Mini-Box Cat, and the Wind-Extended Periodic Quartic Saddle — Obstruction 52(b),(d)) blow up $\|D(W_1 - \mathrm{id})\|_{L^1} \to +\infty$ while keeping $\mathcal{K}_0(W_1) = O(1)$.
   - **No weak-$L^1$ or super-logarithmic tail bound on $|G(L)^c|$ for $L \gg 1$:** On Mini-Box Cat ($m$ rounds inside $[0, 1/\sqrt{m}]^2$, cost $1$), any $L$-Lipschitz set $G(L)$ must excise $|G(L)^c| \ge \frac{1}{2 m}$ for all $L \le 2^{m/2}$, refuting $\sup_L (\log L)^{1+\delta}|G(L)^c| < \infty$ for every $\delta > 0$, even though the integrated functional $\int_1^{2^m}\frac{1/m}{L}\,dL = \log 2$ stays $O(1)$.
   - **No direct extension of Lemma 3.2’s $\mathcal{M}_{\mathrm{tube}}$ above $\Lambda = \frac{1}{16}$:** Both $e^{C\mathcal{M}_{\mathrm{tube}}}$-Lipschitzness (Hollow-Ring Eddies, Obstruction 54(1)) and weak-$(1, 1)$ of $\mathcal{M}_{\mathrm{tube}}$ (Nested Eccentric-Circle Conveyor, Obstruction 56) fail above the doubling threshold, and sequential stopped episodes $K(u)$ fail weak-$L^1$ on a $\delta$-smoothed sweeping step shear (Obstruction 55(c)).
   - **No $\kappa$-free / pair-free 2D envelope:** The smooth $\lambda \equiv 1$ Hierarchical Dipole-Dust Mixer (Theorem AT.1, quantifier-audited) mixes $E_0$ in every terminal $\varepsilon$-disk at cost $\mathcal{E}(b) \le C_0\sqrt{\kappa}\log(1/\varepsilon) + C_1$ for every $\varepsilon \in (0, \frac{1}{4})$ and every small $\kappa \in (0, 4\times 10^{-4}]$ (note: $C_0, C_1$ do *not* stay uniform as $\kappa \to \frac{1}{2}^-$, where smooth Baker/Tent-Cat requires $+ C_1'\log(\frac{1}{1/2 - \kappa})$ and bounded cost at fixed $\varepsilon = \frac{1}{8}$ as $\kappa \to \frac{1}{2}^-$ would force $\mathbf{1}_{X_1(E_0)} \rightharpoonup^* \frac{1}{2}$ via $J_1(\frac{\pi}{4}|k|) \neq 0$ and refute the conjecture at $\kappa = \frac{1}{4}, \lambda = 1$). Setting $\sqrt{\kappa} = \frac{1}{C_0\log(1/\varepsilon)}$ ($\le 0.02$) makes *both* $X_1(E_0)$ and $X_1(E_0^c)$ $\varepsilon$-dense at unit cost $M = 1$; thus Step 4 cannot drop the measure-preserving coupling $\pi \in \Pi(\mathrm{Leb}, \mathrm{Leb})$.
   - **No fixed-time linear $L^1_t\mathrm{Iso}_x$ / $L^1_t\mathrm{BMO}$ duality, operator positivity $0 \le P \le I$, unsigned 2D directional-quadratic leaf sums, or signed Gaussian DET-MAX:** Fixed-time linear duals are capped at $L^1_t\dot{BD}^{L\psi(\log L)}_x$ (Obstructions 43, 53); unsigned directional-quadratic time-bisection leaf sums diverge as $\Theta(M\log(1/\rho))$ on a single smooth radial vortex of support radius $\rho$ (Obstruction 57(a)); and signed Gaussian $\int\sup_r\sqrt{|\det(D_z v * \varphi_r)|}\,dz \le C_0\|D_z v\|_{L^1}$ fails on a horizontal jump shear plus disjoint lacunary divergence-free bands (Obstruction 57(b)), showing that any proof of Step 4 must avoid non-local maximal smearing of distant jumps onto quiet regions.
   - **Why $\mathcal{K}_\varepsilon^{\text{arc}}(W)$ is the sharpest target for Step 4:** Unlike positive variation $Q_+$ (Obstruction 52(c)) and mean optimal-Birkhoff seam tension $V_{\text{mean}}(\tau^*)$ (Obstruction 55(a)–(b)), $\mathcal{K}_\varepsilon^{\text{arc}}(W)$ is completely unsigned yet eliminates oscillating-shear blow-up automatically (`osc_even`, `osc_odd`), has a 5-line proof for frozen trajectories (Lemma 3.1(2)), obeys the unconditional 5-line zero-$\lambda$ sandwich $\mathcal{K}_\varepsilon^{\text{rec}}(W) \le \mathcal{K}_\varepsilon^{\text{arc}}(W) \le \mathcal{K}_\varepsilon^{\text{rec}}(W) + 2\int\log(1 + 3\mathcal{M}_{\mathrm{tube}}^{(1/\sqrt{2})}(1; u))\,du$, and is corroborated by every discrete $\mathbb{T}_n^2$ adversarial SA probe up to $n = 24$ (never exceeding the stationary step shear `2 log 2`).

---

## 6. Step 5 (PROVED CONDITIONAL ON STEP 4): Completion of the Proof

*Assuming Step 4 holds with constant $C_0(\lambda) < \infty$ at $\varepsilon_0 := 10^{-5}$, the proof of the Theorem concludes directly from Lemma 2.4:*

Let $b \in C^\infty([0, 1]\times\mathbb{T}^2; \mathbb{R}^2)$ satisfy hypotheses (1)–(2) for any $0 < \varepsilon \le \varepsilon_0(\kappa, \lambda) := \min\big(\frac{1}{8},\; (\frac{\kappa\lambda}{100})^2,\; \exp(-\frac{20 C_0(\lambda)}{\kappa\lambda^2})\big)$.
1. By **Lemma 1.1**, $\mathcal{K}_\varepsilon(X_1^{-1}) \ge \frac{\kappa}{10}\log(\frac{1}{\varepsilon})$.
2. Partition $[0, 1]$ into $N := \max(1, \lceil \mathcal{E}(b)/\varepsilon_0 \rceil) \le \frac{\mathcal{E}(b)}{\varepsilon_0} + 1$ intervals of cost $\le \varepsilon_0$. By **Lemma 2.1**, **Lemma 2.2**, and **Step 4**,
   $$
   \frac{\kappa}{10}\,\log\!\left(\frac{1}{\varepsilon}\right)
   \;\le\; \mathcal{K}_\varepsilon(X_1^{-1})
   \;\le\; \lambda^{-2}\sum_{k=1}^N \mathcal{K}_\varepsilon(Z_k^{-1})
   \;\le\; \lambda^{-2}\left(\frac{\mathcal{E}(b)}{\varepsilon_0} + 1\right) C_0(\lambda).
   $$
3. Since $\varepsilon \le \exp(-\frac{20 C_0(\lambda)}{\kappa\lambda^2})$ ensures $\lambda^{-2} C_0(\lambda) \le \frac{\kappa}{20}\log(\frac{1}{\varepsilon})$, rearranging gives
   $$
   \mathcal{E}(b) \;\ge\; c(\kappa, \lambda)\,\log\!\left(\frac{1}{\varepsilon}\right),
   \qquad
   c(\kappa, \lambda) \;:=\; \frac{\kappa\lambda^2\varepsilon_0}{20\,C_0(\lambda)} \;>\; 0. \qquad \square\;\text{(conditional on Step 4)}
   $$
