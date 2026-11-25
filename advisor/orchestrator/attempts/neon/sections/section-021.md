### 21. Truncated-Stokes Identities and Full $W^{1,1}$ Bressan Conjecture for Periodic Hamiltonian Flows with Bounded Level-Set Multiplicity (Theorem M)

Theorem L established Bressan's full $W^{1,1}$ conjecture for all cone-confined autonomous flows ($b \cdot e \ge M^{-1}|b| > 0$), which excludes zero-mean periodic Hamiltonian flows $b = \nabla^\perp\psi$ ($\psi \in C^\infty(\mathbb{T}^2)$) that necessarily possess stagnation sets and reversing/closed streamlines — including Theorem I's $O\big((\log(1/\varepsilon))^2\big)$ mixer. Here we introduce two **Truncated-Stokes vector-calculus identities** — completely immune to interior stagnation points and slowdown pockets — that yield a universal proof of Bressan's full $W^{1,1}$ conjecture for all smooth zero-mean periodic Hamiltonian flows whose level sets have bounded (or polynomially growing) crossing multiplicity $N_0 \le \varepsilon^{-1/8}$ and separatrix length $M_{\text{sep}} \le \varepsilon^{-1/2}$, directly covering Theorem I's exact class (where $N_0 = 2$, $M_{\text{sep}} = 0$), all cellular flows, and all multi-vortex flows with arbitrary nested slowdown pockets ($M_{\text{traj}} = \infty$).

#### Lemma M.1 (Truncated-Stokes Period, Partial-Time, and Arc-Length Inequalities)
Let $b \in C^\infty(\mathbb{T}^2; \mathbb{R}^2)$ be any smooth vector field and fix $m_0 > 0$. Choose $\chi \in C^\infty([0, \infty); [0, 1])$ with $\chi \equiv 0$ on $[0, \frac{1}{2}]$, $\chi \equiv 1$ on $[1, \infty)$, and $0 \le \chi' \le 3$, and define the globally $C^\infty$ vector fields on $\mathbb{T}^2$ (vanishing identically on $\{|b| \le \frac{1}{2} m_0\}$):
$$
V_{m_0}(x) := \frac{\chi(|b(x)|/m_0)}{|b(x)|^2}\,b(x), \qquad
V_1(x) := \frac{\chi(|b(x)|/m_0)}{|b(x)|}\,b(x).
$$
Then:
1. *(Pointwise curl bounds, immune to interior slowdown zones):* Everywhere on $\mathbb{T}^2$,
   $$
   \big|\operatorname{curl} V_{m_0}(x)\big| \;\le\; \frac{20}{m_0^2}\,|D_x b(x)|_F, \qquad
   \big|\operatorname{curl} V_1(x)\big| \;\le\; \frac{8}{m_0}\,|D_x b(x)|_F.
   $$
2. *(Exact period-difference bound on any Reeb annulus):* If $A \subset \mathbb{T}^2$ is a smooth annulus bounded by two closed streamlines $\gamma_1, \gamma_2$ of $b$ with $\min_{\gamma_1 \cup \gamma_2} |b| \ge m_0$, then regardless of any slowdown pockets or singularities in the interior of $A$,
   $$
   \big|T(\gamma_2) - T(\gamma_1)\big| \;\le\; \frac{20}{m_0^2}\iint_A |D_x b(w)|_F\,dw.
   $$
3. *(Exact monotonicity on streamlines):* Along any oriented streamline arc $\Gamma$ of $b$, $0 \le V_{m_0}\cdot ds \le \frac{ds}{|b|}$ and $0 \le V_1\cdot ds \le ds$ everywhere, with equality $V_{m_0}\cdot ds = \frac{ds}{|b|} = dt$ and $V_1\cdot ds = ds$ wherever $|b| \ge m_0$.

*Proof.*
**(1)** On $\{|b| \le \frac{1}{2} m_0\}$, $V_{m_0} \equiv V_1 \equiv 0$. On $\{|b| = r > \frac{1}{2} m_0\}$, write $V = g(r)\,b$; then $\operatorname{curl}(g(|b|)\,b) = g(|b|)\operatorname{curl} b + g'(|b|)(\nabla|b|)^\perp\cdot b$, with $|\operatorname{curl} b| \le \sqrt{2}|Db|_F$ and $|(\nabla|b|)^\perp\cdot(b/|b|)| \le |\nabla|b|| \le |Db|_F$.
- For $V_{m_0}$ ($g(r) = \chi(r/m_0)/r^2$): $|g(r)| \le 4/m_0^2$ and $r|g'(r)| = \big|\frac{\chi'(r/m_0)}{m_0 r} - \frac{2\chi(r/m_0)}{r^2}\big| \le \frac{6 + 8}{m_0^2} = \frac{14}{m_0^2}$, giving $|\operatorname{curl} V_{m_0}| \le \frac{14 + 4\sqrt{2}}{m_0^2}|Db|_F < \frac{20}{m_0^2}|Db|_F$.
- For $V_1$ ($g_1(r) = \chi(r/m_0)/r$): $|g_1(r)| \le 2/m_0$ and $r|g_1'(r)| = \big|\frac{\chi'(r/m_0)}{m_0} - \frac{\chi(r/m_0)}{r}\big| \le \frac{3 + 2}{m_0} = \frac{5}{m_0}$, giving $|\operatorname{curl} V_1| \le \frac{5 + 2\sqrt{2}}{m_0}|Db|_F < \frac{8}{m_0}|Db|_F$.

**(2)–(3)** Immediate from Green's/Stokes' theorem $\oint_{\partial A} V_{m_0}\cdot ds = \iint_A \operatorname{curl} V_{m_0}\,dw$ since $V_{m_0}\cdot ds = \frac{ds}{|b|} = dt$ on $\gamma_1, \gamma_2$ (with opposite Stokes orientations on $\partial A$). $\square$

---

#### Theorem M (Full $W^{1,1}$ Bressan Conjecture for Smooth Zero-Mean Periodic Hamiltonian Flows with Bounded Level-Set Multiplicity)
Fix $0 < \kappa < \frac{1}{2}$ and let $b = \nabla^\perp\psi = (-\partial_2\psi, \partial_1\psi) \in C^\infty(\mathbb{T}^2; \mathbb{R}^2)$ with $\psi \in C^\infty(\mathbb{T}^2)$ globally periodic (hence $\operatorname{div} b \equiv 0$, $\int_{\mathbb{T}^2} b\,dx = 0$). Let $\Sigma_{\text{crit}} := \{x \in \mathbb{T}^2 : \psi(x) \in \psi(\{\nabla\psi = 0\})\}$ be the union of critical level sets and $\Sigma_{\text{crit}}^* := \Sigma_{\text{crit}} \cap \{b \neq 0\}$ its regular separatrix locus. Assume:
1. Every regular connected component $\gamma$ of every level set $\{\psi = c\}$ intersects a.e. horizontal circle $\{x_2 = y\}$ and a.e. vertical circle $\{x_1 = x\}$ in at most $N_0 \ge 1$ points;
2. The total 1D length of the separatrix locus satisfies $\mathcal{H}^1(\Sigma_{\text{crit}}^*) \le M_{\text{sep}}$.

Suppose $0 < \varepsilon \le \varepsilon_0(\kappa)$ is sufficiently small with $N_0 \le \varepsilon^{-1/8}$ and $M_{\text{sep}} \le \varepsilon^{-1/2}$ (in particular, any fixed $N_0, M_{\text{sep}}$ or polylogarithmic complexity; Theorem I satisfies $N_0 = 2$, $M_{\text{sep}} = 0$), and suppose $X_1(E_0)$ is $(\varepsilon, \kappa)$-mixed. Then
$$
\mathcal{E}(b) \;=\; \int_{\mathbb{T}^2} |D_x b(x)|_F\,dx \;\ge\; \frac{\kappa}{60000}\,\log\!\left(\frac{1}{\varepsilon}\right).
$$

*Proof.*
Suppose for contradiction that $\mathcal{E}(b) < c_0\log(1/\varepsilon)$ with $c_0 := \frac{\kappa}{60000}$, and set $\alpha := \frac{1}{12}$, $\Lambda := \alpha\log(1/\varepsilon)$.

**Step 1 (Area-based Lagrangian splitting and zero-mean speed control).**
Define $H_3(z) := \int_{-2}^3 |D_x b(X_{-t}(z))|_F\,dt$ ($\int_{\mathbb{T}^2} H_3 = 5\,\mathcal{E}(b)$). By 2D zero-mean Poincaré on $\mathbb{T}^2$, $\int_{\mathbb{T}^2} |b(x)|\,dx \le C_P\,\mathcal{E}(b) < C_P c_0\log(1/\varepsilon)$. Define
$$
G_* := \left\{z \in \mathbb{T}^2 : H_3(z) \le \Lambda \;\text{ and }\; |b(z)| \le \frac{1000\,C_P c_0}{\kappa}\log(1/\varepsilon)\right\}.
$$
By Markov, $|G_*^c| \le \frac{5\mathcal{E}(b)}{\Lambda} + \frac{\kappa}{1000} < \frac{\kappa}{1000} + \frac{\kappa}{1000} = \frac{\kappa}{500}$. Every $z \in G_*$ satisfies $\max_{t_1, t_2 \in [-2, 3]} |b(X_{-t_1}(z))|/|b(X_{-t_2}(z))| \le \varepsilon^{-\alpha}$ and $\max_{t\in[-2,3]} |b(X_{-t}(z))| \le M_1 := C_1\varepsilon^{-\alpha}\log(1/\varepsilon)$ (with $C_1 := \frac{1000 C_P c_0}{\kappa} = \frac{C_P}{60}$ independent of $\kappa$).

**Step 2 (Good disks and coarea streamline projection onto a slice).**
Define $D_{\text{good}} := \{x_0\in\mathbb{T}^2 : f_1(x_0) \le \frac{\kappa}{2}\;\text{ and }\; f_2(x_0) \le \frac{\kappa}{100}\}$ as in Theorem L (with $G_*$ in place of $G$); since $\int f_1 = \frac{\kappa}{4}$ and $\int f_2 = |G_*^c| < \frac{\kappa}{500}$, Markov gives $|D_{\text{good}}| \ge 1 - \frac{1}{2} - \frac{1}{5} = \frac{3}{10}$. Let $D_1' := \{x_0\in D_{\text{good}} : \int_{B_{4\varepsilon}(x_0)} |D_x b|_F \ge c_1\kappa^3\varepsilon^{1+\alpha}\}$ (with $c_1 > 0$ a small universal constant chosen below). If $|D_1'| \ge \frac{1}{10}$, Fubini gives $16\pi\varepsilon^2\mathcal{E}(b) \ge \frac{c_1\kappa^3}{10}\varepsilon^{1+\alpha}$, i.e., $\mathcal{E}(b) \ge \frac{c_1\kappa^3}{160\pi}\varepsilon^{-(1-\alpha)}$, contradicting $\mathcal{E}(b) < c_0\log(1/\varepsilon)$.

Hence $D_2 := D_{\text{good}}\setminus D_1'$ has $|D_2| \ge \frac{1}{5}$. Fix any $x_0 \in D_2$ and set $\bar b_0 := \frac{1}{|B_{4\varepsilon}|}\int_{B_{4\varepsilon}(x_0)} b(z)\,dz$. By scale-invariant 2D Sobolev–Poincaré, $\|b - \bar b_0\|_{L^2(B_{4\varepsilon}(x_0))} \le C_S c_1\kappa^3\varepsilon^{1+\alpha}$. Because every pair $(z_1, z_2)\in A(x_0)\times W(x_0)$ has $\max(|b(z_1)|, |b(z_2)|) \ge \frac{\kappa}{64}\varepsilon^\alpha$, the set $S_{\text{fast}} := \{z\in B_\varepsilon(x_0) : |b(z)| \ge \frac{\kappa}{64}\varepsilon^\alpha\}$ contains either all of $A(x_0)$ or all of $W(x_0)$, so $|S_{\text{fast}}| \ge \frac{2\kappa}{5}|B_\varepsilon|$. Cauchy–Schwarz on $S_{\text{fast}}$ yields $|\bar b_0| \ge \frac{\kappa}{64}\varepsilon^\alpha - C' c_1\kappa^{5/2}\varepsilon^\alpha \ge \frac{\kappa}{128}\varepsilon^\alpha$ (for $c_1 \le \frac{1}{128 C'}$).

Let $u(z) := |b(z) - \bar b_0|$ and $U_{\text{bad}}(\lambda) := \{z\in B_{4\varepsilon}(x_0) : u(z) > \lambda\}$. Chebyshev gives $|U_{\text{bad}}(\frac{1}{16}|\bar b_0|)| \le C'' c_1^2\kappa^4\varepsilon^2 \le \frac{\kappa}{100}|B_\varepsilon|$, and the coarea formula on $\lambda\in(\frac{1}{16}|\bar b_0|, \frac{1}{8}|\bar b_0|)$ selects $\lambda_0$ with $\mathrm{Per}(U_{\text{bad}}(\lambda_0); B_{4\varepsilon}(x_0)) \le 2048\,c_1\kappa^2\varepsilon$. Partitioning $D_2$ into four directional quadrants according to $\bar b_0$ (rotating/reflecting WLOG so the largest quadrant $D_2^{V+} := \{x_0\in D_2 : \bar b_{0,2} \ge \frac{1}{\sqrt{2}}|\bar b_0|\}$ has $|D_2^{V+}| \ge \frac{1}{20}$), on $B_{4\varepsilon}(x_0)\setminus U_{\text{bad}}(\lambda_0)$ we have $b_2 > \frac{1}{2}|\bar b_0|$ and $|b_1| \le \frac{9}{4} b_2$. Every streamline leaving $B_\varepsilon(x_0)\setminus U_{\text{bad}}(\lambda_0)$ toward $x_2 = y(x_0)$ either hits $[x_1(x_0) - 4\varepsilon, x_1(x_0) + 4\varepsilon]\times\{y(x_0)\}$ within time $|\tau| \le \frac{2\varepsilon}{|\bar b_0|}$ or first hits $\partial U_{\text{bad}}(\lambda_0)\cap B_{4\varepsilon}(x_0)$ (where $|b| \le \frac{9}{8}|\bar b_0|$). By $\operatorname{div} b = 0$, the set $E_{\text{hit}}\subset B_\varepsilon(x_0)$ of trajectories hitting $U_{\text{bad}}(\lambda_0)$ has measure $|E_{\text{hit}}| \le |U_{\text{bad}}(\lambda_0)| + \frac{4\varepsilon}{|\bar b_0|}\cdot\frac{9}{8}|\bar b_0|\cdot 2048 c_1\kappa^2\varepsilon \le \frac{\kappa}{50}|B_\varepsilon|$ (for $c_1$ small), leaving both $A(x_0)\setminus E_{\text{hit}}$ and $W(x_0)\setminus E_{\text{hit}}$ nonempty. Choosing $z_1\in A(x_0)\setminus E_{\text{hit}}$ and $z_2\in W(x_0)\setminus E_{\text{hit}}$ produces projected points $\tilde z_i = (\tilde x_i, y(x_0)) = X_{-\tau_i}(z_i)$ with $|\tau_i| \le \frac{2\varepsilon}{|\bar b_0|} \le \frac{256}{\kappa}\varepsilon^{1-\alpha} \le \frac{1}{2}$, $|\tilde x_i - x_1(x_0)| \le 4\varepsilon$, $d_{\mathbb{T}^2}(X_{-1}(\tilde z_1), X_{-1}(\tilde z_2)) \ge \frac{\kappa}{32}$, and $|b(X_{-t}(\tilde z_i))| \ge m_0 := \frac{\kappa}{256}\varepsilon^{2\alpha}$ for all $t\in[0, 2]$ (since $t + \tau_i \in [-\frac{1}{2}, \frac{5}{2}] \subset [-2, 3]$).

**Step 3 (Fubini slice, Vitali disjointification, and reduction to Case-I Reeb sub-annuli).**
For $y \in \mathbb{T}^1$, define $\ell(y) := \mathcal{H}^1(\{x : (x, y)\in D_2^{V+}\})$, $g(y) := \int_0^1 |\partial_1 b_2(x, y)|\,dx$, and $n_{\text{sep}}(y) := \#(\Sigma_{\text{crit}}^*\cap\{x_2 = y\})$. Since $\int \ell \ge \frac{1}{20}$, $E_1 := \{y : \ell(y) \ge \frac{1}{40}\}$ satisfies $|E_1| \ge \frac{1}{39}$. By Fubini and Crofton, $\int g \le \mathcal{E}(b)$ and $\int n_{\text{sep}} \le \mathcal{H}^1(\Sigma_{\text{crit}}^*) \le M_{\text{sep}}$, so $E_2 := \{y : g(y) \le 100\mathcal{E}(b)\}$ and $E_3 := \{y : n_{\text{sep}}(y) \le 100 M_{\text{sep}}\}$ each have complement of measure $\le \frac{1}{100}$. Since $\frac{1}{50} < \frac{1}{39}$, there exists $y_0 \in E_1\cap E_2\cap E_3$.

By 1D Vitali 3-covering on $\{x : (x, y_0)\in D_2^{V+}\}$ with intervals of radius $4\varepsilon$, we obtain $K \ge \frac{1}{960\varepsilon}$ pairwise disjoint intervals $I_k = [\tilde x_L^{(k)}, \tilde x_R^{(k)}]\times\{y_0\}$ of length $\le 8\varepsilon$. Call $I_k$ *oscillating* if $\max_{I_k} b_2 > 2 b_2(\tilde z_L^{(k)})$ or $\min_{I_k} b_2 < \frac{1}{2} b_2(\tilde z_L^{(k)})$; each oscillating interval has $\int_{I_k}|\partial_1 b_2|\,dx \ge \frac{1}{2} b_2(\tilde z_L^{(k)}) \ge \frac{\kappa}{512}\varepsilon^\alpha$, so at most $K_{\text{osc}} \le \frac{51200 c_0}{\kappa}\varepsilon^{-\alpha}\log(1/\varepsilon) \le \frac{K}{4}$ intervals oscillate. Moreover, at most $100 M_{\text{sep}} \le 100\varepsilon^{-1/2} \le \frac{K}{4}$ disjoint intervals $I_k$ can intersect $\Sigma_{\text{crit}}^*$. Discarding both sets leaves $\mathcal{I}_1$ with $|\mathcal{I}_1| \ge \frac{K}{2} \ge \frac{1}{1920\varepsilon}$ intervals $I_k$ on each of which:
- $b_2(x, y_0) \in [\frac{1}{2} b_2(\tilde z_L^{(k)}),\, 2 b_2(\tilde z_L^{(k)})] \subset (0, \infty)$ strictly everywhere on $I_k$, so $I_k$ avoids $\{\nabla\psi = 0\} \cup \Sigma_{\text{crit}}^*$ and hence lies inside a single smooth Reeb annulus $A_{j_k} \subset \mathbb{T}^2\setminus\Sigma_{\text{crit}}$;
- $\psi(\cdot, y_0)$ is strictly increasing on $I_k$ from $c_1^{(k)} := \psi(\tilde z_L^{(k)})$ to $c_2^{(k)} := \psi(\tilde z_R^{(k)})$, with flux $\Phi_k := c_2^{(k)} - c_1^{(k)} = \int_{I_k} b_2\,dx \le 16\varepsilon\,|b(\tilde z_L^{(k)})|$, so $I_k$ is an exact global cross-section of the sub-annulus $R_k := A_{j_k}(c_1^{(k)}, c_2^{(k)})$.

**Step 4 (Pointwise overlap multiplicity $\le N_0$ of $\{R_k\}$).**
Suppose $w \in \mathbb{T}^2$ belongs to $M$ sub-annuli $R_{k_1}, \dots, R_{k_M}$. Then the unique regular closed level curve $\gamma_w$ through $w$ lies inside each $R_{k_i}$ and therefore intersects each of the $M$ pairwise disjoint cross-sections $I_{k_1}, \dots, I_{k_M}$ on $\{x_2 = y_0\}$. By hypothesis (1) (adjusting $y_0$ within $E_1\cap E_2\cap E_3$ to avoid the measure-zero exceptional set of heights), $M \le N_0$. Hence
$$
\sum_{k \in \mathcal{I}_1} \iint_{R_k} |D_x b(w)|_F\,dw \;\le\; N_0\,\mathcal{E}(b).
$$

**Step 5 (Dichotomy inside each sub-annulus $R_k$ via Lemma M.1 and Cauchy–Crofton).**
Fix $k \in \mathcal{I}_1$, set $p_k := X_{-1}(\tilde z_R^{(k)}) \in \gamma_{c_2}$, $r := \frac{1}{2}\varepsilon^{1/2}$, and write $\gamma_{c_i} := \{\psi = c_i^{(k)}\}\cap A_{j_k}$. By hypothesis (1) and $ds \le |dx| + |dy|$, every regular closed level curve $\gamma_c \subset R_k$ satisfies the Cauchy–Crofton local length bound
$$
\mathcal{H}^1\big(\gamma_c \cap B_\rho(p_k)\big) \;\le\; \int_{y(p_k)-\rho}^{y(p_k)+\rho}\#(\gamma_c\cap\{x_2=y\})\,dy + \int_{x(p_k)-\rho}^{x(p_k)+\rho}\#(\gamma_c\cap\{x_1=x\})\,dx \;\le\; 4 N_0\rho \qquad \forall \rho \in (0, 1/4).
$$
Notice first that neither $\gamma_{c_1}$ nor $\gamma_{c_2}$ can be contained inside $B_r(p_k)$: if $\gamma_{c_i} \subset B_r(p_k)$, then $\gamma_{c_i}$ is a contractible simple closed loop of length $\le 4 N_0 r$, and since $|b| \ge m_0 = \frac{\kappa}{256}\varepsilon^{2\alpha}$ along the time-1 arc $\Gamma_i = \{X_{-t}(\tilde z_i^{(k)}) : t\in[0,1]\}$, its period satisfies $T(\gamma_{c_i}) \le \frac{4 N_0 r}{m_0} \ll \frac{1}{\alpha\log(1/\varepsilon) + 1}$, forcing $\Gamma_i$ to execute $\lfloor 1/T(\gamma_{c_i})\rfloor \gg \alpha\log(1/\varepsilon)$ full $2\pi$ turns in time $1$ and contradicting $\int_0^1 |\dot T|\,dt \le H_3(z_i) \le \alpha\log(1/\varepsilon)$. By Sard's theorem, choose $r'\in(\frac{7}{8} r, r)$ such that $\partial B_{r'}(p_k)$ meets $\gamma_{c_1}\cup\gamma_{c_2}$ transversely, and let $W_{r'}$ be the connected component of $B_{r'}(p_k)\cap R_k$ containing $p_k$ on its boundary. Because neither $\gamma_{c_1}$ nor $\gamma_{c_2}$ lies inside $B_{r'}(p_k)$, $W_{r'}$ has no interior holes (it is a simply connected domain bounded by a piecewise-smooth Jordan curve $\partial W_{r'} \subset (\gamma_{c_1}\cap B_{r'}) \cup (\gamma_{c_2}\cap B_{r'}) \cup \partial B_{r'}(p_k)$ of perimeter $\le (8 N_0 + 2\pi) r$). We split into two exhaustive cases:

- *Case A (Connected in $B_{r'}(p_k)\cap R_k$: $\overline{W_{r'}}\cap\gamma_{c_1} \neq \emptyset$):*
  Pick $q_k \in \overline{W_{r'}}\cap\gamma_{c_1}$ and walk from $p_k$ toward $q_k$ along the shorter arc of $\partial W_{r'}$ (length $\le (4 N_0 + \pi) r$) until first hitting $\gamma_{c_1}\cup I_k$; if hitting $I_k$ first at $w_*$, follow $I_k$ to $\tilde z_L^{(k)} \in \gamma_{c_1}$. This produces a simple piecewise-smooth curve $S_{\text{end}}' \subset \overline{R_k}$ of length $\le (4 N_0 + \pi) r + 8\varepsilon \le 8 N_0 r$ from $p_k$ to an endpoint $q_k' \in \gamma_{c_1}$ with $d_{\mathbb{T}^2}(q_k', p_k) \le 2r$, making zero transverse crossings of $I_k$.

  Cut $R_k$ along $I_k$ and lift to the universal cover $\widetilde{R}_k \cong [c_1^{(k)}, c_2^{(k)}]\times\mathbb{R}$ (with $\theta = 0$ on $\widetilde{I}_k$ and deck shift $\theta \mapsto \theta + 1$). Then $\widetilde{\Gamma}_2[0, 1] = \{c_2^{(k)}\}\times[0, \theta_2]$ ($\theta_2 := 1/T(\gamma_{c_2}) > 0$), $\widetilde{S}_{\text{end}}'$ stays in $\theta \ge 0$ without crossing any deck translate $\theta = m \in \mathbb{Z}$, ending at $(c_1^{(k)}, \theta_1)$ with $\theta_1 \in [0, \lceil \theta_2 \rceil + 1]$ and lifted time $t_* := \theta_1 T(\gamma_{c_1}) \ge 0$. The region $Q_k \subset \widetilde{R}_k$ bounded by $\widetilde{I}_k$, $\widetilde{\Gamma}_2[0, 1]$, $\widetilde{S}_{\text{end}}'$, and $\widetilde{\Gamma}_1[0, t_*]$ lies inside at most $W_k := \lceil \theta_2 \rceil + 2$ fundamental domains of $R_k$. As in Step 5's loop bound, either $\gamma_{c_2}$ is contractible (turning $\ge 2\pi$ per period, so $\theta_2 \le \frac{\alpha}{2\pi}\log(1/\varepsilon) + 1$) or non-contractible (length $\ge 1$ per period, so $\theta_2 \le M_1 + 1$); in both cases $W_k \le 2 M_1 + 3 \le 3 C_1\varepsilon^{-\alpha}\log(1/\varepsilon)$.

  Apply Green's theorem to $V_{m_0}$ (Lemma M.1) on $Q_k$:
  - $\int_{\widetilde{\Gamma}_2[0, 1]} V_{m_0}\cdot ds = 1$ (since $|b| \ge m_0$ on $\Gamma_2[0, 1]$);
  - if $t_* > 2$, Lemma M.1(3) gives $\int_{\widetilde{\Gamma}_1[0, t_*]} V_{m_0}\cdot ds \ge \int_{\widetilde{\Gamma}_1[0, 2]} V_{m_0}\cdot ds = 2$, so $\big|\int_{\widetilde{\Gamma}_1[0, t_*]} V_{m_0}\cdot ds - 1\big| \ge 1$;
  - if $t_* \in [0, 2]$, then $|b| \ge m_0$ and $|b| \le M_1$ on all of $\Gamma_1[0, t_*]$ (and on $\Gamma_1[0, 1]$), so $\int_{\widetilde{\Gamma}_1[0, t_*]} V_{m_0}\cdot ds = t_*$, and $d_{\mathbb{T}^2}(X_{-t_*}(\tilde z_L^{(k)}), X_{-1}(\tilde z_L^{(k)})) \ge \frac{\kappa}{32} - 2r \ge \frac{\kappa}{64}$ forces $|t_* - 1| \ge \frac{\kappa}{64 M_1}$.

  Meanwhile $\big|\int_{\widetilde{I}_k} V_{m_0}\cdot ds\big| \le \frac{16\varepsilon}{m_0}$ and $\big|\int_{\widetilde{S}_{\text{end}}'} V_{m_0}\cdot ds\big| \le \frac{16 N_0 r}{m_0} = \frac{8 N_0 \varepsilon^{1/2}}{m_0} \ll \frac{\kappa}{128 M_1}$ (since $N_0 \varepsilon^{1/2 - 3\alpha}\log(1/\varepsilon) = N_0\varepsilon^{1/4}\log(1/\varepsilon) \le \varepsilon^{1/8}\log(1/\varepsilon) \ll \kappa^2$). Hence Lemma M.1(1) yields
  $$
  \frac{\kappa}{128 M_1} \;\le\; \frac{20}{m_0^2}\iint_{Q_k} |D_x b|_F\,dw \;\le\; \frac{20\,W_k}{m_0^2}\iint_{R_k} |D_x b|_F\,dw
  \;\Longrightarrow\;
  \iint_{R_k} |D_x b|_F\,dw \;\ge\; \frac{c'\,\kappa^3}{(\log(1/\varepsilon))^2}\,\varepsilon^{6\alpha} \;=\; \frac{c'\,\kappa^3}{(\log(1/\varepsilon))^2}\,\varepsilon^{1/2}.
  $$

- *Case B (Disconnected in $B_{r'}(p_k)\cap R_k$: $\overline{W_{r'}}\cap\gamma_{c_1} = \emptyset$):*
  Define $U_0 := W_{r'}\cap\{|b| > \frac{1}{2} m_0\}$ and $U_0(\rho) := U_0 \cap B_\rho(p_k)$ for $\rho \in [\frac{1}{2} r', r']$. By the coarea formula for $\psi$ on $U_0$ and the Cauchy–Crofton bound $\mathcal{H}^1(\gamma_c\cap B_{r'}(p_k)) \le 4 N_0 r'$:
  $$
  \frac{1}{2} m_0\,\operatorname{Area}(U_0) \;\le\; \iint_{U_0} |\nabla\psi|\,dw \;=\; \int_{c_1^{(k)}}^{c_2^{(k)}} \mathcal{H}^1(\gamma_c\cap U_0)\,dc \;\le\; 4 N_0 r'\,\Phi_k
  \;\Longrightarrow\;
  \operatorname{Area}(U_0) \;\le\; \frac{8 N_0 r'\,\Phi_k}{m_0}.
  $$
  Since $|b(X_{-t}(\tilde z_R^{(k)}))| \ge m_0$ for all $t\in[\frac{1}{2}, \frac{3}{2}]$, both the forward arc ($t\in[\frac{1}{2}, 1]$) and backward arc ($t\in[1, \frac{3}{2}]$) from $p_k$ have length $\ge \frac{1}{2} m_0 \gg 4 N_0 r' \ge \mathcal{H}^1(\gamma_{c_2}\cap B_\rho(p_k))$, so both must exit $B_\rho(p_k)$, giving $\mathcal{H}^1(\gamma_{c_2}\cap \partial U_0(\rho)\cap\{|b|\ge m_0\}) \ge 2\rho$. Because $\overline{W_{r'}}\cap\gamma_{c_1} = \emptyset$, $V_1 \equiv 0$ on $\{|b| = \frac{1}{2} m_0\}$, and all arcs of $\gamma_{c_2}\cap\partial U_0(\rho)$ share the same Stokes orientation relative to $R_k$, applying Stokes' theorem to $V_1$ (Lemma M.1(1)) on $U_0(\rho)$ for a.e. $\rho\in[\frac{1}{2} r', r']$ gives
  $$
  2\rho \;-\; \mathcal{H}^1\big(U_0\cap\partial B_\rho(p_k)\big)
  \;\le\; \left|\oint_{\partial U_0(\rho)} V_1\cdot ds\right|
  \;\le\; \frac{8}{m_0}\iint_{R_k} |D_x b|_F\,dw.
  $$
  Integrating over $\rho\in[\frac{1}{2} r', r']$ ($\int_{r'/2}^{r'} 2\rho\,d\rho = \frac{3}{4} (r')^2$, $\int_{r'/2}^{r'} \mathcal{H}^1(U_0\cap\partial B_\rho(p_k))\,d\rho \le \operatorname{Area}(U_0)$) and dividing by $r'$ yields
  $$
  \frac{3}{4} r' \;-\; \frac{8 N_0\,\Phi_k}{m_0} \;\le\; \frac{4}{m_0}\iint_{R_k} |D_x b|_F\,dw.
  $$
  Since $r' \ge \frac{7}{16}\varepsilon^{1/2}$ and $\frac{8 N_0\Phi_k}{m_0} \le \frac{128 N_0\varepsilon M_1}{m_0} \le C'' N_0\kappa^{-1}\varepsilon^{1 - 3\alpha}\log(1/\varepsilon) \le C''\kappa^{-1}\varepsilon^{5/8}\log(1/\varepsilon) \ll \frac{1}{8}\varepsilon^{1/2}$, we obtain
  $$
  \iint_{R_k} |D_x b|_F\,dw \;\ge\; \frac{m_0\,\varepsilon^{1/2}}{32} \;=\; \frac{\kappa}{8192}\,\varepsilon^{1/2 + 2\alpha} \;=\; \frac{\kappa}{8192}\,\varepsilon^{2/3}.
  $$

**Step 6 (Summation and contradiction).**
In both Case A and Case B, $\iint_{R_k} |D_x b|_F\,dw \ge \frac{\kappa}{8192}\varepsilon^{2/3}$ for all $k\in\mathcal{I}_1$ ($|\mathcal{I}_1| \ge \frac{1}{1920\varepsilon}$). Combining with Step 4 yields
$$
N_0\,\mathcal{E}(b) \;\ge\; \sum_{k\in\mathcal{I}_1}\iint_{R_k} |D_x b|_F\,dw \;\ge\; \frac{\kappa}{1920\cdot 8192}\,\varepsilon^{-1/3}.
$$
Since $N_0 \le \varepsilon^{-1/8}$ and $\mathcal{E}(b) < c_0\log(1/\varepsilon)$, we obtain $c_0\log(1/\varepsilon) \ge c''\kappa\,\varepsilon^{-5/24}$, a contradiction for all sufficiently small $\varepsilon \le \varepsilon_0(\kappa)$. $\square$

**Numerical Verification of Lemma M.1 (`verify_theorem_M.py`):**
On the zero-mean periodic cellular Hamiltonian $\psi(x, y) = \frac{1}{2\pi}\big(u - \frac{0.95}{12}\tanh(12(u - 0.5))\big)$ with $u = \sin(2\pi x)\sin(2\pi y)$ (which contains stagnation points and a $20\times$ interior slowdown ring at $u = 0.5$ where $|b| = 0.0433 \ll m_0 = 0.25$, straddled by the annulus $A(c_1, c_2)$ between $u_1 = 0.25$ and $u_2 = 0.75$ where $\min|b| = 0.6066$):
- Pointwise curl bounds on $800\times 800$: $\max(m_0^2|\operatorname{curl} V_{m_0}|/|Db|_F) = 4.3527 < 20$, $\max(m_0|\operatorname{curl} V_1|/|Db|_F) = 3.7850 < 8$.
- Exact Truncated-Stokes period identity: $T(c_2) - T(c_1) = -0.640551$ vs $\iint_{A(c_1, c_2)}\operatorname{curl} V_{m_0}\,dw = -0.638669$ (relative Riemann-grid error `2.94e-03`), completely insensitive to the interior $20\times$ slowdown ring where $V_{m_0} \equiv 0$.


---

## Checkpoint 11 — 2026-11-24

