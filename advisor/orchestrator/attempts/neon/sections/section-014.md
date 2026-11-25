### 14. Smooth Autonomous Hamiltonian Mixing at Polylogarithmic Cost $O\big((\log(1/\varepsilon))^2\big)$ (Theorem I)

Standard autonomous divergence-free mixers on $\mathbb{T}^2$ (straight/tilted shears, vortices, cellular flows) require $\mathcal{E}(b) \gtrsim 1/\varepsilon$ because trajectories are confined to 1D level sets of the streamfunction and cannot undergo time-dependent folding. The following theorem refutes any polynomial lower bound for autonomous flows: by routing streamlines through a fractal hierarchy of $2\times 2$ nested slowdown pockets where velocity scales proportionally to pocket size ($V_j \asymp a_j \asymp 2^{-j}$), the $W^{1,1}$ cost per pocket scales as $V_j a_j \asymp 4^{-j}$ (canceling the $4^j$ pocket count), while the pocket transit time $a_j / V_j \asymp 1$ remains scale-invariant down to scale $\varepsilon$.

#### Theorem I (Smooth Autonomous Divergence-Free and Hamiltonian Mixing at Polylogarithmic Cost)
For every $0 < \kappa < \frac{1}{2}$, there exist constants $C(\kappa) > 0$ and $\varepsilon_0(\kappa) > 0$ such that for every $0 < \varepsilon \le \varepsilon_0(\kappa)$, there exists a time-independent (autonomous) smooth Hamiltonian vector field $b = \nabla^\perp\psi = (-\partial_2\psi, \partial_1\psi) \in C^\infty(\mathbb{T}^2; \mathbb{R}^2)$ with $\psi \in C^\infty(\mathbb{T}^2)$ globally periodic (hence $\operatorname{div} b \equiv 0$, $\det DX_t \equiv 1$, and $\int_{\mathbb{T}^2} b\,dx = 0$) whose time-1 flow $X_1$ mixes $E_0 = \{(x_1, x_2)\in\mathbb{T}^2 : 0 < x_2 < 1/2\}$ at scale $\varepsilon$ with parameter $\kappa$:
$$
\kappa |B_\varepsilon(x)| \;\le\; |B_\varepsilon(x) \cap X_1(E_0)| \;\le\; (1 - \kappa)|B_\varepsilon(x)| \qquad \forall\, x\in\mathbb{T}^2,
$$
and satisfies the polylogarithmic $W^{1,1}$ energy bound
$$
\mathcal{E}(b) = \int_{\mathbb{T}^2} |D_x b(x)|\,dx \;\le\; C(\kappa)\,\big(\log(1/\varepsilon)\big)^2.
$$

*Proof.* Set $\gamma_0 := \frac{1}{2} - \kappa \in (0, \frac{1}{2})$. We first construct a smooth $1/2$-periodic-in-$x_2$ upward divergence-free flow on $[0, 1/2]\times\mathbb{T}^1$ (which already yields a non-zero-mean autonomous mixer on $\mathbb{T}^2$ by stacking two identical columns), and in Step 6 embed it with its odd mirror into a globally periodic Hamiltonian $\psi \in C^\infty(\mathbb{T}^2)$ with $\int_{\mathbb{T}^2} b = 0$.

**Step 1 (Single-cell flat-top bypass building block).** Fix an odd-symmetric smooth monotone transition function $\chi \in C^\infty(\mathbb{R}; [0, 1])$ with $\chi(t) = 0$ for $t \le 0$, $\chi(t) = 1$ for $t \ge 1$, and $\chi(1 - t) = 1 - \chi(t)$ (hence $\int_0^1 \chi(t)\,dt = \frac{1}{2}$). Fix parameters $0 < \eta \le \frac{1}{16}$ and $0 < \delta \le \frac{\eta}{10}$.

Define the vertical bump $\beta_\eta \in C^\infty([0, 1]; [0, 1])$ by
$$
\beta_\eta(v) := \chi\!\left(\frac{v - \eta/4}{3\eta/4}\right)\!\left(1 - \chi\!\left(\frac{v - (1 - \eta)}{3\eta/4}\right)\right).
$$
Then $\beta_\eta \equiv 0$ on $[0, \eta/4]\cup[1 - \eta/4, 1]$, $\beta_\eta \equiv 1$ on $[\eta, 1 - \eta]$, $\int_0^1 |\beta_\eta'(v)|\,dv = 2$, and $\int_0^1 |\beta_\eta''(v)|\,dv = \frac{8}{3\eta}\|\chi''\|_{L^1([0,1])}$.

Next, set $u_L := 3\delta$, $u_A := 1 - 2\eta + 3\delta$, $u_2 := u_A + \delta$, $u_3 := 1 - 2\delta$, $u_B := 1 - \delta$ (strictly ordered since $2\eta - 6\delta \ge \frac{7}{5}\eta > 0$), and define positive constants
$$
m := \frac{\frac{1}{2} - \frac{5}{8}\delta}{1 - 2\eta + \frac{19}{8}\delta} \in \Big(\frac{1}{2},\, \frac{4}{7}\Big), \qquad
M_{\text{peak}} := \frac{\frac{1}{2} - \frac{3 + m}{2}\delta}{2\eta - 5\delta} \in \Big[\frac{1}{4\eta},\, \frac{1}{3\eta}\Big].
$$
(For $\eta \le \frac{1}{16}$ and $\delta \le \frac{\eta}{10}$, $\frac{1/2 - 2\delta}{2\eta - 5\delta} \ge \frac{1}{4\eta} \iff 5\delta \ge 8\eta\delta$, which holds identically; and $2\eta - 5\delta \ge \frac{3}{2}\eta$ gives $M_{\text{peak}} \le \frac{1}{3\eta}$.) Define $h_0 \in C^\infty([0, 1])$ with $h_0(0) = 0$ by specifying its smooth derivative $h_0' > 0$ piecewise on $[0, 1]$:
$$
h_0'(u) := \begin{cases}
1, & u \in [0,\, \delta/4] \cup [1 - \delta,\, 1], \\
1 - (1 - m)\,\chi\!\left(\frac{u - \delta/4}{3\delta/4}\right), & u \in [\delta/4,\, \delta], \\
m, & u \in [\delta,\, u_A], \\
m + (M_{\text{peak}} - m)\,\chi\!\left(\frac{u - u_A}{\delta}\right), & u \in [u_A,\, u_2], \\
M_{\text{peak}}, & u \in [u_2,\, u_3], \\
1 + (M_{\text{peak}} - 1)\,\chi\!\left(\frac{u_B - u}{\delta}\right), & u \in [u_3,\, u_B].
\end{cases}
$$
Using $\int_0^1 \chi = \frac{1}{2}$, direct integration yields:
- $h_0(\delta) = \frac{5 + 3m}{8}\delta$ and $h_0(u_L) = \frac{5 + 19m}{8}\delta \in (\frac{3}{2}\delta, 2\delta)$;
- $h_0(u_A) = \frac{5 + 3m}{8}\delta + m(1 - 2\eta + 2\delta) = \frac{1}{2}$ identically;
- $h_0(u_B) = \frac{1}{2} + \frac{m + M_{\text{peak}}}{2}\delta + M_{\text{peak}}(2\eta - 6\delta) + \frac{1 + M_{\text{peak}}}{2}\delta = 1 - \delta$, so $h_0(u) \equiv u$ on $[0, \delta/4] \cup [1 - \delta, 1]$, and $h_0(1) = 1$ identically;
- $h_0'(u) \ge m > \frac{1}{2}$ everywhere on $[0, 1]$, $0 \le u - h_0(u) \le \frac{1}{2}$ everywhere on $[0, 1]$, and $h_0''(u) \equiv 0$ outside the spatial transition union $Z_{\text{tr}} := [\delta/4, \delta] \cup [u_A, u_2] \cup [u_3, u_B]$ of total width $< 3\delta$.
- Because $h_0'$ is monotone on each of its three transitions ($1 \downarrow m \uparrow M_{\text{peak}} \downarrow 1$), its exact total variation is **independent of $\delta$**:
  $$
  \int_0^1 |h_0''(u)|\,du = (1 - m) + (M_{\text{peak}} - m) + (M_{\text{peak}} - 1) = 2(M_{\text{peak}} - m) \;\le\; \frac{2}{3\eta}.
  $$

Set $h_1(u) := 1 - h_0(1 - u)$ and define $\Phi_q(u, v) := u + \beta_\eta(v)\big(h_q(u) - u\big)$ on $[0, 1]^2$ for $q \in \{0, 1\}$. Then:
1. $\Phi_q(u, v) \equiv u$ on an open neighborhood of the entire boundary $\partial([0, 1]^2)$;
2. $\partial_u \Phi_q(u, v) = (1 - \beta_\eta(v)) + \beta_\eta(v) h_q'(u) \ge m > \frac{1}{2}$ everywhere on $[0, 1]^2$;
3. On the interior square pocket $D_0 := [u_L, u_A] \times [\eta, 1 - \eta]$ (for $q = 0$) and $D_1 := [1 - u_A, 1 - u_L] \times [\eta, 1 - \eta]$ (for $q = 1$), each of exact side length $1 - 2\eta$, $\Phi_q$ is **strictly linear** in $u$ and independent of $v$: $\Phi_0(u, v) = h_0(u_L) + m(u - u_L)$ on $D_0$ (flux $[h_0(u_L), \frac{1}{2}]$) and $\Phi_1(u, v) = \frac{1}{2} + m(u - (1 - u_A))$ on $D_1$ (flux $[\frac{1}{2}, 1 - h_0(u_L)]$);
4. The Frobenius $L^1$ Hessian norm satisfies, completely independently of $\delta$,
   $$
   \iint_{[0,1]^2} |D^2\Phi_q(u, v)|_F\,du\,dv
   \;\le\; \int_0^1 |h_q''|\,du + \sqrt{2}\int_0^1 |\beta_\eta'|\int_0^1 |h_q' - 1| + \int_0^1 |\beta_\eta''|\int_0^1 |h_q(u) - u|
   \;\le\; \frac{2 + 4\|\chi''\|_{L^1}}{3\eta} + 4\sqrt{2}
   \;=:\; \frac{C_\chi}{\eta}.
   $$

**Step 2 ($K$-level recursive pocket hierarchy and exact $W^{1,1}$ cost).** Start from a single Level-0 square $Q^{(0)} := [x_0, x_0 + a_0] \times [y_0, y_0 + a_0]$ of side $a_0 \in (\frac{1}{4}, \frac{1}{2}]$ carrying uniform vertical flow $\psi^{(0)}(x_1, x_2) = \psi_0 + V_0(x_1 - x_0)$ (speed $V_0 > 0$, flux $\Delta\psi_0 = V_0 a_0$).

Recursively for levels $j = 1, \dots, K$, subdivide each Level-$(j-1)$ linear square $D_\beta^{(j-1)} = [x_L, x_L + a_{j-1}]\times[y_B, y_B + a_{j-1}]$ (side $a_{j-1}$, incoming vertical speed $V_{j-1}$, incoming flux $\Delta\psi_{j-1} = V_{j-1} a_{j-1}$) into $2 \times 2$ equal cells $Q_{p,q}^{(j)}$ ($p, q \in \{0, 1\}$) of side $a_{j-1}/2$. In local coordinates $(u, v) \in [0, 1]^2$ on $Q_{p,q}^{(j)}$, replace the linear streamfunction by
$$
\psi(x_1, x_2) := \psi_L + V_{j-1}\frac{a_{j-1}}{2}\big(p + \Phi_q(u, v)\big).
$$
Because $\Phi_q(u, v) \equiv u$ near $\partial([0, 1]^2)$, $\psi$ glues $C^\infty$-smoothly across all cell boundaries. Inside each cell $Q_{p,q}^{(j)}$, the interior pocket $D_{p,q}^{(j)}$ is an exact square of side
$$
a_j = \frac{1 - 2\eta}{2}\,a_{j-1} = a_0\left(\frac{1 - 2\eta}{2}\right)^j
$$
carrying exact linear streamfunction with uniform vertical speed $V_j = m\,V_{j-1} = m^j V_0$ and flux
$$
\Delta\psi_j = V_j a_j = \frac{m(1 - 2\eta)}{2}\,\Delta\psi_{j-1} \;\le\; \frac{1}{4}\,\Delta\psi_{j-1}
\quad \Big(\text{since } m(1-2\eta) = \frac{1}{2} - h_0(u_L) < \frac{1}{2}\Big).
$$
The $W^{1,1}$ Hessian cost of Level $j$ across all $4^{j-1} \cdot 4 = 4^j$ Level-$j$ cells is therefore **uniformly bounded independent of $j$**:
$$
\mathcal{E}_j := \sum_{\text{all } 4^j \text{ cells}} \iint_{Q_{p,q}^{(j)}} |D^2\psi|_F\,dx
\;\le\; 4^j \cdot \left(V_{j-1}\frac{a_{j-1}}{2}\right)\frac{C_\chi}{\eta}
\;=\; 2 \cdot 4^{j-1}\Delta\psi_{j-1}\cdot \frac{C_\chi}{\eta}
\;\le\; \frac{2 C_\chi V_0 a_0}{\eta}.
$$
Moreover, the transit time through each Level-$j$ pocket is
$$
T_j := \frac{a_j}{V_j} = \frac{a_0}{V_0}\left(\frac{1 - 2\eta}{2 m}\right)^j,
\qquad
(1 - 2\eta)^2 \;\le\; \frac{1 - 2\eta}{2 m} = (1 - 2\eta)\frac{1 - 2\eta + \frac{19}{8}\delta}{1 - \frac{5}{4}\delta} \;\le\; 1 - 3\eta < 1.
$$

**Step 3 (Level-$K$ $M$-speed phase splitter).** Fix integers $M := \lceil \frac{40}{\gamma_0} \rceil$ and $N_0 := \lceil \frac{100 M}{\gamma_0} \rceil$, set $\bar N := N_0 + \frac{M - 1}{2 M}$, $\sigma := \frac{\gamma_0}{100 M}$, and define the $M$ symmetric relative speeds
$$
\alpha_r := \frac{N_0 + r/M}{\bar N} \in \Big[1 - \frac{1}{2 N_0},\; 1 + \frac{1}{2 N_0}\Big], \qquad r = 0, 1, \dots, M - 1.
$$
Let $B_r \in C^\infty([0, 1]; [0, 1])$ be translates of a single symmetric smooth bump supported in $[\frac{r}{M} + \frac{\sigma}{4}, \frac{r+1}{M} - \frac{\sigma}{4}]$ and identically $1$ on $[\frac{r}{M} + \sigma, \frac{r+1}{M} - \sigma]$. Set
$$
h_{\text{split}}'(u) := 1 + \sum_{r=0}^{M-1} (\alpha_r - 1)\,B_r(u), \qquad h_{\text{split}}(0) = 0,
$$
and $\Phi_{\text{split}}(u, v) := u + \beta_\sigma(v)\big(h_{\text{split}}(u) - u\big)$. Because $\sum_{r=0}^{M-1} (\alpha_r - 1) = 0$ identically and all $B_r$ have identical integrals, $h_{\text{split}}(1) = 1$ and $\Phi_{\text{split}}(u, v) \equiv u$ near $\partial([0, 1]^2)$. Inside every Level-$K$ pocket $D_\alpha^{(K)}$ (side $a_K$, incoming speed $V_K$), replace $\psi$ by $\psi_L + V_K a_K \Phi_{\text{split}}(u, v)$. The total $W^{1,1}$ cost across all $4^K$ Level-$K$ pockets is
$$
\mathcal{E}_{\text{split}} \;\le\; 4^K \cdot \Delta\psi_K \cdot \iint_{[0,1]^2} |D^2\Phi_{\text{split}}|_F\,du\,dv \;\le\; C_{\text{split}}(\kappa)\,V_0 a_0 = O_\kappa(1).
$$
Choose $V_0 > 0$ so that $T_K = \frac{1}{2\bar N}$, i.e., $V_0 := 2\bar N a_0 \left(\frac{1 - 2\eta}{2 m}\right)^K \in [\frac{1}{2}\bar N a_0, 2\bar N a_0]$ whenever $4 K \eta \le \frac{1}{4}$. Because $|h_{\text{split}}'(u) - 1| \le \frac{1}{2 N_0} \le \frac{\gamma_0}{200 M}$ everywhere, we have $|h_{\text{split}}(u) - u| \le \frac{\gamma_0}{400 M} < \frac{\sigma}{2}$ everywhere, so every streamline entering the inner core $u \in I_r^{\text{core}} := [\frac{r}{M} + \frac{\gamma_0}{50 M}, \frac{r+1}{M} - \frac{\gamma_0}{50 M}]$ stays inside the constant-speed plateau $[\frac{r}{M} + \sigma, \frac{r+1}{M} - \sigma]$ for all $v \in [0, 1]$; its exact transit time through $D_\alpha^{(K)}$ is
$$
t_r = \frac{T_K}{\alpha_r} + O\!\left(\frac{\sigma T_K}{N_0}\right) = \frac{1}{2(N_0 + r/M)} + O\!\left(\frac{\sigma}{N_0^2}\right).
$$

**Step 4 (Uniform non-pocket transit-time bound and global buffer area).** Stack two identical copies of $Q^{(0)}$ vertically (in $[0, 1/2]$ and $[1/2, 1]$) so that the flow is $1/2$-periodic in $x_2$; every streamline $s$ has half-period $T_{\text{half}}(s)$ (transit time from $x_2 = 0$ to $x_2 = 1/2$) and full period $P(s) = 2 T_{\text{half}}(s)$. At every level $j \in \{1, \dots, K\}$, inside each column of $D_\beta^{(j-1)}$, define the normalized flux buffer set
$$
B_{\text{flux}} := \Big[0,\, \frac{\delta}{\eta}\Big] \cup \Big[\frac{1}{2} - \frac{\delta}{\eta},\; \frac{1}{2} + \frac{\delta}{\eta}\Big] \cup \Big[1 - \frac{\delta}{\eta},\; 1\Big] \subset [0, 1],
$$
of combined flux fraction $\le \frac{4\delta}{\eta}$. Let $\mathcal{S}_{\text{buf}}$ be the union over $j = 1, \dots, K$ of all streamlines landing in $B_{\text{flux}}$ at level $j$.
- **Non-buffer transit time:** Any streamline $s \notin \mathcal{S}_{\text{buf}}$ enters a unique Level-$K$ pocket $D_\alpha^{(K)}$; at every level $j \in \{1, \dots, K\}$, in its four vertical transition strips ($v \in [0, \eta]\cup[1-\eta, 1]$, total height $2\eta a_{j-1}$, speed $b_2 \ge m V_{j-1} > \frac{1}{2} V_{j-1}$) it spends time $\le 4\eta\frac{a_{j-1}}{V_{j-1}}$, and in the middle of its bypass cell ($v \in [\eta, 1-\eta]$, height $\le \frac{a_{j-1}}{2}$) it lies strictly on the flat top where $b_2 = M_{\text{peak}} V_{j-1} \ge \frac{V_{j-1}}{4\eta}$, spending time $\le 2\eta\frac{a_{j-1}}{V_{j-1}}$. Summing over $j = 1, \dots, K$ using $\frac{a_{j-1}}{V_{j-1}} \le \frac{a_0}{V_0}$ gives
  $$
  0 \;\le\; T_{\text{non-pocket}}(s) \;\le\; \frac{6 K \eta a_0}{V_0} \qquad \forall\, s \notin \mathcal{S}_{\text{buf}}.
  $$
- **Global area of all buffers:** For *every* streamline $s$ (including $s \in \mathcal{S}_{\text{buf}}$), at each level $j$ its speed in the bypass cell is still $\ge m V_{j-1} > \frac{1}{2} V_{j-1}$, so its transit time outside $D^{(j)}$ is $\le \frac{a_{j-1}}{V_{j-1}} + 4\eta\frac{a_{j-1}}{V_{j-1}} \le \frac{2 a_0}{V_0}$, giving $P(s) \le \frac{2(2K + 2)a_0}{V_0}$ for all $s$. By the coarea formula for $\psi$,
  $$
  \operatorname{Area}(\mathcal{S}_{\text{buf}}) = \int_{\mathcal{S}_{\text{buf}}} P(s)\,ds \;\le\; \frac{4(K + 1)a_0}{V_0} \cdot \left(K\cdot\frac{4\delta}{\eta}\cdot V_0 a_0\right) \;\le\; \frac{4 K(K + 1)\delta}{\eta}.
  $$
  Likewise, the spatial transition union $\mathcal{B}_{\text{spatial}} := \bigcup_{j=1}^K \bigcup_{\text{cells}} Z_{\text{tr}}^{(j)}$ has global area $\operatorname{Area}(\mathcal{B}_{\text{spatial}}) \le 6 K \delta$.

**Step 5 (Parameter selection and all-disk mixing proof).** Given $\varepsilon \in (0, \varepsilon_0(\kappa)]$, choose:
- $K_0 := \lceil \log_2(\frac{100}{\gamma_0 \varepsilon}) \rceil$ (so $a_{K_0} \le \frac{\gamma_0\varepsilon}{200}$),
- $L := \lceil \log_2(\frac{1000 K_0}{\gamma_0}) \rceil = O_\kappa(\log\log(1/\varepsilon))$, and $K := K_0 + L = \log_2(1/\varepsilon) + O_\kappa(\log\log(1/\varepsilon))$,
- $\eta := \frac{1}{C_2 N_0 M K}$ (for a universal constant $C_2$ large enough that the phase error below is $\le \frac{1}{4M}$ and $4 K \eta \le \frac{1}{4}$),
- $\delta := \frac{\gamma_0 \eta \varepsilon^2}{1000 K(K + 1)}$ (so $\operatorname{Area}(\mathcal{S}_{\text{buf}}) + \operatorname{Area}(\mathcal{B}_{\text{spatial}}) \le \frac{\gamma_0}{100}|B_\varepsilon|$).

Then the total $W^{1,1}$ cost is $\mathcal{E}(b) \le 2\sum_{j=1}^K \mathcal{E}_j + 2\mathcal{E}_{\text{split}} \le C(\kappa)\, K^2 \le C'(\kappa)\big(\log(1/\varepsilon)\big)^2$.

For any non-buffer streamline $s$ in the core $I_r^{\text{core}}$ of Strip $r$ of $D_\alpha^{(K)}$, let $\tau(x) \in [0, 2 T_{\text{half}}(s))$ be the travel time from $x_2 = 0$ along $s$; then $X_1^{-1}(x) \in E_0 \iff \theta(x) := \frac{\tau(x) - 1}{2 T_{\text{half}}(s)} \pmod 1 \in (0, \frac{1}{2})$. With $v \in [0, 1]$ denoting the vertical coordinate inside $D_\alpha^{(K)}$ (and $v = 0$ or $1$ outside $D_\alpha^{(K)}$ in $E_0$, or $+1/2 \pmod 1$ in $E_0^c$), our choice of $\eta$ and $\sigma$ ensures
$$
\left|\theta(x) - \Big(\frac{v}{2} - \frac{r}{M}\Big)\right|
\;\le\; \frac{T_{\text{non-pocket}}(s) + O(\sigma/N_0^2)}{2 t_r^2} + \frac{T_{\text{non-pocket}}(s)}{2 t_r}
\;\le\; C N_0 K \eta + C\sigma
\;\le\; \frac{1}{4 M} \pmod 1.
$$
For *every* $v \in [0, 1]$, among the $M$ equally spaced circle points $\{\frac{v}{2} - \frac{r}{M} \pmod 1\}_{r=0}^{M-1}$, at least $\frac{M}{2} - 2$ lie in $(\frac{1}{4M}, \frac{1}{2} - \frac{1}{4M})$ (so their entire core $I_r^{\text{core}}$ lands in $X_1(E_0)$) and at least $\frac{M}{2} - 2$ lie in $(\frac{1}{2} + \frac{1}{4M}, 1 - \frac{1}{4M})$ (so their entire core lands in $X_1(E_0^c)$). Because every strip has width $\frac{1}{M}$ and relative speed $\alpha_r \in [1 - \frac{1}{2N_0}, 1 + \frac{1}{2N_0}]$, both the area fraction inside $D_\alpha^{(K)}$ and the flux fraction of $X_1(E_0)$ in $D_\alpha^{(K)}$ lie in $[\frac{1}{2} - \frac{\gamma_0}{4},\, \frac{1}{2} + \frac{\gamma_0}{4}]$.

Now let $B_\varepsilon(x_*)$ be any $\varepsilon$-disk in $\mathbb{T}^2$, and partition $\mathbb{T}^2 = \mathcal{U}_{\text{in}} \sqcup \mathcal{U}_{\text{out}}$ where $\mathcal{U}_{\text{in}}$ is the disjoint union of all Level-$K_0$ pocket squares $D_\beta^{(K_0)}$ (side $a_{K_0} \le \frac{\gamma_0\varepsilon}{200}$):
1. **On $B_\varepsilon(x_*) \cap \mathcal{U}_{\text{in}}$:** The Level-$K_0$ squares crossing $\partial B_\varepsilon(x_*)$ lie within distance $\sqrt{2} a_{K_0}$ of $\partial B_\varepsilon(x_*)$ and have total area $\le 8\pi \varepsilon a_{K_0} \le \frac{\gamma_0}{20}|B_\varepsilon|$. Every complete square $D_\beta^{(K_0)} \subset B_\varepsilon(x_*)$ is covered up to fraction $(1 - 2\eta)^{2L} \ge 1 - \frac{\gamma_0}{20}$ by its $4^L$ Level-$K$ pockets $D_\alpha^{(K)}$, on each of which $X_1(E_0)$ has area fraction in $[\frac{1}{2} - \frac{\gamma_0}{4}, \frac{1}{2} + \frac{\gamma_0}{4}]$.
2. **On $B_\varepsilon(x_*) \cap \mathcal{U}_{\text{out}}$:** Slice horizontally at height $y$: let $J(y) = \{x_1 : (x_1, y) \in B_\varepsilon(x_*)\}$ and $S(y) = J(y) \cap (\mathcal{U}_{\text{out}} \setminus \mathcal{B}_{\text{spatial}})$. Because every vertical wall of a Level-$K_0$ square $D_\beta^{(K_0)}$ is an exact streamline ($\beta_\eta \equiv 1$ on the pocket height), no Level-$K$ pocket bundle is ever cut by $\partial\mathcal{U}_{\text{in}}$. The only endpoints of $S(y)$ that can cut a Level-$K$ pocket bundle are the $2$ endpoints of $J(y)$ and the cuts of $\mathcal{B}_{\text{spatial}}$ from levels $j = 1, \dots, K_0$; since each level $j$ has cell side $a_{j-1}/2$, $J(y)$ intersects at most $\sum_{j=1}^{K_0} 3(\frac{2\varepsilon}{a_j} + 2) \le \frac{12\varepsilon}{a_{K_0}} + 6 K_0$ transition zones. Because $b_2 \ge \frac{1}{2} V_K$ everywhere, every Level-$K$ pocket bundle has horizontal width $\le \frac{\Delta\psi_K}{V_K/2} = 2 a_K$, so all partial Level-$K$ bundles along $J(y)$ have combined length $\le (2 + \frac{12\varepsilon}{a_{K_0}} + 6 K_0)\cdot 2 a_K \le \frac{\gamma_0}{10}\varepsilon$ by our choice of $L$. Crucially, outside $\mathcal{B}_{\text{spatial}}$, $h_q'' \equiv 0$ identically at every level $j \le K_0$, so **$b_2(\cdot, y)$ is strictly constant** across every complete Level-$K$ pocket bundle $I_\alpha(y) \subset S(y)$. Hence the 1D length fraction of $I_\alpha(y) \cap X_1(E_0)$ equals its exact flux fraction $\in [\frac{1}{2} - \frac{\gamma_0}{4}, \frac{1}{2} + \frac{\gamma_0}{4}]$.

Summing the contributions from $\mathcal{U}_{\text{in}}$, $\mathcal{U}_{\text{out}} \setminus \mathcal{B}_{\text{spatial}}$, and the negligible boundary/buffer/spatial-transition sets (combined area $\le \frac{\gamma_0}{2}|B_\varepsilon|$) yields
$$
\left(\frac{1}{2} - \gamma_0\right)|B_\varepsilon(x_*)| \;\le\; |B_\varepsilon(x_*) \cap X_1(E_0)| \;\le\; \left(\frac{1}{2} + \gamma_0\right)|B_\varepsilon(x_*)| \qquad \forall\, x_*\in\mathbb{T}^2.
$$

**Step 6 (Zero-mean purely Hamiltonian periodic streamfunction $\psi \in C^\infty(\mathbb{T}^2)$).** Set $\delta_0 := \frac{\gamma_0\varepsilon^2}{100}$ and $a_0 := \frac{1}{2} - 2\delta_0$. Let $\Psi_0 \in C^\infty(\mathbb{T}^1)$ be an even, $1$-periodic streamfunction with $\Psi_0'(x_1) \equiv +V_0$ on $[\delta_0, \frac{1}{2} - \delta_0]$, $\Psi_0'(x_1) \equiv -V_0$ on $[\frac{1}{2} + \delta_0, 1 - \delta_0]$, and monotone transitions on $[-\delta_0, \delta_0]$ and $[\frac{1}{2} - \delta_0, \frac{1}{2} + \delta_0]$ (adding cost $\int_0^1 |\Psi_0''| = 4 V_0$, independent of $\delta_0$). Place two vertically stacked copies of Steps 1–5 inside the two squares $[\delta_0, \frac{1}{2} - \delta_0] \times [\delta_0, \frac{1}{2} - \delta_0]$ and $[\delta_0, \frac{1}{2} - \delta_0] \times [\frac{1}{2} + \delta_0, 1 - \delta_0]$ (the horizontal gaps of height $2\delta_0$ add only $\frac{2\delta_0}{V_0}$ to $T_{\text{non-pocket}}$), and extend to the right half $x_1 \in [\frac{1}{2}, 1]$ by even reflection $\psi(x_1, x_2) := \psi(1 - x_1, x_2)$. Then $\psi \in C^\infty(\mathbb{T}^2)$ is globally periodic, $b = \nabla^\perp\psi$ has $\int_{\mathbb{T}^2} b = 0$, $\mathcal{E}(b) \le C(\kappa)(\log(1/\varepsilon))^2$, the turnaround strips $|x_1| \le \delta_0$ and $|x_1 - 1/2| \le \delta_0$ have total area $4\delta_0 \ll \gamma_0 |B_\varepsilon|$, and on the right half the reflection $x_1 \mapsto 1 - x_1$ conjugates $b$ to $-b_{\text{left}}$ (so $X_{-1}^{\text{right}}(x_1, x_2) \in E_0 \iff X_{+1}^{\text{left}}(1 - x_1, x_2) \in E_0$, yielding the same equally spaced phases $\frac{v}{2} + \frac{r}{M} \pmod 1$ and identical mixing bounds). $\square$

**Numerical Verification (`verify_autonomous_mixer.py`, `check_smoothness.py`, `verify_flattop.py`):**
1. *Flat-top single-cell verification:* For $\eta \in \{0.05, 0.025, 0.01\}$ and $\delta \in \{\eta/10, \eta/100\}$, continuity jumps across all knots are $< 10^{-10}$, $\int_0^1 |h_0''|$ matches $2(M_{\text{peak}} - m)$ to $5$ digits, and $\eta \iint_{[0,1]^2} |D^2\Phi|_F \le 3.10$, independent of $\delta$.
2. *Multi-level $O(K^2)$ cost scaling:* With $\eta = 0.05/K$, $\mathcal{E}(b)/K^2 = 119.3,\, 128.1,\, 116.8,\, 115.9$ for $K = 1, 2, 3, 4$, confirming exact quadratic scaling in $K \asymp \log(1/\varepsilon)$.
3. *Exact all-disk mixing via streamline quadrature ($M = 3$ speeds, $\sigma = 0.02$):*

| $K$ | $\eta$ | $a_K$ | $\min_{x\in\mathbb{T}^2}\frac{|B_{a_K}(x)\cap X_1(E_0)|}{|B_{a_K}|}$ | $\max_{x\in\mathbb{T}^2}\frac{|B_{a_K}(x)\cap X_1(E_0)|}{|B_{a_K}|}$ | $\min / \max$ at $\varepsilon = 1.5\,a_K$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 0.015 | 0.2425 | 0.3389 | 0.6611 | 0.4045 / 0.5955 |
| 2 | 0.008 | 0.1210 | 0.3146 | 0.6854 | 0.3445 / 0.6555 |
| 3 | 0.005 | 0.0606 | 0.3197 | 0.6803 | 0.3521 / 0.6479 |

*Remark (Why $(\log(1/\varepsilon))^2$ arises and open question for autonomous flows):* Even allowing arbitrary rectangular $M_j \times N_j$ branching per level, the single-level cost scales as $N_j / \eta_j$ while area conservation $\int_0^{V_0} P(s)\,ds = 1$ enforces $\sum_{j=1}^K \eta_j \le O(1)$; by Cauchy–Schwarz, $\sum_{j=1}^K N_j/\eta_j \gtrsim (\sum_{j=1}^K \sqrt{N_j})^2 \gtrsim (\log(1/\varepsilon))^2$ (with optimum branching $N_j \approx e^2$). Whether *any* autonomous smooth divergence-free flow on $\mathbb{T}^2$ can beat $(\log(1/\varepsilon))^2$ down to $O(\log(1/\varepsilon))$ remains a sharp open question.

---

## Checkpoint 6 — 2026-11-24

