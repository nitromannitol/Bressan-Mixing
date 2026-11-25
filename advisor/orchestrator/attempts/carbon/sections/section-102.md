## 102. Referee Corrections on `Sections 100–101` & Scratch Notes: Retraction of Unverified `(b_\varepsilon^{\mathrm{park}}, \mu_{\mathrm{pair}})`, Exact Damped Prefactor $5$, Conditional Attrition Rule, and the $64(\varepsilon + h)V$ Global Ramp-Variation Bound

### 102.1 Remark 102.1 (Independent Verification and Record Corrections)
1. **Retraction of `Section 101.1(2)–(3)` (`Phase 54 Theorem 1.2–1.3`):**
   - `Phase 54 Theorem 1.2`'s claimed $O(\frac{\log(1/\varepsilon)}{\log\log(1/\varepsilon)})$ pair-separation construction $(b_\varepsilon^{\mathrm{park}}, \mu_{\mathrm{pair}})$ has three fatal errors and is **retracted**:
     *(i)* $J = \lceil\frac{n - 8}{L}\rceil$ gives $8 + (J - 1)L < n$, so $R_{q_J} = 2^{-8 - (J - 1)L} > 2^{-n} \ge \varepsilon$ (`violating |z - w| < \varepsilon`);
     *(ii)* at $j = 1$ ($R_{q_1} = 2^{-8}$, $B = 2^L \ge 256$), the final vertical shift $2 B R_{q_1} = \frac{B}{128} = 2^{L - 7} \in \mathbb{Z}$ vanishes modulo $1$ on $\mathbb{T}^2$ (`failing |\Psi_1(z) - \Psi_1(w)|_{\mathbb{T}^2} \ge \frac{1}{8}`); and
     *(iii)* at $s = 0$, the leaf pairing pairs disjoint sets $\bigsqcup_k (2 k R_{q_J}, (2 k + 1) R_{q_J}) \times \mathbb{T}^1$ and $\bigsqcup_k ((2 k + 1) R_{q_J}, (2 k + 2) R_{q_J}) \times \mathbb{T}^1$, which **is** an involutive bipartite matching (`zero odd cycles`) and stays bipartite under every invertible relabeling $\Psi_s$. Thus `(5.1)` is **not** refuted even for general couplings $\mu \in \Pi_{\le 1}(\mathbb{T}^2)$.
2. **Conditional vs. unconditional attrition across stages:**
   - Across $J$ sequential stages, per-stage lost fraction $p_j$ yields survival $\prod_{j = 1}^J (1 - p_j)$ **only** when $p_j$ is proved conditionally on surviving all stages $1, \dots, j - 1$; unconditional per-stage losses obey only the union bound $1 - \sum_{j = 1}^J p_j$.
3. **Exact prefactor $5$ in `Section 100.1(3)` (`Phase 49.3(1)`):**
   - Since $x(1 - x) < \frac{1}{4}$ for $x = e^{-2/3} \ne \frac{1}{2}$ (`specifically e^{-2/3}(1 - e^{-2/3}) = 0.2498199809 < \frac{1}{4}`, reciprocal $4.00288238$), the prefactor $4$ in `Section 100.1(3)` is corrected to **$5$**: $\mathbf{1}_{\widehat{\mathcal{E}}_q^{\mathrm{zs}*}}(z, w) < 5\int_0^1 e^{-b_q^{\mathrm{cf}}(s, z, w)}\dot{b}_q^{\mathrm{hi}}(s, z, w; \Lambda_1)\,ds$.
4. **Global $[0, 1]$ macroscopic completion bound $64(\varepsilon + h)V$ on parallel-ramp histories (`correcting uncompleted sub-macroscopic scaling in Section 100.1(1)–(2)`):**
   - For any 1D vertical ramp $S : \mathbb{T}^1 \to \mathbb{R}$ of total variation $V := \int_{\mathbb{T}^1}|S'(u)|\,du$ (`and \varepsilon \le \frac{1}{32}`), suppose a cohort of genuine half-band pairs $(z, w) \in P_{\mathrm{hb}}$ (`|z - w|_{\mathbb{T}^2} < \varepsilon` at $s = 0$, $|\Psi_1(z)_2 - \Psi_1(w)_2|_{\mathbb{T}^1} \ge \frac{1}{8}$ at $s = 1$) writes $\Psi_1(z)_2 - z_2 = S(\tilde{x}_1(z)) + R_2(z)$ with transverse residual excursions $|\tilde{x}_1(z) - z_1| < h$, $|\tilde{x}_1(w) - w_1| < h$ and relative longitudinal residual $|R_2(z) - R_2(w)| < \frac{1}{16}$. Then $\tilde{x}_1(z), \tilde{x}_1(w) \in (z_1 - (\varepsilon + h), z_1 + (\varepsilon + h))$ and $|S(\tilde{x}_1(z)) - S(\tilde{x}_1(w))| \ge \frac{1}{8} - \frac{1}{16} - \varepsilon \ge \frac{1}{32}$, so integrating $\frac{1}{32} \le \int_{z_1 - (\varepsilon + h)}^{z_1 + (\varepsilon + h)}|S'(u)|\,du$ over $z \in \mathbb{T}^2$ by Fubini yields
     $$\mu_{\mathrm{hb}}(\text{cohort}) \;\le\; 64\,(\varepsilon + h)\,V.$$
   - In particular, in `Section 100.1(1)–(2)`, fine-strip mergers confined to width $R_{q_1} \ll \frac{1}{16}$ (`h \le R_{q_1}`, $|R_2(z) - R_2(w)| \lesssim R_{q_1} \ll \frac{1}{16}$) cannot achieve macroscopic unmixing to $E_0$ on $[0, 1]$ without either $V \gtrsim R_{q_1}^{-1}$ or macroscopic transport on $[R_{q_1}, \frac{1}{8}]$ (`supplying h \gtrsim 1` or $|R_2(z) - R_2(w)| \ge \frac{1}{16}$). `candidate-proof.md` remains 100% unaffected and completely sound.


---

