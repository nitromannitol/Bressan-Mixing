### 6. Active Research Directions and Precise Unresolved Steps

Every instantaneous, unsigned, and single-scale mechanism has now been rigorously ruled out. Our remaining live targets toward the full conjecture (and toward stronger intermediate quantitative theorems) are:

1. **Analytical Proof of Obstruction 7 (Seis Log-Wasserstein):** Construct an explicit Kantorovich dual potential for the stacked period-$6h$, density-$2/3$, shift-$h$ dyadic strips to upgrade the numerical/finite-difference verification to a completely analytical counterexample.
2. **Finite-Time Unit-Cost Log-Besov Energy $|\mathcal{F}_\varepsilon(g_1) - \mathcal{F}_\varepsilon(g_0)| \le C_0$:** Unlike its instantaneous derivative (refuted by Obstruction 4), the **finite-time unit-cost** increment of $\mathcal{F}_\varepsilon$ automatically incorporates signed time cancellation and time-integrated displacement. Test it analytically and numerically on general unit-cost flows (starting with single $BV$ shears and alternating shears).
3. **Attacking $(\star)$ / $(\star\star)$ for Alternating Shears (Removing $K$ from Theorem B):** Focus on the exact $\{M_k < 1\}$ regime isolated in Remark B.1—in particular, the discrete $2^N\times 2^N$ chessboard game and alternating micro-shears—seeking a genuinely non-telescoping space-time or multiscale combinatorial/analytic invariant that respects signed cancellation (Obstruction 9) and beats the $\Delta\log(1/\Delta)$ barrier (Obstruction 5).
4. **Autonomous 2D Divergence-Free Flows ($b(x)$ time-independent):** Prove a sharp quantitative lower bound (expecting $\mathcal{E}(b) \ge c(\kappa)/\varepsilon$ or $c(\kappa)\log(1/\varepsilon)$) by exploiting streamline invariance / level sets of the Hamiltonian streamfunction $\psi$.
5. **Any Explicit Quantitative Lower Bound for General $W^{1,1}$ Flows & Closing the $\lambda < 1$ Qualitative Gap:** Investigate whether Ambrosio's anisotropic commutator (Theorem A.2) or a multiscale/Lagrangian-graph entropy estimate can yield an explicit growing function of $1/\varepsilon$ for general $b \in L^1_t W^{1,1}_x$, and whether nearly incompressible renormalization holds without $b\in L^\infty_{t,x}$ (Proposition A.3).


---

## Checkpoint 3 — 2026-11-24

Since Checkpoint 2, we have:
1. Upgraded **Obstruction 7** (failure of the instantaneous Seis Log-Wasserstein bound at $p=1$) to a **100% analytical proof** via exact concave-cost reflection duality;
2. Proved **Theorem E** (finite-time isotropic heat-kernel Log-Besov energy bound for arbitrary single $BV$ shears in any rational direction), explaining the exact phase-cancellation mechanism separating finite-time from infinitesimal Log-Besov estimates;
3. Proved **Theorem F** (exact 5-line variance-scale propagation from pairwise $L^1$ modulus) and **Theorem G** (unconditional scale-invariant continuity for all $L^1_t W^{1,1}_x$ divergence-free flows at small cost $\varepsilon_0 = \eta / C_*$, bypassing the moving-vortex obstruction via single-ball co-moving blow-up and streamfunction cutoff);
4. Proved **Obstruction 11** (the Rescaled Box-Mixer Obstruction), establishing sharp lower bounds on Lusin–Lipschitz constants ($L(\eta) \ge e^{c/\eta}$), $L^1$-modulus ($\omega(r) \ge c/\log(1/r)$), and blow-up of $\|DX_1\|_{L^p}$ and $\|(\log^+|DX_1|)^{1+\alpha}\|_{L^1}$ at unit cost;
5. Recorded exact geometric/Gauss–Bonnet identities for autonomous 2D Hamiltonian flows and conducted adversarial numerical tests of unit-cost Log-Besov increments up to $n = 512$.

---

