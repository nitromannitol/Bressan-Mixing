import Bressan.DoubleLog.Glue
import Bressan.DoubleLog.Locfin

/-! # Step 2 of Section 6: the glued field `w`

With the local data of Proposition 8 at every grid point (`GlueData`), let
`P_ℓ = θ(· - y_ℓ) q_ℓ`, `P_{(ℓ,k)}(x) = P_ℓ(x + k)` (supported in `B_{3ρ}(y_ℓ - k)`),
`Q = Σ_{(ℓ,k)} P_{(ℓ,k)}` and `w = v - ∇^⊥ Q`. This file proves that `w` is smooth, periodic and
divergence-free, and the local formula `w z - w p = Σ_{(ℓ,k)} T (z + k) (p + k)` for `|z - p| ≤ ρ`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace Bressan.DoubleLog

/-- The data of Proposition 8 at every grid point. -/
structure GlueData (N : ℕ) (ρ : ℝ) (ξ : Plane) (v : Plane → Plane) where
  e : Fin N × Fin N → Plane
  n : Fin N × Fin N → Plane
  g : Fin N × Fin N → ℝ → ℝ
  vbd : Fin N × Fin N → Plane → Plane
  verr : Fin N × Fin N → Plane → Plane
  q : Fin N × Fin N → Plane → ℝ
  Bd : Fin N × Fin N → ℝ
  L : Fin N × Fin N → ℝ
  loc : ∀ ℓ, GlueLocalData ρ (gridPt ξ ρ ℓ) v (e ℓ) (n ℓ) (g ℓ) (vbd ℓ) (verr ℓ) (q ℓ) (Bd ℓ) (L ℓ)

/-- The index set of the pieces: pairs `(ℓ, k)`. -/
abbrev GluePieceIdx (N : ℕ) := (Fin N × Fin N) × (Fin 2 → ℤ)

namespace GlueData

variable {N : ℕ} {ρ : ℝ} {ξ : Plane} {v : Plane → Plane} (β : ℝ → ℝ) (D : GlueData N ρ ξ v)

/-- The local function `P_ℓ = θ(· - y_ℓ) q_ℓ`. -/
def Pl (ℓ : Fin N × Fin N) (x : Plane) : ℝ := glueBump β ρ (gridPt ξ ρ ℓ) x * D.q ℓ x

/-- The piece `P_{(ℓ,k)}(x) = P_ℓ(x + k)`. -/
def Pp (p : GluePieceIdx N) (x : Plane) : ℝ := D.Pl β p.1 (x + lattice p.2)

/-- The potential `Q = Σ P_{(ℓ,k)}`. -/
def Qf (x : Plane) : ℝ := ∑' p, D.Pp β p x

/-- The glued field `w = v - ∇^⊥ Q`. -/
def wf (x : Plane) : Plane := v x - perpv (fderiv ℝ (D.Qf β) x)

variable {β} (h : BumpSpec β) (hρ0 : 0 < ρ)
include h hρ0

theorem Pl_eq_zero (ℓ : Fin N × Fin N) {x : Plane} (hx : 5 / 2 * ρ ≤ ‖x - gridPt ξ ρ ℓ‖) :
    D.Pl β ℓ x = 0 := by
  simp [Pl, glueBump_eq_zero h hρ0 hx]

theorem contDiff_Pl (ℓ : Fin N × Fin N) : ContDiff ℝ ∞ (D.Pl β ℓ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Metric.ball (gridPt ξ ρ ℓ) (5 * ρ)
  · have := (((contDiff_glueBump (ρ := ρ) (y := gridPt ξ ρ ℓ) h).contDiffOn
      (s := Metric.ball (gridPt ξ ρ ℓ) (5 * ρ))).mul (D.loc ℓ).hq).contDiffAt
      (Metric.isOpen_ball.mem_nhds hx)
    exact this
  · have hx' : 5 * ρ ≤ ‖x - gridPt ξ ρ ℓ‖ := by
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx; exact hx
    have hopen : IsOpen {x : Plane | 5 / 2 * ρ < ‖x - gridPt ξ ρ ℓ‖} :=
      isOpen_lt continuous_const (by fun_prop)
    have : D.Pl β ℓ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds (show 5 / 2 * ρ < ‖x - gridPt ξ ρ ℓ‖ by linarith)] with z hz
      exact D.Pl_eq_zero h hρ0 ℓ hz.le
    exact (contDiffAt_const).congr_of_eventuallyEq this

theorem Pp_eq_zero {p : GluePieceIdx N} {x : Plane}
    (hx : x ∉ Metric.ball (gridLatt ξ ρ p) (3 * ρ)) : D.Pp β p x = 0 := by
  have hx' : 3 * ρ ≤ ‖x - gridLatt ξ ρ p‖ := by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx; exact hx
  apply D.Pl_eq_zero h hρ0
  have : x + lattice p.2 - gridPt ξ ρ p.1 = x - gridLatt ξ ρ p := by
    simp only [gridLatt]; abel
  rw [this]; linarith

theorem contDiff_Pp (p : GluePieceIdx N) : ContDiff ℝ ∞ (D.Pp β p) :=
  (D.contDiff_Pl h hρ0 p.1).comp (contDiff_id.add contDiff_const)

theorem exists_finset_Pp (hN : 0 < N) (hρ : 2 * ρ * N = 1) (x : Plane) :
    ∃ F : Finset (GluePieceIdx N), ∀ᶠ y in 𝓝 x, ∀ p ∉ F, D.Pp β p y = 0 :=
  exists_finset_eventually_zero hN hρ ξ (s := 3 * ρ) (fun p => D.Pp β p)
    (fun _ _ hx => D.Pp_eq_zero h hρ0 hx) x

theorem contDiff_Qf (hN : 0 < N) (hρ : 2 * ρ * N = 1) : ContDiff ℝ ∞ (D.Qf β) :=
  contDiff_tsum_of_locallyFinite (P := fun p => D.Pp β p) (D.contDiff_Pp h hρ0)
    (D.exists_finset_Pp h hρ0 hN hρ)

theorem fderiv_Qf {x : Plane} {F : Finset (GluePieceIdx N)}
    (hF : ∀ᶠ y in 𝓝 x, ∀ p ∉ F, D.Pp β p y = 0) :
    fderiv ℝ (D.Qf β) x = ∑ p ∈ F, fderiv ℝ (D.Pp β p) x :=
  fderiv_tsum_eq_sum (P := fun p => D.Pp β p) (D.contDiff_Pp h hρ0) hF

omit h hρ0 in
theorem Qf_add_lattice (k : Fin 2 → ℤ) (x : Plane) :
    D.Qf β (x + lattice k) = D.Qf β x := by
  unfold Qf
  let e : GluePieceIdx N ≃ GluePieceIdx N := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight k)
  calc ∑' p, D.Pp β p (x + lattice k) = ∑' p, D.Pp β (e p) x := by
        refine tsum_congr fun p => ?_
        show D.Pl β p.1 (x + lattice k + lattice p.2) = D.Pl β p.1 (x + lattice (p.2 + k))
        rw [lattice_add]; congr 1; abel
    _ = ∑' p, D.Pp β p x := e.tsum_eq (fun p => D.Pp β p x)

omit h hρ0 in
theorem fderiv_Qf_add_lattice (k : Fin 2 → ℤ) (x : Plane) :
    fderiv ℝ (D.Qf β) (x + lattice k) = fderiv ℝ (D.Qf β) x := by
  rw [← fderiv_comp_add_right (f := D.Qf β) (lattice k)]
  congr 1
  funext y
  exact D.Qf_add_lattice (β := β) k y

theorem contDiff_wf (hN : 0 < N) (hρ : 2 * ρ * N = 1) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (D.wf β) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ (D.Qf β)) :=
    (D.contDiff_Qf h hρ0 hN hρ).fderiv_right (m := ∞) le_rfl
  exact hv.sub (perpL.contDiff.comp h1)

omit h hρ0 in
theorem wf_add_lattice (hv : ∀ p k, v (p + lattice k) = v p) (k : Fin 2 → ℤ) (x : Plane) :
    D.wf β (x + lattice k) = D.wf β x := by
  simp only [wf, hv, fderiv_Qf_add_lattice]

theorem divergence_wf (hN : 0 < N) (hρ : 2 * ρ * N = 1) (hv : ContDiff ℝ ∞ v)
    (hdv : ∀ x, divergence v x = 0) (x : Plane) : divergence (D.wf β) x = 0 := by
  have hQ : ContDiff ℝ 2 (D.Qf β) := (D.contDiff_Qf h hρ0 hN hρ).of_le (WithTop.coe_le_coe.2 le_top)
  have h1 : ContDiff ℝ ∞ (fun y => perpv (fderiv ℝ (D.Qf β) y)) := by
    have := (D.contDiff_Qf h hρ0 hN hρ).fderiv_right (m := ∞) le_rfl
    exact perpL.contDiff.comp this
  have hd1 := hv.differentiable (by simp) x
  have hd2 := (h1.differentiable (by simp)) x
  unfold divergence at *
  have : fderiv ℝ (D.wf β) x = fderiv ℝ v x - fderiv ℝ (fun y => perpv (fderiv ℝ (D.Qf β) y)) x :=
    fderiv_sub hd1 hd2
  have h3 := divergence_perpv_fderiv hQ x
  unfold divergence at h3
  rw [this]
  simp only [ContinuousLinearMap.toLinearMap_sub, map_sub, hdv x, h3, sub_zero]

omit hρ0 in
theorem perpv_fderiv_Pl (ℓ : Fin N × Fin N) {x : Plane} (hx : x ∈ Metric.ball (gridPt ξ ρ ℓ) (5 * ρ)) :
    perpv (fderiv ℝ (D.Pl β ℓ) x) =
      glueBump β ρ (gridPt ξ ρ ℓ) x • D.verr ℓ x + glueRot β ρ (gridPt ξ ρ ℓ) (D.q ℓ) x := by
  have hqd : DifferentiableAt ℝ (D.q ℓ) x :=
    (((D.loc ℓ).hq.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hx))
  have htd : DifferentiableAt ℝ (glueBump β ρ (gridPt ξ ρ ℓ)) x :=
    ((contDiff_glueBump h).differentiable (by simp)) x
  have : fderiv ℝ (D.Pl β ℓ) x = glueBump β ρ (gridPt ξ ρ ℓ) x • fderiv ℝ (D.q ℓ) x +
      D.q ℓ x • fderiv ℝ (glueBump β ρ (gridPt ξ ρ ℓ)) x := fderiv_mul htd hqd
  rw [this, perpv_add, perpv_smul, perpv_smul, ← (D.loc ℓ).hqv x hx]
  rfl

theorem Pp_eq_zero' {p : GluePieceIdx N} {x : Plane} (hx : 5 / 2 * ρ ≤ ‖x - gridLatt ξ ρ p‖) :
    D.Pp β p x = 0 := by
  apply D.Pl_eq_zero h hρ0
  have : x + lattice p.2 - gridPt ξ ρ p.1 = x - gridLatt ξ ρ p := by
    simp only [gridLatt]; abel
  rw [this]; exact hx

/-- The finite set of pieces active near `z`. -/
def activeSet (hN : 0 < N) (hρ : 2 * ρ * N = 1) (ξ : Plane) (z : Plane) : Finset (GluePieceIdx N) :=
  (finite_near_gridLatt hN hρ ξ z (4 * ρ)).toFinset

omit h hρ0 in
theorem mem_activeSet {hN : 0 < N} {hρ : 2 * ρ * N = 1} {z : Plane} {p : GluePieceIdx N} :
    p ∈ activeSet (ρ := ρ) hN hρ ξ z ↔ z ∈ Metric.ball (gridLatt ξ ρ p) (4 * ρ) := by
  simp [activeSet]

theorem eventually_Pp_zero (hN : 0 < N) (hρ : 2 * ρ * N = 1) {z x : Plane} (hzx : ‖z - x‖ ≤ ρ) :
    ∀ᶠ y in 𝓝 x, ∀ p ∉ activeSet (ρ := ρ) hN hρ ξ z, D.Pp β p y = 0 := by
  filter_upwards [Metric.ball_mem_nhds x (half_pos hρ0)] with y hy p hp
  rw [mem_activeSet (hN := hN) (hρ := hρ), Metric.mem_ball, dist_eq_norm, not_lt] at hp
  apply D.Pp_eq_zero' h hρ0
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h1 := norm_sub_le_norm_sub_add_norm_sub z y (gridLatt ξ ρ p)
  have h2 := norm_sub_le_norm_sub_add_norm_sub z x y
  rw [norm_sub_rev] at hy
  linarith

theorem sum_glueBump_activeSet (hN : 0 < N) (hρ : 2 * ρ * N = 1) (z : Plane) :
    ∑ p' ∈ activeSet (ρ := ρ) hN hρ ξ z, glueBump β ρ (gridPt ξ ρ p'.1) (z + lattice p'.2) = 1 := by
  have hs := hasSum_theta_grid h hN hρ ξ z
  have hzero : ∀ p' ∉ activeSet (ρ := ρ) hN hρ ξ z, theta β ρ (z - gridLatt ξ ρ p') = 0 := by
    intro p' hp'
    rw [mem_activeSet (hN := hN) (hρ := hρ), Metric.mem_ball, dist_eq_norm, not_lt] at hp'
    exact theta_eq_zero h hρ0 (by linarith)
  have := (hasSum_sum_of_ne_finset_zero hzero).unique hs
  rw [← this]
  refine Finset.sum_congr rfl fun p' _ => ?_
  show theta β ρ (z + lattice p'.2 - gridPt ξ ρ p'.1) = _
  rw [show z + lattice p'.2 - gridPt ξ ρ p'.1 = z - gridLatt ξ ρ p' by simp only [gridLatt]; abel]

omit h hρ0 in
theorem norm_lt_of_mem_activeSet {hN : 0 < N} {hρ : 2 * ρ * N = 1} {z : Plane} {p' : GluePieceIdx N}
    (hp' : p' ∈ activeSet (ρ := ρ) hN hρ ξ z) :
    ‖z + lattice p'.2 - gridPt ξ ρ p'.1‖ < 4 * ρ := by
  rw [mem_activeSet (hN := hN) (hρ := hρ), Metric.mem_ball, dist_eq_norm] at hp'
  rw [show z + lattice p'.2 - gridPt ξ ρ p'.1 = z - gridLatt ξ ρ p' by simp only [gridLatt]; abel]
  exact hp'

/-- The local formula: `w z - w p = Σ_{(ℓ,k)} T (z + k) (p + k)`, over the active pieces. -/
theorem wf_sub_eq_sum (hN : 0 < N) (hρ : 2 * ρ * N = 1) (hv : ∀ p k, v (p + lattice k) = v p)
    {z p : Plane} (hzp : ‖z - p‖ ≤ ρ) :
    D.wf β z - D.wf β p = ∑ p' ∈ activeSet (ρ := ρ) hN hρ ξ z,
      glueDiff β ρ (gridPt ξ ρ p'.1) (D.e p'.1) (D.n p'.1) (D.g p'.1) (D.vbd p'.1) (D.verr p'.1)
        (D.q p'.1) (z + lattice p'.2) (p + lattice p'.2) := by
  set F := activeSet (ρ := ρ) hN hρ ξ z with hF
  have hzev := D.eventually_Pp_zero h hρ0 hN hρ (z := z) (x := z) (by simp; positivity)
  have hpev := D.eventually_Pp_zero h hρ0 hN hρ (z := z) (x := p) hzp
  have hmemz : ∀ p' ∈ F, z + lattice p'.2 ∈ Metric.ball (gridPt ξ ρ p'.1) (4 * ρ) := by
    intro p' hp'
    rw [hF, mem_activeSet (hN := hN) (hρ := hρ), Metric.mem_ball, dist_eq_norm] at hp'
    rw [Metric.mem_ball, dist_eq_norm]
    rw [show z + lattice p'.2 - gridPt ξ ρ p'.1 = z - gridLatt ξ ρ p' by simp only [gridLatt]; abel]
    exact hp'
  have hmemp : ∀ p' ∈ F, p + lattice p'.2 ∈ Metric.ball (gridPt ξ ρ p'.1) (5 * ρ) := by
    intro p' hp'
    have := hmemz p' hp'
    rw [Metric.mem_ball, dist_eq_norm] at this ⊢
    calc ‖p + lattice p'.2 - gridPt ξ ρ p'.1‖
        = ‖(p - z) + (z + lattice p'.2 - gridPt ξ ρ p'.1)‖ := by congr 1; abel
      _ ≤ ‖p - z‖ + ‖z + lattice p'.2 - gridPt ξ ρ p'.1‖ := norm_add_le _ _
      _ < 5 * ρ := by rw [norm_sub_rev]; linarith
  have hQ : ∀ x, (∀ᶠ y in 𝓝 x, ∀ p ∉ F, D.Pp β p y = 0) →
      perpv (fderiv ℝ (D.Qf β) x) =
        ∑ p' ∈ F, perpv (fderiv ℝ (D.Pl β p'.1) (x + lattice p'.2)) := by
    intro x hx
    rw [D.fderiv_Qf h hρ0 hx, perpv_sum]
    refine Finset.sum_congr rfl fun p' _ => ?_
    congr 1
    exact fderiv_comp_add_right (f := D.Pl β p'.1) (lattice p'.2)
  have hGz : perpv (fderiv ℝ (D.Qf β) z) = ∑ p' ∈ F,
      (glueBump β ρ (gridPt ξ ρ p'.1) (z + lattice p'.2) • D.verr p'.1 (z + lattice p'.2) +
        glueRot β ρ (gridPt ξ ρ p'.1) (D.q p'.1) (z + lattice p'.2)) := by
    rw [hQ z hzev]
    refine Finset.sum_congr rfl fun p' hp' => ?_
    exact D.perpv_fderiv_Pl h p'.1 (Metric.ball_subset_ball (by linarith) (hmemz p' hp'))
  have hGp : perpv (fderiv ℝ (D.Qf β) p) = ∑ p' ∈ F,
      (glueBump β ρ (gridPt ξ ρ p'.1) (p + lattice p'.2) • D.verr p'.1 (p + lattice p'.2) +
        glueRot β ρ (gridPt ξ ρ p'.1) (D.q p'.1) (p + lattice p'.2)) := by
    rw [hQ p hpev]
    refine Finset.sum_congr rfl fun p' hp' => ?_
    exact D.perpv_fderiv_Pl h p'.1 (hmemp p' hp')
  have hsum := sum_glueBump_activeSet (ξ := ξ) h hρ0 hN hρ z
  have hvdiff : v z - v p = ∑ p' ∈ F, glueBump β ρ (gridPt ξ ρ p'.1) (z + lattice p'.2) • (v z - v p) := by
    rw [← Finset.sum_smul, hsum, one_smul]
  unfold wf
  have : v z - perpv (fderiv ℝ (D.Qf β) z) - (v p - perpv (fderiv ℝ (D.Qf β) p)) =
      (v z - v p) - (perpv (fderiv ℝ (D.Qf β) z) - perpv (fderiv ℝ (D.Qf β) p)) := by abel
  rw [this, hGz, hGp, ← Finset.sum_sub_distrib, hvdiff, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p' hp' => ?_
  have l := D.loc p'.1
  have dz := l.hdec _ (Metric.ball_subset_ball (by linarith) (hmemz p' hp'))
  have dp := l.hdec _ (hmemp p' hp')
  rw [hv] at dz dp
  simp only [glueDiff, glueField]
  rw [dz, dp]
  simp only [smul_add, smul_sub, sub_smul]
  abel

end GlueData

end Bressan.DoubleLog
