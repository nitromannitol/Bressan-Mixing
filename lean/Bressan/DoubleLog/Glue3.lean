import Bressan.DoubleLog.Glue2

/-! # Step 2 of Section 6: the bound `Sh` on the deformation term

`Sh d z = Σ_ℓ Σ_k (A_ℓ (d (· - k)) (z + k) + H_ℓ (z + k))`, where `A_ℓ` is the shear term (Lemma 9)
and `H_ℓ` collects the bounded part and the gluing term. This file proves the pointwise bound
(`Sh_pointwise`), the measurability and the periodicity of `Sh`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace Bressan.DoubleLog

lemma glue_infDist_image_add (C : Set Plane) (a x : Plane) :
    Metric.infDist x ((fun c => c + a) '' C) = Metric.infDist (x - a) C := by
  have := Metric.infDist_image (x := x - a) (t := C) (IsometryEquiv.addRight a).isometry
  simpa using this

lemma glue_ofReal_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.ofReal_add_le).trans (add_le_add_right ih _)

/-- The bounded part and gluing term at one grid point. -/
def glueBounded (β : ℝ → ℝ) (ρ : ℝ) (y : Plane) (Bd L : ℝ) (x : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (glueBump β ρ y x * Bd) +
    (Metric.ball y (4 * ρ)).indicator (fun _ => ENNReal.ofReal (126 * L / ρ)) x

namespace GlueData

variable {N : ℕ} {ρ : ℝ} {ξ : Plane} {v : Plane → Plane} (β : ℝ → ℝ) (D : GlueData N ρ ξ v)

/-- One grid point of `Sh`. -/
def Sh1 (ℓ : Fin N × Fin N) (d : Plane → ℝ) (z : Plane) : ℝ≥0∞ :=
  ∑' k : Fin 2 → ℤ,
    (glueShear β ρ (gridPt ξ ρ ℓ) (D.n ℓ) (D.g ℓ) (fun x => d (x - lattice k)) (z + lattice k) +
      glueBounded β ρ (gridPt ξ ρ ℓ) (D.Bd ℓ) (D.L ℓ) (z + lattice k))

/-- The bound `Sh d z` on the deformation term, depending on the closed set only through its
distance function `d`. -/
def Sh (d : Plane → ℝ) (z : Plane) : ℝ≥0∞ := ∑ ℓ : Fin N × Fin N, D.Sh1 β ℓ d z

variable {β} (h : BumpSpec β) (hρ0 : 0 < ρ)
include h hρ0

/-- The pointwise bound on the deformation term. -/
theorem Sh_pointwise (hN : 0 < N) (hρ : 2 * ρ * N = 1) (hv : ∀ p k, v (p + lattice k) = v p)
    (C : Set Plane) {z p : Plane} (hr : 0 < dist z p) (hrρ : dist z p ≤ ρ)
    (hd : dist z p = Metric.infDist z C) :
    ENNReal.ofReal (inner ℝ (p - z) (D.wf β z - D.wf β p) / dist z p ^ 2) ≤
      D.Sh β (fun x => Metric.infDist x C) z := by
  have hzp : ‖z - p‖ ≤ ρ := by rw [← dist_eq_norm]; exact hrρ
  rw [D.wf_sub_eq_sum h hρ0 hN hρ hv hzp, inner_sum, Finset.sum_div]
  refine (glue_ofReal_sum_le _ _).trans ?_
  have hterm : ∀ p' ∈ activeSet (ρ := ρ) hN hρ ξ z,
      ENNReal.ofReal (inner ℝ (p - z)
        (glueDiff β ρ (gridPt ξ ρ p'.1) (D.e p'.1) (D.n p'.1) (D.g p'.1) (D.vbd p'.1) (D.verr p'.1)
          (D.q p'.1) (z + lattice p'.2) (p + lattice p'.2)) / dist z p ^ 2) ≤
      glueShear β ρ (gridPt ξ ρ p'.1) (D.n p'.1) (D.g p'.1)
          (fun x => Metric.infDist (x - lattice p'.2) C) (z + lattice p'.2) +
        glueBounded β ρ (gridPt ξ ρ p'.1) (D.Bd p'.1) (D.L p'.1) (z + lattice p'.2) := by
    intro p' hp'
    have hz4 := norm_lt_of_mem_activeSet hp'
    have hr' : 0 < dist (z + lattice p'.2) (p + lattice p'.2) := by rwa [dist_add_right]
    have hrρ' : dist (z + lattice p'.2) (p + lattice p'.2) ≤ ρ := by rwa [dist_add_right]
    have hd' : dist (z + lattice p'.2) (p + lattice p'.2) =
        Metric.infDist (z + lattice p'.2) ((fun c => c + lattice p'.2) '' C) := by
      rw [dist_add_right, glue_infDist_image_add, add_sub_cancel_right, ← hd]
    have key := glueDiff_bound h hρ0 (D.loc p'.1) hr' hrρ' hd' hz4
    rw [add_sub_add_right_eq_sub, dist_add_right] at key
    have hfun : (fun x => Metric.infDist x ((fun c => c + lattice p'.2) '' C)) =
        fun x => Metric.infDist (x - lattice p'.2) C := by
      funext x; exact glue_infDist_image_add _ _ _
    rw [hfun] at key
    refine key.trans ?_
    unfold glueBounded
    rw [Set.indicator_of_mem (by rwa [Metric.mem_ball, dist_eq_norm]), add_assoc]
  calc ∑ p' ∈ activeSet (ρ := ρ) hN hρ ξ z, ENNReal.ofReal (inner ℝ (p - z)
        (glueDiff β ρ (gridPt ξ ρ p'.1) (D.e p'.1) (D.n p'.1) (D.g p'.1) (D.vbd p'.1) (D.verr p'.1)
          (D.q p'.1) (z + lattice p'.2) (p + lattice p'.2)) / dist z p ^ 2)
      ≤ ∑ p' ∈ activeSet (ρ := ρ) hN hρ ξ z,
        (glueShear β ρ (gridPt ξ ρ p'.1) (D.n p'.1) (D.g p'.1)
          (fun x => Metric.infDist (x - lattice p'.2) C) (z + lattice p'.2) +
        glueBounded β ρ (gridPt ξ ρ p'.1) (D.Bd p'.1) (D.L p'.1) (z + lattice p'.2)) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑' p' : GluePieceIdx N,
        (glueShear β ρ (gridPt ξ ρ p'.1) (D.n p'.1) (D.g p'.1)
          (fun x => Metric.infDist (x - lattice p'.2) C) (z + lattice p'.2) +
        glueBounded β ρ (gridPt ξ ρ p'.1) (D.Bd p'.1) (D.L p'.1) (z + lattice p'.2)) :=
        ENNReal.sum_le_tsum _
    _ = D.Sh β (fun x => Metric.infDist x C) z := by
        unfold Sh Sh1
        rw [← tsum_fintype (L := SummationFilter.unconditional _)]
        exact ENNReal.tsum_prod (f := fun (ℓ : Fin N × Fin N) (k : Fin 2 → ℤ) =>
          glueShear β ρ (gridPt ξ ρ ℓ) (D.n ℓ) (D.g ℓ)
            (fun x => Metric.infDist (x - lattice k) C) (z + lattice k) +
          glueBounded β ρ (gridPt ξ ρ ℓ) (D.Bd ℓ) (D.L ℓ) (z + lattice k))

omit h hρ0 in
/-- Measurability of the shear term in parameters. -/
theorem measurable_glueShear {α : Type*} [MeasurableSpace α] (h : BumpSpec β) (y n : Plane)
    (g : ℝ → ℝ) {Dd : α → Plane → ℝ} (hD : Measurable (fun r : α × Plane => Dd r.1 r.2)) :
    Measurable (fun r : α × Plane => glueShear β ρ y n g (Dd r.1) r.2) := by
  have hU : MeasurableSet {q : α × Plane |
      q.2 ∈ {x | x ∈ Metric.ball y (4 * ρ) ∧ 0 < Dd q.1 x}} :=
    (measurable_snd Metric.isOpen_ball.measurableSet).inter (measurableSet_lt measurable_const hD)
  have hK := measurable_glueShearKernel_param (D := Dd)
    (U := fun a => {x | x ∈ Metric.ball y (4 * ρ) ∧ 0 < Dd a x}) hD hU n (glueShift y n g)
  have hmap : Measurable (fun r : (α × Plane) × ℝ =>
      ((r.1.1, r.1.2 + r.2 • n, r.2) : α × Plane × ℝ)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (((measurable_snd.comp measurable_fst).add (measurable_snd.smul_const _)).prodMk
        measurable_snd)
  have hF := hK.comp hmap
  have hI := hF.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have hthc : Measurable (glueBump β ρ y) :=
    (contDiff_glueBump (ρ := ρ) (y := y) h).continuous.measurable
  exact (ENNReal.measurable_ofReal.comp (hthc.comp measurable_snd)).mul hI

omit h hρ0 in
/-- Measurability of `Sh` in the parameters (the distance function is a measurable function of a
parameter). -/
theorem measurable_Sh1 {α : Type*} [MeasurableSpace α] (h : BumpSpec β) (ℓ : Fin N × Fin N)
    {Dd : α → Plane → ℝ} (hD : Measurable (fun r : α × Plane => Dd r.1 r.2)) :
    Measurable (fun r : α × Plane => D.Sh1 β ℓ (Dd r.1) r.2) := by
  unfold Sh1
  refine Measurable.tsum fun k => Measurable.add ?_ ?_
  all_goals have hthc : Measurable (glueBump β ρ (gridPt ξ ρ ℓ)) :=
    (contDiff_glueBump (ρ := ρ) (y := gridPt ξ ρ ℓ) h).continuous.measurable
  · have hD' : Measurable (fun q : α × Plane => Dd q.1 (q.2 - lattice k)) :=
      hD.comp (measurable_fst.prodMk (measurable_snd.sub_const _))
    have hm : Measurable (fun r : α × Plane => glueShear β ρ (gridPt ξ ρ ℓ) (D.n ℓ) (D.g ℓ)
        (fun x => Dd r.1 (x - lattice k)) r.2) :=
      measurable_glueShear (ρ := ρ) h (gridPt ξ ρ ℓ) (D.n ℓ) (D.g ℓ)
        (Dd := fun a x => Dd a (x - lattice k)) hD'
    have hm2 : Measurable (fun r : α × Plane => ((r.1, r.2 + lattice k) : α × Plane)) :=
      measurable_fst.prodMk (measurable_snd.add_const _)
    have hc := hm.comp hm2
    exact hc
  · -- the bounded part and the gluing term
    unfold glueBounded
    exact (ENNReal.measurable_ofReal.comp ((hthc.comp (measurable_snd.add_const _)).mul_const _)).add
      ((measurable_const.indicator Metric.isOpen_ball.measurableSet).comp
        (measurable_snd.add_const _))

omit h hρ0 in
theorem measurable_Sh {α : Type*} [MeasurableSpace α] (h : BumpSpec β) {Dd : α → Plane → ℝ}
    (hD : Measurable (fun r : α × Plane => Dd r.1 r.2)) :
    Measurable (fun r : α × Plane => D.Sh β (Dd r.1) r.2) :=
  Finset.measurable_sum _ fun ℓ _ => D.measurable_Sh1 h ℓ hD

omit h hρ0 in
/-- `Sh d` is periodic when `d` is. -/
theorem Sh_add_lattice {d : Plane → ℝ} (hd : ∀ x k, d (x + lattice k) = d x) (k' : Fin 2 → ℤ)
    (z : Plane) : D.Sh β d (z + lattice k') = D.Sh β d z := by
  have hd' : ∀ k x, d (x - lattice k) = d x := by
    intro k x
    have := hd (x - lattice k) k
    rw [sub_add_cancel] at this
    exact this.symm
  unfold Sh Sh1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [hd']
  let e : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) := Equiv.addRight k'
  have hrhs := e.tsum_eq (fun k => glueShear β ρ (gridPt ξ ρ ℓ) (D.n ℓ) (D.g ℓ) d (z + lattice k) +
    glueBounded β ρ (gridPt ξ ρ ℓ) (D.Bd ℓ) (D.L ℓ) (z + lattice k))
  rw [← hrhs]
  refine tsum_congr fun k => ?_
  simp only [e, Equiv.coe_addRight, lattice_add]
  rw [show z + lattice k' + lattice k = z + (lattice k + lattice k') by abel]

end GlueData

end Bressan.DoubleLog
