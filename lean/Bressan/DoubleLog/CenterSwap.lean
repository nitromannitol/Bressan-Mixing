import Bressan.DoubleLog.EnergyGrowth

/-! # Averaging over the centres of the moving disks

For an area-preserving map `Φ` and `0 ≤ ρ ≤ 1/2`, every point `x` of the plane lies in
`Φ(B_ρ(c))` (periodic disk) for a set of centres `c ∈ [0,1)²` of area exactly `πρ²`
(`AreaMap.volume_centers`). Hence, swapping the integrals in `c` and `x`,
`∫_{c ∈ [0,1)²} ∫_{x ∈ Φ(B_ρ(c))} H(x) = πρ² ∫_{ℝ²} H` (`lintegral_centers_eq`), and the same with
`≤` for every kernel bounded by `H` on `Φ(B_ρ(c))` and vanishing outside (`lintegral_centers_le`).
This is the average over the disks in Step 3 of Section 6 of the paper.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Bressan.DoubleLog

/-- The set of pairs `(c, x)` with `x ∈ Φ(B_ρ(c))` is measurable. -/
theorem measurableSet_centers_prod (Φ : AreaMap) (ρ : ℝ) :
    MeasurableSet {q : Plane × Plane | q.2 ∈ Φ '' periodicBall q.1 ρ} := by
  have hm : Measurable (fun q : Plane × Plane => ((0 : ℝ), q.2, q.1)) :=
    measurable_const.prodMk (measurable_snd.prodMk measurable_fst)
  exact hm (measurableSet_moving (fun _ => Φ) (fun _ => continuous_const) ρ)

open Classical in
/-- Average over the centres: `∫_{c ∈ [0,1)²} ∫_{x ∈ Φ(B_ρ(c))} H(x) dx dc = πρ² ∫ H`. -/
theorem lintegral_centers_eq (Φ : AreaMap) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2)
    {H : Plane → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ c in unitCell, ∫⁻ x, (if x ∈ Φ '' periodicBall c ρ then H x else 0) =
      ENNReal.ofReal (Real.pi * ρ ^ 2) * ∫⁻ x, H x := by
  have hF : Measurable (fun q : Plane × Plane =>
      if q.2 ∈ Φ '' periodicBall q.1 ρ then H q.2 else 0) :=
    Measurable.ite (measurableSet_centers_prod Φ ρ) (hH.comp measurable_snd) measurable_const
  rw [lintegral_lintegral_swap (μ := volume.restrict unitCell) (ν := volume)
    (f := fun c x => if x ∈ Φ '' periodicBall c ρ then H x else 0) hF.aemeasurable]
  have hin : ∀ x, ∫⁻ c in unitCell, (if x ∈ Φ '' periodicBall c ρ then H x else 0) =
      H x * ENNReal.ofReal (Real.pi * ρ ^ 2) := by
    intro x
    have hBm : MeasurableSet {c : Plane | x ∈ Φ '' periodicBall c ρ} := by
      have hm : Measurable (fun c : Plane => ((c, x) : Plane × Plane)) :=
        measurable_id.prodMk measurable_const
      exact hm (measurableSet_centers_prod Φ ρ)
    have : (fun c => if x ∈ Φ '' periodicBall c ρ then H x else 0) =
        {c : Plane | x ∈ Φ '' periodicBall c ρ}.indicator (fun _ => H x) := by
      funext c; exact (if_congr Iff.rfl rfl rfl)
    rw [this, lintegral_indicator_const hBm, Measure.restrict_apply hBm,
      ← Φ.volume_centers x hρ0 hρ]
    congr 2
    ext c; simp [and_comm]
  simp only [hin]
  rw [lintegral_mul_const _ hH, mul_comm]

open Classical in
/-- Average over the centres, inequality form: if `K c x ≤ H x` for `x ∈ Φ(B_ρ(c))` and
`K c x = 0` otherwise, then `∫_{c ∈ [0,1)²} ∫ K(c, x) dx dc ≤ πρ² ∫ H`. -/
theorem lintegral_centers_le (Φ : AreaMap) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2)
    {K : Plane → Plane → ℝ≥0∞} (_hK : Measurable (fun q : Plane × Plane => K q.1 q.2))
    {H : Plane → ℝ≥0∞} (hH : Measurable H)
    (hKH : ∀ c x, K c x ≤ if x ∈ Φ '' periodicBall c ρ then H x else 0) :
    ∫⁻ c in unitCell, ∫⁻ x, K c x ≤ ENNReal.ofReal (Real.pi * ρ ^ 2) * ∫⁻ x, H x := by
  rw [← lintegral_centers_eq Φ hρ0 hρ hH]
  exact lintegral_mono fun c => lintegral_mono fun x => hKH c x

end Bressan.DoubleLog
