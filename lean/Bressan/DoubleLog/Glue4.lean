import Bressan.DoubleLog.Glue3
import Bressan.DoubleLog.CellUnfold
import Bressan.DoubleLog.CenterSwap
import Bressan.DoubleLog.MovingDist

/-! # Step 3 of Section 6: the average of `Sh` over the moving disks

For an area-preserving map `Φ`, the average over the centres `c` of `∫_{Φ(B_ρ(c))} Sh` is bounded
by the sum over `ℓ` of the integrals of the shear kernel (Lemma 9), the bounded part and the gluing
term (`Sh_average`). The proof unfolds the sum over `k` over the cell (`lintegral_cell_tsum_shift`)
and uses that each `z` lies in `Φ(B_ρ(c))` for a set of centres `c` of area `πρ²`
(`lintegral_centers_eq`).
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace Bressan.DoubleLog

/-- The distance to the complement of a moving disk, as a function of `(c, x)`, is measurable. -/
theorem measurable_infDist_centers (Φ : AreaMap) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 8) :
    Measurable (fun q : Plane × Plane => Metric.infDist q.2 (Φ '' periodicBall q.1 ρ)ᶜ) := by
  have h1 : ∀ y, ContinuousOn (fun s : ℝ => (fun _ : ℝ => Φ) s y) (Icc (0 : ℝ) 0) :=
    fun y => continuousOn_const
  have h2 : ∀ t ∈ Ioo (0 : ℝ) 0, ∀ y, HasDerivAt (fun s : ℝ => (fun _ : ℝ => Φ) s y)
      ((fun _ : Plane => (0 : Plane)) ((fun _ : ℝ => Φ) t y)) t := by
    intro t _ y
    exact hasDerivAt_const t (Φ y)
  have := measurable_infDist_projIcc (fun _ : ℝ => Φ) (t₀ := 0) (t₁ := 0) le_rfl
    (w := fun _ : Plane => (0 : Plane)) continuous_const (fun _ _ => rfl) h1 h2 hρ0 hρ
  have hm : Measurable (fun q : Plane × Plane => ((0 : ℝ), q.2, q.1)) :=
    measurable_const.prodMk (measurable_snd.prodMk measurable_fst)
  have hc := this.comp hm
  exact hc

theorem isPer_image_periodicBall (Φ : AreaMap) (c : Plane) (ρ : ℝ) :
    IsPer (Φ '' periodicBall c ρ) := by
  rw [periodicBall_eq_perSet, Φ.image_perSet]
  exact isPer_perSet _

theorem infDist_compl_add_lattice {S : Set Plane} (hS : IsPer S) (k : Fin 2 → ℤ) (x : Plane) :
    Metric.infDist (x + lattice k) Sᶜ = Metric.infDist x Sᶜ := by
  have himg : (fun c => c + lattice k) '' Sᶜ = Sᶜ := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa [hS a k] using ha
    · intro hy
      refine ⟨y - lattice k, ?_, by simp⟩
      have := hS (y - lattice k) k
      rw [sub_add_cancel] at this
      exact fun h => hy (this.2 h)
  have := glue_infDist_image_add Sᶜ (lattice k) (x + lattice k)
  rw [himg, add_sub_cancel_right] at this
  exact this

/-- The density `|g'(⟨x - y, n⟩)|` of the shear on `B_{4ρ}(y)`. -/
def glueShearDens (ρ : ℝ) (y n : Plane) (g : ℝ → ℝ) (x : Plane) : ℝ≥0∞ :=
  (Metric.ball y (4 * ρ)).indicator (fun x => ENNReal.ofReal |deriv g (inner ℝ (x - y) n)|) x

open Classical in
/-- The integral of the shear term over the plane: Lemma 9, then the disk `Φ(B_ρ(c)) = S`. -/
theorem lintegral_glueShear_le {β : ℝ → ℝ} (h : BumpSpec β) (ρ : ℝ) (y n : Plane) (g : ℝ → ℝ)
    {S : Set Plane} :
    ∫⁻ z, glueShear β ρ y n g (fun x => Metric.infDist x Sᶜ) z ≤
      ∫⁻ x, (if x ∈ S then 11 * glueShearDens ρ y n g x else 0) := by
  have hdm : Measurable (fun x => Metric.infDist x Sᶜ) :=
    (Metric.continuous_infDist_pt _).measurable
  set U : Set Plane := {x | x ∈ Metric.ball y (4 * ρ) ∧ 0 < Metric.infDist x Sᶜ} with hUdef
  have hU : MeasurableSet U :=
    Metric.isOpen_ball.measurableSet.inter (measurableSet_lt measurable_const hdm)
  calc ∫⁻ z, glueShear β ρ y n g (fun x => Metric.infDist x Sᶜ) z
      ≤ ∫⁻ z, ∫⁻ s, glueShearKernel (fun x => Metric.infDist x Sᶜ) U n (glueShift y n g) (z + s • n) s := by
        refine lintegral_mono fun z => ?_
        unfold glueShear
        refine mul_le_of_le_one_left bot_le ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (glueBump_le_one h z)
    _ ≤ 11 * ∫⁻ x in U, ENNReal.ofReal |deriv (glueShift y n g) (inner ℝ x n)| :=
        lintegral_glueShearKernel_le hdm (fun x => Metric.infDist_nonneg) hU n _
    _ = ∫⁻ x, U.indicator (fun x => 11 * ENNReal.ofReal |deriv (glueShift y n g) (inner ℝ x n)|) x := by
        rw [lintegral_indicator hU, lintegral_const_mul' _ _ (by simp)]
    _ ≤ _ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ U
        · rw [Set.indicator_of_mem hx]
          have hxS : x ∈ S := by
            by_contra hxS
            have := Metric.infDist_zero_of_mem (s := Sᶜ) hxS
            exact absurd hx.2 (by rw [this]; exact lt_irrefl _)
          rw [if_pos hxS]
          refine le_of_eq ?_
          unfold glueShearDens
          rw [Set.indicator_of_mem hx.1]
          have : deriv (glueShift y n g) (inner ℝ x n) = deriv g (inner ℝ (x - y) n) := by
            unfold glueShift
            rw [deriv_comp_sub_const, inner_sub_left]
          rw [this]
        · rw [Set.indicator_of_notMem hx]; exact zero_le

open Classical in
/-- Over the cell and a periodic set `S`: `∫_{cell ∩ S} Σ_k f(z + k) = ∫_S f`. -/
theorem lintegral_inter_tsum_periodic {S : Set Plane} (hS : IsPer S) (hSm : MeasurableSet S)
    {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in unitCell ∩ S, ∑' k : Fin 2 → ℤ, f (z + lattice k) = ∫⁻ z, S.indicator f z := by
  have hcell : MeasurableSet unitCell := TorusArea.unitCell_measurable
  rw [Set.inter_comm, ← Measure.restrict_restrict hSm,
    ← lintegral_indicator hSm]
  have : ∀ z, S.indicator (fun z => ∑' k : Fin 2 → ℤ, f (z + lattice k)) z =
      ∑' k : Fin 2 → ℤ, S.indicator f (z + lattice k) := by
    intro z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      refine tsum_congr fun k => ?_
      rw [Set.indicator_of_mem ((hS z k).2 hz)]
    · rw [Set.indicator_of_notMem hz]
      have : ∀ k : Fin 2 → ℤ, S.indicator f (z + lattice k) = 0 := fun k =>
        Set.indicator_of_notMem (fun h' => hz ((hS z k).1 h')) _
      simp [this]
  simp only [this]
  exact lintegral_cell_tsum_shift (hf.indicator hSm)

theorem measurable_glueShearDens (ρ : ℝ) (y n : Plane) (g : ℝ → ℝ) :
    Measurable (glueShearDens ρ y n g) := by
  unfold glueShearDens
  exact (ENNReal.measurable_ofReal.comp
    (((measurable_deriv g).comp (by fun_prop : Measurable fun x : Plane => inner ℝ (x - y) n)).abs)
    ).indicator Metric.isOpen_ball.measurableSet

theorem measurable_glueBounded {β : ℝ → ℝ} (h : BumpSpec β) (ρ : ℝ) (y : Plane) (Bd L : ℝ) :
    Measurable (glueBounded β ρ y Bd L) := by
  have hthc : Measurable (glueBump β ρ y) := (contDiff_glueBump (ρ := ρ) (y := y) h).continuous.measurable
  unfold glueBounded
  exact (ENNReal.measurable_ofReal.comp (hthc.mul_const _)).add
    (measurable_const.indicator Metric.isOpen_ball.measurableSet)

namespace GlueData

variable {N : ℕ} {ρ : ℝ} {ξ : Plane} {v : Plane → Plane} {β : ℝ → ℝ} (D : GlueData N ρ ξ v)

/-- The density, over the plane, of the bound for the grid point `ℓ`. -/
def Kell (β : ℝ → ℝ) (ℓ : Fin N × Fin N) (x : Plane) : ℝ≥0∞ :=
  11 * glueShearDens ρ (gridPt ξ ρ ℓ) (D.n ℓ) (D.g ℓ) x +
    glueBounded β ρ (gridPt ξ ρ ℓ) (D.Bd ℓ) (D.L ℓ) x

/-- The sum over the grid of the densities. -/
def Ktot (β : ℝ → ℝ) (x : Plane) : ℝ≥0∞ := ∑ ℓ, D.Kell β ℓ x

theorem measurable_Kell (h : BumpSpec β) (ℓ : Fin N × Fin N) : Measurable (D.Kell β ℓ) :=
  (measurable_glueShearDens _ _ _ _).const_mul _ |>.add (measurable_glueBounded h _ _ _ _)

theorem measurable_Ktot (h : BumpSpec β) : Measurable (D.Ktot β) :=
  Finset.measurable_sum _ fun ℓ _ => D.measurable_Kell h ℓ

open Classical in
/-- The bound for one grid point and one centre `c`: `S = Φ(B_ρ(c))`. -/
theorem cell_bound_ell (h : BumpSpec β) {S : Set Plane} (hS : IsPer S) (hSm : MeasurableSet S)
    (ℓ : Fin N × Fin N) :
    ∫⁻ z in unitCell ∩ S, ∑' k : Fin 2 → ℤ,
        (glueShear β ρ (gridPt ξ ρ ℓ) (D.n ℓ) (D.g ℓ) (fun x => Metric.infDist (x - lattice k) Sᶜ)
            (z + lattice k) + glueBounded β ρ (gridPt ξ ρ ℓ) (D.Bd ℓ) (D.L ℓ) (z + lattice k)) ≤
      ∫⁻ x, (if x ∈ S then D.Kell β ℓ x else 0) := by
  have hd' : ∀ k x, Metric.infDist (x - lattice k) Sᶜ = Metric.infDist x Sᶜ := by
    intro k x
    have := infDist_compl_add_lattice hS k (x - lattice k)
    rw [sub_add_cancel] at this
    exact this.symm
  simp only [hd']
  set a : Plane → ℝ≥0∞ := glueShear β ρ (gridPt ξ ρ ℓ) (D.n ℓ) (D.g ℓ)
    (fun x => Metric.infDist x Sᶜ) with ha
  set hl : Plane → ℝ≥0∞ := glueBounded β ρ (gridPt ξ ρ ℓ) (D.Bd ℓ) (D.L ℓ) with hhl
  have ham : Measurable a := by
    have := measurable_glueShear (ρ := ρ) (β := β) h (gridPt ξ ρ ℓ) (D.n ℓ) (D.g ℓ)
      (Dd := fun (_ : Unit) x => Metric.infDist x Sᶜ)
      ((Metric.continuous_infDist_pt _).measurable.comp measurable_snd)
    have hc := this.comp (measurable_const.prodMk measurable_id : Measurable fun z : Plane => ((), z))
    exact hc
  have hhm : Measurable hl := measurable_glueBounded h _ _ _ _
  have hsum : Measurable (fun z => ∑' k : Fin 2 → ℤ, a (z + lattice k)) :=
    Measurable.tsum fun k => ham.comp (measurable_id.add_const _)
  simp only [ENNReal.tsum_add]
  rw [lintegral_add_left hsum]
  have I1 : ∫⁻ z in unitCell ∩ S, ∑' k : Fin 2 → ℤ, a (z + lattice k) ≤
      ∫⁻ x, (if x ∈ S then 11 * glueShearDens ρ (gridPt ξ ρ ℓ) (D.n ℓ) (D.g ℓ) x else 0) := by
    calc _ ≤ ∫⁻ z in unitCell, ∑' k : Fin 2 → ℤ, a (z + lattice k) :=
          lintegral_mono_set Set.inter_subset_left
      _ = ∫⁻ z, a z := lintegral_cell_tsum_shift ham
      _ ≤ _ := lintegral_glueShear_le h ρ _ _ _
  have I2 : ∫⁻ z in unitCell ∩ S, ∑' k : Fin 2 → ℤ, hl (z + lattice k) =
      ∫⁻ x, (if x ∈ S then hl x else 0) := by
    rw [lintegral_inter_tsum_periodic hS hSm hhm]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ S <;> simp [hx]
  refine (add_le_add I1 I2.le).trans_eq ?_
  rw [← lintegral_add_left]
  · refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ S <;> simp [hx, Kell, hhl]
  · exact (measurable_glueShearDens _ _ _ _).const_mul _ |>.ite hSm measurable_const

open Classical in
/-- The bound for one centre `c`: `∫_{cell ∩ Φ(B_ρ(c))} Sh ≤ ∫_{Φ(B_ρ(c))} Ktot`. -/
theorem cell_bound (h : BumpSpec β) {S : Set Plane} (hS : IsPer S) (hSm : MeasurableSet S) :
    ∫⁻ z in unitCell ∩ S, D.Sh β (fun x => Metric.infDist x Sᶜ) z ≤
      ∫⁻ x, (if x ∈ S then D.Ktot β x else 0) := by
  have hmeas : ∀ ℓ : Fin N × Fin N, Measurable
      (fun z => D.Sh1 β ℓ (fun x => Metric.infDist x Sᶜ) z) := by
    intro ℓ
    have := D.measurable_Sh1 h ℓ (α := Unit) (Dd := fun _ x => Metric.infDist x Sᶜ)
      ((Metric.continuous_infDist_pt _).measurable.comp measurable_snd)
    have hc := this.comp (measurable_const.prodMk measurable_id : Measurable fun z : Plane => ((), z))
    exact hc
  unfold Sh
  rw [lintegral_finsetSum _ fun ℓ _ => hmeas ℓ]
  have : ∫⁻ x, (if x ∈ S then D.Ktot β x else 0) =
      ∑ ℓ, ∫⁻ x, (if x ∈ S then D.Kell β ℓ x else 0) := by
    have hfs := lintegral_finsetSum (μ := (volume : Measure Plane)) Finset.univ
      (f := fun (ℓ : Fin N × Fin N) (x : Plane) => if x ∈ S then D.Kell β ℓ x else 0)
      (fun ℓ _ => (D.measurable_Kell h ℓ).ite hSm measurable_const)
    rw [← hfs]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ S <;> simp [hx, Ktot]
  rw [this]
  exact Finset.sum_le_sum fun ℓ _ => D.cell_bound_ell h hS hSm ℓ

open Classical in
/-- The average over the disks: `∫_c ∫_{cell ∩ Φ(B_ρ(c))} Sh ≤ πρ² ∫ Ktot`. -/
theorem average_le (h : BumpSpec β) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ 1 / 8) (Φ : AreaMap) :
    ∫⁻ c in unitCell, ∫⁻ z in unitCell ∩ (Φ '' periodicBall c ρ),
        D.Sh β (fun x => Metric.infDist x (Φ '' periodicBall c ρ)ᶜ) z ≤
      ENNReal.ofReal (Real.pi * ρ ^ 2) * ∫⁻ x, D.Ktot β x := by
  rw [← lintegral_centers_eq Φ hρ0.le (by linarith) (D.measurable_Ktot h)]
  refine lintegral_mono fun c => ?_
  exact D.cell_bound h (isPer_image_periodicBall Φ c ρ)
    (Φ.isOpen_image_periodicBall c ρ).measurableSet

end GlueData

end Bressan.DoubleLog
