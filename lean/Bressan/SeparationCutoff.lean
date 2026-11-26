import Bressan.SeparationStream
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # A smooth cutoff on the plane, and estimates on boxes

Section 3, Step 3 of the paper on Conjecture 2. The cutoff `χ(p) = b(p₁) b(p₂)` is the product of a
smooth function `b` of one variable that equals one on `[-3,3]` and vanishes off `(-4,4)`. Its
rotated gradient `∇^⊥χ = (-b(p₁) b'(p₂), b'(p₁) b(p₂))` is divergence-free. We also compare the
Frobenius norm with the operator norm, and bound the integral of a `ℤ²`-periodic function over the
box `[-4,4]²` by `81` times its integral over the unit cell. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ContDiff Topology ENNReal
namespace Bressan.Separation.Localize

/-- A smooth function on the line, equal to one on `[-3,3]` and to zero off `(-4,4)`. -/
def bump (x : ℝ) : ℝ := smoothTransition (x + 4) * smoothTransition (4 - x)

theorem bump_smooth : ContDiff ℝ ∞ bump := by
  unfold bump; fun_prop

theorem bump_deriv_smooth : ContDiff ℝ ∞ (deriv bump) :=
  (contDiff_infty_iff_deriv.mp bump_smooth).2

theorem bump_one {x : ℝ} (hx : |x| ≤ 3) : bump x = 1 := by
  have := abs_le.mp hx
  rw [bump, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith), mul_one]

theorem bump_zero {x : ℝ} (hx : 4 ≤ |x|) : bump x = 0 := by
  rcases le_abs'.mp hx with h | h
  · rw [bump, smoothTransition.zero_of_nonpos (by linarith : x + 4 ≤ 0), zero_mul]
  · rw [bump, smoothTransition.zero_of_nonpos (by linarith : 4 - x ≤ 0), mul_zero]

theorem deriv_bump_inner {x : ℝ} (hx : |x| < 3) : deriv bump x = 0 := by
  have : bump =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    exact bump_one hy.le
  rw [this.deriv_eq, deriv_const]

theorem deriv_bump_outer {x : ℝ} (hx : 4 < |x|) : deriv bump x = 0 := by
  have : bump =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    exact bump_zero hy.le
  rw [this.deriv_eq, deriv_const]

/-- The derivative of `q ↦ a(q₁) b(q₂)`. -/
theorem hasFDerivAt_tensor {a b : ℝ → ℝ} {p : Plane} (ha : DifferentiableAt ℝ a (p 0))
    (hb : DifferentiableAt ℝ b (p 1)) :
    HasFDerivAt (fun q : Plane => a (q 0) * b (q 1))
      (a (p 0) • (deriv b (p 1) • coordCLM 1) + b (p 1) • (deriv a (p 0) • coordCLM 0)) p := by
  have h0 : HasFDerivAt (fun q : Plane => a (q 0)) (deriv a (p 0) • coordCLM 0) p :=
    ha.hasDerivAt.comp_hasFDerivAt p (coordCLM 0).hasFDerivAt
  have h1 : HasFDerivAt (fun q : Plane => b (q 1)) (deriv b (p 1) • coordCLM 1) p :=
    hb.hasDerivAt.comp_hasFDerivAt p (coordCLM 1).hasFDerivAt
  exact h0.mul h1

/-- The cutoff `χ(p) = b(p₁) b(p₂)`. -/
def cutoff (p : Plane) : ℝ := bump (p 0) * bump (p 1)

/-- The rotated gradient `∇^⊥χ = (-∂₂χ, ∂₁χ)` of the cutoff. -/
def cutoffPerp (p : Plane) : Plane :=
  (-(bump (p 0) * deriv bump (p 1))) • e₀ + (deriv bump (p 0) * bump (p 1)) • e₁

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  (bump_smooth.comp (contDiff_coord 0)).mul (bump_smooth.comp (contDiff_coord 1))

theorem cutoffPerp_smooth : ContDiff ℝ ∞ cutoffPerp :=
  ((((bump_smooth.comp (contDiff_coord 0)).mul (bump_deriv_smooth.comp (contDiff_coord 1))).neg).smul
    contDiff_const).add
  (((bump_deriv_smooth.comp (contDiff_coord 0)).mul (bump_smooth.comp (contDiff_coord 1))).smul
    contDiff_const)

theorem cutoffPerp_apply (p : Plane) :
    cutoffPerp p 0 = -(bump (p 0) * deriv bump (p 1)) ∧
      cutoffPerp p 1 = deriv bump (p 0) * bump (p 1) := by
  constructor <;> simp [cutoffPerp]

theorem cutoff_hasFDerivAt (p : Plane) : HasFDerivAt cutoff (fderiv ℝ cutoff p) p :=
  (cutoff_smooth.differentiable (by simp) p).hasFDerivAt

theorem cutoffPerp_hasFDerivAt (p : Plane) : HasFDerivAt cutoffPerp (fderiv ℝ cutoffPerp p) p :=
  (cutoffPerp_smooth.differentiable (by simp) p).hasFDerivAt

theorem fderiv_cutoff_apply (p v : Plane) :
    fderiv ℝ cutoff p v = deriv bump (p 0) * bump (p 1) * v 0 + bump (p 0) * deriv bump (p 1) * v 1 := by
  have hd := bump_smooth.differentiable (by simp)
  have h : HasFDerivAt cutoff _ p := hasFDerivAt_tensor (hd (p 0)) (hd (p 1))
  rw [h.fderiv]
  simp
  ring

/-- The rotated gradient of the cutoff is divergence-free. -/
theorem cutoffPerp_divergence (p : Plane) :
    fderiv ℝ cutoffPerp p e₀ 0 + fderiv ℝ cutoffPerp p e₁ 1 = 0 := by
  have hd := bump_smooth.differentiable (by simp)
  have hd' := bump_deriv_smooth.differentiable (by simp)
  have hA := ((hasFDerivAt_tensor (hd (p 0)) (hd' (p 1))).neg).smul_const e₀
  have hB := (hasFDerivAt_tensor (hd' (p 0)) (hd (p 1))).smul_const e₁
  have h : HasFDerivAt cutoffPerp _ p := hA.add hB
  rw [h.fderiv]
  simp
  ring

theorem cutoff_box_two {p : Plane} (hp : p ∈ box 2) : cutoff p = 1 ∧ cutoffPerp p = 0 := by
  obtain ⟨h0, h1⟩ := hp
  refine ⟨by rw [cutoff, bump_one (by linarith), bump_one (by linarith), mul_one], ?_⟩
  rw [cutoffPerp, deriv_bump_inner (by linarith : |p 1| < 3),
    deriv_bump_inner (by linarith : |p 0| < 3)]
  simp

theorem cutoff_off_box {p : Plane} (hp : p ∉ box 4) : cutoff p = 0 ∧ cutoffPerp p = 0 := by
  simp only [box, mem_setOf_eq, not_and_or, not_le] at hp
  rcases hp with h | h
  · rw [cutoff, cutoffPerp, bump_zero h.le, deriv_bump_outer h]
    simp
  · rw [cutoff, cutoffPerp, bump_zero h.le, deriv_bump_outer h]
    simp

/-! ### Boxes and norms -/

theorem norm_le_abs_coords (x : Plane) : ‖x‖ ≤ |x 0| + |x 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [Real.sqrt_le_left (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1)]

theorem norm_le_of_mem_box {R : ℝ} {p : Plane} (hp : p ∈ box R) : ‖p‖ ≤ 2 * R := by
  have := norm_le_abs_coords p
  linarith [hp.1, hp.2]

theorem box_closed (R : ℝ) : IsClosed (box R) := by
  have c : ∀ i : Fin 2, Continuous (fun p : Plane => |p i|) :=
    fun i => continuous_abs.comp (contDiff_coord (n := 0) i).continuous
  exact (isClosed_le (c 0) continuous_const).inter (isClosed_le (c 1) continuous_const)

theorem box_compact (R : ℝ) : IsCompact (box R) :=
  Metric.isCompact_of_isClosed_isBounded (box_closed R)
    ((Metric.isBounded_closedBall (x := (0:Plane)) (r := 2 * R)).subset fun p hp => by
      simpa using norm_le_of_mem_box hp)

theorem box_volume {R : ℝ} (hR : 0 ≤ R) : volume (box R) = ENNReal.ofReal ((2 * R) ^ 2) := by
  have pair : MeasurePreserving (fun p : Plane => (p 0, p 1)) volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have : box R = (fun p : Plane => (p 0, p 1)) ⁻¹' (Icc (-R) R ×ˢ Icc (-R) R) := by
    ext p
    simp only [box, mem_setOf_eq, mem_preimage, mem_prod, mem_Icc, abs_le]
  rw [this, pair.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

theorem coordCLM_norm_le (i : Fin 2) : ‖coordCLM i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa [Real.norm_eq_abs] using coord_le_norm x i

theorem frobenius_le (L : Plane →L[ℝ] Plane) : frobenius L ≤ 2 * ‖L‖ := by
  unfold frobenius
  rw [Fin.sum_univ_two]
  have h0 : ‖L e₀‖ ≤ ‖L‖ := by simpa using L.le_opNorm e₀
  have h1 : ‖L e₁‖ ≤ ‖L‖ := by simpa using L.le_opNorm e₁
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [norm_nonneg (L e₀), norm_nonneg (L e₁)]

theorem norm_le_gradientSize (L : Plane →L[ℝ] Plane) : ‖L‖ ≤ 2 * gradientSize L := by
  have hs : gradientSize L = Real.sqrt (‖L e₀‖ ^ 2 + ‖L e₁‖ ^ 2) := by
    rw [gradientSize, Fin.sum_univ_two]
  have g0 : ‖L e₀‖ ≤ gradientSize L := by
    rw [hs]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖L e₁‖])
  have g1 : ‖L e₁‖ ≤ gradientSize L := by
    rw [hs]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖L e₀‖])
  refine L.opNorm_le_bound (by linarith [norm_nonneg (L e₀)]) fun v => ?_
  have hv : L v = v 0 • L e₀ + v 1 • L e₁ := by
    conv_lhs => rw [plane_decomp v]
    simp
  rw [hv]
  calc ‖v 0 • L e₀ + v 1 • L e₁‖ ≤ |v 0| * ‖L e₀‖ + |v 1| * ‖L e₁‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖v‖ * gradientSize L + ‖v‖ * gradientSize L := by
        gcongr
        · exact coord_le_norm v 0
        · exact coord_le_norm v 1
    _ = 2 * gradientSize L * ‖v‖ := by ring

/-! ### Periodic integrals over the box `[-4,4]²` -/

theorem unitCell_measurable : MeasurableSet unitCell := by
  have : unitCell = ⋂ i : Fin 2, (fun p : Plane => p i) ⁻¹' Ico 0 1 := by
    ext p; simp [unitCell]
  rw [this]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (contDiff_coord (n := 0) i).continuous.measurable

theorem neg_lattice (k : Fin 2 → ℤ) : -lattice k = lattice (-k) := by
  ext i
  simp [lattice]

/-- The integral over `[-4,4]²` of a `ℤ²`-periodic function is at most `81` times its integral over
the unit cell. -/
theorem lintegral_box_le {G : Plane → ℝ≥0∞} (hG : ∀ p k, G (p + lattice k) = G p) :
    ∫⁻ p in box 4, G p ≤ 81 * ∫⁻ p in unitCell, G p := by
  let c : (Fin 2 → Fin 9) → Plane := fun j => lattice (fun i => ((j i : ℕ) : ℤ) - 4)
  have cover : box 4 ⊆ ⋃ j, (fun p => p + -c j) ⁻¹' unitCell := by
    intro p hp
    have bnd : ∀ i : Fin 2, -4 ≤ p i ∧ p i ≤ 4 := by
      intro i
      fin_cases i
      · exact abs_le.mp hp.1
      · exact abs_le.mp hp.2
    have fl : ∀ i : Fin 2, 0 ≤ ⌊p i⌋ + 4 ∧ ⌊p i⌋ + 4 < 9 := by
      intro i
      have h1 : (-4 : ℤ) ≤ ⌊p i⌋ := Int.le_floor.mpr (by push_cast; linarith [(bnd i).1])
      have h2 : ⌊p i⌋ ≤ (4 : ℤ) := Int.floor_le_iff.mpr (by push_cast; linarith [(bnd i).2])
      omega
    refine mem_iUnion.mpr ⟨fun i => ⟨(⌊p i⌋ + 4).toNat, by have := fl i; omega⟩, ?_⟩
    intro i
    have e : (((⌊p i⌋ + 4).toNat : ℕ) : ℤ) - 4 = ⌊p i⌋ := by
      rw [Int.toNat_of_nonneg (fl i).1]; ring
    simp only [c, PiLp.add_apply, PiLp.neg_apply, lattice, e]
    rw [← sub_eq_add_neg, Int.self_sub_floor]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  calc ∫⁻ p in box 4, G p ≤ ∫⁻ p in ⋃ j, (fun p => p + -c j) ⁻¹' unitCell, G p :=
        lintegral_mono_set cover
    _ ≤ ∑' j, ∫⁻ p in (fun p => p + -c j) ⁻¹' unitCell, G p := lintegral_iUnion_le _ _
    _ = ∑' j : Fin 2 → Fin 9, ∫⁻ p in unitCell, G p := by
        congr 1
        ext j
        have e := (measurePreserving_add_right volume (-c j)).setLIntegral_comp_preimage_emb
          (measurableEmbedding_addRight (-c j)) G unitCell
        rw [← e]
        refine setLIntegral_congr_fun (measurableSet_preimage (measurable_add_const _)
          ?_) fun p _ => ?_
        · exact unitCell_measurable
        · simp only [c, neg_lattice, hG]
    _ = 81 * ∫⁻ p in unitCell, G p := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        norm_num

end Bressan.Separation.Localize
