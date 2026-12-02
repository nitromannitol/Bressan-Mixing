import Bressan.DoubleLog.Basic

/-! # The shear slice estimate (Lemma 9 of the paper)

This file proves Lemma 9 of the paper (`\label{lem:slice}`, Section 6), the estimate
`∫_{O₁} |w(p) − w(z)·(p − z)| / r² ≤ 11 ∫_{O ∩ W} |Dw|` for the shear `w(x) = g(x·n) e`, as
`slice_bound`. The proof follows the paper: the fundamental theorem of calculus along the slice
`z + s n`, the elementary bound `|τ|/r² ≤ ϖ(s, a)` (`abs_div_sq_le_varpi`), Tonelli twice and
translation invariance, and `∫ ϖ(s, a) ds = 4 + 4√3 < 11` (`lintegral_varpi_le`).
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Bressan.DoubleLog

/-- The weight `ϖ(s, a)` of the proof of Lemma 9: `2/a` for `|s| ≤ a`, and `√(3a) |s|^{-3/2}`
for `|s| > a`. -/
def varpi (s a : ℝ) : ℝ :=
  if |s| ≤ a then 2 / a else √(3 * a) * |s| ^ (-(3 / 2 : ℝ))

lemma varpi_nonneg (s a : ℝ) : 0 ≤ varpi s a := by
  unfold varpi
  split_ifs with h
  · exact div_nonneg zero_le_two ((abs_nonneg s).trans h)
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (abs_nonneg s) _)

lemma varpi_neg (s a : ℝ) : varpi (-s) a = varpi s a := by
  simp [varpi]

lemma varpi_zero (s : ℝ) : varpi s 0 = 0 := by
  unfold varpi
  split_ifs with h
  · simp
  · simp

lemma measurable_varpi : Measurable (fun p : ℝ × ℝ => varpi p.1 p.2) := by
  unfold varpi
  refine Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) ?_
  exact (by fun_prop : Measurable fun p : ℝ × ℝ => √(3 * p.2)).mul
    ((by fun_prop : Measurable fun p : ℝ × ℝ => |p.1|).pow_const _)

/-- The elementary estimate of the proof of Lemma 9: `|τ| / r² ≤ ϖ(s, a)`, where `r` is the radius
at `z`, `a` the radius at `z + s n`, and `τ² ≤ r² - s²`. -/
lemma abs_div_sq_le_varpi {r a s τ : ℝ} (hr : 0 < r) (hs : |s| ≤ r) (hτ : τ ^ 2 ≤ r ^ 2 - s ^ 2)
    (hra : r ≤ |s| + a) (har : a ≤ 2 * r) : |τ| / r ^ 2 ≤ varpi s a := by
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have hsq : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  have ha0 : 0 ≤ a := by linarith
  unfold varpi
  split_ifs with h
  · have hapos : 0 < a := by linarith
    have hτr : |τ| ≤ r := abs_le_of_sq_le_sq (by nlinarith) hr.le
    rw [div_le_div_iff₀ (by positivity) hapos]
    nlinarith [mul_le_mul_of_nonneg_right hτr hapos.le]
  · rw [not_le] at h
    have hspos : 0 < |s| := lt_of_le_of_lt ha0 h
    have h3 : τ ^ 2 ≤ 3 * a * |s| := by nlinarith
    have hτ' : |τ| ≤ √(3 * a) * √|s| := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.abs_le_sqrt (h3.trans_eq (by ring))
    have hr2 : |s| ^ 2 ≤ r ^ 2 := by nlinarith
    have hrpow : |s| ^ (-(3 / 2 : ℝ)) = √|s| / |s| ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hspos]
      norm_num
    rw [hrpow, ← mul_div_assoc]
    calc |τ| / r ^ 2 ≤ (√(3 * a) * √|s|) / r ^ 2 := by gcongr
      _ ≤ (√(3 * a) * √|s|) / |s| ^ 2 := by gcongr

/-- The half-line integral `∫_a^∞ √(3a) s^{-3/2} ds = 2 √3`. -/
lemma lintegral_tail {a : ℝ} (ha : 0 < a) :
    ∫⁻ s in Ioi a, ENNReal.ofReal (√(3 * a) * s ^ (-(3 / 2 : ℝ))) =
      ENNReal.ofReal (2 * √3) := by
  have hint : IntegrableOn (fun s : ℝ => √(3 * a) * s ^ (-(3 / 2 : ℝ))) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) ha).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ha]
    have h1 : a ^ (-(3 / 2 : ℝ) + 1) = (√a)⁻¹ := by
      rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, Real.rpow_neg ha.le,
        ← Real.sqrt_eq_rpow]
    rw [h1, Real.sqrt_mul (by norm_num)]
    have : 0 < √a := Real.sqrt_pos.2 ha
    field_simp
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (ha.le.trans (le_of_lt hs)) _)

/-- `∫_ℝ ϖ(s, a) ds = 4 + 4√3`, here only as an upper bound. -/
lemma lintegral_varpi_le {a : ℝ} (ha : 0 < a) :
    ∫⁻ s, ENNReal.ofReal (varpi s a) ≤ ENNReal.ofReal (4 + 4 * √3) := by
  set u : ℝ → ℝ≥0∞ := fun s =>
    (Icc 0 a).indicator (fun _ => ENNReal.ofReal (2 / a)) s +
      (Ioi a).indicator (fun s => ENNReal.ofReal (√(3 * a) * s ^ (-(3 / 2 : ℝ)))) s with hu
  have hpos : ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal (varpi s a) ≤ u s := by
    intro s hs
    unfold varpi
    by_cases h : |s| ≤ a
    · rw [if_pos h, abs_of_nonneg hs] at *
      simp only [hu]
      rw [Set.indicator_of_mem (show s ∈ Icc 0 a from ⟨hs, h⟩)]
      exact le_self_add
    · rw [if_neg h, abs_of_nonneg hs]
      have h' : s ∈ Ioi a := by
        rw [abs_of_nonneg hs] at h
        exact not_le.1 h
      simp only [hu]
      rw [Set.indicator_of_mem h']
      exact le_add_self
  have hle : ∀ s, ENNReal.ofReal (varpi s a) ≤ u s + u (-s) := by
    intro s
    rcases le_total 0 s with hs | hs
    · exact (hpos s hs).trans le_self_add
    · have := hpos (-s) (by linarith)
      rw [varpi_neg] at this
      exact this.trans le_add_self
  have hum : Measurable u := by
    refine Measurable.add ?_ ?_
    · exact measurable_const.indicator measurableSet_Icc
    · exact (by fun_prop : Measurable fun s : ℝ =>
        ENNReal.ofReal (√(3 * a) * s ^ (-(3 / 2 : ℝ)))).indicator measurableSet_Ioi
  have hu1 : ∫⁻ s, u s = ENNReal.ofReal (2 + 2 * √3) := by
    rw [hu, lintegral_add_left (measurable_const.indicator measurableSet_Icc),
      lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Ioi,
      lintegral_tail ha]
    simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  calc ∫⁻ s, ENNReal.ofReal (varpi s a) ≤ ∫⁻ s, (u s + u (-s)) := lintegral_mono hle
    _ = (∫⁻ s, u s) + ∫⁻ s, u (-s) := lintegral_add_left hum _
    _ = ENNReal.ofReal (2 + 2 * √3) + ENNReal.ofReal (2 + 2 * √3) := by
        rw [hu1]
        congr 1
        rw [(Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding]
        exact hu1
    _ = ENNReal.ofReal (4 + 4 * √3) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

lemma norm_sq_eq_inner_sq {e n : Plane} (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    (hen : inner ℝ e n = 0) (v : Plane) :
    ‖v‖ ^ 2 = inner ℝ v e ^ 2 + inner ℝ v n ^ 2 := by
  have ho : Orthonormal ℝ ![e, n] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [he, hn, hen, real_inner_comm]
  have hc : Fintype.card (Fin 2) = Module.finrank ℝ Plane := by simp [Plane]
  let b := (basisOfOrthonormalOfCardEqFinrank ho hc).toOrthonormalBasis (by simpa using ho)
  have := b.sum_sq_norm_inner_left v
  have hb : ∀ i, b i = ![e, n] i := by
    intro i; simp [b]
  simp only [Fin.sum_univ_two, hb] at this
  simpa [Real.norm_eq_abs, sq_abs] using this.symm

open scoped Classical in
/-- The integrand of the proof of Lemma 9, as a function of the point `x` and the slice
parameter `s`. -/
def sliceKernel (S U : Set Plane) (n : Plane) (g : ℝ → ℝ) (x : Plane) (s : ℝ) : ℝ≥0∞ :=
  if x ∈ U then
    ENNReal.ofReal (varpi s (Metric.infDist x S)) * ENNReal.ofReal |deriv g (inner ℝ x n)|
  else 0

/-- The pointwise estimate of the proof of Lemma 9, for one point `z` and its projection `q`. -/
lemma slice_pointwise {S W U : Set Plane} {z q : Plane} (hr : 0 < Metric.infDist z S)
    (hq : dist z q = Metric.infDist z S) (hW : Metric.closedBall z (Metric.infDist z S) ⊆ W)
    (hU : Metric.ball z (Metric.infDist z S) ⊆ U) {e n : Plane} (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    (hen : inner ℝ e n = 0) {g : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hg : ContDiffOn ℝ 1 g I)
    (hWI : ∀ x ∈ W, inner ℝ x n ∈ I) :
    ENNReal.ofReal (|g (inner ℝ q n) - g (inner ℝ z n)| * |inner ℝ (q - z) e| /
        Metric.infDist z S ^ 2) ≤
      ∫⁻ s, sliceKernel S U n g (z + s • n) s := by
  set r := Metric.infDist z S with hrdef
  set t : ℝ := inner ℝ z n with ht
  set l : ℝ := inner ℝ (q - z) n with hl
  set τ : ℝ := inner ℝ (q - z) e with hτdef
  have hqz : ‖q - z‖ = r := by rw [← hq, dist_comm, dist_eq_norm]
  have hlτ : l ^ 2 + τ ^ 2 = r ^ 2 := by
    rw [← hqz, norm_sq_eq_inner_sq he hn hen (q - z)]; ring
  have hlr : |l| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg τ]) hr.le
  have hdist : ∀ s : ℝ, dist (z + s • n) z = |s| := by
    intro s; simp [dist_eq_norm, norm_smul, hn]
  have hinner : ∀ s : ℝ, inner ℝ (z + s • n) n = t + s := by
    intro s
    simp [inner_add_left, inner_smul_left, hn, ht]
  have hmemI : ∀ s : ℝ, |s| ≤ r → t + s ∈ I := by
    intro s hs
    rw [← hinner]
    refine hWI _ (hW ?_)
    rw [Metric.mem_closedBall, hdist]; exact hs
  have hqn : inner ℝ q n = t + l := by
    simp only [hl, ht, inner_sub_left]; ring
  -- fundamental theorem of calculus
  have hgd : ∀ x ∈ I, HasDerivAt g (deriv g x) x := fun x hx =>
    ((hg.differentiableOn one_ne_zero).differentiableAt (hI.mem_nhds hx)).hasDerivAt
  have hcont : ContinuousOn (deriv g) I := hg.continuousOn_deriv_of_isOpen hI le_rfl
  have hsub : ∀ s ∈ uIcc 0 l, |s| ≤ r := by
    intro s hs
    have : |s| ≤ |l| := by
      rcases le_total 0 l with h | h
      · rw [uIcc_of_le h] at hs
        rw [abs_of_nonneg hs.1, abs_of_nonneg h]; exact hs.2
      · rw [uIcc_of_ge h] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos h]; linarith [hs.1]
    exact this.trans hlr
  have hFTC : g (t + l) - g t = ∫ s in (0 : ℝ)..l, deriv g (t + s) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => g (t + s))
      (f' := fun s => deriv g (t + s)) (a := 0) (b := l)
      (fun s hs => by
        have := (hgd _ (hmemI s (hsub s hs))).comp_const_add t s
        simpa using this)
      (by
        refine ContinuousOn.intervalIntegrable ?_
        exact hcont.comp (by fun_prop) (fun s hs => hmemI s (hsub s hs)))
    simpa using this.symm
  have hC : ENNReal.ofReal |g (inner ℝ q n) - g (inner ℝ z n)| ≤
      ∫⁻ s in uIoc 0 l, ENNReal.ofReal |deriv g (t + s)| := by
    have hint : IntegrableOn (fun s => deriv g (t + s)) (uIoc 0 l) := by
      have : IntervalIntegrable (fun s => deriv g (t + s)) volume 0 l :=
        ContinuousOn.intervalIntegrable (hcont.comp (by fun_prop)
          (fun s hs => hmemI s (hsub s hs)))
      exact (intervalIntegrable_iff.1 this)
    rw [hqn, ← ht, hFTC]
    calc ENNReal.ofReal |∫ s in (0 : ℝ)..l, deriv g (t + s)|
        ≤ ENNReal.ofReal (∫ s in uIoc 0 l, ‖deriv g (t + s)‖) := by
          apply ENNReal.ofReal_le_ofReal
          simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm_uIoc (a := 0) (b := l)
            (f := fun s => deriv g (t + s))
      _ = ∫⁻ s in uIoc 0 l, ENNReal.ofReal |deriv g (t + s)| := by
          rw [ofReal_integral_eq_lintegral_ofReal hint.norm
            (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
          simp only [Real.norm_eq_abs]
  have hnull : ∀ᵐ s : ℝ, s ∉ ({r, -r} : Set ℝ) :=
    (Set.toFinite ({r, -r} : Set ℝ)).countable.ae_notMem volume
  calc ENNReal.ofReal (|g (inner ℝ q n) - g (inner ℝ z n)| * |τ| / r ^ 2)
      = ENNReal.ofReal |g (inner ℝ q n) - g (inner ℝ z n)| * ENNReal.ofReal (|τ| / r ^ 2) := by
        rw [mul_div_assoc, ENNReal.ofReal_mul (abs_nonneg _)]
    _ ≤ (∫⁻ s in uIoc 0 l, ENNReal.ofReal |deriv g (t + s)|) * ENNReal.ofReal (|τ| / r ^ 2) := by
        gcongr
    _ = ∫⁻ s in uIoc 0 l, ENNReal.ofReal |deriv g (t + s)| * ENNReal.ofReal (|τ| / r ^ 2) :=
        (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ s in uIoc 0 l, sliceKernel S U n g (z + s • n) s := by
        refine lintegral_mono_ae ?_
        rw [ae_restrict_iff' measurableSet_uIoc]
        filter_upwards [hnull] with s hs hsI
        have hsl : |s| ≤ |l| := by
          rcases Set.mem_uIoc.1 hsI with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_pos h1, abs_of_pos (h1.trans_le h2)]; exact h2
          · rw [abs_of_nonpos h2, abs_of_neg (h1.trans_le h2)]; linarith
        have hsr : |s| < r := by
          refine lt_of_le_of_ne (hsl.trans hlr) fun h => hs ?_
          rcases abs_eq hr.le |>.1 h with h | h <;> simp [h]
        have hmem : z + s • n ∈ U := hU (by rw [Metric.mem_ball, hdist]; exact hsr)
        have hra : r ≤ |s| + Metric.infDist (z + s • n) S := by
          have := Metric.infDist_le_infDist_add_dist (x := z) (y := z + s • n) (s := S)
          rw [dist_comm, hdist] at this
          linarith
        have har : Metric.infDist (z + s • n) S ≤ 2 * r := by
          have := Metric.infDist_le_infDist_add_dist (x := z + s • n) (y := z) (s := S)
          rw [hdist] at this
          linarith
        have hτ : τ ^ 2 ≤ r ^ 2 - s ^ 2 := by
          have := sq_le_sq.2 hsl
          linarith
        have key := abs_div_sq_le_varpi hr hsr.le hτ hra har
        unfold sliceKernel
        rw [if_pos hmem, hinner, mul_comm]
        gcongr
    _ ≤ ∫⁻ s, sliceKernel S U n g (z + s • n) s := setLIntegral_le_lintegral _ _

lemma measurable_sliceKernel (S : Set Plane) {U : Set Plane} (hU : MeasurableSet U) (n : Plane)
    (g : ℝ → ℝ) : Measurable (fun p : Plane × ℝ => sliceKernel S U n g p.1 p.2) := by
  unfold sliceKernel
  refine Measurable.ite (measurable_fst hU) ?_ measurable_const
  have h1 : Measurable fun p : Plane × ℝ =>
      ENNReal.ofReal (varpi p.2 (Metric.infDist p.1 S)) :=
    ENNReal.measurable_ofReal.comp (measurable_varpi.comp (measurable_snd.prodMk
      ((Metric.continuous_infDist_pt S).measurable.comp measurable_fst)))
  have h2 : Measurable fun p : Plane × ℝ => ENNReal.ofReal |deriv g (inner ℝ p.1 n)| :=
    ENNReal.measurable_ofReal.comp
      (((measurable_deriv g).comp (by fun_prop : Measurable fun p : Plane × ℝ => inner ℝ p.1 n)).abs)
  exact h1.mul h2

/-- **Lemma 9 of the paper** (the shear slice estimate, constant `11`). -/
theorem slice_bound {O O₁ W : Set Plane} (hO : IsOpen O) (hOc : Oᶜ.Nonempty)
    (hO₁ : MeasurableSet O₁) (hO₁O : O₁ ⊆ O) {p : Plane → Plane} (hp : Measurable p)
    (hpO : ∀ z ∈ O₁, p z ∉ O) (hpz : ∀ z ∈ O₁, dist z (p z) = Metric.infDist z Oᶜ)
    (hW : ∀ z ∈ O₁, Metric.closedBall z (Metric.infDist z Oᶜ) ⊆ W)
    {e n : Plane} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : inner ℝ e n = 0)
    {g : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hg : ContDiffOn ℝ 1 g I)
    (hWI : ∀ x ∈ W, inner ℝ x n ∈ I) :
    ∫⁻ z in O₁, ENNReal.ofReal (|g (inner ℝ (p z) n) - g (inner ℝ z n)| *
        |inner ℝ (p z - z) e| / Metric.infDist z Oᶜ ^ 2) ≤
      11 * ∫⁻ x in O ∩ W, ENNReal.ofReal |deriv g (inner ℝ x n)| := by
  -- `hp` and `hpO` are not needed for the estimate itself (it uses no measurability of `p`)
  have _ := hp
  have _ := hpO
  set U : Set Plane := ⋃ z ∈ O₁, Metric.ball z (Metric.infDist z Oᶜ) with hUdef
  have hUo : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hUO : U ⊆ O := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hx
    by_contra hxO
    have := Metric.infDist_le_dist_of_mem (s := Oᶜ) hxO (x := z)
    rw [Metric.mem_ball, dist_comm] at hxz
    linarith
  have hUW : U ⊆ W := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hx
    exact hW z hz (Metric.ball_subset_closedBall hxz)
  have hK := measurable_sliceKernel Oᶜ hUo.measurableSet n g
  -- pointwise bound by the slice integral
  have step1 : ∫⁻ z in O₁, ENNReal.ofReal (|g (inner ℝ (p z) n) - g (inner ℝ z n)| *
        |inner ℝ (p z - z) e| / Metric.infDist z Oᶜ ^ 2) ≤
      ∫⁻ z in O₁, ∫⁻ s, sliceKernel Oᶜ U n g (z + s • n) s := by
    refine setLIntegral_mono' hO₁ fun z hz => ?_
    have hr : 0 < Metric.infDist z Oᶜ :=
      (hO.isClosed_compl.notMem_iff_infDist_pos hOc).1 (fun h => h (hO₁O hz))
    exact slice_pointwise hr (hpz z hz) (hW z hz)
      (Set.subset_iUnion₂ (s := fun z (_ : z ∈ O₁) => Metric.ball z (Metric.infDist z Oᶜ)) z hz)
      he hn hen hI hg hWI
  have hKs : Measurable (fun p : Plane × ℝ => sliceKernel Oᶜ U n g (p.1 + p.2 • n) p.2) :=
    hK.comp (by fun_prop : Measurable fun q : Plane × ℝ => (q.1 + q.2 • n, q.2))
  have e1 : ∫⁻ z, ∫⁻ s, sliceKernel Oᶜ U n g (z + s • n) s =
      ∫⁻ s, ∫⁻ z, sliceKernel Oᶜ U n g (z + s • n) s :=
    lintegral_lintegral_swap (f := fun z s => sliceKernel Oᶜ U n g (z + s • n) s)
      hKs.aemeasurable
  have e2 : ∫⁻ s, ∫⁻ z, sliceKernel Oᶜ U n g (z + s • n) s =
      ∫⁻ s, ∫⁻ x, sliceKernel Oᶜ U n g x s :=
    lintegral_congr fun s =>
      lintegral_add_right_eq_self (fun x => sliceKernel Oᶜ U n g x s) (s • n)
  have e3 : ∫⁻ s, ∫⁻ x, sliceKernel Oᶜ U n g x s = ∫⁻ x, ∫⁻ s, sliceKernel Oᶜ U n g x s :=
    (lintegral_lintegral_swap (f := fun x s => sliceKernel Oᶜ U n g x s) hK.aemeasurable).symm
  have h11 : ∀ a : ℝ, 0 ≤ a → ∫⁻ s, ENNReal.ofReal (varpi s a) ≤ 11 := by
    intro a ha
    rcases ha.eq_or_lt with rfl | ha
    · simp [varpi_zero]
    · refine (lintegral_varpi_le ha).trans ?_
      have h3 : √3 ≤ 7 / 4 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc ENNReal.ofReal (4 + 4 * √3) ≤ ENNReal.ofReal 11 :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = 11 := by simp
  have step3 : ∀ x, ∫⁻ s, sliceKernel Oᶜ U n g x s ≤
      U.indicator (fun x => 11 * ENNReal.ofReal |deriv g (inner ℝ x n)|) x := by
    intro x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      have : ∀ s, sliceKernel Oᶜ U n g x s =
          ENNReal.ofReal (varpi s (Metric.infDist x Oᶜ)) *
            ENNReal.ofReal |deriv g (inner ℝ x n)| := fun s => if_pos hx
      simp only [this]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_left (h11 _ Metric.infDist_nonneg) _ |>.trans_eq (by rw [mul_comm])
    · rw [Set.indicator_of_notMem hx]
      simp [sliceKernel, hx]
  calc ∫⁻ z in O₁, ENNReal.ofReal (|g (inner ℝ (p z) n) - g (inner ℝ z n)| *
        |inner ℝ (p z - z) e| / Metric.infDist z Oᶜ ^ 2)
      ≤ ∫⁻ z in O₁, ∫⁻ s, sliceKernel Oᶜ U n g (z + s • n) s := step1
    _ ≤ ∫⁻ z, ∫⁻ s, sliceKernel Oᶜ U n g (z + s • n) s := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, ∫⁻ s, sliceKernel Oᶜ U n g x s := e1.trans (e2.trans e3)
    _ ≤ ∫⁻ x, U.indicator (fun x => 11 * ENNReal.ofReal |deriv g (inner ℝ x n)|) x :=
        lintegral_mono step3
    _ = 11 * ∫⁻ x in U, ENNReal.ofReal |deriv g (inner ℝ x n)| := by
        rw [lintegral_indicator hUo.measurableSet, lintegral_const_mul' _ _ (by simp)]
    _ ≤ 11 * ∫⁻ x in O ∩ W, ENNReal.ofReal |deriv g (inner ℝ x n)| := by
        gcongr
        exact fun x hx => ⟨hUO hx, hUW hx⟩


end Bressan.DoubleLog
