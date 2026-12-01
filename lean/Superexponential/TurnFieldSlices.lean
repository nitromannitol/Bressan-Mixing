import Mathlib

/-!
# Slicing the triangles of the turn field

The turn field of a square of half-side `L` is, in the coordinates `y` centered at the center of
the square, `(0, 2 y₁)` on the right and left triangles `LR L = {|y₂| < |y₁| < L}` and
`(-2 y₂, 0)` on the top and bottom triangles `TB L = {|y₁| ≤ |y₂| < L}`, up to a sign.
This file computes the integrals over `LR L` and `TB L` of `2 y₁ ∂ᵢ Φ` and `2 y₂ ∂ᵢ Φ`, for a
`C¹` function `Φ` of two real variables, as integrals of boundary values over `[-L, L]`, by
slicing the triangles and applying the fundamental theorem of calculus on each slice.
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential.TurnSlices

/-- The right and left triangles `{|y₂| < |y₁| < L}`. -/
def LR (L : ℝ) : Set (ℝ × ℝ) := {y | |y.2| < |y.1| ∧ |y.1| < L}

/-- The top and bottom triangles `{|y₁| ≤ |y₂| < L}`. -/
def TB (L : ℝ) : Set (ℝ × ℝ) := {y | |y.1| ≤ |y.2| ∧ |y.2| < L}

theorem measurableSet_LR (L : ℝ) : MeasurableSet (LR L) :=
  show MeasurableSet ({y : ℝ × ℝ | |y.2| < |y.1|} ∩ {y : ℝ × ℝ | |y.1| < L}) from
    (measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_lt (by fun_prop) (by fun_prop))

theorem measurableSet_TB (L : ℝ) : MeasurableSet (TB L) :=
  show MeasurableSet ({y : ℝ × ℝ | |y.1| ≤ |y.2|} ∩ {y : ℝ × ℝ | |y.2| < L}) from
    (measurableSet_le (by fun_prop) (by fun_prop)).inter (measurableSet_lt (by fun_prop) (by fun_prop))

theorem LR_subset (L : ℝ) : LR L ⊆ Icc (-L) L ×ˢ Icc (-L) L := by
  intro y ⟨h1, h2⟩
  have := lt_trans h1 h2
  rw [abs_lt] at h2 this
  exact ⟨⟨h2.1.le, h2.2.le⟩, ⟨this.1.le, this.2.le⟩⟩

theorem TB_subset (L : ℝ) : TB L ⊆ Icc (-L) L ×ˢ Icc (-L) L := by
  intro y ⟨h1, h2⟩
  have := lt_of_le_of_lt h1 h2
  rw [abs_lt] at h2 this
  exact ⟨⟨this.1.le, this.2.le⟩, ⟨h2.1.le, h2.2.le⟩⟩

/-- A function of two variables with continuous partial derivatives `D1`, `D2`. -/
structure C1Fun (Φ D1 D2 : ℝ × ℝ → ℝ) : Prop where
  cont : Continuous Φ
  cont1 : Continuous D1
  cont2 : Continuous D2
  d1 : ∀ x y, HasDerivAt (fun s => Φ (s, y)) (D1 (x, y)) x
  d2 : ∀ x y, HasDerivAt (fun t => Φ (x, t)) (D2 (x, y)) y

theorem integrable_indicator_box {R : Set (ℝ × ℝ)} {L : ℝ} (hR : MeasurableSet R)
    (hRL : R ⊆ Icc (-L) L ×ˢ Icc (-L) L) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable (R.indicator f) := by
  rw [integrable_indicator_iff hR]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hRL

theorem integral_byparts {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : Continuous g')
    (a b : ℝ) :
    ∫ s in a..b, 2 * s * g' s = 2 * b * g b - 2 * a * g a - 2 * ∫ s in a..b, g s := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  have hd : ∀ s ∈ uIcc a b, HasDerivAt (fun s => 2 * s * g s) (2 * g s + 2 * s * g' s) s := by
    intro s _
    have := ((hasDerivAt_id s).const_mul (2 : ℝ)).mul (hg s)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [id]; ring
    · exact Filter.Eventually.of_forall fun _ => rfl
  have hint : IntervalIntegrable (fun s => 2 * g s + 2 * s * g' s) volume a b :=
    (by fun_prop : Continuous fun s => 2 * g s + 2 * s * g' s).intervalIntegrable _ _
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [intervalIntegral.integral_add (f := fun s => 2 * g s) (g := fun s => 2 * s * g' s)
    ((continuous_const.mul hgc).intervalIntegrable _ _)
    (((continuous_const.mul continuous_id).mul hg').intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at this
  linarith


theorem integral_Ioo_deriv {F D : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (D t) t) (hD : Continuous D)
    {a b : ℝ} (hab : a ≤ b) : ∫ t in Ioo a b, D t = F b - F a := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) (hD.intervalIntegrable _ _)]

theorem integral_Icc_deriv {F D : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (D t) t) (hD : Continuous D)
    {a b : ℝ} (hab : a ≤ b) : ∫ t in Icc a b, D t = F b - F a := by
  rw [integral_Icc_eq_integral_Ioo, integral_Ioo_deriv hF hD hab]

theorem integral_indicator_Ioo (H : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∫ x, (Ioo (-L) L).indicator H x = ∫ x in (-L)..L, H x := by
  rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo]

/-- The integral of `2 y₁ ∂₂Φ` over the triangles `LR L`. -/
theorem integral_LR_D2 {Φ D1 D2 : ℝ × ℝ → ℝ} (h : C1Fun Φ D1 D2) {L : ℝ} (hL : 0 ≤ L) :
    ∫ y, (LR L).indicator (fun y => 2 * y.1 * D2 y) y =
      ∫ x in (-L)..L, 2 * x * (Φ (x, |x|) - Φ (x, -|x|)) := by
  have hint : Integrable ((LR L).indicator fun y => 2 * y.1 * D2 y) :=
    integrable_indicator_box (measurableSet_LR L) (LR_subset L)
      (by have := h.cont2; fun_prop)
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have key : ∀ x, ∫ t, (LR L).indicator (fun y => 2 * y.1 * D2 y) (x, t) =
      (Ioo (-L) L).indicator (fun x => 2 * x * (Φ (x, |x|) - Φ (x, -|x|))) x := by
    intro x
    by_cases hx : |x| < L
    · rw [indicator_of_mem (show x ∈ Ioo (-L) L from abs_lt.1 hx)]
      have e : (fun t => (LR L).indicator (fun y => 2 * y.1 * D2 y) (x, t)) =
          (Ioo (-|x|) |x|).indicator (fun t => 2 * x * D2 (x, t)) := by
        funext t
        by_cases ht : |t| < |x|
        · rw [indicator_of_mem (show t ∈ Ioo (-|x|) |x| from abs_lt.1 ht),
            indicator_of_mem (show (x, t) ∈ LR L from ⟨ht, hx⟩)]
        · rw [indicator_of_notMem (show t ∉ Ioo (-|x|) |x| from fun h => ht (abs_lt.2 h)),
            indicator_of_notMem (show (x, t) ∉ LR L from fun h => ht h.1)]
      rw [e, integral_indicator measurableSet_Ioo, integral_const_mul,
        integral_Ioo_deriv (F := fun t => Φ (x, t)) (fun t => h.d2 x t)
          (h.cont2.comp (by fun_prop)) (neg_le_self (abs_nonneg x))]
    · rw [indicator_of_notMem (show x ∉ Ioo (-L) L from fun h => hx (abs_lt.2 h))]
      have e : (fun t => (LR L).indicator (fun y => 2 * y.1 * D2 y) (x, t)) = fun _ => 0 := by
        funext t
        exact indicator_of_notMem (fun h => hx h.2) _
      rw [e]; simp
  simp_rw [key]
  exact integral_indicator_Ioo _ hL


/-- The integral of `-2 y₂ ∂₁Φ` over the triangles `TB L`. -/
theorem integral_TB_D1 {Φ D1 D2 : ℝ × ℝ → ℝ} (h : C1Fun Φ D1 D2) {L : ℝ} (hL : 0 ≤ L) :
    ∫ y, (TB L).indicator (fun y => -(2 * y.2) * D1 y) y =
      ∫ t in (-L)..L, -(2 * t * (Φ (|t|, t) - Φ (-|t|, t))) := by
  have hint : Integrable ((TB L).indicator fun y => -(2 * y.2) * D1 y) :=
    integrable_indicator_box (measurableSet_TB L) (TB_subset L)
      (by have := h.cont1; fun_prop)
  rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
  have key : ∀ t, ∫ x, (TB L).indicator (fun y => -(2 * y.2) * D1 y) (x, t) =
      (Ioo (-L) L).indicator (fun t => -(2 * t * (Φ (|t|, t) - Φ (-|t|, t)))) t := by
    intro t
    by_cases ht : |t| < L
    · rw [indicator_of_mem (show t ∈ Ioo (-L) L from abs_lt.1 ht)]
      have e : (fun x => (TB L).indicator (fun y => -(2 * y.2) * D1 y) (x, t)) =
          (Icc (-|t|) |t|).indicator (fun x => -(2 * t) * D1 (x, t)) := by
        funext x
        by_cases hx : |x| ≤ |t|
        · rw [indicator_of_mem (show x ∈ Icc (-|t|) |t| from abs_le.1 hx),
            indicator_of_mem (show (x, t) ∈ TB L from ⟨hx, ht⟩)]
        · rw [indicator_of_notMem (show x ∉ Icc (-|t|) |t| from fun h => hx (abs_le.2 h)),
            indicator_of_notMem (show (x, t) ∉ TB L from fun h => hx h.1)]
      rw [e, integral_indicator measurableSet_Icc, integral_const_mul,
        integral_Icc_deriv (F := fun x => Φ (x, t)) (fun x => h.d1 x t)
          (h.cont1.comp (by fun_prop)) (neg_le_self (abs_nonneg t))]
      ring
    · rw [indicator_of_notMem (show t ∉ Ioo (-L) L from fun h => ht (abs_lt.2 h))]
      have e : (fun x => (TB L).indicator (fun y => -(2 * y.2) * D1 y) (x, t)) = fun _ => 0 := by
        funext x
        exact indicator_of_notMem (fun h => ht h.2) _
      rw [e]; simp
  simp_rw [key]
  exact integral_indicator_Ioo _ hL

/-- Integration by parts for `2 s g'(s)` over `(-L, L)` minus a subset `T` with the integrals of
`[-r, r]`. -/
theorem byparts_diff {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : Continuous g')
    {L r : ℝ} (hL : 0 ≤ L) {T : Set ℝ} (hTm : MeasurableSet T) (hTs : T ⊆ Ioo (-L) L)
    (hT : ∀ f : ℝ → ℝ, Continuous f → ∫ s in T, f s = ∫ s in (-r)..r, f s) :
    ∫ s in Ioo (-L) L \ T, 2 * s * g' s =
      2 * L * g L + 2 * L * g (-L) - 2 * r * g r - 2 * r * g (-r) -
        2 * ∫ s in Ioo (-L) L \ T, g s := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  have hI : ∀ f : ℝ → ℝ, Continuous f → ∫ s in Ioo (-L) L, f s = ∫ s in (-L)..L, f s := by
    intro f _
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  have i1 : IntegrableOn (fun s => 2 * s * g' s) (Ioo (-L) L) :=
    ((continuous_const.mul continuous_id).mul hg').integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have i2 : IntegrableOn g (Ioo (-L) L) := hgc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [setIntegral_sdiff hTm i1 hTs, setIntegral_sdiff hTm i2 hTs,
    hI _ (by have := hg'; fun_prop), hI _ hgc, hT _ (by have := hg'; fun_prop), hT _ hgc,
    integral_byparts hg hg', integral_byparts hg hg']
  ring

theorem Icc_subset_Ioo_of_abs_lt {t L : ℝ} (ht : |t| < L) : Icc (-|t|) |t| ⊆ Ioo (-L) L := by
  intro s hs
  constructor <;> linarith [hs.1, hs.2, neg_abs_le t, le_abs_self t]

theorem Ioo_subset_Ioo_of_abs_lt {t L : ℝ} (ht : |t| < L) : Ioo (-|t|) |t| ⊆ Ioo (-L) L := by
  intro s hs
  constructor <;> linarith [hs.1, hs.2, neg_abs_le t, le_abs_self t]

/-- The integral of `2 y₁ ∂₁Φ` over the triangles `LR L`, by parts. -/
theorem integral_LR_D1 {Φ D1 D2 : ℝ × ℝ → ℝ} (h : C1Fun Φ D1 D2) {L : ℝ} (hL : 0 ≤ L) :
    ∫ y, (LR L).indicator (fun y => 2 * y.1 * D1 y) y =
      (∫ t in (-L)..L, (2 * L * Φ (L, t) + 2 * L * Φ (-L, t) - 2 * |t| * Φ (|t|, t) -
        2 * |t| * Φ (-|t|, t))) - 2 * ∫ y, (LR L).indicator Φ y := by
  have hintA : Integrable ((LR L).indicator fun y => 2 * y.1 * D1 y) :=
    integrable_indicator_box (measurableSet_LR L) (LR_subset L)
      (by have := h.cont1; fun_prop)
  have hintB : Integrable ((LR L).indicator Φ) :=
    integrable_indicator_box (measurableSet_LR L) (LR_subset L) h.cont
  have eA := integral_prod_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) _
    (by rwa [← Measure.volume_eq_prod] : Integrable ((LR L).indicator fun y => 2 * y.1 * D1 y)
      (volume.prod volume))
  have eB := integral_prod_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) _
    (by rwa [← Measure.volume_eq_prod] : Integrable ((LR L).indicator Φ) (volume.prod volume))
  rw [← Measure.volume_eq_prod] at eA eB
  have hBint : Integrable (fun t => ∫ x, (LR L).indicator Φ (x, t)) := by
    have := (by rwa [← Measure.volume_eq_prod] : Integrable ((LR L).indicator Φ)
      (volume.prod volume)).integral_prod_right
    exact this
  have slice : ∀ (F : ℝ × ℝ → ℝ) (t : ℝ), |t| < L →
      (fun x => (LR L).indicator F (x, t)) =
        (Ioo (-L) L \ Icc (-|t|) |t|).indicator (fun x => F (x, t)) := by
    intro F t ht
    funext x
    by_cases hx : x ∈ Ioo (-L) L \ Icc (-|t|) |t|
    · rw [indicator_of_mem hx, indicator_of_mem (show (x, t) ∈ LR L from ?_)]
      obtain ⟨h1, h2⟩ := hx
      refine ⟨?_, abs_lt.2 h1⟩
      by_contra hc
      exact h2 (abs_le.1 (not_lt.1 hc))
    · rw [indicator_of_notMem hx, indicator_of_notMem (show (x, t) ∉ LR L from ?_)]
      intro hm
      exact hx ⟨abs_lt.1 hm.2, fun hh => absurd (abs_le.2 hh) (not_le.2 hm.1)⟩
  have key : ∀ t, ∫ x, (LR L).indicator (fun y => 2 * y.1 * D1 y) (x, t) =
      (Ioo (-L) L).indicator (fun t => 2 * L * Φ (L, t) + 2 * L * Φ (-L, t) - 2 * |t| * Φ (|t|, t) -
        2 * |t| * Φ (-|t|, t)) t - 2 * ∫ x, (LR L).indicator Φ (x, t) := by
    intro t
    by_cases ht : |t| < L
    · rw [indicator_of_mem (show t ∈ Ioo (-L) L from abs_lt.1 ht)]
      have h1 := slice (fun y => 2 * y.1 * D1 y) t ht
      have h2 := slice Φ t ht
      have hm : MeasurableSet (Ioo (-L) L \ Icc (-|t|) |t|) :=
        measurableSet_Ioo.diff measurableSet_Icc
      simp only at h1 h2
      rw [h1, h2, integral_indicator hm, integral_indicator hm]
      have := byparts_diff (g := fun x => Φ (x, t)) (g' := fun x => D1 (x, t))
        (fun x => h.d1 x t) (h.cont1.comp (by fun_prop)) (r := |t|) hL measurableSet_Icc
        (Icc_subset_Ioo_of_abs_lt ht) (fun f hf => by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [abs_nonneg t])])
      linarith
    · rw [indicator_of_notMem (show t ∉ Ioo (-L) L from fun h => ht (abs_lt.2 h))]
      have e : ∀ F : ℝ × ℝ → ℝ, (fun x => (LR L).indicator F (x, t)) = fun _ => 0 := by
        intro F
        funext x
        exact indicator_of_notMem (fun h => ht (lt_trans h.1 h.2)) _
      rw [e, e]; simp
  rw [eA, eB]
  simp_rw [key]
  rw [integral_sub, integral_indicator_Ioo _ hL, integral_const_mul]
  · rw [integrable_indicator_iff measurableSet_Ioo]
    exact (by have := h.cont; fun_prop : Continuous fun t =>
      2 * L * Φ (L, t) + 2 * L * Φ (-L, t) - 2 * |t| * Φ (|t|, t) -
        2 * |t| * Φ (-|t|, t)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact hBint.const_mul 2


/-- The integral of `-2 y₂ ∂₂Φ` over the triangles `TB L`, by parts. -/
theorem integral_TB_D2 {Φ D1 D2 : ℝ × ℝ → ℝ} (h : C1Fun Φ D1 D2) {L : ℝ} (hL : 0 ≤ L) :
    ∫ y, (TB L).indicator (fun y => -(2 * y.2) * D2 y) y =
      (∫ x in (-L)..L, (-(2 * L * Φ (x, L)) - 2 * L * Φ (x, -L) + 2 * |x| * Φ (x, |x|) +
        2 * |x| * Φ (x, -|x|))) + 2 * ∫ y, (TB L).indicator Φ y := by
  have hintA : Integrable ((TB L).indicator fun y => -(2 * y.2) * D2 y) :=
    integrable_indicator_box (measurableSet_TB L) (TB_subset L)
      (by have := h.cont2; fun_prop)
  have hintB : Integrable ((TB L).indicator Φ) :=
    integrable_indicator_box (measurableSet_TB L) (TB_subset L) h.cont
  have eA := integral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) _
    (by rwa [← Measure.volume_eq_prod] : Integrable ((TB L).indicator fun y => -(2 * y.2) * D2 y)
      (volume.prod volume))
  have eB := integral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) _
    (by rwa [← Measure.volume_eq_prod] : Integrable ((TB L).indicator Φ) (volume.prod volume))
  rw [← Measure.volume_eq_prod] at eA eB
  have hBint : Integrable (fun x => ∫ t, (TB L).indicator Φ (x, t)) := by
    have := (by rwa [← Measure.volume_eq_prod] : Integrable ((TB L).indicator Φ)
      (volume.prod volume)).integral_prod_left
    exact this
  have slice : ∀ (F : ℝ × ℝ → ℝ) (x : ℝ), |x| < L →
      (fun t => (TB L).indicator F (x, t)) =
        (Ioo (-L) L \ Ioo (-|x|) |x|).indicator (fun t => F (x, t)) := by
    intro F x hx
    funext t
    by_cases ht : t ∈ Ioo (-L) L \ Ioo (-|x|) |x|
    · rw [indicator_of_mem ht, indicator_of_mem (show (x, t) ∈ TB L from ?_)]
      obtain ⟨h1, h2⟩ := ht
      exact ⟨not_lt.1 fun hc => h2 (abs_lt.1 hc), abs_lt.2 h1⟩
    · rw [indicator_of_notMem ht, indicator_of_notMem (show (x, t) ∉ TB L from ?_)]
      intro hm
      exact ht ⟨abs_lt.1 hm.2, fun hh => absurd (abs_lt.2 hh) (not_lt.2 hm.1)⟩
  have key : ∀ x, ∫ t, (TB L).indicator (fun y => -(2 * y.2) * D2 y) (x, t) =
      (Ioo (-L) L).indicator (fun x => -(2 * L * Φ (x, L)) - 2 * L * Φ (x, -L) + 2 * |x| * Φ (x, |x|) +
        2 * |x| * Φ (x, -|x|)) x + 2 * ∫ t, (TB L).indicator Φ (x, t) := by
    intro x
    by_cases hx : |x| < L
    · rw [indicator_of_mem (show x ∈ Ioo (-L) L from abs_lt.1 hx)]
      have h1 := slice (fun y => -(2 * y.2) * D2 y) x hx
      have h2 := slice Φ x hx
      have hm : MeasurableSet (Ioo (-L) L \ Ioo (-|x|) |x|) :=
        measurableSet_Ioo.diff measurableSet_Ioo
      simp only at h1 h2
      rw [h1, h2, integral_indicator hm, integral_indicator hm]
      have := byparts_diff (g := fun t => Φ (x, t)) (g' := fun t => D2 (x, t))
        (fun t => h.d2 x t) (h.cont2.comp (by fun_prop)) (r := |x|) hL measurableSet_Ioo
        (Ioo_subset_Ioo_of_abs_lt hx) (fun f hf => by
          rw [integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le
            (by linarith [abs_nonneg x])])
      have e : ∫ t in Ioo (-L) L \ Ioo (-|x|) |x|, -(2 * t) * D2 (x, t) =
          -∫ t in Ioo (-L) L \ Ioo (-|x|) |x|, 2 * t * D2 (x, t) := by
        rw [← integral_neg]; congr 1; funext t; ring
      rw [e, this]
      ring
    · rw [indicator_of_notMem (show x ∉ Ioo (-L) L from fun h => hx (abs_lt.2 h))]
      have e : ∀ F : ℝ × ℝ → ℝ, (fun t => (TB L).indicator F (x, t)) = fun _ => 0 := by
        intro F
        funext t
        exact indicator_of_notMem (fun h => hx (lt_of_le_of_lt h.1 h.2)) _
      rw [e, e]; simp
  rw [eA, eB]
  simp_rw [key]
  rw [integral_add, integral_indicator_Ioo _ hL, integral_const_mul]
  · rw [integrable_indicator_iff measurableSet_Ioo]
    exact (by have := h.cont; fun_prop : Continuous fun x =>
      -(2 * L * Φ (x, L)) - 2 * L * Φ (x, -L) + 2 * |x| * Φ (x, |x|) +
        2 * |x| * Φ (x, -|x|)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact hBint.const_mul 2

end Superexponential.TurnSlices
