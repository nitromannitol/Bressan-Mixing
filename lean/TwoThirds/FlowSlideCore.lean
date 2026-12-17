import TwoThirds.Statements
import Superexponential.TurnField

/-!
# The field of the slide in local coordinates (Lemma A.1, `.tex` lines 445-449)

In the local coordinates `(x, t) ∈ (0, W) × (0, h)` of the rectangle, with the slope `k = a/h`,
the function `ψ = min(t, h - t, x/k, (W - x)/k)` of Appendix A is strictly given by one of its
four branches on the open regions `B` (bottom, `ψ = t`), `T` (top, `ψ = h - t`), `L` (left,
`ψ = x/k`) and `R` (right, `ψ = (W - x)/k`), which cover the rectangle up to a null set. The field
`a(-∂₂ψ, ∂₁ψ)` is `(-a, 0)` on `B`, `(a, 0)` on `T`, `(0, h)` on `L` and `(0, -h)` on `R`.

This file slices the four regions, horizontally and vertically, and computes the integrals over
them of the partial derivatives of a `C¹` function as integrals of boundary values.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential.TurnSlices (C1Fun integral_Ioo_deriv)

/-- The bottom region `{0 < t < h/2, k t < x < W - k t}`. -/
def FlowSlide_B (W h k : ℝ) : Set (ℝ × ℝ) :=
  {y | 0 < y.2 ∧ y.2 < h / 2 ∧ k * y.2 < y.1 ∧ y.1 < W - k * y.2}

/-- The top region `{h/2 < t < h, k (h - t) < x < W - k (h - t)}`. -/
def FlowSlide_T (W h k : ℝ) : Set (ℝ × ℝ) :=
  {y | h / 2 < y.2 ∧ y.2 < h ∧ k * (h - y.2) < y.1 ∧ y.1 < W - k * (h - y.2)}

/-- The left region `{0 < x < W/2, x < k t, x < k (h - t)}`. -/
def FlowSlide_L (W h k : ℝ) : Set (ℝ × ℝ) :=
  {y | 0 < y.1 ∧ y.1 < W / 2 ∧ y.1 < k * y.2 ∧ y.1 < k * (h - y.2)}

/-- The right region `{W/2 < x < W, W - x < k t, W - x < k (h - t)}`. -/
def FlowSlide_R (W h k : ℝ) : Set (ℝ × ℝ) :=
  {y | W / 2 < y.1 ∧ y.1 < W ∧ W - y.1 < k * y.2 ∧ W - y.1 < k * (h - y.2)}

theorem FlowSlide_measB (W h k : ℝ) : MeasurableSet (FlowSlide_B W h k) := by
  simp only [FlowSlide_B, setOf_and]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter ((measurableSet_lt (by fun_prop)
    (by fun_prop)).inter ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))))

theorem FlowSlide_measT (W h k : ℝ) : MeasurableSet (FlowSlide_T W h k) := by
  simp only [FlowSlide_T, setOf_and]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter ((measurableSet_lt (by fun_prop)
    (by fun_prop)).inter ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))))

theorem FlowSlide_measL (W h k : ℝ) : MeasurableSet (FlowSlide_L W h k) := by
  simp only [FlowSlide_L, setOf_and]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter ((measurableSet_lt (by fun_prop)
    (by fun_prop)).inter ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))))

theorem FlowSlide_measR (W h k : ℝ) : MeasurableSet (FlowSlide_R W h k) := by
  simp only [FlowSlide_R, setOf_and]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter ((measurableSet_lt (by fun_prop)
    (by fun_prop)).inter ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))))

/-- The integral over a region sliced horizontally into the intervals `(α t, β t)`, `p < t < q`,
of the partial derivative `D = ∂₁ g`. -/
theorem FlowSlide_sliceH {g D : ℝ × ℝ → ℝ} (hd : ∀ x t, HasDerivAt (fun s => g (s, t)) (D (x, t)) x)
    (hD : Continuous D) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {p q a₀ b₀ : ℝ} {α β : ℝ → ℝ}
    (hpq : p ≤ q) (hab : ∀ t ∈ Ioo p q, α t ≤ β t) (ha : ∀ t ∈ Ioo p q, a₀ ≤ α t)
    (hb : ∀ t ∈ Ioo p q, β t ≤ b₀) (hsl : ∀ x t, (x, t) ∈ S ↔ t ∈ Ioo p q ∧ x ∈ Ioo (α t) (β t)) :
    ∫ y, S.indicator D y = ∫ t in p..q, (g (β t, t) - g (α t, t)) := by
  have hSK : S ⊆ Icc a₀ b₀ ×ˢ Icc p q := by
    rintro ⟨x, t⟩ hy
    obtain ⟨ht, hx⟩ := (hsl x t).1 hy
    exact ⟨⟨(ha t ht).trans hx.1.le, hx.2.le.trans (hb t ht)⟩, ht.1.le, ht.2.le⟩
  have hint : Integrable (S.indicator D) := (integrable_indicator_iff hS).2
    ((hD.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hSK)
  rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
  have key : ∀ t, ∫ x, S.indicator D (x, t) =
      (Ioo p q).indicator (fun t => g (β t, t) - g (α t, t)) t := by
    intro t
    by_cases ht : t ∈ Ioo p q
    · rw [indicator_of_mem ht]
      have e : (fun x => S.indicator D (x, t)) = (Ioo (α t) (β t)).indicator (fun x => D (x, t)) := by
        funext x
        by_cases hx : x ∈ Ioo (α t) (β t)
        · rw [indicator_of_mem ((hsl x t).2 ⟨ht, hx⟩), indicator_of_mem hx]
        · rw [indicator_of_notMem (fun h => hx ((hsl x t).1 h).2), indicator_of_notMem hx]
      rw [e, integral_indicator measurableSet_Ioo, integral_Ioo_deriv (F := fun s => g (s, t))
        (fun s => hd s t) (hD.comp (by fun_prop)) (hab t ht)]
    · rw [indicator_of_notMem ht]
      have e : (fun x => S.indicator D (x, t)) = fun _ => 0 :=
        funext fun x => indicator_of_notMem (fun h => ht ((hsl x t).1 h).1) _
      rw [e]; simp
  simp_rw [key]
  rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hpq,
    integral_Ioc_eq_integral_Ioo]

/-- The same, sliced vertically, for `D = ∂₂ g`. -/
theorem FlowSlide_sliceV {g D : ℝ × ℝ → ℝ} (hd : ∀ x t, HasDerivAt (fun s => g (x, s)) (D (x, t)) t)
    (hD : Continuous D) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {p q a₀ b₀ : ℝ} {α β : ℝ → ℝ}
    (hpq : p ≤ q) (hab : ∀ x ∈ Ioo p q, α x ≤ β x) (ha : ∀ x ∈ Ioo p q, a₀ ≤ α x)
    (hb : ∀ x ∈ Ioo p q, β x ≤ b₀) (hsl : ∀ x t, (x, t) ∈ S ↔ x ∈ Ioo p q ∧ t ∈ Ioo (α x) (β x)) :
    ∫ y, S.indicator D y = ∫ x in p..q, (g (x, β x) - g (x, α x)) := by
  have hSK : S ⊆ Icc p q ×ˢ Icc a₀ b₀ := by
    rintro ⟨x, t⟩ hy
    obtain ⟨hx, ht⟩ := (hsl x t).1 hy
    exact ⟨⟨hx.1.le, hx.2.le⟩, (ha x hx).trans ht.1.le, ht.2.le.trans (hb x hx)⟩
  have hint : Integrable (S.indicator D) := (integrable_indicator_iff hS).2
    ((hD.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hSK)
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have key : ∀ x, ∫ t, S.indicator D (x, t) =
      (Ioo p q).indicator (fun x => g (x, β x) - g (x, α x)) x := by
    intro x
    by_cases hx : x ∈ Ioo p q
    · rw [indicator_of_mem hx]
      have e : (fun t => S.indicator D (x, t)) = (Ioo (α x) (β x)).indicator (fun t => D (x, t)) := by
        funext t
        by_cases ht : t ∈ Ioo (α x) (β x)
        · rw [indicator_of_mem ((hsl x t).2 ⟨hx, ht⟩), indicator_of_mem ht]
        · rw [indicator_of_notMem (fun h => ht ((hsl x t).1 h).2), indicator_of_notMem ht]
      rw [e, integral_indicator measurableSet_Ioo, integral_Ioo_deriv (F := fun s => g (x, s))
        (fun s => hd x s) (hD.comp (by fun_prop)) (hab x hx)]
    · rw [indicator_of_notMem hx]
      have e : (fun t => S.indicator D (x, t)) = fun _ => 0 :=
        funext fun t => indicator_of_notMem (fun h => hx ((hsl x t).1 h).1) _
      rw [e]; simp
  simp_rw [key]
  rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hpq,
    integral_Ioc_eq_integral_Ioo]

variable {W h k : ℝ}

/-- The half-width `n = min(k h/2, W/2)` of the left and right regions. -/
def FlowSlide_n (W h k : ℝ) : ℝ := min (k * h / 2) (W / 2)

/-- The height `min(h/2, x/k, (W - x)/k)` of the bottom region above `x`. -/
def FlowSlide_mB (W h k x : ℝ) : ℝ := min (h / 2) (min (x / k) ((W - x) / k))

/-- The width `min(W/2, k t, k (h - t))` of the left region at height `t`. -/
def FlowSlide_nL (W h k t : ℝ) : ℝ := min (W / 2) (min (k * t) (k * (h - t)))

theorem FlowSlide_lt_n {a : ℝ} : a < FlowSlide_n W h k ↔ a < k * h / 2 ∧ a < W / 2 := lt_min_iff

theorem FlowSlide_n_nonneg (hW : 0 < W) (hh : 0 < h) (hk : 0 < k) : 0 ≤ FlowSlide_n W h k :=
  le_min (by positivity) (by positivity)

theorem FlowSlide_lt_div (hk : 0 < k) {a b : ℝ} : a < b / k ↔ k * a < b := by
  rw [lt_div_iff₀ hk, mul_comm]

theorem FlowSlide_div_lt (hk : 0 < k) {a b : ℝ} : b / k < a ↔ b < k * a := by
  rw [div_lt_iff₀ hk, mul_comm]

section
variable {Φ D1 D2 : ℝ × ℝ → ℝ} (hΦ : C1Fun Φ D1 D2) (hW : 0 < W) (hh : 0 < h) (hk : 0 < k)
include hΦ hW hh hk

theorem FlowSlide_B_D1 : ∫ y, (FlowSlide_B W h k).indicator D1 y =
    ∫ t in (0 : ℝ)..FlowSlide_n W h k / k, (Φ (W - k * t, t) - Φ (k * t, t)) := by
  have hn := FlowSlide_n_nonneg hW hh hk
  refine FlowSlide_sliceH (a₀ := 0) (b₀ := W) (α := fun t => k * t) (β := fun t => W - k * t)
    hΦ.d1 hΦ.cont1 (FlowSlide_measB W h k) (div_nonneg hn hk.le) (fun t ht => ?_)
    (fun t ht => mul_nonneg hk.le ht.1.le) (fun t ht => sub_le_self _ (mul_nonneg hk.le ht.1.le))
    (fun x t => ?_)
  · have h1 := (FlowSlide_lt_div hk).1 ht.2
    have h2 := (FlowSlide_lt_n.1 h1).2
    show k * t ≤ W - k * t; linarith
  · simp only [FlowSlide_B, mem_setOf_eq, mem_Ioo, FlowSlide_lt_div hk, FlowSlide_lt_n]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, by nlinarith, by linarith⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2, -⟩, h4, h5⟩; exact ⟨h1, by nlinarith, h4, h5⟩

theorem FlowSlide_T_D1 : ∫ y, (FlowSlide_T W h k).indicator D1 y =
    ∫ t in h - FlowSlide_n W h k / k..h, (Φ (W - k * (h - t), t) - Φ (k * (h - t), t)) := by
  have hn := FlowSlide_n_nonneg hW hh hk
  have e1 : ∀ t, h - FlowSlide_n W h k / k < t ↔ k * (h - t) < FlowSlide_n W h k := fun t => by
    rw [sub_lt_comm, FlowSlide_lt_div hk]
  refine FlowSlide_sliceH (a₀ := 0) (b₀ := W) (α := fun t => k * (h - t))
    (β := fun t => W - k * (h - t)) hΦ.d1 hΦ.cont1 (FlowSlide_measT W h k)
    (by linarith [div_nonneg hn hk.le]) (fun t ht => ?_)
    (fun t ht => mul_nonneg hk.le (by linarith [ht.2]))
    (fun t ht => sub_le_self _ (mul_nonneg hk.le (by linarith [ht.2]))) (fun x t => ?_)
  · have h2 := (FlowSlide_lt_n.1 ((e1 t).1 ht.1)).2
    show k * (h - t) ≤ W - k * (h - t); linarith
  · simp only [FlowSlide_T, mem_setOf_eq, mem_Ioo, e1, FlowSlide_lt_n]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨by nlinarith, by linarith⟩, h2⟩, h3, h4⟩
    · rintro ⟨⟨⟨h1, -⟩, h3⟩, h4, h5⟩; exact ⟨by nlinarith, h3, h4, h5⟩

theorem FlowSlide_L_D2 : ∫ y, (FlowSlide_L W h k).indicator D2 y =
    ∫ x in (0 : ℝ)..FlowSlide_n W h k, (Φ (x, h - x / k) - Φ (x, x / k)) := by
  have hn := FlowSlide_n_nonneg hW hh hk
  have e2 : ∀ x t : ℝ, t < h - x / k ↔ x < k * (h - t) := fun x t => by
    rw [lt_sub_comm, FlowSlide_div_lt hk]
  refine FlowSlide_sliceV (a₀ := 0) (b₀ := h) (α := fun x => x / k) (β := fun x => h - x / k)
    hΦ.d2 hΦ.cont2 (FlowSlide_measL W h k) hn (fun x hx => ?_)
    (fun x hx => div_nonneg hx.1.le hk.le) (fun x hx => sub_le_self _ (div_nonneg hx.1.le hk.le))
    (fun x t => ?_)
  · have h1 := (FlowSlide_lt_n.1 hx.2).1
    have h2 : x / k < h / 2 := by rw [div_lt_iff₀ hk]; linarith
    show x / k ≤ h - x / k; linarith
  · simp only [FlowSlide_L, mem_setOf_eq, mem_Ioo, e2, FlowSlide_div_lt hk, FlowSlide_lt_n]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, by linarith, h2⟩, h3, h4⟩
    · rintro ⟨⟨h1, -, h2⟩, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩

theorem FlowSlide_R_D2 : ∫ y, (FlowSlide_R W h k).indicator D2 y =
    ∫ x in W - FlowSlide_n W h k..W, (Φ (x, h - (W - x) / k) - Φ (x, (W - x) / k)) := by
  have hn := FlowSlide_n_nonneg hW hh hk
  have e2 : ∀ x t : ℝ, t < h - x / k ↔ x < k * (h - t) := fun x t => by
    rw [lt_sub_comm, FlowSlide_div_lt hk]
  have e3 : ∀ x, W - FlowSlide_n W h k < x ↔ W - x < FlowSlide_n W h k := fun x => sub_lt_comm
  refine FlowSlide_sliceV (a₀ := 0) (b₀ := h) (α := fun x => (W - x) / k)
    (β := fun x => h - (W - x) / k) hΦ.d2 hΦ.cont2 (FlowSlide_measR W h k) (by linarith)
    (fun x hx => ?_) (fun x hx => div_nonneg (by linarith [hx.2]) hk.le)
    (fun x hx => sub_le_self _ (div_nonneg (by linarith [hx.2]) hk.le)) (fun x t => ?_)
  · have h1 := (FlowSlide_lt_n.1 ((e3 x).1 hx.1)).1
    have h2 : (W - x) / k < h / 2 := by rw [div_lt_iff₀ hk]; linarith
    show (W - x) / k ≤ h - (W - x) / k; linarith
  · simp only [FlowSlide_R, mem_setOf_eq, mem_Ioo, e3, e2, FlowSlide_div_lt hk, FlowSlide_lt_n]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨by linarith, by linarith⟩, h2⟩, h3, h4⟩
    · rintro ⟨⟨⟨-, h1⟩, h2⟩, h3, h4⟩; exact ⟨by linarith, h2, h3, h4⟩

theorem FlowSlide_B_D2 : ∫ y, (FlowSlide_B W h k).indicator D2 y =
    ∫ x in (0 : ℝ)..W, (Φ (x, FlowSlide_mB W h k x) - Φ (x, 0)) := by
  refine FlowSlide_sliceV (a₀ := 0) (b₀ := h) (α := fun _ => 0) (β := FlowSlide_mB W h k)
    hΦ.d2 hΦ.cont2 (FlowSlide_measB W h k) hW.le
    (fun x hx => le_min (by linarith) (le_min (div_nonneg hx.1.le hk.le)
      (div_nonneg (by linarith [hx.2]) hk.le)))
    (fun x hx => le_rfl) (fun x hx => (min_le_left _ _).trans (by linarith)) (fun x t => ?_)
  simp only [FlowSlide_B, FlowSlide_mB, mem_setOf_eq, mem_Ioo, lt_min_iff, FlowSlide_lt_div hk]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by linarith [mul_pos hk h1], by linarith [mul_pos hk h1]⟩, h1, h2, h3, by linarith⟩
  · rintro ⟨-, h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, by linarith⟩

theorem FlowSlide_T_D2 : ∫ y, (FlowSlide_T W h k).indicator D2 y =
    ∫ x in (0 : ℝ)..W, (Φ (x, h) - Φ (x, h - FlowSlide_mB W h k x)) := by
  have e4 : ∀ x t, h - FlowSlide_mB W h k x < t ↔ h - t < FlowSlide_mB W h k x :=
    fun _ _ => sub_lt_comm
  have m0 : ∀ x ∈ Ioo (0 : ℝ) W, 0 ≤ FlowSlide_mB W h k x := fun x hx =>
    le_min (by linarith) (le_min (div_nonneg hx.1.le hk.le) (div_nonneg (by linarith [hx.2]) hk.le))
  refine FlowSlide_sliceV (a₀ := 0) (b₀ := h) (α := fun x => h - FlowSlide_mB W h k x)
    (β := fun _ => h) hΦ.d2 hΦ.cont2 (FlowSlide_measT W h k) hW.le
    (fun x hx => sub_le_self _ (m0 x hx))
    (fun x hx => by have := min_le_left (h / 2) (min (x / k) ((W - x) / k))
                    simp only [FlowSlide_mB]; linarith)
    (fun x hx => le_rfl) (fun x t => ?_)
  simp only [mem_Ioo, e4]
  simp only [FlowSlide_T, FlowSlide_mB, mem_setOf_eq, lt_min_iff, FlowSlide_lt_div hk]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have := mul_pos hk (sub_pos.2 h2)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h3, by linarith⟩, h2⟩
  · rintro ⟨-, ⟨h1, h2, h3⟩, h4⟩; exact ⟨by linarith, h4, h2, by linarith⟩

theorem FlowSlide_L_D1 : ∫ y, (FlowSlide_L W h k).indicator D1 y =
    ∫ t in (0 : ℝ)..h, (Φ (FlowSlide_nL W h k t, t) - Φ (0, t)) := by
  refine FlowSlide_sliceH (a₀ := 0) (b₀ := W) (α := fun _ => 0) (β := FlowSlide_nL W h k)
    hΦ.d1 hΦ.cont1 (FlowSlide_measL W h k) hh.le
    (fun t ht => le_min (by linarith) (le_min (mul_nonneg hk.le ht.1.le)
      (mul_nonneg hk.le (by linarith [ht.2]))))
    (fun t ht => le_rfl) (fun t ht => (min_le_left _ _).trans (by linarith)) (fun x t => ?_)
  simp only [FlowSlide_L, FlowSlide_nL, mem_setOf_eq, mem_Ioo, lt_min_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by nlinarith, by nlinarith⟩, h1, h2, h3, h4⟩
  · rintro ⟨-, h⟩; exact h

theorem FlowSlide_R_D1 : ∫ y, (FlowSlide_R W h k).indicator D1 y =
    ∫ t in (0 : ℝ)..h, (Φ (W, t) - Φ (W - FlowSlide_nL W h k t, t)) := by
  have e5 : ∀ t x, W - FlowSlide_nL W h k t < x ↔ W - x < FlowSlide_nL W h k t :=
    fun _ _ => sub_lt_comm
  have m0 : ∀ t ∈ Ioo (0 : ℝ) h, 0 ≤ FlowSlide_nL W h k t := fun t ht =>
    le_min (by linarith) (le_min (mul_nonneg hk.le ht.1.le) (mul_nonneg hk.le (by linarith [ht.2])))
  refine FlowSlide_sliceH (a₀ := 0) (b₀ := W) (α := fun t => W - FlowSlide_nL W h k t)
    (β := fun _ => W) hΦ.d1 hΦ.cont1 (FlowSlide_measR W h k) hh.le
    (fun t ht => sub_le_self _ (m0 t ht))
    (fun t ht => by have := min_le_left (W / 2) (min (k * t) (k * (h - t)))
                    simp only [FlowSlide_nL]; linarith)
    (fun t ht => le_rfl) (fun x t => ?_)
  simp only [mem_Ioo, e5]
  simp only [FlowSlide_R, FlowSlide_nL, mem_setOf_eq, lt_min_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by linarith, h3, h4⟩, h2⟩
  · rintro ⟨-, ⟨h1, h2, h3⟩, h4⟩; exact ⟨by linarith, h4, h2, h3⟩

end

end TwoThirds
