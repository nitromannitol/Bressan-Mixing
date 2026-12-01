import Superexponential.TurnFieldSlices

/-!
# The turn field is divergence-free with total variation at most `8 ℓ²`: the computation in the
centered coordinates

With `L = ℓ/2`, the centered turn field of a counterclockwise turn is
`(-2 y₂ 1_{TB L}, 2 y₁ 1_{LR L})` (`Superexponential.TurnSlices.LR`, `TB`). Using the slicing
formulas of `TurnFieldSlices.lean` we prove that for every `C¹` function `Φ`,
`∫ (-2 y₂ 1_{TB L} ∂₁Φ + 2 y₁ 1_{LR L} ∂₂Φ) = 0` (`divFree_core`), and that for every `C¹`
matrix field `Φ` with Frobenius norm at most one, `|∫ v · div Φ| ≤ 32 L² = 8 ℓ²`
(`tv_core`).
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential.TurnSlices

/-- An odd continuous function has zero integral over `[-L, L]`. -/
theorem integral_odd {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) (L : ℝ) :
    ∫ t in (-L)..L, g t = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -L) (b := L) g
  simp only [neg_neg, hodd, intervalIntegral.integral_neg] at h
  linarith

/-- The integral over `[-L, L]` is the integral over `[0, L]` of `h t + h (-t)`. -/
theorem integral_fold {h : ℝ → ℝ} (hc : Continuous h) (L : ℝ) :
    ∫ t in (-L)..L, h t = ∫ t in (0 : ℝ)..L, (h t + h (-t)) := by
  rw [intervalIntegral.integral_add (f := h) (g := fun t => h (-t)) (hc.intervalIntegrable _ _)
    ((hc.comp continuous_neg).intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg (fun t => h t)]
  simp only [neg_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-L) 0)
    (hc.intervalIntegrable 0 L)]
  ring

/-- The field `(-2 y₂ 1_{TB L}, 2 y₁ 1_{LR L})` is divergence-free against `Φ`. -/
theorem divFree_core {Φ D1 D2 : ℝ × ℝ → ℝ} (h : C1Fun Φ D1 D2) {L : ℝ} (hL : 0 ≤ L) :
    ∫ y, ((TB L).indicator (fun y => -(2 * y.2) * D1 y) y +
      (LR L).indicator (fun y => 2 * y.1 * D2 y) y) = 0 := by
  rw [integral_add
    (integrable_indicator_box (measurableSet_TB L) (TB_subset L) (by have := h.cont1; fun_prop))
    (integrable_indicator_box (measurableSet_LR L) (LR_subset L) (by have := h.cont2; fun_prop)),
    integral_TB_D1 h hL, integral_LR_D2 h hL,
    ← intervalIntegral.integral_add
      ((by have := h.cont; fun_prop : Continuous fun t : ℝ =>
        -(2 * t * (Φ (|t|, t) - Φ (-|t|, t)))).intervalIntegrable _ _)
      ((by have := h.cont; fun_prop : Continuous fun t : ℝ =>
        2 * t * (Φ (t, |t|) - Φ (t, -|t|))).intervalIntegrable _ _)]
  apply integral_odd
  have aux : ∀ t : ℝ, 0 ≤ t →
      (-(2 * -t * (Φ (|-t|, -t) - Φ (-|-t|, -t))) + 2 * -t * (Φ (-t, |-t|) - Φ (-t, -|-t|))) =
      -(-(2 * t * (Φ (|t|, t) - Φ (-|t|, t))) + 2 * t * (Φ (t, |t|) - Φ (t, -|t|))) := by
    intro t ht
    simp only [abs_neg, abs_of_nonneg ht]
    ring
  intro t
  rcases le_total 0 t with ht | ht
  · exact aux t ht
  · have := aux (-t) (by linarith)
    simp only [neg_neg] at this
    linarith


theorem four_signs (p q r s : ℝ) (h : p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 ≤ 1) : |p + q + r + s| ≤ 2 := by
  rw [abs_le]
  constructor <;>
  nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (p - s), sq_nonneg (q - r),
    sq_nonneg (q - s), sq_nonneg (r - s), sq_nonneg (p + q + r + s)]

theorem abs_le_one_of_sq {x : ℝ} (h : x ^ 2 ≤ 1) : |x| ≤ 1 := by
  rw [abs_le]; constructor <;> nlinarith

theorem abs_le_one_of_sum_sq (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 1) : |a| ≤ 1 :=
  abs_le_one_of_sq (by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d])

/-- The side terms of the total variation computation. -/
def side (L : ℝ) (P S : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 * L * P (L, t) + 2 * L * P (-L, t)) + (-(2 * L * S (t, L)) - 2 * L * S (t, -L))

/-- The diagonal terms of the total variation computation. -/
def diag (P Q R S : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  -(2 * |t| * P (|t|, t)) - 2 * |t| * P (-|t|, t) + 2 * t * (Q (t, |t|) - Q (t, -|t|)) -
    2 * t * (R (|t|, t) - R (-|t|, t)) + 2 * |t| * S (t, |t|) + 2 * |t| * S (t, -|t|)

/-- The four diagonal terms at `±a` combine at each corner, giving `|diag a + diag (-a)| ≤ 16 a`. -/
theorem diag_pair (P Q R S : ℝ × ℝ → ℝ)
    (hb : ∀ y, R y ^ 2 + S y ^ 2 + P y ^ 2 + Q y ^ 2 ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    |diag P Q R S a + diag P Q R S (-a)| ≤ 16 * a := by
  have key : diag P Q R S a + diag P Q R S (-a) = 2 * a *
      (((-P (a, a) + Q (a, a) - R (a, a) + S (a, a)) +
        (-P (-a, a) - Q (-a, a) + R (-a, a) + S (-a, a))) +
       ((-P (a, -a) - Q (a, -a) + R (a, -a) + S (a, -a)) +
        (-P (-a, -a) + Q (-a, -a) - R (-a, -a) + S (-a, -a)))) := by
    simp only [diag, abs_neg, abs_of_nonneg ha]
    ring
  have c1 := four_signs (-P (a, a)) (Q (a, a)) (-R (a, a)) (S (a, a)) (by nlinarith [hb (a, a)])
  have c2 := four_signs (-P (-a, a)) (-Q (-a, a)) (R (-a, a)) (S (-a, a))
    (by nlinarith [hb (-a, a)])
  have c3 := four_signs (-P (a, -a)) (-Q (a, -a)) (R (a, -a)) (S (a, -a))
    (by nlinarith [hb (a, -a)])
  have c4 := four_signs (-P (-a, -a)) (Q (-a, -a)) (-R (-a, -a)) (S (-a, -a))
    (by nlinarith [hb (-a, -a)])
  rw [key, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * a)]
  have : |(-P (a, a) + Q (a, a) - R (a, a) + S (a, a)) +
        (-P (-a, a) - Q (-a, a) + R (-a, a) + S (-a, a)) +
       ((-P (a, -a) - Q (a, -a) + R (a, -a) + S (a, -a)) +
        (-P (-a, -a) + Q (-a, -a) - R (-a, -a) + S (-a, -a)))| ≤ 8 := by
    have e1 : -P (a, a) + Q (a, a) - R (a, a) + S (a, a) = -P (a, a) + Q (a, a) + -R (a, a) + S (a, a) := by ring
    have e2 : -P (-a, a) - Q (-a, a) + R (-a, a) + S (-a, a) = -P (-a, a) + -Q (-a, a) + R (-a, a) + S (-a, a) := by ring
    have e3 : -P (a, -a) - Q (a, -a) + R (a, -a) + S (a, -a) = -P (a, -a) + -Q (a, -a) + R (a, -a) + S (a, -a) := by ring
    have e4 : -P (-a, -a) + Q (-a, -a) - R (-a, -a) + S (-a, -a) = -P (-a, -a) + Q (-a, -a) + -R (-a, -a) + S (-a, -a) := by ring
    rw [e1, e2, e3, e4]
    obtain ⟨c1a, c1b⟩ := abs_le.1 c1
    obtain ⟨c2a, c2b⟩ := abs_le.1 c2
    obtain ⟨c3a, c3b⟩ := abs_le.1 c3
    obtain ⟨c4a, c4b⟩ := abs_le.1 c4
    rw [abs_le]
    constructor <;> linarith
  nlinarith


theorem volume_real_box (L : ℝ) (hL : 0 ≤ L) :
    (volume : Measure (ℝ × ℝ)).real (Icc (-L) L ×ˢ Icc (-L) L) = 4 * L ^ 2 := by
  rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- The area terms: `|2 ∫ (1_{TB} S - 1_{LR} P)| ≤ 8 L²`. -/
theorem area_bound {P S : ℝ × ℝ → ℝ} (hP : Continuous P) (hS : Continuous S)
    (hPb : ∀ y, |P y| ≤ 1) (hSb : ∀ y, |S y| ≤ 1) {L : ℝ} (hL : 0 ≤ L) :
    |2 * ((∫ y, (TB L).indicator S y) - ∫ y, (LR L).indicator P y)| ≤ 8 * L ^ 2 := by
  have i1 := integrable_indicator_box (measurableSet_TB L) (TB_subset L) hS
  have i2 := integrable_indicator_box (measurableSet_LR L) (LR_subset L) hP
  rw [← integral_sub i1 i2]
  have hz : ∀ y ∉ Icc (-L) L ×ˢ Icc (-L) L, (TB L).indicator S y - (LR L).indicator P y = 0 := by
    intro y hy
    rw [indicator_of_notMem (fun h => hy (TB_subset L h)),
      indicator_of_notMem (fun h => hy (LR_subset L h))]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, abs_mul, abs_two]
  have := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure (ℝ × ℝ)))
    (s := Icc (-L) L ×ˢ Icc (-L) L) (C := 1)
    (f := fun y => (TB L).indicator S y - (LR L).indicator P y)
    (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    (fun y _ => by
      rw [Real.norm_eq_abs]
      by_cases h1 : y ∈ TB L
      · have h2 : y ∉ LR L := fun h => by
          have := h1.1; have := h.1; linarith
        rw [indicator_of_mem h1, indicator_of_notMem h2]; simpa using hSb y
      · by_cases h2 : y ∈ LR L
        · rw [indicator_of_notMem h1, indicator_of_mem h2]; simpa using hPb y
        · rw [indicator_of_notMem h1, indicator_of_notMem h2]; simp)
  rw [volume_real_box L hL, Real.norm_eq_abs] at this
  linarith


/-- The total variation estimate, with the four entries of the matrix field `Φ` named
`R = Φ₀₀`, `S = Φ₀₁`, `P = Φ₁₀`, `Q = Φ₁₁`. -/
theorem tv_core_aux {R R1 R2 S S1 S2 P P1 P2 Q Q1 Q2 : ℝ × ℝ → ℝ}
    (hR : C1Fun R R1 R2) (hS : C1Fun S S1 S2) (hP : C1Fun P P1 P2) (hQ : C1Fun Q Q1 Q2)
    (hb : ∀ y, R y ^ 2 + S y ^ 2 + P y ^ 2 + Q y ^ 2 ≤ 1) {L : ℝ} (hL : 0 ≤ L) :
    |∫ y, ((TB L).indicator (fun y => -(2 * y.2) * (R1 y + S2 y)) y +
      (LR L).indicator (fun y => 2 * y.1 * (P1 y + Q2 y)) y)| ≤ 32 * L ^ 2 := by
  have bR : ∀ y, |R y| ≤ 1 := fun y => abs_le_one_of_sum_sq (R y) (S y) (P y) (Q y) (hb y)
  have bS : ∀ y, |S y| ≤ 1 := fun y =>
    abs_le_one_of_sum_sq (S y) (R y) (P y) (Q y) (by linarith [hb y])
  have bP : ∀ y, |P y| ≤ 1 := fun y =>
    abs_le_one_of_sum_sq (P y) (R y) (S y) (Q y) (by linarith [hb y])
  have bQ : ∀ y, |Q y| ≤ 1 := fun y =>
    abs_le_one_of_sum_sq (Q y) (R y) (S y) (P y) (by linarith [hb y])
  have cR := hR.cont
  have cS := hS.cont
  have cP := hP.cont
  have cQ := hQ.cont
  have cR1 := hR.cont1
  have cS2 := hS.cont2
  have cP1 := hP.cont1
  have cQ2 := hQ.cont2
  have i1 := integrable_indicator_box (measurableSet_TB L) (TB_subset L)
    (by fun_prop : Continuous fun y : ℝ × ℝ => -(2 * y.2) * R1 y)
  have i2 := integrable_indicator_box (measurableSet_TB L) (TB_subset L)
    (by fun_prop : Continuous fun y : ℝ × ℝ => -(2 * y.2) * S2 y)
  have i3 := integrable_indicator_box (measurableSet_LR L) (LR_subset L)
    (by fun_prop : Continuous fun y : ℝ × ℝ => 2 * y.1 * P1 y)
  have i4 := integrable_indicator_box (measurableSet_LR L) (LR_subset L)
    (by fun_prop : Continuous fun y : ℝ × ℝ => 2 * y.1 * Q2 y)
  have e : (fun y => (TB L).indicator (fun y => -(2 * y.2) * (R1 y + S2 y)) y +
      (LR L).indicator (fun y => 2 * y.1 * (P1 y + Q2 y)) y) =
      fun y => ((TB L).indicator (fun y => -(2 * y.2) * R1 y) y +
        (TB L).indicator (fun y => -(2 * y.2) * S2 y) y) +
        ((LR L).indicator (fun y => 2 * y.1 * P1 y) y +
        (LR L).indicator (fun y => 2 * y.1 * Q2 y) y) := by
    funext y
    classical
    simp only [indicator_apply]
    split_ifs <;> ring
  have i12 : Integrable (fun y => (TB L).indicator (fun y => -(2 * y.2) * R1 y) y +
      (TB L).indicator (fun y => -(2 * y.2) * S2 y) y) := i1.add i2
  have i34 : Integrable (fun y => (LR L).indicator (fun y => 2 * y.1 * P1 y) y +
      (LR L).indicator (fun y => 2 * y.1 * Q2 y) y) := i3.add i4
  rw [e, integral_add i12 i34, integral_add i1 i2, integral_add i3 i4,
    integral_TB_D1 hR hL, integral_TB_D2 hS hL, integral_LR_D1 hP hL, integral_LR_D2 hQ hL]
  -- the interval integrals
  have cside : Continuous (side L P S) := by unfold side; fun_prop
  have cdiag : Continuous (diag P Q R S) := by unfold diag; fun_prop
  have hI : ((∫ t in (-L)..L, -(2 * t * (R (|t|, t) - R (-|t|, t)))) +
      (∫ x in (-L)..L, (-(2 * L * S (x, L)) - 2 * L * S (x, -L) + 2 * |x| * S (x, |x|) +
        2 * |x| * S (x, -|x|)))) +
      ((∫ t in (-L)..L, (2 * L * P (L, t) + 2 * L * P (-L, t) - 2 * |t| * P (|t|, t) -
        2 * |t| * P (-|t|, t))) + ∫ x in (-L)..L, 2 * x * (Q (x, |x|) - Q (x, -|x|))) =
      (∫ t in (-L)..L, side L P S t) + ∫ t in (-L)..L, diag P Q R S t := by
    rw [← intervalIntegral.integral_add (cside.intervalIntegrable _ _)
      (cdiag.intervalIntegrable _ _),
      ← intervalIntegral.integral_add ((by fun_prop : Continuous fun t : ℝ =>
        -(2 * t * (R (|t|, t) - R (-|t|, t)))).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x : ℝ => (-(2 * L * S (x, L)) - 2 * L * S (x, -L) +
          2 * |x| * S (x, |x|) + 2 * |x| * S (x, -|x|))).intervalIntegrable _ _),
      ← intervalIntegral.integral_add ((by fun_prop : Continuous fun t : ℝ =>
        (2 * L * P (L, t) + 2 * L * P (-L, t) - 2 * |t| * P (|t|, t) -
          2 * |t| * P (-|t|, t))).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x : ℝ => 2 * x * (Q (x, |x|) - Q (x, -|x|))).intervalIntegrable _ _),
      ← intervalIntegral.integral_add (by
        exact ((by fun_prop : Continuous fun t : ℝ =>
        -(2 * t * (R (|t|, t) - R (-|t|, t)))).add (by fun_prop : Continuous fun x : ℝ => (-(2 * L * S (x, L)) - 2 * L * S (x, -L) +
          2 * |x| * S (x, |x|) + 2 * |x| * S (x, -|x|)))).intervalIntegrable _ _)
        (by exact ((by fun_prop : Continuous fun t : ℝ =>
        (2 * L * P (L, t) + 2 * L * P (-L, t) - 2 * |t| * P (|t|, t) -
          2 * |t| * P (-|t|, t))).add (by fun_prop : Continuous fun x : ℝ => 2 * x * (Q (x, |x|) - Q (x, -|x|)))).intervalIntegrable _ _)]
    congr 1
    funext t
    simp only [side, diag]
    ring
  have abs_mul_le : ∀ c x : ℝ, 0 ≤ c → |x| ≤ 1 → |c * x| ≤ c := fun c x hc hx => by
    rw [abs_mul, abs_of_nonneg hc]; exact mul_le_of_le_one_right hc hx
  have bound1 : |∫ t in (-L)..L, side L P S t| ≤ 16 * L ^ 2 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -L) (b := L)
      (f := side L P S) (C := 8 * L) (fun t _ => by
        rw [Real.norm_eq_abs]
        have h1 := abs_mul_le (2 * L) _ (by linarith) (bP (L, t))
        have h2 := abs_mul_le (2 * L) _ (by linarith) (bP (-L, t))
        have h3 := abs_mul_le (2 * L) _ (by linarith) (bS (t, L))
        have h4 := abs_mul_le (2 * L) _ (by linarith) (bS (t, -L))
        obtain ⟨h1a, h1b⟩ := abs_le.1 h1
        obtain ⟨h2a, h2b⟩ := abs_le.1 h2
        obtain ⟨h3a, h3b⟩ := abs_le.1 h3
        obtain ⟨h4a, h4b⟩ := abs_le.1 h4
        rw [abs_le]; unfold side
        constructor <;> linarith)
    rw [Real.norm_eq_abs, show |L - -L| = 2 * L by rw [abs_of_nonneg (by linarith)]; ring] at this
    nlinarith
  have bound2 : |∫ t in (-L)..L, diag P Q R S t| ≤ 8 * L ^ 2 := by
    rw [integral_fold cdiag L]
    calc |∫ a in (0 : ℝ)..L, (diag P Q R S a + diag P Q R S (-a))|
        ≤ ∫ a in (0 : ℝ)..L, |diag P Q R S a + diag P Q R S (-a)| :=
          intervalIntegral.abs_integral_le_integral_abs hL
      _ ≤ ∫ a in (0 : ℝ)..L, 16 * a :=
          intervalIntegral.integral_mono_on hL
            ((cdiag.add (cdiag.comp continuous_neg)).abs.intervalIntegrable _ _)
            ((continuous_const.mul continuous_id).intervalIntegrable _ _)
            (fun a ha => diag_pair P Q R S hb ha.1)
      _ = 8 * L ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have bound3 := area_bound cP cS bP bS hL
  obtain ⟨b1a, b1b⟩ := abs_le.1 bound1
  obtain ⟨b2a, b2b⟩ := abs_le.1 bound2
  obtain ⟨b3a, b3b⟩ := abs_le.1 bound3
  rw [abs_le]
  constructor <;> linarith

end Superexponential.TurnSlices
