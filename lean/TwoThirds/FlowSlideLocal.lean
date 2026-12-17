import TwoThirds.FlowSlideCore

/-!
# The field of the slide in local coordinates: divergence and total variation

The components of the local field are `c₀ = σ a (1_T - 1_B)` and `c₁ = σ h (1_L - 1_R)`. Against a
`C¹` function the field has zero divergence (`FlowSlide_div_core`): the boundary values on the four
diagonals cancel after the substitutions `x = k s` and `x = W - k s`, where `k h = a`. Against a
`C¹` matrix field with entries at most one, `|∫ v · div Φ| ≤ 8 (a W + h²)` (`FlowSlide_tv_core`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential.TurnSlices (C1Fun)

variable {W h k : ℝ}

/-- The first component `σa (1_T - 1_B)` of the local field. -/
def FlowSlide_c0 (W h k σa : ℝ) (y : ℝ × ℝ) : ℝ :=
  σa * ((FlowSlide_T W h k).indicator 1 y - (FlowSlide_B W h k).indicator 1 y)

/-- The second component `σh (1_L - 1_R)` of the local field. -/
def FlowSlide_c1 (W h k σh : ℝ) (y : ℝ × ℝ) : ℝ :=
  σh * ((FlowSlide_L W h k).indicator 1 y - (FlowSlide_R W h k).indicator 1 y)

theorem FlowSlide_c0_mul (σa : ℝ) (D : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    FlowSlide_c0 W h k σa y * D y =
      σa * ((FlowSlide_T W h k).indicator D y - (FlowSlide_B W h k).indicator D y) := by
  classical
  simp only [FlowSlide_c0, indicator_apply, Pi.one_apply]
  split_ifs <;> ring

theorem FlowSlide_c1_mul (σh : ℝ) (D : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    FlowSlide_c1 W h k σh y * D y =
      σh * ((FlowSlide_L W h k).indicator D y - (FlowSlide_R W h k).indicator D y) := by
  classical
  simp only [FlowSlide_c1, indicator_apply, Pi.one_apply]
  split_ifs <;> ring

theorem FlowSlide_subB (hk : 0 < k) : FlowSlide_B W h k ⊆ Ioo 0 W ×ˢ Ioo 0 h := by
  rintro ⟨x, t⟩ ⟨h1, h2, h3, h4⟩
  have := mul_pos hk h1
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem FlowSlide_subT (hk : 0 < k) : FlowSlide_T W h k ⊆ Ioo 0 W ×ˢ Ioo 0 h := by
  rintro ⟨x, t⟩ ⟨h1, h2, h3, h4⟩
  have := mul_pos hk (sub_pos.2 h2)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem FlowSlide_subL (hk : 0 < k) : FlowSlide_L W h k ⊆ Ioo 0 W ×ˢ Ioo 0 h := by
  rintro ⟨x, t⟩ ⟨h1, h2, h3, h4⟩
  exact ⟨⟨by linarith, by linarith⟩, by nlinarith, by nlinarith⟩

theorem FlowSlide_subR (hk : 0 < k) : FlowSlide_R W h k ⊆ Ioo 0 W ×ˢ Ioo 0 h := by
  rintro ⟨x, t⟩ ⟨h1, h2, h3, h4⟩
  exact ⟨⟨by linarith, by linarith⟩, by nlinarith, by nlinarith⟩

theorem FlowSlide_int {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hSK : S ⊆ Ioo 0 W ×ˢ Ioo 0 h)
    {D : ℝ × ℝ → ℝ} (hD : Continuous D) : Integrable (S.indicator D) :=
  (integrable_indicator_iff hS).2
    ((hD.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (hSK.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)))

theorem FlowSlide_split {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hSK : S ⊆ Ioo 0 W ×ˢ Ioo 0 h)
    {D E : ℝ × ℝ → ℝ} (hD : Continuous D) (hE : Continuous E) :
    ∫ y, S.indicator (fun y => D y + E y) y = (∫ y, S.indicator D y) + ∫ y, S.indicator E y := by
  have e : S.indicator (fun y => D y + E y) = fun y => S.indicator D y + S.indicator E y := by
    funext y
    classical
    simp only [indicator_apply]
    split_ifs <;> simp
  rw [e, integral_add (FlowSlide_int hS hSK hD) (FlowSlide_int hS hSK hE)]

/-- The pairing of the local field with `(D, E)`, as integrals over the four regions. -/
theorem FlowSlide_pair_int (hk : 0 < k) {D E : ℝ × ℝ → ℝ} (hD : Continuous D)
    (hE : Continuous E) (σa σh : ℝ) :
    ∫ y, (FlowSlide_c0 W h k σa y * D y + FlowSlide_c1 W h k σh y * E y) =
      σa * ((∫ y, (FlowSlide_T W h k).indicator D y) - ∫ y, (FlowSlide_B W h k).indicator D y) +
        σh * ((∫ y, (FlowSlide_L W h k).indicator E y) -
          ∫ y, (FlowSlide_R W h k).indicator E y) := by
  have iT := FlowSlide_int (FlowSlide_measT W h k) (FlowSlide_subT hk) hD
  have iB := FlowSlide_int (FlowSlide_measB W h k) (FlowSlide_subB hk) hD
  have iL := FlowSlide_int (FlowSlide_measL W h k) (FlowSlide_subL hk) hE
  have iR := FlowSlide_int (FlowSlide_measR W h k) (FlowSlide_subR hk) hE
  simp_rw [FlowSlide_c0_mul, FlowSlide_c1_mul]
  rw [integral_add
    (f := fun y => σa * ((FlowSlide_T W h k).indicator D y - (FlowSlide_B W h k).indicator D y))
    (g := fun y => σh * ((FlowSlide_L W h k).indicator E y - (FlowSlide_R W h k).indicator E y))
    ((iT.sub iB).const_mul σa) ((iL.sub iR).const_mul σh),
    integral_const_mul, integral_const_mul, integral_sub iT iB, integral_sub iL iR]

/-- The local field is divergence-free against a `C¹` function. -/
theorem FlowSlide_div_core {Φ D1 D2 : ℝ × ℝ → ℝ} (hΦ : C1Fun Φ D1 D2) (hW : 0 < W) (hh : 0 < h)
    (hk : 0 < k) (σ a : ℝ) (hka : k * h = a) :
    ∫ y, (FlowSlide_c0 W h k (σ * a) y * D1 y + FlowSlide_c1 W h k (σ * h) y * D2 y) = 0 := by
  subst hka
  rw [FlowSlide_pair_int hk hΦ.cont1 hΦ.cont2, FlowSlide_T_D1 hΦ hW hh hk,
    FlowSlide_B_D1 hΦ hW hh hk, FlowSlide_L_D2 hΦ hW hh hk, FlowSlide_R_D2 hΦ hW hh hk]
  have hkm : k * (FlowSlide_n W h k / k) = FlowSlide_n W h k := by field_simp
  have cP : Continuous fun s : ℝ => Φ (W - k * s, h - s) := hΦ.cont.comp (by fun_prop)
  have cQ : Continuous fun s : ℝ => Φ (k * s, h - s) := hΦ.cont.comp (by fun_prop)
  have cU : Continuous fun s : ℝ => Φ (W - k * s, s) := hΦ.cont.comp (by fun_prop)
  have cV : Continuous fun s : ℝ => Φ (k * s, s) := hΦ.cont.comp (by fun_prop)
  have eT : ∫ t in h - FlowSlide_n W h k / k..h, (Φ (W - k * (h - t), t) - Φ (k * (h - t), t)) =
      ∫ s in (0 : ℝ)..FlowSlide_n W h k / k, (Φ (W - k * s, h - s) - Φ (k * s, h - s)) := by
    have := intervalIntegral.integral_comp_sub_left
      (fun s => Φ (W - k * s, h - s) - Φ (k * s, h - s)) (a := h - FlowSlide_n W h k / k) (b := h) h
    simp only [sub_sub_cancel, sub_self] at this
    exact this
  have eL : ∫ x in (0 : ℝ)..FlowSlide_n W h k, (Φ (x, h - x / k) - Φ (x, x / k)) =
      k * ∫ s in (0 : ℝ)..FlowSlide_n W h k / k, (Φ (k * s, h - s) - Φ (k * s, s)) := by
    have := intervalIntegral.integral_comp_mul_left
      (f := fun x => Φ (x, h - x / k) - Φ (x, x / k)) (a := 0) (b := FlowSlide_n W h k / k) hk.ne'
    simp only [mul_div_cancel_left₀ _ hk.ne', mul_zero, hkm, smul_eq_mul] at this
    rw [this, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
  have eR : ∫ x in W - FlowSlide_n W h k..W, (Φ (x, h - (W - x) / k) - Φ (x, (W - x) / k)) =
      k * ∫ s in (0 : ℝ)..FlowSlide_n W h k / k, (Φ (W - k * s, h - s) - Φ (W - k * s, s)) := by
    have := intervalIntegral.integral_comp_sub_mul
      (f := fun x => Φ (x, h - (W - x) / k) - Φ (x, (W - x) / k)) (a := 0)
      (b := FlowSlide_n W h k / k) (d := W) hk.ne'
    simp only [sub_sub_cancel, mul_div_cancel_left₀ _ hk.ne', mul_zero, sub_zero, hkm,
      smul_eq_mul] at this
    rw [this, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
  rw [eT, eL, eR, intervalIntegral.integral_sub (cP.intervalIntegrable _ _) (cQ.intervalIntegrable _ _),
    intervalIntegral.integral_sub (cU.intervalIntegrable _ _) (cV.intervalIntegrable _ _),
    intervalIntegral.integral_sub (cQ.intervalIntegrable _ _) (cV.intervalIntegrable _ _),
    intervalIntegral.integral_sub (cP.intervalIntegrable _ _) (cU.intervalIntegrable _ _)]
  ring

theorem FlowSlide_ibound {f g : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) (hf : ∀ t, |f t| ≤ 1)
    (hg : ∀ t, |g t| ≤ 1) : |∫ t in p..q, (f t - g t)| ≤ 2 * (q - p) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q) (C := 2)
    (f := fun t => f t - g t) (fun t _ => (norm_sub_le _ _).trans
      (by rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith [hf t, hg t]))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hpq)] at this
  exact this

theorem FlowSlide_arith {σ a h W X1 X2 X3 X4 Y1 Y2 Y3 Y4 : ℝ} (hσ : |σ| = 1) (ha : 0 ≤ a)
    (hh : 0 ≤ h) (hah : a ≤ h) (hW : 0 ≤ W) (b1 : |X1| ≤ h) (b2 : |X2| ≤ 2 * W) (b3 : |X3| ≤ h)
    (b4 : |X4| ≤ 2 * W) (b5 : |Y1| ≤ 2 * h) (b6 : |Y2| ≤ a) (b7 : |Y3| ≤ 2 * h) (b8 : |Y4| ≤ a) :
    |σ * a * ((X1 + X2) - (X3 + X4)) + σ * h * ((Y1 + Y2) - (Y3 + Y4))| ≤ 8 * (a * W + h ^ 2) := by
  have hX : |(X1 + X2) - (X3 + X4)| ≤ 2 * h + 4 * W := by
    rw [abs_le] at b1 b2 b3 b4 ⊢; constructor <;> linarith
  have hY : |(Y1 + Y2) - (Y3 + Y4)| ≤ 4 * h + 2 * a := by
    rw [abs_le] at b5 b6 b7 b8 ⊢; constructor <;> linarith
  calc _ ≤ |σ * a * ((X1 + X2) - (X3 + X4))| + |σ * h * ((Y1 + Y2) - (Y3 + Y4))| := abs_add_le _ _
    _ = a * |(X1 + X2) - (X3 + X4)| + h * |(Y1 + Y2) - (Y3 + Y4)| := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, hσ, abs_of_nonneg ha, abs_of_nonneg hh]; ring
    _ ≤ a * (2 * h + 4 * W) + h * (4 * h + 2 * a) :=
      add_le_add (mul_le_mul_of_nonneg_left hX ha) (mul_le_mul_of_nonneg_left hY hh)
    _ ≤ 8 * (a * W + h ^ 2) := by nlinarith

/-- The total variation estimate in local coordinates, with the entries `R = Φ₀₀`, `S = Φ₀₁`,
`P = Φ₁₀`, `Q = Φ₁₁` of the matrix field. -/
theorem FlowSlide_tv_core {R R1 R2 S S1 S2 P P1 P2 Q Q1 Q2 : ℝ × ℝ → ℝ}
    (hR : C1Fun R R1 R2) (hS : C1Fun S S1 S2) (hP : C1Fun P P1 P2) (hQ : C1Fun Q Q1 Q2)
    (hb : ∀ y, R y ^ 2 + S y ^ 2 + P y ^ 2 + Q y ^ 2 ≤ 1) (hW : 0 < W) (hh : 0 < h) (hk : 0 < k)
    {σ a : ℝ} (hσ : |σ| = 1) (hka : k * h = a) (hah : a ≤ h) :
    |∫ y, (FlowSlide_c0 W h k (σ * a) y * (R1 y + S2 y) +
      FlowSlide_c1 W h k (σ * h) y * (P1 y + Q2 y))| ≤ 8 * (a * W + h ^ 2) := by
  have bR : ∀ y, |R y| ≤ 1 := fun y =>
    Superexponential.TurnSlices.abs_le_one_of_sum_sq (R y) (S y) (P y) (Q y) (hb y)
  have bS : ∀ y, |S y| ≤ 1 := fun y =>
    Superexponential.TurnSlices.abs_le_one_of_sum_sq (S y) (R y) (P y) (Q y) (by linarith [hb y])
  have bP : ∀ y, |P y| ≤ 1 := fun y =>
    Superexponential.TurnSlices.abs_le_one_of_sum_sq (P y) (R y) (S y) (Q y) (by linarith [hb y])
  have bQ : ∀ y, |Q y| ≤ 1 := fun y =>
    Superexponential.TurnSlices.abs_le_one_of_sum_sq (Q y) (R y) (S y) (P y) (by linarith [hb y])
  have hn := FlowSlide_n_nonneg hW hh hk
  have hn1 : FlowSlide_n W h k ≤ k * h / 2 := min_le_left _ _
  have hm : FlowSlide_n W h k / k ≤ h / 2 := by rw [div_le_iff₀ hk]; linarith
  have hm0 : 0 ≤ FlowSlide_n W h k / k := div_nonneg hn hk.le
  have b1 : |∫ y, (FlowSlide_T W h k).indicator R1 y| ≤ h := by
    rw [FlowSlide_T_D1 hR hW hh hk]
    refine (FlowSlide_ibound (by linarith) (fun t => ?_) (fun t => ?_)).trans ?_
    · exact bR _
    · exact bR _
    · linarith
  have b2 : |∫ y, (FlowSlide_T W h k).indicator S2 y| ≤ 2 * W := by
    rw [FlowSlide_T_D2 hS hW hh hk]
    refine (FlowSlide_ibound hW.le (fun t => ?_) (fun t => ?_)).trans ?_
    · exact bS _
    · exact bS _
    · linarith
  have b3 : |∫ y, (FlowSlide_B W h k).indicator R1 y| ≤ h := by
    rw [FlowSlide_B_D1 hR hW hh hk]
    refine (FlowSlide_ibound hm0 (fun t => ?_) (fun t => ?_)).trans ?_
    · exact bR _
    · exact bR _
    · linarith
  have b4 : |∫ y, (FlowSlide_B W h k).indicator S2 y| ≤ 2 * W := by
    rw [FlowSlide_B_D2 hS hW hh hk]
    refine (FlowSlide_ibound hW.le (fun t => ?_) (fun t => ?_)).trans ?_
    · exact bS _
    · exact bS _
    · linarith
  have b5 : |∫ y, (FlowSlide_L W h k).indicator P1 y| ≤ 2 * h := by
    rw [FlowSlide_L_D1 hP hW hh hk]
    refine (FlowSlide_ibound hh.le (fun t => ?_) (fun t => ?_)).trans ?_
    · exact bP _
    · exact bP _
    · linarith
  have b6 : |∫ y, (FlowSlide_L W h k).indicator Q2 y| ≤ a := by
    rw [FlowSlide_L_D2 hQ hW hh hk]
    refine (FlowSlide_ibound hn (fun t => ?_) (fun t => ?_)).trans ?_
    · exact bQ _
    · exact bQ _
    · linarith
  have b7 : |∫ y, (FlowSlide_R W h k).indicator P1 y| ≤ 2 * h := by
    rw [FlowSlide_R_D1 hP hW hh hk]
    refine (FlowSlide_ibound hh.le (fun t => ?_) (fun t => ?_)).trans ?_
    · exact bP _
    · exact bP _
    · linarith
  have b8 : |∫ y, (FlowSlide_R W h k).indicator Q2 y| ≤ a := by
    rw [FlowSlide_R_D2 hQ hW hh hk]
    refine (FlowSlide_ibound (by linarith) (fun t => ?_) (fun t => ?_)).trans ?_
    · exact bQ _
    · exact bQ _
    · linarith
  have ha0 : 0 ≤ a := by rw [← hka]; positivity
  rw [FlowSlide_pair_int hk (D := fun y => R1 y + S2 y) (E := fun y => P1 y + Q2 y)
      (hR.cont1.add hS.cont2) (hP.cont1.add hQ.cont2),
    FlowSlide_split (FlowSlide_measT W h k) (FlowSlide_subT hk) hR.cont1 hS.cont2,
    FlowSlide_split (FlowSlide_measB W h k) (FlowSlide_subB hk) hR.cont1 hS.cont2,
    FlowSlide_split (FlowSlide_measL W h k) (FlowSlide_subL hk) hP.cont1 hQ.cont2,
    FlowSlide_split (FlowSlide_measR W h k) (FlowSlide_subR hk) hP.cont1 hQ.cont2]
  exact FlowSlide_arith hσ ha0 hh.le hah hW.le b1 b2 b3 b4 b5 b6 b7 b8

end TwoThirds
