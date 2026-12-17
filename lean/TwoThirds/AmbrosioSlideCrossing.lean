import TwoThirds.AmbrosioSlideVelocity

/-!
A nondegenerate level meets the exceptional set in finitely many points per periodic cell. Near
each such point a linear observable advances at unit speed, including when the field switches
between two neighboring sides.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TwoThirds

open Superexponential (Plane)
open Superexponential.Ambrosio.Turn

section
variable {x y W h a : ℝ} {cw : Bool}

theorem AmbrosioSlide_crossing (hW1 : W ≤ 1) (hh1 : h ≤ 1) (ha : 0 < a) (hh : 0 < h)
    {p : Plane} {C : ℝ} (hC : AmbrosioSlide_levY W h a (AmbrosioSlide_Y x y W h p) = C)
    (hC0 : 0 < C) (hC1 : 2 * C < 1) (hC2 : 2 * C < W / a) :
    ∃ L : Plane →L[ℝ] ℝ, ∀ᶠ q in 𝓝 p, L (AmbrosioSlide_velocity x y W h a cw q) = 1 := by
  let Y := AmbrosioSlide_Y x y W h
  let R₀ (q : Plane) : ℝ := (W / 2 - |Y q 0|) / a
  let R₁ (q : Plane) : ℝ := (h / 2 - |Y q 1|) / h
  have hR₀ : ContinuousAt R₀ p :=
    (continuousAt_const.sub (AmbrosioSlide_abs_cont x y W h 0).continuousAt).div_const _
  have hR₁ : ContinuousAt R₁ p :=
    (continuousAt_const.sub (AmbrosioSlide_abs_cont x y W h 1).continuousAt).div_const _
  have hm : min (R₁ p) (R₀ p) = C := (AmbrosioSlide_levY_eq ha hh _).symm.trans hC
  obtain ⟨h0, h1⟩ := AmbrosioSlide_bound_of_lev ha hh hC
  have i0 : |Y p 0| < W / 2 := by nlinarith [mul_pos ha hC0]
  have i1 : |Y p 1| < h / 2 := by nlinarith [mul_pos hh hC0]
  have hY := AmbrosioSlide_Y_continuousAt hW1 hh1 i0 i1
  have near0 := (AmbrosioSlide_abs_cont x y W h 0).continuousAt.eventually_lt continuousAt_const i0
  have near1 := (AmbrosioSlide_abs_cont x y W h 1).continuousAt.eventually_lt continuousAt_const i1
  have hsgn₁ : ∀ᶠ q in 𝓝 p, R₁ q < R₀ q →
      AmbrosioSlide_sgn (Y q 1) = AmbrosioSlide_sgn (Y p 1) := by
    by_cases h : Y p 1 = 0
    · have e : R₁ p = 1 / 2 := by dsimp [R₁]; rw [h, abs_zero, sub_zero]; field_simp
      have hlt : R₀ p < R₁ p := by
        by_contra! hle
        rw [min_eq_left hle, e] at hm
        linarith
      filter_upwards [hR₀.eventually_lt hR₁ hlt] with q hq hq'
      exact (hq.not_gt hq').elim
    · exact (AmbrosioSlide_sgn_eventually ((AmbrosioSlide_cont_coord 1).continuousAt.comp hY) h).mono
        fun _ he _ => he
  have hsgn₀ : ∀ᶠ q in 𝓝 p, ¬ R₁ q < R₀ q →
      AmbrosioSlide_sgn (Y q 0) = AmbrosioSlide_sgn (Y p 0) := by
    by_cases h : Y p 0 = 0
    · have e : R₀ p = W / a / 2 := by
        dsimp [R₀]; rw [h, abs_zero, sub_zero]; ring
      have hlt : R₁ p < R₀ p := by
        by_contra! hle
        rw [min_eq_right hle, e] at hm
        linarith
      filter_upwards [hR₁.eventually_lt hR₀ hlt] with q hq hq'
      exact (hq' hq).elim
    · exact (AmbrosioSlide_sgn_eventually ((AmbrosioSlide_cont_coord 0).continuousAt.comp hY) h).mono
        fun _ he _ => he
  let v₀ := AmbrosioSlide_sg cw * (a * AmbrosioSlide_sgn (Y p 1))
  let v₁ := -(AmbrosioSlide_sg cw * (h * AmbrosioSlide_sgn (Y p 0)))
  have hsign (v : ℝ) : AmbrosioSlide_sgn v ≠ 0 := by
    intro he
    simpa [he] using AmbrosioSlide_sgn_abs v
  have hv₀ : v₀ ≠ 0 := mul_ne_zero AmbrosioSlide_sign_ne (mul_ne_zero ha.ne' (hsign _))
  have hv₁ : v₁ ≠ 0 := neg_ne_zero.2 (mul_ne_zero AmbrosioSlide_sign_ne (mul_ne_zero hh.ne' (hsign _)))
  let L : Plane →L[ℝ] ℝ := v₀⁻¹ • coord 0 + v₁⁻¹ • coord 1
  have ev₀ : L (vec v₀ 0) = 1 := by simp [L, coord_apply, vec, hv₀]
  have ev₁ : L (vec 0 v₁) = 1 := by simp [L, coord_apply, vec, hv₁]
  refine ⟨L, ?_⟩
  filter_upwards [near0, near1, hsgn₁, hsgn₀] with q q0 q1 s1 s0
  have ho : ¬ (W / 2 < |Y q 0| ∨ h / 2 < |Y q 1|) :=
    not_or.2 ⟨q0.not_gt, q1.not_gt⟩
  unfold AmbrosioSlide_velocity
  rw [if_neg ho]
  change L (if R₁ q < R₀ q then vec (AmbrosioSlide_sg cw * (a * AmbrosioSlide_sgn (Y q 1))) 0
    else vec 0 (-(AmbrosioSlide_sg cw * (h * AmbrosioSlide_sgn (Y q 0))))) = 1
  by_cases hq : R₁ q < R₀ q
  · rw [if_pos hq, s1 hq]; exact ev₀
  · rw [if_neg hq, s0 hq]; exact ev₁

theorem AmbrosioSlide_countable_level (ha : 0 < a) (hh : 0 < h) {C : ℝ} (hC : 0 < C)
    (hC1 : 2 * C < 1) (hC2 : 2 * C < W / a) :
    {p | p ∈ AmbrosioSlide_N x y W h a ∧
      AmbrosioSlide_levY W h a (AmbrosioSlide_Y x y W h p) = C}.Countable := by
  let Y := AmbrosioSlide_Y x y W h
  let A := W / 2 - a * C
  let B := h / 2 - h * C
  let c := liftCenter (x + W / 2) (y + h / 2) 0
  let P (i : Fin 2) (r : ℝ) : Set ℝ :=
    (fun q : ℝ × ℤ => q.1 + c i + q.2) '' (({0, r, -r} : Set ℝ) ×ˢ (univ : Set ℤ))
  have hP (i : Fin 2) (r : ℝ) : (P i r).Countable :=
    (((finite_singleton (-r)).insert r |>.insert 0).countable.prod countable_univ).image _
  have hcoords : Function.Injective (fun p : Plane => (p 0, p 1)) := by
    intro p q he
    ext i
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  refine (((hP 0 A).prod (hP 1 B)).preimage hcoords).mono ?_
  rintro p ⟨hpN, hpC⟩
  have hpC' := hpC
  rw [AmbrosioSlide_levY_eq ha hh] at hpC'
  have hb0 := (AmbrosioSlide_bound_of_lev ha hh hpC).1
  have hb1 := (AmbrosioSlide_bound_of_lev ha hh hpC).2
  have hchoice : |Y p 0| = A ∨ |Y p 1| = B := by
    rcases min_choice ((h / 2 - |Y p 1|) / h) ((W / 2 - |Y p 0|) / a) with h | h
    · right
      rw [h, div_eq_iff hh.ne'] at hpC'
      dsimp [B]; linarith
    · left
      rw [h, div_eq_iff ha.ne'] at hpC'
      dsimp [A]; linarith
  have hpN' : |Y p 0| = W / 2 ∨ |Y p 1| = h / 2 ∨ Y p 0 = 0 ∨ Y p 1 = 0 ∨
      a * (h / 2 - |Y p 1|) = h * (W / 2 - |Y p 0|) := hpN
  have hA : 0 < A := by
    have := (lt_div_iff₀ ha).1 hC2
    dsimp [A]; linarith
  have hB : 0 < B := by
    dsimp [B]; nlinarith
  have hs : (Y p 0 = 0 ∨ |Y p 0| = A) ∧ (Y p 1 = 0 ∨ |Y p 1| = B) := by
    rcases hpN' with e | e | e | e | e
    · exfalso; linarith [mul_pos ha hC]
    · exfalso; linarith [mul_pos hh hC]
    · refine ⟨Or.inl e, Or.inr (hchoice.resolve_left ?_)⟩
      simpa [e] using hA.ne
    · refine ⟨Or.inr (hchoice.resolve_right ?_), Or.inl e⟩
      simpa [e] using hB.ne
    · have heq : (h / 2 - |Y p 1|) / h = (W / 2 - |Y p 0|) / a :=
        (div_eq_div_iff hh.ne' ha.ne').2 (by linarith)
      rw [← heq, min_self] at hpC'
      have h0 := heq.symm.trans hpC'
      rw [div_eq_iff hh.ne'] at hpC'
      rw [div_eq_iff ha.ne'] at h0
      exact ⟨Or.inr (by dsimp [A]; linarith), Or.inr (by dsimp [B]; linarith)⟩
  have hmem (i : Fin 2) (r : ℝ) (hs : Y p i = 0 ∨ |Y p i| = r) : p i ∈ P i r := by
    refine ⟨(Y p i, nearest (p - c) i), ⟨?_, mem_univ _⟩, ?_⟩
    · rcases hs with h | h
      · simp [h]
      · have hn : 0 ≤ r := h ▸ abs_nonneg (Y p i)
        rcases (abs_eq hn).1 h with h | h <;> simp [h]
    · have e := ctr_apply' (x + W / 2) (y + h / 2) 0 p i
      change Y p i = _ at e
      dsimp [c] at *
      linarith
  exact ⟨hmem 0 A hs.1, hmem 1 B hs.2⟩

end
end TwoThirds
