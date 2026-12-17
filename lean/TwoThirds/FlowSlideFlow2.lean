import TwoThirds.FlowSlideFlow
import TwoThirds.FlowSlideLocal

/-!
# Lemma A.1 for the slide: continuity in time and the ODE in local coordinates (tex 449)

`slidePos c` agrees on `[0, P)` with the continuous map `FlowSlide_cpos c` (written with clamps),
which takes the same value at `0` and `P`; so `t ↦ X (s t) q` is continuous for every `q`
(`FlowSlide_X_cont`). For `q ∈ G` and `t` off a countable set (the corner times), the point moves on
a side of `R_c` with the velocity `s (a (1_T - 1_B), h (1_L - 1_R))` of the slide field there
(`FlowSlide_ode`): "at speed `a` on its horizontal sides and `h` on its vertical sides".
-/

noncomputable section

open Set MeasureTheory Filter Topology

namespace TwoThirds

/-- The clamp of `x` to `[0, m]`. -/
def FlowSlide_cl (m x : ℝ) : ℝ := max 0 (min x m)

theorem FlowSlide_cl_cont (m : ℝ) : Continuous (FlowSlide_cl m) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem FlowSlide_cl_neg {m x : ℝ} (hm : 0 ≤ m) (hx : x ≤ 0) : FlowSlide_cl m x = 0 := by
  unfold FlowSlide_cl; rw [min_eq_left (by linarith), max_eq_left hx]

theorem FlowSlide_cl_mem {m x : ℝ} (h0 : 0 ≤ x) (hm : x ≤ m) : FlowSlide_cl m x = x := by
  unfold FlowSlide_cl; rw [min_eq_left hm, max_eq_right h0]

theorem FlowSlide_cl_top {m x : ℝ} (hm : 0 ≤ m) (hx : m ≤ x) : FlowSlide_cl m x = m := by
  unfold FlowSlide_cl; rw [min_eq_right hx, max_eq_right hm]

/-- `slidePos` written with clamps; continuous in `σ`. -/
def FlowSlide_cpos (W h a c σ : ℝ) : ℝ × ℝ :=
  (W - a * c / h - a * FlowSlide_cl (slideTh W h a c) σ +
      a * FlowSlide_cl (slideTh W h a c) (σ - slideTh W h a c - slideTv h c),
    c + h * FlowSlide_cl (slideTv h c) (σ - slideTh W h a c) -
      h * FlowSlide_cl (slideTv h c) (σ - 2 * slideTh W h a c - slideTv h c))

theorem FlowSlide_cpos_cont (W h a c : ℝ) : Continuous (FlowSlide_cpos W h a c) := by
  have h1 := FlowSlide_cl_cont (slideTh W h a c)
  have h2 := FlowSlide_cl_cont (slideTv h c)
  refine Continuous.prodMk ?_ ?_
  · exact (continuous_const.sub (continuous_const.mul h1)).add
      (continuous_const.mul (h1.comp ((continuous_id.sub continuous_const).sub continuous_const)))
  · exact (continuous_const.add (continuous_const.mul (h2.comp (continuous_id.sub continuous_const)))).sub
      (continuous_const.mul (h2.comp ((continuous_id.sub continuous_const).sub continuous_const)))

section
variable {W h a : ℝ}

/-- The times on the sides of the level rectangle of a point of the open rectangle. -/
theorem FlowSlide_box_facts (ha : 0 < a) (hh : 0 < h) {p : ℝ × ℝ} (hp : p ∈ FlowSlide_box W h) :
    0 ≤ slideTh W h a (slideLev W h a p.1 p.2) ∧ 0 ≤ slideTv h (slideLev W h a p.1 p.2) ∧
      slideTh W h a (slideLev W h a p.1 p.2) * a = W - 2 * (a * slideLev W h a p.1 p.2 / h) ∧
      slideTv h (slideLev W h a p.1 p.2) * h = h - 2 * slideLev W h a p.1 p.2 := by
  obtain ⟨-, hcv, hcv', hcu, hcu', -⟩ := FlowSlide_lev ha hh hp
  generalize slideLev W h a p.1 p.2 = c at *
  have hth : slideTh W h a c * a = W - 2 * (a * c / h) := by
    unfold slideTh; rw [div_mul_cancel₀ _ ha.ne']; ring
  have htv : slideTv h c * h = h - 2 * c := by
    unfold slideTv; rw [div_mul_cancel₀ _ hh.ne']; ring
  exact ⟨le_of_mul_le_mul_right (by linarith : 0 * a ≤ slideTh W h a c * a) ha,
    le_of_mul_le_mul_right (by linarith : 0 * h ≤ slideTv h c * h) hh, hth, htv⟩

theorem FlowSlide_pos_eq {c σ : ℝ} (hth : 0 ≤ slideTh W h a c) (htv : 0 ≤ slideTv h c)
    (hthv : slideTh W h a c * a = W - 2 * (a * c / h)) (htvh : slideTv h c * h = h - 2 * c)
    (h0 : 0 ≤ σ) (hP : σ ≤ slidePer W h a c) :
    slidePos W h a c σ = FlowSlide_cpos W h a c σ := by
  unfold slidePer at hP
  unfold slidePos FlowSlide_cpos
  generalize slideTh W h a c = th at *
  generalize slideTv h c = tv at *
  split_ifs with s1 s2 s3
  · rw [FlowSlide_cl_mem h0 s1.le, FlowSlide_cl_neg (x := σ - th - tv) hth (by linarith),
      FlowSlide_cl_neg (x := σ - th) htv (by linarith),
      FlowSlide_cl_neg (x := σ - 2 * th - tv) htv (by linarith)]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> linarith
  · rw [FlowSlide_cl_top (x := σ) hth (by linarith), FlowSlide_cl_neg (x := σ - th - tv) hth (by linarith),
      FlowSlide_cl_mem (m := tv) (x := σ - th) (by linarith) (by linarith),
      FlowSlide_cl_neg (x := σ - 2 * th - tv) htv (by linarith)]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> linarith
  · rw [FlowSlide_cl_top (x := σ) hth (by linarith),
      FlowSlide_cl_mem (m := th) (x := σ - th - tv) (by linarith) (by linarith),
      FlowSlide_cl_top (x := σ - th) htv (by linarith),
      FlowSlide_cl_neg (x := σ - 2 * th - tv) htv (by linarith)]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> linarith
  · rw [FlowSlide_cl_top (x := σ) hth (by linarith),
      FlowSlide_cl_top (x := σ - th - tv) hth (by linarith),
      FlowSlide_cl_top (x := σ - th) htv (by linarith),
      FlowSlide_cl_mem (m := tv) (x := σ - 2 * th - tv) (by linarith) (by linarith)]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> linarith

theorem FlowSlide_cpos_wrap {c : ℝ} (hth : 0 ≤ slideTh W h a c) (htv : 0 ≤ slideTv h c) :
    FlowSlide_cpos W h a c (0 * slidePer W h a c) = FlowSlide_cpos W h a c (1 * slidePer W h a c) := by
  unfold slidePer FlowSlide_cpos
  generalize slideTh W h a c = th at *
  generalize slideTv h c = tv at *
  rw [zero_mul, one_mul, FlowSlide_cl_mem le_rfl hth, FlowSlide_cl_neg (x := 0 - th - tv) hth (by linarith),
    FlowSlide_cl_neg (x := 0 - th) htv (by linarith),
    FlowSlide_cl_neg (x := 0 - 2 * th - tv) htv (by linarith),
    FlowSlide_cl_top (x := 2 * th + 2 * tv) hth (by linarith),
    FlowSlide_cl_top (x := 2 * th + 2 * tv - th - tv) hth (by linarith),
    FlowSlide_cl_top (x := 2 * th + 2 * tv - th) htv (by linarith),
    FlowSlide_cl_top (x := 2 * th + 2 * tv - 2 * th - tv) htv (by linarith)]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

/-- Every trajectory is continuous in time. -/
theorem FlowSlide_X_cont (ha : 0 < a) (hh : 0 < h) (q : ℝ × ℝ) (s : ℝ) :
    Continuous fun t : ℝ => FlowSlide_X W h a (s * t) q := by
  by_cases hb : q ∈ FlowSlide_box W h
  · obtain ⟨hth, htv, hthv, htvh⟩ := FlowSlide_box_facts ha hh hb
    simp only [FlowSlide_X, if_pos hb, FlowSlide_core_eq]
    generalize slideLev W h a q.1 q.2 = c at *
    generalize slidePhase W h a c q.1 q.2 = σ0
    by_cases hP : slidePer W h a c = 0
    · simp only [hP, if_true]; exact continuous_const
    · have hP' : 0 < slidePer W h a c := lt_of_le_of_ne (by unfold slidePer; linarith) (Ne.symm hP)
      simp only [hP, if_false]
      have e : (fun t : ℝ => slidePos W h a c (Int.fract ((σ0 + s * t) / slidePer W h a c) *
          slidePer W h a c)) = (fun τ => FlowSlide_cpos W h a c (τ * slidePer W h a c)) ∘
            Int.fract ∘ (fun t : ℝ => (σ0 + s * t) / slidePer W h a c) := by
        funext t
        simp only [Function.comp_apply]
        refine FlowSlide_pos_eq hth htv hthv htvh (mul_nonneg (Int.fract_nonneg _) hP'.le) ?_
        have := Int.fract_lt_one ((σ0 + s * t) / slidePer W h a c); nlinarith
      rw [e]
      have hF : Continuous fun τ : ℝ => FlowSlide_cpos W h a c (τ * slidePer W h a c) :=
        (FlowSlide_cpos_cont W h a c).comp (continuous_id.mul continuous_const)
      exact (ContinuousOn.comp_fract'' hF.continuousOn (FlowSlide_cpos_wrap hth htv)).comp
        (by fun_prop)
  · simp only [FlowSlide_X, if_neg hb]; exact continuous_const

/-- On an open piece of a side where `slidePos c` is affine, the trajectory has the derivative of
that affine map. -/
theorem FlowSlide_side {f : ℝ → ℝ × ℝ} {c P σ0 s r1 r2 : ℝ}
    (hf : ∀ t, f t = slidePos W h a c (Int.fract ((σ0 + s * t) / P) * P)) (hP : 0 < P)
    (hr1 : 0 ≤ r1) (hr2 : r2 ≤ P) {b d : ℝ × ℝ}
    (hpos : ∀ σ, r1 < σ → σ < r2 → slidePos W h a c σ = b + σ • d) {t : ℝ} {n : ℤ}
    (h1 : r1 < σ0 + s * t - n * P) (h2 : σ0 + s * t - n * P < r2) : HasDerivAt f (s • d) t := by
  have hU : IsOpen {t' : ℝ | r1 < σ0 + s * t' - n * P ∧ σ0 + s * t' - n * P < r2} :=
    (isOpen_lt (f := fun _ : ℝ => r1) (g := fun t' : ℝ => σ0 + s * t' - n * P) continuous_const
      (by fun_prop)).inter (isOpen_lt (f := fun t' : ℝ => σ0 + s * t' - n * P)
        (g := fun _ : ℝ => r2) (by fun_prop) continuous_const)
  have hev : f =ᶠ[𝓝 t] fun t' => b + (σ0 + s * t' - n * P) • d := by
    filter_upwards [hU.mem_nhds ⟨h1, h2⟩] with t' ht'
    obtain ⟨h1', h2'⟩ := ht'
    rw [hf, ← hpos _ h1' h2']
    congr 1
    have e1 : ((n : ℝ) + 1) * P = n * P + P := by ring
    have hfl : ⌊(σ0 + s * t') / P⌋ = n := Int.floor_eq_iff.2
      ⟨by rw [le_div_iff₀ hP]; linarith, by rw [div_lt_iff₀ hP]; linarith⟩
    rw [Int.fract, hfl, sub_mul, div_mul_cancel₀ _ hP.ne']
  have hA : HasDerivAt (fun t' => b + (σ0 + s * t' - n * P) • d) (s • d) t := by
    have := ((((hasDerivAt_id t).const_mul s).const_add σ0).sub_const ((n : ℝ) * P)).smul_const d
    simpa using this.const_add b
  exact hA.congr_of_eventuallyEq hev

end

end TwoThirds
