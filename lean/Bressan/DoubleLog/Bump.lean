import Mathlib

/-!
# A smooth partition-of-unity bump with explicit derivative bounds

We construct `β : ℝ → ℝ` that is `C^∞`, takes values in `[0,1]`, vanishes for `|s| ≥ 3/4`, satisfies
`∑_{k ∈ ℤ} β (s - k) = 1`, and has `|β'| ≤ 4`, `|β''| ≤ 40` (`exists_bump`).

The construction is elementary. Starting from the smooth step `Real.smoothTransition (8 x + 1/2)`
(transition on `[-1/16, 1/16]`), we take two moving averages (windows `1/8` and `1/4`); each
average of a smooth monotone step is again a smooth monotone step, with a transition region
that is wider by the half-window, and its derivative is `(g (x + h) - g (x - h)) / (2 h)`.
This gives an explicit step `F` with transition on `[-1/4, 1/4]`, `0 ≤ F' ≤ 4`, `|F''| ≤ 32`,
and `β s = F (s + 1/2) - F (s - 1/2)`.
-/

open scoped ContDiff
open intervalIntegral

namespace Bressan.DoubleLog

/-- The moving average of `g` over the window `[x - h, x + h]`. -/
noncomputable def movAvg (h : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * h)) * ∫ u in (x - h)..(x + h), g u

/-- A smooth monotone step from `0` to `1`, equal to `0` on `(-∞, -a]` and to `1` on `[a, ∞)`. -/
structure IsSmoothStep (g : ℝ → ℝ) (a : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  monotone : Monotone g
  mem : ∀ x, 0 ≤ g x ∧ g x ≤ 1
  zero : ∀ x, x ≤ -a → g x = 0
  one : ∀ x, a ≤ x → g x = 1

/-- Derivative of a moving average of a continuous function. -/
theorem hasDerivAt_movAvg {g : ℝ → ℝ} (hg : Continuous g) (h x : ℝ) :
    HasDerivAt (movAvg h g) ((1 / (2 * h)) * (g (x + h) - g (x - h))) x := by
  have key : ∀ y, HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, g u) (g y) y :=
    fun y => (hg.integral_hasStrictDerivAt 0 y).hasDerivAt
  have e : movAvg h g = fun x => (1 / (2 * h)) *
      ((∫ u in (0 : ℝ)..(x + h), g u) - ∫ u in (0 : ℝ)..(x - h), g u) := by
    funext x
    unfold movAvg
    rw [integral_interval_sub_left (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  rw [e]
  exact (((key (x + h)).comp_add_const x h).sub ((key (x - h)).comp_sub_const x h)).const_mul _

theorem deriv_movAvg {g : ℝ → ℝ} (hg : Continuous g) (h x : ℝ) :
    deriv (movAvg h g) x = (1 / (2 * h)) * (g (x + h) - g (x - h)) :=
  (hasDerivAt_movAvg hg h x).deriv

/-- A moving average of a `C^∞` function is `C^∞`. -/
theorem contDiff_movAvg {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (h : ℝ) :
    ContDiff ℝ ∞ (movAvg h g) := by
  have hc := hg.continuous
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAt_movAvg hc h x).differentiableAt, ?_⟩
  have : deriv (movAvg h g) = fun x => (1 / (2 * h)) * (g (x + h) - g (x - h)) :=
    funext (deriv_movAvg hc h)
  rw [this]
  exact contDiff_const.mul
    ((hg.comp (contDiff_id.add contDiff_const)).sub (hg.comp (contDiff_id.sub contDiff_const)))

/-- Second derivative of a moving average of a `C^∞` function. -/
theorem deriv_deriv_movAvg {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (h x : ℝ) :
    deriv (deriv (movAvg h g)) x =
      (1 / (2 * h)) * (deriv g (x + h) - deriv g (x - h)) := by
  have hc := hg.continuous
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have : deriv (movAvg h g) = fun x => (1 / (2 * h)) * (g (x + h) - g (x - h)) :=
    funext (deriv_movAvg hc h)
  rw [this]
  exact ((((hd (x + h)).hasDerivAt.comp_add_const x h).sub
    ((hd (x - h)).hasDerivAt.comp_sub_const x h)).const_mul _).deriv

/-- A moving average of a smooth step is a smooth step with a wider transition region. -/
theorem IsSmoothStep.movAvg_step {g : ℝ → ℝ} {a : ℝ} (hg : IsSmoothStep g a) {h : ℝ} (hh : 0 < h) :
    IsSmoothStep (movAvg h g) (a + h) := by
  have hc := hg.contDiff.continuous
  have hcd := contDiff_movAvg hg.contDiff h
  have mono : Monotone (movAvg h g) := by
    refine monotone_of_deriv_nonneg (hcd.differentiable (by simp)) fun x => ?_
    rw [deriv_movAvg hc]
    have : 0 ≤ g (x + h) - g (x - h) := sub_nonneg.2 (hg.monotone (by linarith))
    positivity
  have zero : ∀ x, x ≤ -(a + h) → movAvg h g x = 0 := by
    intro x hx
    unfold Bressan.DoubleLog.movAvg
    have : ∫ u in (x - h)..(x + h), g u = ∫ u in (x - h)..(x + h), (0 : ℝ) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by linarith)] at hu
      exact hg.zero u (by linarith [hu.2])
    rw [this]
    simp
  have one : ∀ x, a + h ≤ x → movAvg h g x = 1 := by
    intro x hx
    unfold Bressan.DoubleLog.movAvg
    have : ∫ u in (x - h)..(x + h), g u = ∫ u in (x - h)..(x + h), (1 : ℝ) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by linarith)] at hu
      exact hg.one u (by linarith [hu.1])
    rw [this]
    simp only [integral_const, smul_eq_mul, mul_one]
    field_simp
    ring
  refine ⟨hcd, mono, fun x => ⟨?_, ?_⟩, zero, one⟩
  · calc 0 = movAvg h g (min x (-(a + h))) := (zero _ (min_le_right _ _)).symm
      _ ≤ movAvg h g x := mono (min_le_left _ _)
  · calc movAvg h g x ≤ movAvg h g (max x (a + h)) := mono (le_max_left _ _)
      _ = 1 := one _ (le_max_right _ _)

/-- The derivative of a moving average of a smooth step lies in `[0, 1 / (2 h)]`. -/
theorem IsSmoothStep.deriv_mem {g : ℝ → ℝ} {a : ℝ} (hg : IsSmoothStep g a) {h : ℝ} (hh : 0 < h)
    (x : ℝ) : 0 ≤ deriv (movAvg h g) x ∧ deriv (movAvg h g) x ≤ 1 / (2 * h) := by
  rw [deriv_movAvg hg.contDiff.continuous]
  have h0 := hg.mem (x + h)
  have h1 := hg.mem (x - h)
  have hp : 0 < 1 / (2 * h) := by positivity
  have hm : 0 ≤ g (x + h) - g (x - h) := sub_nonneg.2 (hg.monotone (by linarith))
  constructor
  · positivity
  · exact mul_le_of_le_one_right hp.le (by linarith)

/-- A function vanishing on `{a < |x|}` has derivative vanishing there. -/
theorem deriv_eq_zero_of_abs_gt {φ : ℝ → ℝ} {a : ℝ} (hφ : ∀ x, a < |x| → φ x = 0) {x : ℝ}
    (hx : a < |x|) : deriv φ x = 0 := by
  have hopen : IsOpen {y : ℝ | a < |y|} := isOpen_lt continuous_const continuous_abs
  have : φ =ᶠ[nhds x] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => hφ y hy
  rw [this.deriv_eq]
  simp

/-- A bound on a function vanishing outside `[-1/4, 1/4]` transfers to differences of translates
by `±1/2`. -/
theorem abs_sub_translate_le {φ : ℝ → ℝ} {M : ℝ} (hz : ∀ x, 1 / 4 < |x| → φ x = 0)
    (hM : ∀ x, |φ x| ≤ M) (s : ℝ) : |φ (s + 1 / 2) - φ (s - 1 / 2)| ≤ M := by
  rcases le_or_gt 0 s with hs | hs
  · rw [hz (s + 1 / 2) (by rw [abs_of_nonneg (by linarith)]; linarith), zero_sub, abs_neg]
    exact hM _
  · rw [hz (s - 1 / 2) (by rw [abs_of_neg (by linarith)]; linarith), sub_zero]
    exact hM _

/-- Telescoping: for a step `F` with transition region in `[-1/4, 1/4]`, the translates of
`F (s + 1/2) - F (s - 1/2)` sum to `1`. -/
theorem hasSum_translates {F : ℝ → ℝ} (hF0 : ∀ x, x ≤ -(1 / 4) → F x = 0)
    (hF1 : ∀ x, 1 / 4 ≤ x → F x = 1) (s : ℝ) :
    HasSum (fun k : ℤ => F (s - k + 1 / 2) - F (s - k - 1 / 2)) 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (|s| + 1)
  have hs1 : s ≤ |s| := le_abs_self s
  have hs2 : -|s| ≤ s := neg_abs_le s
  have hsum : ∑ k ∈ Finset.Ico (-(N : ℤ)) (N + 1), (F (s - k + 1 / 2) - F (s - k - 1 / 2)) = 1 := by
    have tele : ∀ M : ℤ, -(N : ℤ) ≤ M →
        ∑ k ∈ Finset.Ico (-(N : ℤ)) M, (F (s - k + 1 / 2) - F (s - k - 1 / 2)) =
          F (s + N + 1 / 2) - F (s - M + 1 / 2) := by
      intro M hM
      induction M, hM using Int.leInduction with
      | base => simp
      | succ M hM ih =>
        rw [Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_insert_right hM,
          Finset.sum_insert Finset.right_notMem_Ico, ih]
        push_cast
        ring_nf
    rw [tele _ (by omega)]
    rw [hF1 _ (by linarith), hF0 _ (by push_cast; linarith)]
    norm_num
  have key : HasSum (fun k : ℤ => F (s - k + 1 / 2) - F (s - k - 1 / 2))
      (∑ k ∈ Finset.Ico (-(N : ℤ)) (N + 1), (F (s - k + 1 / 2) - F (s - k - 1 / 2))) := by
    refine hasSum_sum_of_ne_finset_zero ?_
    intro k hk
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
    rcases hk with hk | hk
    · have : (k : ℝ) ≤ -(N : ℝ) - 1 := by exact_mod_cast (by omega : k ≤ -(N : ℤ) - 1)
      rw [hF1 _ (by linarith), hF1 _ (by linarith)]
      ring
    · have : (N : ℝ) + 1 ≤ k := by exact_mod_cast hk
      rw [hF0 _ (by linarith), hF0 _ (by linarith)]
      ring
  rwa [hsum] at key

/-- The explicit smooth step `x ↦ Real.smoothTransition (8 x + 1/2)`. -/
theorem isSmoothStep_smoothTransition :
    IsSmoothStep (fun x : ℝ => Real.smoothTransition (8 * x + 1 / 2)) (1 / 16) where
  contDiff := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)
  monotone := Real.smoothTransition.monotone.comp fun x y hxy => by linarith
  mem x := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  zero x hx := Real.smoothTransition.zero_of_nonpos (by linarith)
  one x hx := Real.smoothTransition.one_of_one_le (by linarith)

/-- A smooth partition-of-unity bump with explicit derivative bounds. -/
theorem exists_bump : ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ s, 0 ≤ β s ∧ β s ≤ 1) ∧
    (∀ s, 3 / 4 ≤ |s| → β s = 0) ∧ (∀ s, HasSum (fun k : ℤ => β (s - k)) 1) ∧
    (∀ s, |deriv β s| ≤ 4) ∧ (∀ s, |deriv (deriv β) s| ≤ 40) := by
  set A₀ : ℝ → ℝ := fun x => Real.smoothTransition (8 * x + 1 / 2) with hA₀
  have h0 : IsSmoothStep A₀ (1 / 16) := isSmoothStep_smoothTransition
  have h1 : IsSmoothStep (movAvg (1 / 16) A₀) (1 / 8) := by
    have := h0.movAvg_step (h := 1 / 16) (by norm_num)
    norm_num at this
    exact this
  have h2 : IsSmoothStep (movAvg (1 / 8) (movAvg (1 / 16) A₀)) (1 / 4) := by
    have := h1.movAvg_step (h := 1 / 8) (by norm_num)
    norm_num at this
    exact this
  set A₁ := movAvg (1 / 16) A₀ with hA₁
  set F := movAvg (1 / 8) A₁ with hF
  have hFd : Differentiable ℝ F := h2.contDiff.differentiable (by simp)
  have hF'd : Differentiable ℝ (deriv F) :=
    ((contDiff_infty_iff_deriv.1 h2.contDiff).2).differentiable (by simp)
  -- bounds on F' and F''
  have hF'b : ∀ x, |deriv F x| ≤ 4 := by
    intro x
    obtain ⟨a, b⟩ := h1.deriv_mem (h := 1 / 8) (by norm_num) x
    rw [abs_of_nonneg a]
    norm_num at b
    exact b
  have hF'z : ∀ x, 1 / 4 < |x| → deriv F x = 0 := by
    intro x hx
    rw [hF, deriv_movAvg h1.contDiff.continuous]
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx
      rw [h1.one _ (by linarith), h1.one _ (by linarith)]
      ring
    · rw [abs_of_neg hx0] at hx
      rw [h1.zero _ (by linarith), h1.zero _ (by linarith)]
      ring
  have hF''b : ∀ x, |deriv (deriv F) x| ≤ 40 := by
    intro x
    rw [hF, deriv_deriv_movAvg h1.contDiff]
    obtain ⟨a, b⟩ := h0.deriv_mem (h := 1 / 16) (by norm_num) (x + 1 / 8)
    obtain ⟨c, d⟩ := h0.deriv_mem (h := 1 / 16) (by norm_num) (x - 1 / 8)
    rw [← hA₁] at a b c d
    norm_num at b d
    rw [abs_le]
    constructor <;> nlinarith
  have hF''z : ∀ x, 1 / 4 < |x| → deriv (deriv F) x = 0 :=
    fun x hx => deriv_eq_zero_of_abs_gt hF'z hx
  -- the bump
  have hβd : ∀ s, HasDerivAt (fun s => F (s + 1 / 2) - F (s - 1 / 2))
      (deriv F (s + 1 / 2) - deriv F (s - 1 / 2)) s := fun s =>
    (((hFd _).hasDerivAt.comp_add_const s (1 / 2)).sub
      ((hFd _).hasDerivAt.comp_sub_const s (1 / 2)))
  refine ⟨fun s => F (s + 1 / 2) - F (s - 1 / 2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h2.contDiff.comp (contDiff_id.add contDiff_const)).sub
      (h2.contDiff.comp (contDiff_id.sub contDiff_const))
  · intro s
    have := h2.monotone (show s - 1 / 2 ≤ s + 1 / 2 by linarith)
    have := h2.mem (s + 1 / 2)
    have := h2.mem (s - 1 / 2)
    constructor <;> simp only <;> linarith
  · intro s hs
    simp only
    rcases le_or_gt 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0] at hs
      rw [h2.one _ (by linarith), h2.one _ (by linarith)]
      ring
    · rw [abs_of_neg hs0] at hs
      rw [h2.zero _ (by linarith), h2.zero _ (by linarith)]
      ring
  · intro s
    have := hasSum_translates h2.zero h2.one s
    simpa using this
  · intro s
    rw [(hβd s).deriv]
    exact abs_sub_translate_le hF'z hF'b s
  · intro s
    have : deriv (fun s => F (s + 1 / 2) - F (s - 1 / 2)) =
        fun s => deriv F (s + 1 / 2) - deriv F (s - 1 / 2) := funext fun s => (hβd s).deriv
    rw [this]
    have hd : HasDerivAt (fun s => deriv F (s + 1 / 2) - deriv F (s - 1 / 2))
        (deriv (deriv F) (s + 1 / 2) - deriv (deriv F) (s - 1 / 2)) s :=
      (((hF'd _).hasDerivAt.comp_add_const s (1 / 2)).sub
        ((hF'd _).hasDerivAt.comp_sub_const s (1 / 2)))
    rw [hd.deriv]
    exact abs_sub_translate_le hF''z hF''b s

end Bressan.DoubleLog
