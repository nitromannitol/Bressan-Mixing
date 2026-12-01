import Mathlib

/-!
# Ordinary differential equations: global flows of bounded Lipschitz autonomous fields

For an autonomous field `f : E → E` on a real Banach space that is bounded and Lipschitz we show:
there is a global flow `Φ : ℝ → E → E` (`IsGlobalFlow`), it is unique (Mathlib), and its time-`t`
maps are Lipschitz for `t ≥ 0` (Grönwall). Also the linear equation `x' = B(t) x` on `[0, 1]`,
copied from the old smoothing library.
-/

noncomputable section

open Set Metric Filter
open scoped NNReal Topology ContDiff

namespace Superexponential.Ambrosio.ODE

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Φ` is a global flow of the autonomous field `f`: `Φ 0` is the identity and every trajectory
solves `∂ₜ Φ(t, x) = f(Φ(t, x))` for all real times. -/
def IsGlobalFlow (f : E → E) (Φ : ℝ → E → E) : Prop :=
  (∀ x, Φ 0 x = x) ∧ ∀ t x, HasDerivAt (fun s => Φ s x) (f (Φ t x)) t

/-- Global flows of a Lipschitz field are unique. -/
theorem IsGlobalFlow.unique {f : E → E} {K : ℝ≥0} (hK : LipschitzWith K f) {Φ Ψ : ℝ → E → E}
    (hΦ : IsGlobalFlow f Φ) (hΨ : IsGlobalFlow f Ψ) : Φ = Ψ := by
  funext t x
  have := ODE_solution_unique_univ (v := fun _ => f) (s := fun _ => univ) (K := K)
    (f := fun s => Φ s x) (g := fun s => Ψ s x) (t₀ := 0) (fun _ => hK.lipschitzOnWith)
    (fun s => ⟨hΦ.2 s x, trivial⟩) (fun s => ⟨hΨ.2 s x, trivial⟩) (by simp [hΦ.1, hΨ.1])
  exact congrFun this t

/-- Two solutions of an autonomous Lipschitz equation that agree at one time agree on an interval
`(-m, m)` around `0`, if they solve the equation there. -/
theorem solution_eqOn_Ioo {f : E → E} {K : ℝ≥0} (hK : LipschitzWith K f) {α β : ℝ → E} {m : ℝ}
    (hm : 0 < m) (hα : ∀ t ∈ Ioo (-m) m, HasDerivAt α (f (α t)) t)
    (hβ : ∀ t ∈ Ioo (-m) m, HasDerivAt β (f (β t)) t) (h0 : α 0 = β 0) :
    EqOn α β (Ioo (-m) m) :=
  ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => univ) (K := K)
    (fun _ _ => hK.lipschitzOnWith) ⟨by linarith, hm⟩ (fun t ht => ⟨hα t ht, trivial⟩)
    (fun t ht => ⟨hβ t ht, trivial⟩) h0

/-- A bounded Lipschitz autonomous field has a global flow (Picard–Lindelöf and gluing). -/
theorem exists_isGlobalFlow [CompleteSpace E] {f : E → E} {M : ℝ} {K : ℝ≥0} (hM : ∀ x, ‖f x‖ ≤ M)
    (hK : LipschitzWith K f) : ∃ Φ, IsGlobalFlow f Φ := by
  have hex : ∀ (n : ℕ) (x : E), ∃ α : ℝ → E, α 0 = x ∧
      ∀ t ∈ Icc (-(n : ℝ)) n, HasDerivWithinAt α (f (α t)) (Icc (-(n : ℝ)) n) t := by
    intro n x
    have hn : (0 : ℝ) ∈ Icc (-(n : ℝ)) n := ⟨by simp, by simp⟩
    have hpl : IsPicardLindelof (fun _ : ℝ => f) (tmin := -(n : ℝ)) (tmax := n) ⟨0, hn⟩ x
        (M.toNNReal * n) 0 M.toNNReal K :=
      { lipschitzOnWith := fun _ _ => hK.lipschitzOnWith
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ y _ => (hM y).trans (Real.le_coe_toNNReal M)
        mul_max_le := by
          simp only [NNReal.coe_zero, sub_zero, NNReal.coe_mul, NNReal.coe_natCast, zero_sub,
            neg_neg, max_self]
          exact le_rfl }
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α h0 hα using hex
  have hαI : ∀ (n : ℕ) x, ∀ t ∈ Ioo (-(n : ℝ)) n, HasDerivAt (α n x) (f (α n x t)) t := fun n x t ht =>
    (hα n x t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  -- the solutions for different `n` agree
  have hagree : ∀ x : E, ∀ m n : ℕ, m ≤ n → ∀ t : ℝ, |t| < (m : ℝ) → α m x t = α n x t := by
    intro x m n hmn t ht
    have hm : (0 : ℝ) < m := (abs_nonneg t).trans_lt ht
    have := solution_eqOn_Ioo hK hm (fun s hs => hαI m x s hs)
      (fun s hs => hαI n x s ⟨lt_of_le_of_lt (by simpa using hmn) hs.1,
        lt_of_lt_of_le hs.2 (by exact_mod_cast hmn)⟩) (by rw [h0 m x, h0 n x])
    exact this (abs_lt.1 ht)
  refine ⟨fun t x => α (⌈|t|⌉₊ + 1) x t, fun x => ?_, fun t x => ?_⟩
  · simp [h0]
  · have hN : |t| < ((⌈|t|⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil |t|]
    set N := ⌈|t|⌉₊ + 1 with hNdef
    have hder := hαI N x t (abs_lt.1 hN |> fun h => ⟨h.1, h.2⟩)
    refine hder.congr_of_eventuallyEq ?_
    have hopen : Ioo (-(N : ℝ)) N ∈ 𝓝 t := Ioo_mem_nhds (abs_lt.1 hN).1 (abs_lt.1 hN).2
    filter_upwards [hopen] with s hs
    have hs' : |s| < (N : ℝ) := abs_lt.2 hs
    have hs'' : |s| < ((⌈|s|⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil |s|]
    set N' := ⌈|s|⌉₊ + 1
    show α N' x s = α N x s
    rw [hagree x N' (max N N') (le_max_right _ _) s hs'', hagree x N (max N N') (le_max_left _ _) s hs']


/-- Grönwall: the maps of the flow of a `K`-Lipschitz field separate at most like `e^{K t}` for
`t ≥ 0`. -/
theorem IsGlobalFlow.dist_le {f : E → E} {K : ℝ≥0} (hK : LipschitzWith K f) {Φ : ℝ → E → E}
    (hΦ : IsGlobalFlow f Φ) (x y : E) {t : ℝ} (ht : 0 ≤ t) :
    dist (Φ t x) (Φ t y) ≤ dist x y * Real.exp (K * t) := by
  have := dist_le_of_trajectories_ODE (v := fun _ => f) (K := K) (a := 0) (b := t)
    (f := fun s => Φ s x) (g := fun s => Φ s y) (δ := dist x y) (fun _ => hK)
    (fun s _ => (hΦ.2 s x).continuousAt.continuousWithinAt)
    (fun s _ => (hΦ.2 s x).hasDerivWithinAt)
    (fun s _ => (hΦ.2 s y).continuousAt.continuousWithinAt)
    (fun s _ => (hΦ.2 s y).hasDerivWithinAt) (by simp [hΦ.1])
  simpa using this t ⟨ht, le_rfl⟩

/-- Each trajectory of a global flow is continuous. -/
theorem IsGlobalFlow.continuous_traj {f : E → E} {Φ : ℝ → E → E} (hΦ : IsGlobalFlow f Φ) (x : E) :
    Continuous fun s => Φ s x :=
  continuous_iff_continuousAt.2 fun t => (hΦ.2 t x).continuousAt

/-- The time-one map of the flow of a Lipschitz field is Lipschitz. -/
theorem IsGlobalFlow.continuous_one {f : E → E} {K : ℝ≥0} (hK : LipschitzWith K f)
    {Φ : ℝ → E → E} (hΦ : IsGlobalFlow f Φ) : Continuous (Φ 1) := by
  refine (LipschitzWith.of_dist_le_mul (K := (Real.exp K).toNNReal)
    fun p q => ?_).continuous
  have := hΦ.dist_le hK p q zero_le_one
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
  simpa using this

/-- The time-`t` map of the flow moves a point by at most the bound on the speed times `|t|`. -/
theorem IsGlobalFlow.norm_sub_le {f : E → E} {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) {Φ : ℝ → E → E}
    (hΦ : IsGlobalFlow f Φ) (x : E) (t : ℝ) : ‖Φ t x - x‖ ≤ M * |t| := by
  have key : ∀ t : ℝ, 0 ≤ t → ‖Φ t x - x‖ ≤ M * t := by
    intro t ht
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => Φ s x)
      (f' := fun s => f (Φ s x)) (C := M) (a := 0) (b := t)
      (fun s _ => (hΦ.2 s x).hasDerivWithinAt) (fun s _ => hM _) t ⟨ht, le_rfl⟩
    simpa [hΦ.1] using this
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]; exact key t h
  · -- negative times: flow of `-f`
    have hΨ : IsGlobalFlow (fun y => -f y) (fun s y => Φ (-s) y) := by
      refine ⟨fun y => by simpa using hΦ.1 y, fun s y => ?_⟩
      have := (hΦ.2 (-s) y).scomp s ((hasDerivAt_id s).neg)
      simpa [Function.comp_def] using this
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => Φ (-s) x)
      (f' := fun s => -f (Φ (-s) x)) (C := M) (a := 0) (b := -t)
      (fun s _ => (hΨ.2 s x).hasDerivWithinAt) (fun s _ => by simpa using hM _) (-t)
      ⟨by linarith, le_rfl⟩
    rw [abs_of_nonpos h]
    simpa [hΦ.1] using this

end Basic


/-! ### Linear equations on `[0, 1]` (copied from the old library) -/

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A derivative within `[0,1]` at a point of `[0,1)` is a right derivative. -/
theorem hasDerivWithinAt_Ici {γ : ℝ → E} {v : E} {t : ℝ}
    (h : HasDerivWithinAt γ v (Icc 0 1) t) (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt γ v (Ici t) t :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- A derivative within `[0,1]` at a point of `(0,1]` is a left derivative. -/
theorem hasDerivWithinAt_Iic {γ : ℝ → E} {v : E} {t : ℝ}
    (h : HasDerivWithinAt γ v (Icc 0 1) t) (ht : t ∈ Ioc (0:ℝ) 1) :
    HasDerivWithinAt γ v (Iic t) t :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ht)

theorem continuousOn_of_hasDerivWithinAt {γ γ' : ℝ → E}
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t) :
    ContinuousOn γ (Icc 0 1) :=
  fun t ht => (h t ht).continuousWithinAt

/-- A field on a Banach space that is continuous in time, and bounded and Lipschitz in space for
`0 ≤ t ≤ 1`, has a solution on `[0,1]` from every initial point (Picard–Lindelöf). -/
theorem exists_solution [CompleteSpace E] {g : ℝ → E → E}
    (hc : ∀ x, ContinuousOn (fun t => g t x) (Icc 0 1)) {M : ℝ}
    (hM : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖g t x‖ ≤ M) {K : ℝ≥0}
    (hK : ∀ t ∈ Icc (0:ℝ) 1, LipschitzWith K (g t)) (x : E) :
    ∃ α : ℝ → E, α 0 = x ∧ ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt α (g t (α t)) (Icc 0 1) t := by
  have hpl : IsPicardLindelof g (tmin := 0) (tmax := 1) ⟨0, by simp⟩ x M.toNNReal 0
      M.toNNReal K :=
    { lipschitzOnWith := fun t ht => (hK t ht).lipschitzOnWith
      continuousOn := fun y _ => hc y
      norm_le := fun t ht y _ => (hM t ht y).trans (Real.le_coe_toNNReal M)
      mul_max_le := by simp }
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀



/-- The radial retraction of a normed space onto the closed ball of radius `ρ` about `0`. -/
def ballRetraction (ρ : ℝ) (x : E) : E := min 1 (ρ / ‖x‖) • x

/-- The radial retraction takes values in the ball of radius `ρ`. -/
theorem norm_ballRetraction_le {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) : ‖ballRetraction ρ x‖ ≤ ρ := by
  unfold ballRetraction
  rcases eq_or_lt_of_le (norm_nonneg x) with h | h
  · simp [norm_eq_zero.1 h.symm, hρ]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by positivity))]
    calc min 1 (ρ / ‖x‖) * ‖x‖ ≤ ρ / ‖x‖ * ‖x‖ := by gcongr; exact min_le_right _ _
      _ = ρ := div_mul_cancel₀ _ h.ne'

/-- The radial retraction does not increase the norm. -/
theorem norm_ballRetraction_le_norm {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) :
    ‖ballRetraction ρ x‖ ≤ ‖x‖ := by
  unfold ballRetraction
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by positivity))]
  exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)

/-- The radial retraction fixes the ball of radius `ρ`. -/
theorem ballRetraction_of_norm_le {ρ : ℝ} {x : E} (hx : ‖x‖ ≤ ρ) : ballRetraction ρ x = x := by
  unfold ballRetraction
  rcases eq_or_lt_of_le (norm_nonneg x) with h | h
  · simp [norm_eq_zero.1 h.symm]
  · rw [min_eq_left ((one_le_div h).2 hx), one_smul]

private theorem ballRetraction_sub_le {ρ : ℝ} (hρ : 0 ≤ ρ) {x y : E} (hxy : ‖y‖ ≤ ‖x‖) :
    ‖ballRetraction ρ x - ballRetraction ρ y‖ ≤ 2 * ‖x - y‖ := by
  have hsub : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
  rcases eq_or_lt_of_le (norm_nonneg y) with hy | hy
  · have y0 : y = 0 := norm_eq_zero.1 hy.symm
    subst y0
    simp only [ballRetraction, smul_zero, sub_zero]
    have := norm_ballRetraction_le_norm hρ x
    unfold ballRetraction at this
    linarith [norm_nonneg x]
  have hx : 0 < ‖x‖ := hy.trans_le hxy
  unfold ballRetraction
  set cx := min 1 (ρ / ‖x‖)
  set cy := min 1 (ρ / ‖y‖)
  have hcx0 : 0 ≤ cx := le_min zero_le_one (by positivity)
  have hcx1 : cx ≤ 1 := min_le_left _ _
  have hcxy : cx ≤ cy := min_le_min_left _ (div_le_div_of_nonneg_left hρ hy hxy)
  have key : (cy - cx) * ‖y‖ ≤ ‖x‖ - ‖y‖ := by
    rcases le_or_gt ‖x‖ ρ with h | h
    · have h1 : cx = 1 := min_eq_left ((one_le_div hx).2 h)
      have h2 : cy = 1 := min_eq_left ((one_le_div hy).2 (hxy.trans h))
      rw [h1, h2]
      linarith
    · have h1 : cx = ρ / ‖x‖ := min_eq_right ((div_le_one hx).2 h.le)
      have h2 : cy * ‖y‖ ≤ ρ := by
        calc cy * ‖y‖ ≤ ρ / ‖y‖ * ‖y‖ := by gcongr; exact min_le_right _ _
          _ = ρ := div_mul_cancel₀ _ hy.ne'
      have h3 : ρ - ρ / ‖x‖ * ‖y‖ = ρ / ‖x‖ * (‖x‖ - ‖y‖) := by field_simp
      have h4 : ρ / ‖x‖ * (‖x‖ - ‖y‖) ≤ ‖x‖ - ‖y‖ :=
        mul_le_of_le_one_left (by linarith) ((div_le_one hx).2 h.le)
      rw [h1] at hcxy ⊢
      nlinarith
  calc ‖cx • x - cy • y‖ = ‖cx • (x - y) + (cx - cy) • y‖ := by
        congr 1
        rw [smul_sub, sub_smul]
        abel
    _ ≤ ‖cx • (x - y)‖ + ‖(cx - cy) • y‖ := norm_add_le _ _
    _ = cx * ‖x - y‖ + (cy - cx) * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hcx0,
          abs_of_nonpos (by linarith), neg_sub]
    _ ≤ 1 * ‖x - y‖ + ‖x - y‖ := by gcongr; linarith
    _ = 2 * ‖x - y‖ := by ring

/-- The radial retraction onto a ball is `2`-Lipschitz. -/
theorem lipschitzWith_ballRetraction {ρ : ℝ} (hρ : 0 ≤ ρ) :
    LipschitzWith 2 (ballRetraction (E := E) ρ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact ballRetraction_sub_le hρ h
  · rw [norm_sub_rev, norm_sub_rev x]
    exact ballRetraction_sub_le hρ h

/-- A linear equation `x' = B(t) x` on a Banach space, with `B` continuous and bounded on `[0,1]`,
has a solution on `[0,1]` from every initial value. -/
theorem exists_linear_solution [CompleteSpace E] {B : ℝ → E →L[ℝ] E}
    (hB : ContinuousOn B (Icc 0 1)) {C : ℝ≥0} (hC : ∀ t ∈ Icc (0:ℝ) 1, ‖B t‖ ≤ C) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt x (B t (x t)) (Icc 0 1) t := by
  set ρ := ‖x₀‖ * Real.exp C + 1
  have hρ : 0 ≤ ρ := by positivity
  let g : ℝ → E → E := fun t y => B t (ballRetraction ρ y)
  have hgc : ∀ y, ContinuousOn (fun t => g t y) (Icc 0 1) := fun y =>
    hB.clm_apply continuousOn_const
  have hgM : ∀ t ∈ Icc (0:ℝ) 1, ∀ y, ‖g t y‖ ≤ C * ρ := fun t ht y =>
    calc ‖g t y‖ ≤ ‖B t‖ * ‖ballRetraction ρ y‖ := (B t).le_opNorm _
      _ ≤ C * ρ := mul_le_mul (hC t ht) (norm_ballRetraction_le hρ y) (norm_nonneg _) C.2
  have hgK : ∀ t ∈ Icc (0:ℝ) 1, LipschitzWith (C * 2) (g t) := fun t ht => by
    refine ((B t).lipschitz.comp (lipschitzWith_ballRetraction hρ)).weaken ?_
    gcongr
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact hC t ht
  obtain ⟨x, hx0, hx⟩ := exists_solution hgc hgM hgK x₀
  have hbound : ∀ t ∈ Icc (0:ℝ) 1, ‖x t‖ ≤ ‖x₀‖ * Real.exp (C * t) := by
    intro t ht
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := x) (K := C) (ε := 0)
      (δ := ‖x₀‖) (a := 0) (b := 1) (continuousOn_of_hasDerivWithinAt hx)
      (fun s hs => hasDerivWithinAt_Ici (hx s (Ico_subset_Icc_self hs)) hs)
      (by rw [hx0])
      (fun s hs => by
        calc ‖g s (x s)‖ ≤ ‖B s‖ * ‖ballRetraction ρ (x s)‖ := (B s).le_opNorm _
          _ ≤ C * ‖x s‖ := mul_le_mul (hC s (Ico_subset_Icc_self hs))
                (norm_ballRetraction_le_norm hρ _) (norm_nonneg _) C.2
          _ = C * ‖x s‖ + 0 := (add_zero _).symm) t ht
    simpa [gronwallBound_ε0] using this
  refine ⟨x, hx0, fun t ht => ?_⟩
  have hle : ‖x t‖ ≤ ρ := by
    calc ‖x t‖ ≤ ‖x₀‖ * Real.exp (C * t) := hbound t ht
      _ ≤ ‖x₀‖ * Real.exp C := by
          gcongr
          nlinarith [ht.2, C.2]
      _ ≤ ρ := by linarith
  have := hx t ht
  rwa [show g t (x t) = B t (x t) from congrArg (B t) (ballRetraction_of_norm_le hle)] at this

end Linear

/-- With zero initial value, the Grönwall bound is linear in the forcing term. -/
theorem gronwallBound_zero (K ε x : ℝ) : gronwallBound 0 K ε x = ε * gronwallBound 0 K 1 x := by
  unfold gronwallBound
  split_ifs <;> ring



/-! ### Uniqueness of trajectories -/

section Unique

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two global solutions of a Lipschitz autonomous equation with the same initial value agree. -/
theorem traj_unique {f : E → E} {K : ℝ≥0} (hK : LipschitzWith K f) {α β : ℝ → E}
    (hα : ∀ t, HasDerivAt α (f (α t)) t) (hβ : ∀ t, HasDerivAt β (f (β t)) t)
    (h0 : α 0 = β 0) : α = β :=
  ODE_solution_unique_univ (v := fun _ => f) (s := fun _ => univ) (K := K) (t₀ := 0)
    (fun _ => hK.lipschitzOnWith) (fun t => ⟨hα t, trivial⟩) (fun t => ⟨hβ t, trivial⟩) h0

/-- Two solutions on `[0, 1]` of a Lipschitz autonomous equation with the same initial value
agree on `[0, 1]`. -/
theorem traj_eqOn_Icc {f : E → E} {K : ℝ≥0} (hK : LipschitzWith K f) {α β : ℝ → E}
    (hα : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt α (f (α t)) (Icc 0 1) t)
    (hβ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt β (f (β t)) (Icc 0 1) t) (h0 : α 0 = β 0) :
    EqOn α β (Icc 0 1) :=
  ODE_solution_unique (v := fun _ => f) (K := K) (a := 0) (b := 1) (fun _ => hK)
    (continuousOn_of_hasDerivWithinAt hα)
    (fun t ht => hasDerivWithinAt_Ici (hα t (Ico_subset_Icc_self ht)) ht)
    (continuousOn_of_hasDerivWithinAt hβ)
    (fun t ht => hasDerivWithinAt_Ici (hβ t (Ico_subset_Icc_self ht)) ht) h0

end Unique

end Superexponential.Ambrosio.ODE
