import Superexponential.Ambrosio.SmoothFlowVariation

/-!
# Smoothness of the time-one map of the flow of a compactly supported smooth field

The bootstrap through the variational equation. For a smooth compactly supported field `f` on a
finite-dimensional real normed space, the augmented field
`F(y, A) = β(y, A) (f y, Df(y) ∘ A)` on `E × (E →L[ℝ] E)` is again smooth and compactly supported,
and its time-one map restricted to `(x, id)` is `(Φ₁ x, DΦ₁ x)` (on a ball, for a bump `β` equal
to one on a large ball). Induction on the order of differentiability.
-/

noncomputable section

open Set Metric Filter
open scoped NNReal Topology ContDiff

universe u

namespace Superexponential.Ambrosio.ODE

section Class

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The class `𝒦`: smooth compactly supported fields. -/
structure IsK (f : E → E) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

omit [FiniteDimensional ℝ E] in
theorem IsK.bounded {f : E → E} (hf : IsK f) : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M :=
  hf.compact.exists_bound_of_continuous hf.smooth.continuous

omit [FiniteDimensional ℝ E] in
theorem IsK.lipschitz {f : E → E} (hf : IsK f) : ∃ K : ℝ≥0, LipschitzWith K f :=
  ContDiff.lipschitzWith_of_hasCompactSupport hf.compact hf.smooth (by simp)

theorem IsK.exists_flow {f : E → E} (hf : IsK f) : ∃ Φ, IsGlobalFlow f Φ := by
  obtain ⟨M, hM⟩ := hf.bounded
  obtain ⟨K, hK⟩ := hf.lipschitz
  exact exists_isGlobalFlow hM hK

/-- A smooth compactly supported function equal to one on a ball of radius `R`. -/
theorem exists_bump (R : ℝ) :
    ∃ β : E → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ ∀ x, ‖x‖ ≤ R → β x = 1 := by
  let c : ContDiffBump (0 : E) := ⟨max R 1, max R 1 + 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    by linarith⟩
  refine ⟨c, c.contDiff, c.hasCompactSupport, fun x hx => ?_⟩
  apply c.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff]
  exact hx.trans (le_max_left _ _)

omit [FiniteDimensional ℝ E] in
/-- A smooth function times a smooth compactly supported function is in `𝒦`. -/
theorem IsK.smul_bump {w : E → E} (hw : ContDiff ℝ ∞ w) {β : E → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hβc : HasCompactSupport β) : IsK fun y => β y • w y :=
  ⟨hβ.smul hw, HasCompactSupport.intro hβc fun y hy => by
    simp [image_eq_zero_of_notMem_tsupport hy]⟩

omit [FiniteDimensional ℝ E] in
/-- The norm of the derivative of the time-`t` map is at most `e^{K t}`. -/
theorem IsGlobalFlow.norm_fderiv_le {f : E → E} {K : ℝ≥0} (hK : LipschitzWith K f)
    {Φ : ℝ → E → E} (hΦ : IsGlobalFlow f Φ) {t : ℝ} (ht : 0 ≤ t) {L : ContinuousLinearMap (RingHom.id ℝ) E E}
    {x : E} (hL : HasFDerivAt (Φ t) L x) : ‖L‖ ≤ Real.exp (K * t) := by
  have hlip : LipschitzWith (Real.exp (K * t)).toNNReal (Φ t) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
    exact hΦ.dist_le hK p q ht
  have := hL.le_of_lipschitz hlip
  rwa [Real.coe_toNNReal _ (Real.exp_pos _).le] at this

/-- The augmented field, and the fact that its time-one map computes the derivative of the
time-one map of `f` on the ball of radius `ρ`. -/
theorem exists_augmented {f : E → E} (hf : IsK f) {Φ : ℝ → E → E} (hΦ : IsGlobalFlow f Φ)
    (ρ : ℝ) :
    ∃ F : E × (E →L[ℝ] E) → E × (E →L[ℝ] E), IsK F ∧
      ∀ Ψ, IsGlobalFlow F Ψ → ∀ x, ‖x‖ ≤ ρ →
        Ψ 1 (x, ContinuousLinearMap.id ℝ E) = (Φ 1 x, fderiv ℝ (Φ 1) x) := by
  obtain ⟨M, hM⟩ := hf.bounded
  obtain ⟨K, hK⟩ := hf.lipschitz
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨β, hβ, hβc, hβ1⟩ := exists_bump (E := E × (E →L[ℝ] E)) (max (ρ + M) (Real.exp K))
  let G : E × (E →L[ℝ] E) → E × (E →L[ℝ] E) := fun q => (f q.1, (fderiv ℝ f q.1).comp q.2)
  have hG : ContDiff ℝ ∞ G :=
    (hf.smooth.comp contDiff_fst).prodMk
      (((hf.smooth.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_comp contDiff_snd)
  have hFK : IsK fun q => β q • G q := IsK.smul_bump hG hβ hβc
  refine ⟨_, hFK, fun Ψ hΨ x hx => ?_⟩
  obtain ⟨KF, hKF⟩ := hFK.lipschitz
  obtain ⟨J, hJ0, hJ, hJd⟩ := flow_hasFDerivAt (hf.smooth.of_le (by simp)) hf.compact hK hΦ x
  -- the curve `(Φ t x, J t)` solves the augmented equation on `[0, 1]`
  have hγ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun s => (Φ s x, J s))
      (β (Φ t x, J t) • G (Φ t x, J t)) (Icc 0 1) t := by
    intro t ht
    have hb : β (Φ t x, J t) = 1 := by
      apply hβ1
      have h1 : ‖Φ t x‖ ≤ ρ + M := by
        have := hΦ.norm_sub_le hM x t
        rw [abs_of_nonneg ht.1] at this
        calc ‖Φ t x‖ ≤ ‖Φ t x - x‖ + ‖x‖ := by linarith [norm_sub_norm_le (Φ t x) x]
          _ ≤ M * t + ρ := add_le_add this hx
          _ ≤ ρ + M := by nlinarith [ht.2]
      have h2 : ‖J t‖ ≤ Real.exp K := by
        have := hΦ.norm_fderiv_le hK ht.1 (hJd t ht)
        refine this.trans (Real.exp_le_exp.2 ?_)
        nlinarith [ht.2, K.2]
      rw [Prod.norm_def]
      exact max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _))
    rw [hb, one_smul]
    exact (hΦ.2 t x).hasDerivWithinAt.prodMk (hJ t ht)
  have hΨ' : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun s => Ψ s (x, ContinuousLinearMap.id ℝ E))
      ((fun q => β q • G q) (Ψ t (x, ContinuousLinearMap.id ℝ E))) (Icc 0 1) t :=
    fun t _ => (hΨ.2 t _).hasDerivWithinAt
  have h1 : Ψ 1 (x, ContinuousLinearMap.id ℝ E) = (Φ 1 x, J 1) :=
    traj_eqOn_Icc hKF hΨ' hγ (by simp [hΨ.1, hΦ.1, hJ0]) (⟨zero_le_one, le_rfl⟩ : (1:ℝ) ∈ Icc (0:ℝ) 1)
  rw [h1]
  exact Prod.ext rfl (((hJd 1 ⟨zero_le_one, le_rfl⟩).fderiv).symm)

end Class


/-! ### The induction -/

/-- The time-one map of the flow of every field of `𝒦` on every finite-dimensional space of
universe `u` is `C^n`. -/
def SmoothTimeOne (n : ℕ) : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : E → E),
    IsK f → ∀ Φ : ℝ → E → E, IsGlobalFlow f Φ → ContDiff ℝ n (Φ 1)

theorem smoothTimeOne_succ (n : ℕ) (ih : SmoothTimeOne.{u} n) : SmoothTimeOne.{u} (n + 1) := by
  intro E _ _ _ f hf Φ hΦ
  obtain ⟨K, hK⟩ := hf.lipschitz
  have hdiff : Differentiable ℝ (Φ 1) := fun x => by
    obtain ⟨J, -, -, hJd⟩ := flow_hasFDerivAt (hf.smooth.of_le (by simp)) hf.compact hK hΦ x
    exact (hJd 1 ⟨zero_le_one, le_rfl⟩).differentiableAt
  have hd : ContDiff ℝ n (fderiv ℝ (Φ 1)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨F, hF, hFlow⟩ := exists_augmented hf hΦ (‖x‖ + 1)
    obtain ⟨Ψ, hΨ⟩ := hF.exists_flow
    have h1 : ContDiff ℝ n (Ψ 1) := ih _ F hF Ψ hΨ
    have h2 : ContDiff ℝ n (fun y : E => (Ψ 1 (y, ContinuousLinearMap.id ℝ E)).2) :=
      contDiff_snd.comp (h1.comp (contDiff_id.prodMk contDiff_const))
    refine h2.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds x one_pos] with y hy
    have hy' : ‖y‖ ≤ ‖x‖ + 1 := by
      rw [mem_ball, dist_eq_norm] at hy
      linarith [norm_sub_norm_le y x]
    rw [hFlow Ψ hΨ y hy']
  have := contDiff_succ_iff_fderiv.2 ⟨hdiff, fun h => absurd h (by simp), hd⟩
  exact_mod_cast this

theorem smoothTimeOne (n : ℕ) : SmoothTimeOne.{u} n := by
  induction n with
  | zero =>
    intro E _ _ _ f hf Φ hΦ
    obtain ⟨K, hK⟩ := hf.lipschitz
    exact_mod_cast contDiff_zero.2 (hΦ.continuous_one hK)
  | succ n ih => exact smoothTimeOne_succ n ih

/-- The time-one map of the flow of a field of `𝒦` is smooth. -/
theorem IsK.contDiff_one {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} (hf : IsK f) {Φ : ℝ → E → E} (hΦ : IsGlobalFlow f Φ) :
    ContDiff ℝ ∞ (Φ 1) :=
  contDiff_infty.2 fun n => smoothTimeOne n E f hf Φ hΦ

/-! ### Time as a variable -/

section Time

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The flow of a field of `𝒦` is smooth in time and space together. -/
theorem IsK.contDiff_uncurry {f : E → E} (hf : IsK f) {Φ : ℝ → E → E} (hΦ : IsGlobalFlow f Φ) :
    ContDiff ℝ ∞ (Function.uncurry Φ) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨τ, x⟩
  set T : ℝ := |τ| + 1 with hT
  obtain ⟨β, hβ, hβc, hβ1⟩ := exists_bump (E := ℝ) T
  let χ : ℝ → ℝ := fun s => β s * s
  have hχ : ContDiff ℝ ∞ χ := hβ.mul contDiff_id
  have hχc : HasCompactSupport χ :=
    HasCompactSupport.intro hβc fun s hs => by simp [χ, image_eq_zero_of_notMem_tsupport hs]
  let g : ℝ × E → ℝ × E := fun q => (0, χ q.1 • f q.2)
  have hg : IsK g :=
    ⟨contDiff_const.prodMk ((hχ.comp contDiff_fst).smul (hf.smooth.comp contDiff_snd)),
      HasCompactSupport.intro (hχc.prod hf.compact) fun q hq => by
        simp only [mem_prod, not_and_or] at hq
        rcases hq with h | h
        · simp [g, image_eq_zero_of_notMem_tsupport h]
        · simp [g, image_eq_zero_of_notMem_tsupport h]⟩
  obtain ⟨Ψ, hΨ⟩ := hg.exists_flow
  obtain ⟨Kg, hKg⟩ := hg.lipschitz
  have hΨs : ContDiff ℝ ∞ (Ψ 1) := hg.contDiff_one hΨ
  have hcl : ∀ σ : ℝ, |σ| ≤ T → ∀ y : E, Ψ 1 (σ, y) = (σ, Φ σ y) := by
    intro σ hσ y
    have hχσ : χ σ = σ := by
      have : β σ = 1 := hβ1 σ (by simpa using hσ)
      simp [χ, this]
    have hcurve : (fun s => Ψ s (σ, y)) = fun s => (σ, Φ (s * σ) y) := by
      refine traj_unique hKg (fun s => hΨ.2 s _) (fun s => ?_) (by simp [hΨ.1, hΦ.1])
      have h1 : HasDerivAt (fun s : ℝ => Φ (s * σ) y) (σ • f (Φ (s * σ) y)) s :=
        HasDerivAt.scomp (g₁ := fun r => Φ r y) s (hΦ.2 (s * σ) y) (hasDerivAt_mul_const σ)
      have h2 := (hasDerivAt_const s σ).prodMk h1
      simpa [g, hχσ] using h2
    simpa using congrFun hcurve 1
  have hU : IsOpen {q : ℝ × E | |q.1| < T} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  refine (contDiff_snd.comp hΨs).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds (show |τ| < T by rw [hT]; linarith)] with q hq
  have := hcl q.1 hq.le q.2
  simp [Function.uncurry, this]

end Time


/-! ### Localization -/

section Localization

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The global flow of a smooth bounded Lipschitz field is smooth in time and space together:
locally it agrees with the flow of the field cut off by a bump. -/
theorem contDiff_uncurry_of_bounded {w : E → E} (hw : ContDiff ℝ ∞ w) {M : ℝ}
    (hM : ∀ x, ‖w x‖ ≤ M) {Φ : ℝ → E → E} (hΦ : IsGlobalFlow w Φ) :
    ContDiff ℝ ∞ (Function.uncurry Φ) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [contDiff_iff_contDiffAt]
  rintro ⟨τ, x₀⟩
  set T : ℝ := |τ| + 1 with hT
  set r : ℝ := ‖x₀‖ + 1 with hr
  obtain ⟨β, hβ, hβc, hβ1⟩ := exists_bump (E := E) (r + M * T)
  have hf : IsK fun y => β y • w y := IsK.smul_bump hw hβ hβc
  obtain ⟨Φ', hΦ'⟩ := hf.exists_flow
  obtain ⟨K', hK'⟩ := hf.lipschitz
  have hT0 : 0 < T := by rw [hT]; positivity
  have heq : ∀ t : ℝ, ∀ x : E, |t| < T → ‖x‖ < r → Φ t x = Φ' t x := by
    intro t x ht hx
    have hα : ∀ s ∈ Ioo (-T) T, HasDerivAt (fun s => Φ s x)
        ((fun y => β y • w y) (Φ s x)) s := by
      intro s hs
      have hs' : |s| < T := abs_lt.2 hs
      have hb : β (Φ s x) = 1 := by
        apply hβ1
        have := hΦ.norm_sub_le hM x s
        calc ‖Φ s x‖ ≤ ‖Φ s x - x‖ + ‖x‖ := by linarith [norm_sub_norm_le (Φ s x) x]
          _ ≤ M * |s| + r := add_le_add this hx.le
          _ ≤ r + M * T := by nlinarith [abs_nonneg s]
      simp only [hb, one_smul]
      exact hΦ.2 s x
    have := solution_eqOn_Ioo hK' hT0 hα (fun s _ => hΦ'.2 s x) (by rw [hΦ.1, hΦ'.1])
    exact this (abs_lt.1 ht)
  have hU : IsOpen {q : ℝ × E | |q.1| < T ∧ ‖q.2‖ < r} :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  refine (hf.contDiff_uncurry hΦ').contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds (show |τ| < T ∧ ‖x₀‖ < r from ⟨by rw [hT]; linarith, by rw [hr]; linarith⟩)]
    with q hq
  exact heq q.1 q.2 hq.1 hq.2

end Localization

end Superexponential.Ambrosio.ODE
