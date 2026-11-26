import Bressan.Statement

/-! # Ordinary differential equations on `[0,1]`

Solutions on `[0,1]` of a field that is continuous in time, bounded and Lipschitz in space: their
existence (Picard–Lindelöf), the exponential bound on their separation (Grönwall) and their
uniqueness backward in time. Also bounds on a smooth time-dependent field of the plane and its
space derivative from bounds on a compact set. -/
noncomputable section
open Set Metric Filter
open scoped NNReal Topology ContDiff
namespace Bressan.PlaneODE
open Bressan.Separation

section General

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

/-- Two solutions on `[0,1]` of a field that is `K`-Lipschitz in space separate at most like
`e^{K t}` (Grönwall). -/
theorem dist_le_of_solutions {g : ℝ → E → E} {K : ℝ≥0}
    (hK : ∀ t ∈ Icc (0:ℝ) 1, LipschitzWith K (g t)) {α β : ℝ → E}
    (hα : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt α (g t (α t)) (Icc 0 1) t)
    (hβ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt β (g t (β t)) (Icc 0 1) t) :
    ∀ t ∈ Icc (0:ℝ) 1, dist (α t) (β t) ≤ dist (α 0) (β 0) * Real.exp (K * t) := by
  intro t ht
  have := dist_le_of_trajectories_ODE_of_mem (v := g) (s := fun _ => univ) (K := K)
    (fun t ht => (hK t (Ico_subset_Icc_self ht)).lipschitzOnWith)
    (continuousOn_of_hasDerivWithinAt hα)
    (fun t ht => hasDerivWithinAt_Ici (hα t (Ico_subset_Icc_self ht)) ht) (fun _ _ => trivial)
    (continuousOn_of_hasDerivWithinAt hβ)
    (fun t ht => hasDerivWithinAt_Ici (hβ t (Ico_subset_Icc_self ht)) ht) (fun _ _ => trivial)
    le_rfl t ht
  simpa using this

/-- Two solutions on `[0,1]` of a Lipschitz field that agree at some time agree at time `0`. -/
theorem eq_of_eq_at {g : ℝ → E → E} {K : ℝ≥0}
    (hK : ∀ t ∈ Icc (0:ℝ) 1, LipschitzWith K (g t)) {α β : ℝ → E}
    (hα : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt α (g t (α t)) (Icc 0 1) t)
    (hβ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt β (g t (β t)) (Icc 0 1) t) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (h : α t = β t) : α 0 = β 0 := by
  have sub : ∀ s ∈ Ioc 0 t, s ∈ Ioc (0:ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have := ODE_solution_unique_of_mem_Icc_left (v := g) (s := fun _ => univ) (K := K) (a := 0)
    (b := t) (fun s hs => (hK s (Ioc_subset_Icc_self (sub s hs))).lipschitzOnWith)
    ((continuousOn_of_hasDerivWithinAt hα).mono (Icc_subset_Icc_right ht.2))
    (fun s hs => hasDerivWithinAt_Iic (hα s (Ioc_subset_Icc_self (sub s hs))) (sub s hs))
    (fun _ _ => trivial)
    ((continuousOn_of_hasDerivWithinAt hβ).mono (Icc_subset_Icc_right ht.2))
    (fun s hs => hasDerivWithinAt_Iic (hβ s (Ioc_subset_Icc_self (sub s hs))) (sub s hs))
    (fun _ _ => trivial) h
  exact this ⟨le_rfl, ht.1⟩

end General

/-! ### Smooth time-dependent fields on the plane -/

/-- A slice of a smooth time-dependent field is smooth. -/
theorem contDiff_slice {f : ℝ → Plane → Plane} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (t : ℝ) : ContDiff ℝ ∞ (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

/-- A smooth time-dependent field is continuous in time. -/
theorem continuous_time {f : ℝ → Plane → Plane} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (p : Plane) : Continuous fun t => f t p :=
  hf.continuous.comp (continuous_id.prodMk continuous_const)

/-- The space derivative of a smooth time-dependent field is jointly continuous. -/
theorem continuous_fderiv_slice {f : ℝ → Plane → Plane}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    Continuous fun z : ℝ × Plane => fderiv ℝ (f z.1) z.2 := by
  have h : ContDiff ℝ ∞ (Function.uncurry fun (z : ℝ × Plane) (y : Plane) => f z.1 y) :=
    hf.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact (h.fderiv (n := 0) contDiff_snd (by simp)).continuous

/-- The box `[-R,R]²` is compact. -/
theorem isCompact_box (R : ℝ) : IsCompact (box R) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : box R = {p : Plane | |p 0| ≤ R} ∩ {p | |p 1| ≤ R} := rfl
    rw [this]
    exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0:Plane)) (r := 2 * R)).subset fun p hp => ?_
    have hR : 0 ≤ R := (abs_nonneg _).trans hp.1
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.norm_eq_abs, Real.norm_eq_abs]
    calc √(|p 0| ^ 2 + |p 1| ^ 2) ≤ √((2 * R) ^ 2) := Real.sqrt_le_sqrt (by
          nlinarith [hp.1, hp.2, abs_nonneg (p 0), abs_nonneg (p 1)])
      _ = 2 * R := Real.sqrt_sq (by linarith)

/-- A smooth time-dependent field whose values and space derivatives, at each point, either
vanish or are repeated at a point of a compact set, is bounded and Lipschitz in space for
`0 ≤ t ≤ 1`. -/
theorem bounded_lipschitz_of_compact {f : ℝ → Plane → Plane}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) {S : Set Plane} (hS : IsCompact S)
    (hcov : ∀ t p, (f t p = 0 ∧ fderiv ℝ (f t) p = 0) ∨
      ∃ q ∈ S, f t p = f t q ∧ fderiv ℝ (f t) p = fderiv ℝ (f t) q) :
    (∃ M : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖f t p‖ ≤ M) ∧
      ∃ K : ℝ≥0, ∀ t ∈ Icc (0:ℝ) 1, LipschitzWith K (f t) := by
  have hc : IsCompact (Icc (0:ℝ) 1 ×ˢ S) := isCompact_Icc.prod hS
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (continuous_fderiv_slice hf).continuousOn
  refine ⟨⟨max M 0, fun t ht p => ?_⟩, ⟨C.toNNReal, fun t ht => ?_⟩⟩
  · rcases hcov t p with h | ⟨q, hq, h, -⟩
    · simp [h.1]
    · rw [h]
      exact (hM (t, q) ⟨ht, hq⟩).trans (le_max_left _ _)
  · refine lipschitzWith_of_nnnorm_fderiv_le ((contDiff_slice hf t).differentiable (by simp))
      fun p => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    rcases hcov t p with h | ⟨q, hq, -, h⟩
    · simp [h.2]
    · rw [h]
      exact (hC (t, q) ⟨ht, hq⟩).trans (le_max_left _ _)

end Bressan.PlaneODE
