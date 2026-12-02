import Bressan.DoubleLog.Basic
import Bressan.PlaneODE
import Bressan.PlaneODEVariation
import Bressan.FlowDivergence

/-! # Theorem 1 from Proposition 3, Lemma 4 and the uniform bound on the cost

This file proves `doubleLogBound_of`: the three propositions `BandEstimate` (Proposition 3),
`MixingLemma` (Lemma 4) and `UniformCost` (Step 3 of the proof of Theorem 1) imply
`DoubleLogBound` (Theorem 1). It follows Steps 2 and 4 of the proof of Theorem 1 in the paper, with
`Λ = e^{2.1·10⁹ M}`, `M = max (cost X) 1` and `J = ⌈(20 errConst)⁶ Λ¹²⌉`; the paper takes
`J = ⌈(2·10¹⁶)⁶ Λ¹²⌉` for its own error terms.

It also shows that the time-one map of an `IncompressibleFlow` is an `AreaMap`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace Bressan.DoubleLog

/-! ## The time-one map is an area-preserving map of the torus -/

/-- A continuous `ℤ²`-periodic function is bounded. -/
theorem exists_bound_of_periodic {E : Type*} [NormedAddCommGroup E] {g : Plane → E}
    (hg : Continuous g) (hper : ∀ p k, g (p + lattice k) = g p) : ∃ B, ∀ p, ‖g p‖ ≤ B := by
  have hK : IsCompact (Metric.closedBall (0 : Plane) 2) := isCompact_closedBall _ _
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨B, fun p => ?_⟩
  let k : Fin 2 → ℤ := fun i => -⌊p i⌋
  have hk : ∀ i, (p + lattice k) i = Int.fract (p i) := fun i => by
    simp [k, lattice, ← Int.self_sub_floor, sub_eq_add_neg]
  rw [← hper p k]
  apply hB
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have h0 := hk 0
  have h1 := hk 1
  rw [Real.sqrt_le_left (by norm_num)]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, h0, h1]
  have a0 := Int.fract_nonneg (p 0)
  have a1 := Int.fract_lt_one (p 0)
  have b0 := Int.fract_nonneg (p 1)
  have b1 := Int.fract_lt_one (p 1)
  nlinarith

theorem trajectory_continuous (X : IncompressibleFlow) (t : ℝ) :
    Continuous (X.trajectory t) :=
  X.smoothTrajectory.continuous.comp (continuous_const.prodMk continuous_id)

theorem trajectory_injective (X : IncompressibleFlow) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Function.Injective (X.trajectory t) := by
  obtain ⟨K, hK⟩ :=
    (Separation.boundedLipschitz_of_periodic X.smoothVelocity X.periodic).lipschitz
  refine PlaneODE.flow_injective hK (fun p => by simp [X.initial]) (fun p s hs => ?_) ht
  exact (X.solves s hs p).hasDerivWithinAt

theorem trajectory_surjective (X : IncompressibleFlow) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Function.Surjective (X.trajectory t) := by
  set F := X.trajectory t
  have hF : Continuous F := trajectory_continuous X t
  obtain ⟨B, hB⟩ := exists_bound_of_periodic (g := fun p => F p - p)
    (hF.sub continuous_id) (fun p k => by simp [F, X.equivariant])
  have hproper : IsProperMap F := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨hF, ?_⟩
    rw [← Metric.cobounded_eq_cocompact]
    refine tendsto_norm_atTop_iff_cobounded.mp ?_
    refine tendsto_atTop_mono (fun p => ?_)
      ((tendsto_norm_cobounded_atTop (E := Plane)).atTop_add (tendsto_const_nhds (x := -B)))
    have := hB p
    have h2 : ‖p‖ ≤ ‖F p‖ + ‖F p - p‖ := by
      calc ‖p‖ = ‖F p - (F p - p)‖ := by simp
        _ ≤ ‖F p‖ + ‖F p - p‖ := norm_sub_le _ _
    linarith
  have hclosed : IsClosed (range F) := hproper.isClosedMap.isClosed_range
  have hdense : Dense (range F) := FlowDivergence.range_dense X ht
  intro q
  have : q ∈ closure (range F) := hdense q
  rwa [hclosed.closure_eq] at this

/-- The time-one map of an `IncompressibleFlow` as an `AreaMap`. -/
def timeOne (X : IncompressibleFlow) : AreaMap where
  toFun := X.trajectory 1
  continuous := trajectory_continuous X 1
  bijective := ⟨trajectory_injective X ⟨zero_le_one, le_rfl⟩,
    trajectory_surjective X ⟨zero_le_one, le_rfl⟩⟩
  equivariant := X.equivariant 1
  preserving := X.preservesArea 1 ⟨zero_le_one, le_rfl⟩

/-! ## The scales -/

theorem gridN_pos {Λ : ℝ} (hΛ : 1 < Λ) (j : ℕ) : (0 : ℝ) < gridN Λ j := by
  have : 0 < ⌈16000 * Λ⌉₊ := Nat.ceil_pos.mpr (by linarith)
  unfold gridN
  positivity

theorem gridN_ge {Λ : ℝ} (hΛ : 1 < Λ) (j : ℕ) : (1000 : ℝ) ≤ gridN Λ j := by
  have h1 : 1 ≤ ⌈16000 * Λ⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have : (1 : ℕ) ≤ ⌈16000 * Λ⌉₊ ^ j := Nat.one_le_pow _ _ (by omega)
  unfold gridN
  push_cast
  have : (1 : ℝ) ≤ (⌈16000 * Λ⌉₊ : ℝ) ^ j := by exact_mod_cast this
  linarith

theorem scaleρ_pos {Λ : ℝ} (hΛ : 1 < Λ) (j : ℕ) : 0 < scaleρ Λ j := by
  have := gridN_pos hΛ j
  unfold scaleρ
  positivity

theorem scaleρ_le {Λ : ℝ} (hΛ : 1 < Λ) (j : ℕ) : scaleρ Λ j ≤ 1 / 8 := by
  have := gridN_ge hΛ j
  unfold scaleρ
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem scaleδ_lt_scaleρ {Λ : ℝ} (hΛ : 1 < Λ) (j : ℕ) : scaleδ Λ j < scaleρ Λ j := by
  have := scaleρ_pos hΛ j
  unfold scaleδ
  exact div_lt_self this hΛ

theorem scaleρ_div_scaleδ {Λ : ℝ} (hΛ : 1 < Λ) (j : ℕ) : scaleρ Λ j / scaleδ Λ j = Λ := by
  have := scaleρ_pos hΛ j
  unfold scaleδ
  field_simp

theorem gridN_mono {Λ : ℝ} (hΛ : 1 < Λ) {i j : ℕ} (hij : i ≤ j) : (gridN Λ i : ℝ) ≤ gridN Λ j := by
  have h1 : 1 ≤ ⌈16000 * Λ⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  unfold gridN
  exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 hij)

theorem scaleδ_anti {Λ : ℝ} (hΛ : 1 < Λ) {i j : ℕ} (hij : i ≤ j) : scaleδ Λ j ≤ scaleδ Λ i := by
  have hi := gridN_pos hΛ i
  have hm := gridN_mono hΛ hij
  unfold scaleδ scaleρ
  gcongr

/-- `1/δ_J ≤ (16001 Λ)^{J+1} / 2`, from `⌈16000 Λ⌉ ≤ 16001 Λ`. -/
theorem inv_scaleδ_le {Λ : ℝ} (hΛ : 1 < Λ) (J : ℕ) :
    2 / scaleδ Λ J ≤ (16001 * Λ) ^ (J + 1) := by
  have hc : (⌈16000 * Λ⌉₊ : ℝ) ≤ 16001 * Λ := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 16000 * Λ by linarith)
    linarith
  have hc0 : (0 : ℝ) ≤ ⌈16000 * Λ⌉₊ := Nat.cast_nonneg _
  have hN := gridN_pos hΛ J
  have heq : 2 / scaleδ Λ J = 4000 * Λ * (⌈16000 * Λ⌉₊ : ℝ) ^ J := by
    unfold scaleδ scaleρ gridN
    push_cast
    field_simp
    ring
  rw [heq, pow_succ']
  have hp : (⌈16000 * Λ⌉₊ : ℝ) ^ J ≤ (16001 * Λ) ^ J := pow_le_pow_left₀ hc0 hc J
  have : (0 : ℝ) ≤ (⌈16000 * Λ⌉₊ : ℝ) ^ J := by positivity
  nlinarith

/-! ## Step 2: the double logarithmic bound -/

/-- Numerical facts about `log 2`. -/
theorem log_errConst_le : Real.log (20 * errConst) ≤ 138 * Real.log 2 := by
  have h : (138 : ℝ) * Real.log 2 = Real.log (2 ^ 138) := by rw [Real.log_pow]; norm_num
  rw [h]
  apply Real.log_le_log (by unfold errConst; norm_num)
  unfold errConst
  norm_num

/-- Step 2 of the proof of Theorem 1: `log log (1/ε) < 2.6·10¹⁰ M` with `M = max (cost X) 1`. -/
theorem loglog_lt (hmix : MixingLemma) (hband : BandEstimate) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < 1/16) (X : IncompressibleFlow) (hX : mixed (finalColor X) (1/4) ε) :
    Real.log (Real.log (1/ε)) < 2.6e10 * max (cost X) 1 := by
  set M := max (cost X) 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hcM : cost X ≤ M := le_max_left _ _
  set a : ℝ := 2.1e9 * M with ha
  set Λ := Real.exp a with hΛdef
  have hapos : 0 < a := by positivity
  have hΛ : 1 < Λ := Real.one_lt_exp_iff.mpr hapos
  have hΛpos : 0 < Λ := by positivity
  set C := errConst with hC
  have hCpos : 0 < C := by rw [hC]; unfold errConst; norm_num
  set J := ⌈(20 * C) ^ 6 * Λ ^ 12⌉₊ with hJdef
  have hJge : (20 * C) ^ 6 * Λ ^ 12 ≤ (J : ℝ) := Nat.le_ceil _
  have hbig : (2 : ℝ) ≤ (20 * C) ^ 6 * Λ ^ 12 := by
    have h1 : (1 : ℝ) ≤ Λ ^ 12 := one_le_pow₀ hΛ.le
    have h2 : (2 : ℝ) ≤ (20 * C) ^ 6 := by rw [hC]; unfold errConst; norm_num
    nlinarith
  have hJ1 : 1 ≤ J := by
    have : (1 : ℝ) ≤ J := by linarith
    exact_mod_cast this
  -- the scale `δ_J` is below `2ε`
  have key : scaleδ Λ J < 2 * ε := by
    by_contra h'
    have h := not_lt.mp h'
    obtain ⟨j, hj, Φ, hE⟩ := hband X M Λ J hcM (by linarith) hΛ hJ1
    have hmixE := hmix ε (scaleδ Λ j) (scaleρ Λ j) hε (h.trans (scaleδ_anti hΛ hj.le))
      (scaleδ_lt_scaleρ hΛ j) (scaleρ_le hΛ j) (timeOne X) Φ hX
    have hle := hmixE.trans hE
    have hJpos : (0 : ℝ) < J := by linarith
    have herr : C * Λ ^ 2 * M / (J : ℝ) ^ (1/6 : ℝ) ≤ M / 20 := by
      have h6 : 20 * C * Λ ^ 2 ≤ (J : ℝ) ^ (1/6 : ℝ) := by
        have : (20 * C * Λ ^ 2) = ((20 * C * Λ ^ 2) ^ (6 : ℕ)) ^ (((6 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
        rw [this, show (1/6 : ℝ) = ((6 : ℕ) : ℝ)⁻¹ by norm_num]
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        calc (20 * C * Λ ^ 2) ^ 6 = (20 * C) ^ 6 * Λ ^ 12 := by ring
          _ ≤ (J : ℝ) := hJge
      have hpos : 0 < (J : ℝ) ^ (1/6 : ℝ) := by positivity
      rw [div_le_div_iff₀ hpos (by norm_num)]
      have : 0 ≤ C * Λ ^ 2 * M := by positivity
      nlinarith
    have hrhs : 0 ≤ 3 + 8e6 * M + C * Λ ^ 2 * M / (J : ℝ) ^ (1/6 : ℝ) := by positivity
    rw [ENNReal.ofReal_le_ofReal_iff hrhs, scaleρ_div_scaleδ hΛ j] at hle
    have hlogΛ : Real.log Λ = a := Real.log_exp a
    rw [hlogΛ, ha] at hle
    linarith
  -- hence `1/ε < (16001 Λ)^{J+1}`
  have hδpos : 0 < scaleδ Λ J := div_pos (scaleρ_pos hΛ J) hΛpos
  have hinv : 1 / ε < (16001 * Λ) ^ (J + 1) := by
    have h1 : 1 / ε < 2 / scaleδ Λ J := by
      rw [div_lt_div_iff₀ hε hδpos]
      linarith
    exact h1.trans_le (inv_scaleδ_le hΛ J)
  have hL0 : 1 < 1 / ε := by rw [lt_div_iff₀ hε]; linarith
  have hlogpos : 0 < Real.log (1 / ε) := Real.log_pos hL0
  have hlog1 : Real.log (1 / ε) < (J + 1) * (Real.log 16001 + a) := by
    have := Real.log_lt_log (by positivity) hinv
    rw [Real.log_pow, Real.log_mul (by norm_num) hΛpos.ne', hΛdef, Real.log_exp] at this
    push_cast at this
    linarith
  have hl16 : Real.log 16001 ≤ 14 * Real.log 2 := by
    have h : (14 : ℝ) * Real.log 2 = Real.log (2 ^ 14) := by rw [Real.log_pow]; norm_num
    rw [h]; exact Real.log_le_log (by norm_num) (by norm_num)
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have hJ1' : (J : ℝ) + 1 ≤ 2 * ((20 * C) ^ 6 * Λ ^ 12) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (20 * C) ^ 6 * Λ ^ 12 by positivity)
    rw [← hJdef] at this
    linarith
  have hlogJ : Real.log ((J : ℝ) + 1) ≤ Real.log 2 + 6 * (138 * Real.log 2) + 12 * a := by
    have hpos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    calc Real.log ((J : ℝ) + 1) ≤ Real.log (2 * ((20 * C) ^ 6 * Λ ^ 12)) :=
          Real.log_le_log hpos hJ1'
      _ = Real.log 2 + 6 * Real.log (20 * C) + 12 * a := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity)
            (by positivity), Real.log_pow, Real.log_pow, hΛdef, Real.log_exp]
          push_cast; ring
      _ ≤ _ := by have := log_errConst_le; rw [← hC] at this; linarith
  have hloga : Real.log (Real.log 16001 + a) ≤ 32 * Real.log 2 + (M - 1) := by
    have hpos : 0 < Real.log 16001 + a := by
      have : 0 < Real.log 16001 := Real.log_pos (by norm_num)
      linarith
    calc Real.log (Real.log 16001 + a) ≤ Real.log (2 ^ 32 * M) := by
          apply Real.log_le_log hpos
          rw [ha]; nlinarith
      _ = 32 * Real.log 2 + Real.log M := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ 32 * Real.log 2 + (M - 1) := by
          have := Real.log_le_sub_one_of_pos (show 0 < M by linarith); linarith
  have hfinal : Real.log (Real.log (1 / ε)) <
      Real.log ((J : ℝ) + 1) + Real.log (Real.log 16001 + a) := by
    rw [← Real.log_mul (by positivity) (by
      have : 0 < Real.log 16001 := Real.log_pos (by norm_num)
      positivity)]
    exact Real.log_lt_log hlogpos hlog1
  rw [ha] at hlogJ
  nlinarith

/-! ## Theorem 1 -/

/-- Theorem 1 of the paper, from Proposition 3, Lemma 4 and Step 3 of its proof. -/
theorem doubleLogBound_of (hmix : MixingLemma) (hband : BandEstimate) (hcost : UniformCost) :
    DoubleLogBound := by
  intro ε hε hε' X hX
  have h := loglog_lt hmix hband hε hε' X hX
  have hcnn : 0 ≤ cost X := by
    have := hcost ε hε hε' X hX
    linarith
  have hloglog : 0 < Real.log (Real.log (1 / ε)) := by
    apply Real.log_pos
    have : (16 : ℝ) < 1 / ε := by rw [lt_div_iff₀ hε]; linarith
    calc (1 : ℝ) < Real.log 16 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
          have := Real.log_two_gt_d9; push_cast; linarith
      _ < Real.log (1 / ε) := Real.log_lt_log (by norm_num) this
  constructor
  · have hM : max (cost X) 1 ≤ cost X + 1 := max_le (by linarith) (by linarith)
    rw [div_sub_one (by norm_num), div_le_iff₀ (by norm_num)]
    nlinarith
  · rcases le_or_gt 1 (cost X) with hc | hc
    · rw [max_eq_left hc] at h
      nlinarith
    · rw [max_eq_right hc.le] at h
      have := hcost ε hε hε' X hX
      nlinarith

end Bressan.DoubleLog
