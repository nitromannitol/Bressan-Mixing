import TwoThirds.Edge23
import TwoThirds.EdgeStep1Cols

/-! # Lemma 3.1, Step 1 (tex 274-280), with the repair of tex 274.

Step 1 at the cores `[κ, κ + w]` and `[κ', κ' + w]`, `κ' = κ + ρ`: the reserved squares of the rounds
(`Edge_step1_squares`, tex 280) and the columns of width `4δ` at the right edges of the cores
(`Edge_step1_cols`, tex 274 as repaired). Afterwards the material of both cores is prepared, in the
form asked for by `step_2_spec`. At `c'` the heights are re-indexed by `H/2` (`Edge_sq_shift`), since
`core_step` at `c` first moves everything right of it down by `H/2`. -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-- Step 1 (tex 274-280). The set is `X0 ∈ {A_H, A_Hᶜ}` on the left part and the core at `c` and
`X0ᶜ` on those at `c'`. Afterwards the material of both cores is prepared, the core at `c'` at the
heights moved up by `H/2`. Every point outside `[κ − w − 2p_{m/4}, κ' + w]` is fixed. The set is
unchanged off the reserved squares and the two columns of width `4δ`. -/
theorem step_1_spec (h21 : lemma_2_1_statement) (h22a : lemma_2_2_a_statement)
    (h22b : lemma_2_2_b_statement) :
    ∃ C > (0 : ℝ), ∀ (k t : ℕ), 3 ≤ k → ∀ (κ : ℝ) (X0 Y : Set TwoTorus),
    (X0 = stripes (Par.H k t) ∨ X0 = (stripes (Par.H k t))ᶜ) →
    Par.w k t + 2 * edgeP k t (k - 2) ≤ κ → κ + Par.rho k t + Par.w k t ≤ 1 →
    AgreeOn Y X0 (column (κ - Par.w k t - 2 * edgeP k t (k - 2)) (κ + Par.w k t)) →
    AgreeOn Y X0ᶜ (column (κ + Par.rho k t - Par.w k t - 2 * edgeP k t (k - 2))
      (κ + Par.rho k t + Par.w k t)) →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧
      totalCost ms ≤ C * Par.w k t * (Par.Lambda k : ℝ) ^ 3 ∧
      (∀ z, z ∉ column (κ - Par.w k t - 2 * edgeP k t (k - 2)) (κ + Par.rho k t + Par.w k t) →
        compose ms z = z) ∧
      Edge_prep k t κ 0 (compose ms '' Y) ∧
      Edge_prep k t (κ + Par.rho k t) (Par.H k t / 2) (compose ms '' Y) ∧
      AgreeOn (compose ms '' Y) Y ({z | Edge_sqOff k t κ (κ + Par.rho k t) (k - 2) z} ∩
        (column (κ + Par.w k t - edgeB k t 1) (κ + Par.w k t) ∪
          column (κ + Par.rho k t + Par.w k t - edgeB k t 1) (κ + Par.rho k t + Par.w k t))ᶜ) := by
  obtain ⟨C1, hC1, hSq⟩ := Edge_step1_squares h21 h22a
  obtain ⟨C2, hC2, hCo⟩ := Edge_step1_cols h22a h22b
  refine ⟨C1 + C2, by linarith, fun k t hk κ X0 Y hX0 hκ0 hκ1 hYL hYR => ?_⟩
  have hW := Edge_w_pos k t
  have hp1 : 0 < edgeP k t 1 := by rw [Edge_P_eq]; positivity
  have hpm0 : 0 < edgeP k t (k - 2) := by rw [Edge_P_eq]; positivity
  have hsm := Edge_P_small k t
  have hbW : edgeB k t 1 ≤ Par.w k t := Edge_B_le k t 1 (by omega)
  have hb0 : 0 < edgeB k t 1 := by rw [Edge_B_eq]; have := Edge_m_pos k; positivity
  have hWρ : 4 * Par.w k t ≤ Par.rho k t := by
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have := mul_le_mul_of_nonneg_right h1 hW.le
    rw [Edge_rho_eq, Edge_m_eq]; nlinarith
  -- the squares of the round `i` at the core `x` lie in `(x - w - 2p + p₁, x - w - p + p₁)`
  have hsqx : ∀ x : ℝ, Par.w k t + 2 * edgeP k t (k - 2) ≤ x → x ≤ 1 → ∀ i < k - 2, ∀ q z,
      z ∈ Edge_sq k t x i q → x - Par.w k t - 2 * edgeP k t (i + 1) + edgeP k t 1 < rep z.1 ∧
        rep z.1 < x - Par.w k t - edgeP k t (i + 1) + edgeP k t 1 := by
    intro x hx0 hx1 i hi q z hz
    have hpi : edgeP k t (i + 1) ≤ edgeP k t (k - 2) := Edge_P_mono k t (by omega)
    have hp1i : edgeP k t 1 ≤ edgeP k t (i + 1) := Edge_P_mono k t (by omega)
    have := Edge_rect_x (by linarith) (by linarith) hz
    constructor <;> linarith [this.1, this.2]
  -- a column right of `κ` inside the core, or right of `κ' - w`, misses every reserved square
  have hout : ∀ (α β : ℝ) (z : TwoTorus),
      (κ ≤ α ∧ β ≤ κ + Par.w k t) ∨ (κ + Par.rho k t - Par.w k t ≤ α ∧ β ≤ 1) →
      z ∈ column α β → ∀ i < k - 2, ∀ q : ℕ,
        z ∉ Edge_sq k t κ i q ∧ z ∉ Edge_sq k t (κ + Par.rho k t) i q := by
    intro α β z hαβ hz i hi q
    have hpi : edgeP k t (i + 1) ≤ edgeP k t (k - 2) := Edge_P_mono k t (by omega)
    have hp1i : edgeP k t 1 ≤ edgeP k t (i + 1) := Edge_P_mono k t (by omega)
    have hα0 : 0 ≤ α := by rcases hαβ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
    have hβ1 : β ≤ 1 := by rcases hαβ with ⟨-, h2⟩ | ⟨-, h2⟩ <;> linarith
    have hr1 := (rep_mem z.1).2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have a := hsqx κ hκ0 (by linarith) i hi q z h
      have b := Edge_c1_colrep hz (coe_rep z.1) (by linarith [a.1]) (by linarith)
      rcases hαβ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [a.2, b.1]
    · have a := hsqx (κ + Par.rho k t) (by linarith) (by linarith) i hi q z h
      have b := Edge_c1_colrep hz (coe_rep z.1) (by linarith [a.1]) (by linarith)
      rcases hαβ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · linarith [a.1, b.2]
      · linarith [a.2, b.1]
  -- (1) the reserved squares
  obtain ⟨ms1, hv1, hc1, hfix1, hprep1, hag1⟩ := hSq k t hk κ X0 Y hX0 hκ0 (by linarith)
    (Edge_agree_mono hYL (Edge_column_mono le_rfl (by linarith)))
    (Edge_agree_mono hYR (Edge_column_mono le_rfl (by linarith)))
  -- (2) the columns of width `4δ`, at `x0 = κ + w - 4δ`
  have hoff : ∀ α β (z : TwoTorus),
      (κ ≤ α ∧ β ≤ κ + Par.w k t) ∨ (κ + Par.rho k t - Par.w k t ≤ α ∧ β ≤ 1) →
      z ∈ column α β → z ∈ {z | Edge_sqOff k t κ (κ + Par.rho k t) (k - 2) z} :=
    fun α β z hαβ hz i hi q _ => hout α β z hαβ hz i hi q
  obtain ⟨ms2, hv2, hc2, hfix2, c1, c2, c3⟩ := hCo k t hk (κ + Par.w k t - edgeB k t 1) X0
    (compose ms1 '' Y) hX0 (by linarith) (by linarith)
    (Edge_agree_trans (Edge_agree_mono hag1 fun z hz =>
        hoff _ _ z (Or.inl ⟨by linarith, by linarith⟩) hz)
      (Edge_agree_mono hYL (Edge_column_mono (by linarith) (by linarith))))
    (Edge_agree_trans (Edge_agree_mono hag1 fun z hz =>
        hoff _ _ z (Or.inr ⟨by linarith, by linarith⟩) hz)
      (Edge_agree_mono hYR (Edge_column_mono (by linarith) (by linarith))))
  have e1 : κ + Par.w k t - edgeB k t 1 + Par.rho k t = κ + Par.rho k t + Par.w k t - edgeB k t 1 := by
    ring
  have e2 : κ + Par.w k t - edgeB k t 1 + Par.rho k t + edgeB k t 1 = κ + Par.rho k t + Par.w k t := by
    ring
  have e3 : κ + Par.w k t - edgeB k t 1 + edgeB k t 1 = κ + Par.w k t := by ring
  rw [e3] at c1
  rw [e2, e1] at c2
  rw [e2, e1, e3] at c3
  have himg : compose (ms1 ++ ms2) '' Y = compose ms2 '' (compose ms1 '' Y) := by
    rw [show compose (ms1 ++ ms2) = compose ms2 ∘ compose ms1 from funext (compose_append ms1 ms2),
      Set.image_comp]
  -- the reserved squares miss the two columns
  have hsq2 : ∀ i < k - 2, ∀ q : ℕ, ∀ x, x = κ ∨ x = κ + Par.rho k t → ∀ z ∈ Edge_sq k t x i q,
      z ∈ (column (κ + Par.w k t - edgeB k t 1) (κ + Par.w k t) ∪
        column (κ + Par.rho k t + Par.w k t - edgeB k t 1) (κ + Par.rho k t + Par.w k t))ᶜ := by
    intro i hi q x hx z hz h
    rcases h with h | h
    · have := hout _ _ z (Or.inl ⟨by linarith, le_rfl⟩) h i hi q
      rcases hx with rfl | rfl
      · exact this.1 hz
      · exact this.2 hz
    · have := hout _ _ z (Or.inr ⟨by linarith, hκ1⟩) h i hi q
      rcases hx with rfl | rfl
      · exact this.1 hz
      · exact this.2 hz
  have hL1 : (1 : ℝ) ≤ (Par.Lambda k : ℝ) := by
    simp only [Par.Lambda]; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨ms1 ++ ms2, fun μ h => (List.mem_append.1 h).elim (fun h => (hv1 μ h).2) (hv2 μ), ?_,
    fun z hz => ?_, ⟨fun i hi q hq => ?_, ?_⟩, ⟨fun i hi q hq => ?_, ?_⟩, ?_⟩
  · rw [totalCost_append]
    have hsplit : (C1 + C2) * Par.w k t * (Par.Lambda k : ℝ) ^ 3 =
        C1 * Par.w k t * (Par.Lambda k : ℝ) ^ 3 + C2 * Par.w k t * (Par.Lambda k : ℝ) ^ 3 := by ring
    rw [hsplit]
    linarith
  · rw [compose_append, hfix1 z fun h => hz (Edge_column_mono le_rfl (by linarith) h)]
    exact hfix2 z fun h => hz (Edge_column_mono (by linarith) (by linarith) h)
  · rw [add_zero, himg]
    exact Edge_agree_trans (Edge_agree_mono c3 fun z hz => hsq2 i hi q κ (Or.inl rfl) z hz)
      (hprep1 i hi q hq).1
  · rw [himg]; exact c1
  · rw [himg]
    refine Edge_sq_shift k t i hi _ _ (fun q hq => ?_) q hq
    exact Edge_agree_trans
      (Edge_agree_mono c3 fun z hz => hsq2 i hi q (κ + Par.rho k t) (Or.inr rfl) z hz)
      (hprep1 i hi q hq).2
  · rw [himg]; exact c2
  · rw [himg]
    exact Edge_agree_trans (Edge_agree_mono c3 fun z hz => hz.2)
      (Edge_agree_mono hag1 fun z hz => hz.1)

end TwoThirds
