import TwoThirds.ChargeTree

/-! ## Strong induction on the number of remaining levels -/

noncomputable section
namespace TwoThirds
open Superexponential (TwoTorus)

def ChargeStep (C : ℝ) (k J : ℕ) : Prop :=
  ∀ t : ℕ, t < J → ∀ (S : Input) (X : Set TwoTorus),
    IsInput k t S → Sec4_Aligned k t S → Agrees k J t S X →
    ∀ R : ℕ → Input → Set TwoTorus → List Move,
      (∀ u, t < u → u ≤ J + Par.Q k → Sec4_IsRefineAl k J u (R u)) →
      (∀ T Y, IsInput k (t + Par.Q k) T → Sec4_Aligned k (t + Par.Q k) T →
        ∀ μ ∈ R (t + Par.Q k) T Y, μ.Valid) →
      ∃ ss : List RStep, ChargeLocal C k t S ss ∧
        (∀ μ ∈ runR R ss X, μ.Valid) ∧ PropA k J t S X (runR R ss X) ∧ PropB k t S (runR R ss X)

variable {C : ℝ} {k J t : ℕ}

theorem ChargeStep.trees (h : ChargeStep C k J) (hC : 0 < C) (hk : 5 ≤ k)
    (ht : t ≤ J + Par.Q k) :
    ∀ (S : Input) (X : Set TwoTorus), IsInput k t S → Sec4_Aligned k t S →
      ∃ b, ChargeCertified C k J t S X b := by
  classical
  generalize hn : J - t = n
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    intro S X hi ha
    refine ChargeCertified.total hi ?_ X
    intro Y hy
    by_cases hlt : t < J
    · have avail : ∀ (u : ℕ) (T : Input) (Z : Set TwoTorus), ∃ b,
          t < u → u ≤ J + Par.Q k → IsInput k u T → Sec4_Aligned k u T →
            ChargeCertified C k J u T Z b := by
        intro u T Z
        by_cases he : t < u ∧ u ≤ J + Par.Q k ∧ IsInput k u T ∧ Sec4_Aligned k u T
        · obtain ⟨hu, hv, hT, hA⟩ := he
          obtain ⟨b,hb⟩ := ih (J-u) (by omega) hv rfl T Z hT hA
          exact ⟨b, fun _ _ _ _ => hb⟩
        · exact ⟨[], fun hu hv hT hA => (he ⟨hu,hv,hT,hA⟩).elim⟩
      choose R hR using avail
      have higher : ChargeHigher C k J t R := hR
      obtain ⟨ss, hc, hv, hp, hb⟩ := h t hlt S Y hi ha hy (ChargeMoves R) higher.refine
        (fun T Z hi ha => (higher _ T Z (by rw [Sec4_Q_eq]; omega) (by omega) hi ha).valid)
      exact ⟨_, hc.certified hC (by omega) hlt hi higher hv hp hb⟩
    · exact ChargeCertified.leaf hC hk (le_of_not_gt hlt) ht hi hy

theorem ChargePotential.root (hk : 5 ≤ k) :
    ChargePotential k 0 (S0 k) ≤ 104 * Par.m k ^ 2 := by
  have hm := Cost_one_le_m k
  have hΛ := Cost_Lambda_le_m k hk
  have hH : Par.H k 0 ≤ 1 := by
    simpa [Par.H] using one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 1) hm
  have hr : Par.rho k 0 ≤ 1 := by
    exact (div_le_self (Sec4_H_pos k 0).le hm).trans hH
  have he := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hΛ 2) hr
    (Sec4_rho_pos k 0).le (sq_nonneg _)
  simp [ChargePotential, ChargeColumns, ChargeGaps, S0, ChargeHole.zero]
  linarith only [he, hH, one_le_pow₀ hm (n := 2)]

def ChargeConstant (C : ℝ) : ℝ := 40 * 2 ^ 24 + C * 20000000208

theorem ChargeBudget.root (hC : 0 < C) (hk : 5 ≤ k) (J : ℕ) :
    ChargeBudget C k J 0 (S0 k) ≤
      ChargeConstant C * (Par.m k ^ 2 + J * (Par.Lambda k : ℝ) ^ 3 / Par.m k) := by
  rw [ChargeBudget, ChargeSlope, Sec4_S0_width, mul_one, Cost_leaves,
    Nat.sub_zero, mul_div_assoc, ← ChargeScale]
  have he := mul_le_mul_of_nonneg_left (ChargePotential.root hk) hC.le
  have hJ := mul_nonneg (Nat.cast_nonneg J : (0 : ℝ) ≤ J) (ChargeScale.nonneg k)
  unfold ChargeConstant ChargeLevel
  linarith only [he, hJ, mul_nonneg hC.le hJ, mul_nonneg hC.le (sq_nonneg (Par.m k))]

theorem ChargeConstruction.tree (h : ChargeConstruction) :
    ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ k J : ℕ, k₀ ≤ k → ∀ X : Set TwoTorus, Agrees k J 0 (S0 k) X →
      ∃ b : List Sec4_Tree, let T := Sec4_Tree.node 0 (S0 k) b
        T.WidthBalance k J ∧ Sec4_selectedWidth k (J ≤ ·) T.nodes = 1 ∧
        (∀ u, Sec4_selectedWidth k (· = u) T.nodes ≤ 1) ∧
        (∀ μ ∈ T.moves, μ.Valid) ∧ PropA k J 0 (S0 k) X T.moves ∧ PropB k 0 (S0 k) T.moves ∧
        totalCost T.moves ≤ C * (Par.m k ^ 2 + J * (Par.Lambda k : ℝ) ^ 3 / Par.m k) := by
  obtain ⟨C,hC,k₀,h⟩ := h
  refine ⟨ChargeConstant C, by unfold ChargeConstant; positivity, max k₀ 5, ?_⟩
  intro k J hk X hx
  obtain ⟨hk₀,hk⟩ := max_le_iff.mp hk
  have step : ChargeStep C k J := fun t => h k J t hk₀
  obtain ⟨b, hb⟩ := step.trees hC hk (Nat.zero_le _) (S0 k) X (Sec4_S0_input k) (Sec4_S0_aligned k)
  have hw : Sec4_childWidth k [.node 0 (S0 k) b] = 1 := by
    simp [Sec4_childWidth, Sec4_S0_width]
  exact ⟨b, hb.balance, (Sec4_Tree.leafWidth k J _ hb.balance).trans hw,
    fun u => (Sec4_Tree.levelWidth_le k J u _ hb.balance).trans_eq hw, hb.valid,
    (hb.effect hx).1, (hb.effect hx).2, hb.cost.trans (ChargeBudget.root hC hk J)⟩

theorem section_4_of_construction (h : ChargeConstruction) : section_4_statement := by
  obtain ⟨C,hC,k₀,ht⟩ := h.tree
  refine ⟨C,hC,k₀,?_⟩
  intro k J hk _ X hx
  obtain ⟨b,_,_,_,hv,ha,_,hc⟩ := ht k J hk X hx
  exact ⟨(Sec4_Tree.node 0 (S0 k) b).moves, hv, ha, hc⟩

end TwoThirds
