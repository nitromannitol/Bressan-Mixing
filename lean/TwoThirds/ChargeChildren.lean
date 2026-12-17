import TwoThirds.ChargeRate

/-! ## Weight of all children, including calls that advance by Q -/

noncomputable section
namespace TwoThirds

theorem ChargePotential.nonneg {k t : ℕ} {S : Input} (hS : IsInput k t S) :
    0 ≤ ChargePotential k t S := by
  have hh : 0 ≤ ChargeColumns k t S := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hx
    exact Finset.sum_nonneg fun j hj =>
      ChargeHole.nonneg ((hS.2.1 D hD).2.2.2 j (Finset.mem_range.mp hj)).2.1
  have hg : 0 ≤ ChargeGaps k t S := by
    obtain ⟨a, b, he⟩ := ChargePath.of_input hS
    rw [← he]
    clear hS he hh
    induction S generalizing a with
    | nil => exact ChargeCap.nonneg (Sec4_H_pos k) (le_max_left _ _)
    | cons D S ih =>
      rw [ChargePath]
      exact add_nonneg (ChargeCap.nonneg (Sec4_H_pos k) (le_max_left _ _)) (ih _)
  have := Sec4_H_pos k t
  have := Sec4_rho_pos k t
  unfold ChargePotential
  positivity

def ChargeFactor (k : ℕ) : ℝ := 1000001 * (Par.Lambda k : ℝ)^2

theorem ChargeFactor.nonneg (k : ℕ) : 0 ≤ ChargeFactor k := by
  unfold ChargeFactor
  positivity

theorem ChargeHoles.nonneg {k t : ℕ} {S : Input} (hS : IsInput k t S) : 0 ≤ ChargeHoles S := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hx
  exact Finset.sum_nonneg fun j hj =>
    ((hS.2.1 D hD).2.2.2 j (Finset.mem_range.mp hj)).2.1

theorem ChargeColumns.upper (k t : ℕ) (S : Input) :
    ChargeColumns k t S ≤ ChargeFactor k * ChargeHoles S := by
  rw [ChargeHoles, ← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro D _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => ChargeHole.upper _ _ _

theorem ChargeScale.entry {k t : ℕ} {U : ℝ} (h : Par.e k t ≤ U) :
    (Par.Lambda k : ℝ)^2 * Par.H k (t + Par.Q k) ≤ ChargeScale k * U := by
  have hm := Cost_m_pos k
  have hk := (Cost_one_le_m k).trans (Cost_m_le_K k)
  have hK := Cost_K_pos k
  have he := Sec4_e_pos k t
  have hH : Par.H k (t + Par.Q k) / Par.e k t ≤ 1 / Par.m k := by
    rw [Cost_H_div_e]
    apply (Cost_mK13_le k).trans
    exact one_div_le_one_div_of_le hm ((Cost_m_le_K k).trans
      (by simpa using pow_le_pow_right₀ hk (show 1 ≤ 12 by decide)))
  have hu := ((div_le_iff₀ he).mp hH).trans (mul_le_mul_of_nonneg_left h (by positivity))
  have hL := pow_le_pow_right₀ (Cost_one_le_Lambda k) (show 2 ≤ 3 by decide)
  exact (mul_le_mul hL hu (Sec4_H_pos k _).le (by positivity)).trans_eq (by
    unfold ChargeScale; ring)

theorem ChargePotential.entry {k t : ℕ} {T : Input} (hn : T.length = 1)
    (hw : Par.e k t ≤ activeWidth k (t + Par.Q k) T) :
    ChargePotential k (t + Par.Q k) T ≤ ChargeFactor k * ChargeHoles T +
      104 * ChargeScale k * activeWidth k (t + Par.Q k) T := by
  have gap : ChargeGaps k (t + Par.Q k) T = 0 := by
    obtain ⟨D, rfl⟩ := List.length_eq_one_iff.mp hn
    simp [ChargeGaps]
  have hl : 1 ≤ (Par.Lambda k : ℝ)^2 := one_le_pow₀ (Cost_one_le_Lambda k)
  have hr : Par.rho k (t + Par.Q k) ≤ Par.H k (t + Par.Q k) := by
    rw [Sec4_H_mrho]
    exact le_mul_of_one_le_left (Sec4_rho_pos _ _).le (Cost_one_le_m k)
  rw [ChargePotential, hn, gap, Nat.cast_one]
  linarith only [ChargeColumns.upper k (t + Par.Q k) T, ChargeScale.entry hw,
    mul_le_mul_of_nonneg_left hr (sq_nonneg (Par.Lambda k : ℝ)),
    mul_le_mul_of_nonneg_right hl (Sec4_H_pos k (t + Par.Q k)).le]

def ChargeChild (k : ℕ) : RStep → ℝ
  | .move _ => 0
  | .call u S => ChargePotential k u S

theorem ChargeChild.sum {k t : ℕ} {ss : List RStep}
    (h : ∀ u T, RStep.call u T ∈ ss → IsInput k u T ∧ Sec4_Aligned k u T ∧
      (u = t + 1 ∨ (u = t + Par.Q k ∧ T.length = 1 ∧ Par.e k t ≤ activeWidth k u T))) :
    (ss.map (ChargeChild k)).sum ≤
      ((ss.filterMap (ChargeNext t)).map (ChargePotential k (t+1))).sum +
      ChargeFactor k * (ss.map (ChargeFinish k t)).sum +
      104 * ChargeScale k * (ss.map (RStep.width k)).sum := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    have e := ih (fun u T hT => h u T (List.mem_cons_of_mem _ hT))
    have hQ : t + 1 ≠ t + Par.Q k := by unfold Par.Q Par.Lambda; omega
    cases s with
    | move μ => simpa [ChargeChild, ChargeNext, ChargeFinish, RStep.width] using e
    | call u T =>
      obtain ⟨hi, _, hu⟩ := h u T List.mem_cons_self
      simp only [ChargeNext] at e
      rcases hu with rfl | ⟨rfl, hn, hw⟩
      · simp only [List.map_cons, List.sum_cons, List.filterMap_cons, ChargeChild, ChargeNext,
          ChargeFinish, if_true, if_neg hQ, RStep.width]
        linarith only [e, mul_nonneg (ChargeScale.nonneg k) (Sec4_activeWidth_nonneg hi)]
      · simp only [List.map_cons, List.sum_cons, List.filterMap_cons, ChargeChild, ChargeNext,
          ChargeFinish, if_true, if_neg (Ne.symm hQ), RStep.width]
        linarith only [e, ChargePotential.entry hn hw]

theorem ChargeRetain.sum (k t : ℕ) (Gs : List Input) :
    (Gs.map (ChargeRetain k t)).sum =
      ((Gs.map (Sec4_nextGroup k t)).map (ChargePotential k (t+1))).sum +
      (Gs.map (ChargeGroup k t)).sum + ChargeFactor k * (Gs.map (ChargeBirth k t)).sum := by
  induction Gs with
  | nil => simp
  | cons G Gs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    unfold ChargeRetain ChargeFactor
    ring

def ChargeLevel (k : ℕ) : ℝ := 20000000104 * ChargeScale k

theorem ChargeLocal.estimate {k t : ℕ} {C : ℝ} {S : Input} {ss : List RStep}
    (hc : ChargeLocal C k t S ss) (hk : 1 ≤ k) (hS : IsInput k t S) :
    (ss.map (ChargeChild k)).sum + ChargeOwn k t S ≤
      ChargePotential k t S + ChargeLevel k * activeWidth k t S := by
  have e := ChargeChild.sum hc.child
  rw [hc.retained, hc.balance] at e
  have eg : ((ChargeGroups k t S).map (ChargeRetain k t)).sum ≤
      ChargeKept k t (Sec4_trimInput k t S) := ChargeKept.groups hk _ hc.groups
  rw [ChargeRetain.sum] at eg
  have et := ChargeKept.trim hS
  unfold ChargeUnit at et
  unfold ChargeOwn ChargeLevel
  linarith only [eg, et, e, mul_le_mul_of_nonneg_left hc.initial (ChargeFactor.nonneg k)]

end TwoThirds
