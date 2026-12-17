import TwoThirds.EdgeStep2Complement

/-! # The normal colors of the arms and the unaffected ordinary tiles -/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

structure Edge_CenterColors (k t : ℕ) (κ : ℝ) (X Z : Set TwoTorus) : Prop where
  left_arm : AgreeOn Z X (column (κ - Par.w k t) κ)
  right_arm : AgreeOn Z Xᶜ (column (κ + Par.w k t) (κ + 2 * Par.w k t))
  left_good : AgreeOn Z X {z | κ + Par.w k t / 2 - Par.rho k t / 4 < rep z.1 ∧
    rep z.1 < κ - Par.w k t ∧ Edge_okL k t κ z}
  right_good : AgreeOn Z Xᶜ {z | κ + 2 * Par.w k t < rep z.1 ∧
    rep z.1 < κ + Par.w k t / 2 + Par.rho k t / 4 ∧
    Edge_okR k t κ (k - 2) (up (Edge_okRs k t) z)}

theorem Edge_step2_colors {k t : ℕ} (hk : 3 ≤ k) {κ : ℝ} {X Y Z : Set TwoTorus}
    {f : TwoTorus → TwoTorus}
    (hX : X = stripes (Par.H k t) ∨ X = (stripes (Par.H k t))ᶜ)
    (hR : Edge_CoreRaw k t κ (κ + Par.rho k t) Y Z f)
    (ha : 0 ≤ κ + Par.w k t / 2 - Par.rho k t / 4)
    (hd : κ + Par.rho k t + Par.w k t / 2 + Par.rho k t / 4 ≤ 1)
    (hY : AgreeOn Y X (column (κ + Par.w k t / 2 - Par.rho k t / 4)
        (κ + Par.w k t / 2 + Par.rho k t / 4) \
      (Edge_preparedRegion k t κ ∪ Edge_preparedRegion k t (κ + Par.rho k t))))
    (hY' : AgreeOn Y Xᶜ (column (κ + Par.rho k t + Par.w k t / 2 - Par.rho k t / 4)
        (κ + Par.rho k t + Par.w k t / 2 + Par.rho k t / 4) \
      (Edge_preparedRegion k t κ ∪ Edge_preparedRegion k t (κ + Par.rho k t)))) :
    Edge_CenterColors k t κ X Z ∧ Edge_CenterColors k t (κ + Par.rho k t) X Z := by
  let w := Par.w k t
  let ρ := Par.rho k t
  let H := Par.H k t
  let κ' := κ + ρ
  let a := κ + w / 2 - ρ / 4
  let b := κ + w / 2 + ρ / 4
  let c := κ' + w / 2 - ρ / 4
  let d := κ' + w / 2 + ρ / 4
  let p := edgeP k t (k - 2)
  let P := Edge_preparedRegion k t κ ∪ Edge_preparedRegion k t κ'
  have hw : 0 < w := Edge_w_pos k t
  have hp : 0 < p := by dsimp [p]; rw [Edge_P_eq]; positivity
  have hρ : 64 * w ≤ ρ := by
    dsimp [w, ρ]
    rw [Edge_rho_eq]
    have hm : (1 : ℝ) ≤ Par.m k := by rw [Edge_m_eq]; exact one_le_pow₀ (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hm hw.le
    norm_num
    linarith
  have hpρ : 2 * p < ρ / 1000 := Edge_P_small k t
  have hap : w + 2 * p ≤ κ := by dsimp [a, w, ρ] at *; linarith
  have hap' : w + 2 * p ≤ κ' := by dsimp [κ']; linarith
  have hbp : κ + w < 1 := by dsimp [ρ, w] at *; linarith
  have hbp' : κ' + w < 1 := by dsimp [κ', ρ, w] at *; linarith
  have hpLeft {z : TwoTorus} (hz : z ∈ Edge_preparedRegion k t κ) :
      (κ - w - 2 * p < rep z.1 ∧ rep z.1 < κ - w) ∨ κ ≤ rep z.1 ∧ rep z.1 ≤ κ + w :=
    Edge_prep_x hk hap hbp hz
  have hpRight {z : TwoTorus} (hz : z ∈ Edge_preparedRegion k t κ') :
      (κ' - w - 2 * p < rep z.1 ∧ rep z.1 < κ' - w) ∨ κ' ≤ rep z.1 ∧ rep z.1 ≤ κ' + w :=
    Edge_prep_x hk hap' hbp' hz
  have mkCol {α β : ℝ} {z : TwoTorus} (hl : α ≤ rep z.1) (hr : rep z.1 ≤ β) :
      z ∈ column α β := ⟨rep z.1, ⟨hl, hr⟩, coe_rep _⟩
  have hanti : ∀ z, up (H / 2) z ∈ X ↔ z ∉ X := Edge_large_stripe_anti k t hX
  have hanti' z : up (H / 2) z ∈ Xᶜ ↔ z ∈ X := by
    rw [mem_compl_iff, hanti, not_not]
  have hfull z : up H z ∈ Xᶜ ↔ z ∈ Xᶜ := by
    rw [mem_compl_iff, mem_compl_iff, ← show H / 2 + H / 2 = H by ring, ← Edge_up_add, hanti, hanti]
    tauto
  have org {E : Set TwoTorus} {V : Set TwoTorus} {α β d : ℝ}
      (hd : d = H / 2 ∨ d = H)
      (h : AgreeOn Y V (column α β \ P)) (hp : E ⊆ column α β \ P) :
      AgreeOn {z | up d z ∈ Y} {z | up d z ∈ V} E := by
    have half (z : TwoTorus) : up (H / 2) z ∈ P ↔ z ∈ P :=
      or_congr (Edge_preparedRegion_periodic k t κ z) (Edge_preparedRegion_periodic k t κ' z)
    have move (z : TwoTorus) : up d z ∈ P ↔ z ∈ P := by
      rcases hd with rfl | rfl
      · exact half z
      · rw [← show H / 2 + H / 2 = H by ring, ← Edge_up_add, half, half]
    exact Edge_agree_mono (Edge_agree_up d (fun z => and_congr Iff.rfl (not_congr (move z))) h) hp
  have smallL {z} (hl : a < rep z.1) (hr : rep z.1 < κ - w) (hz : Edge_okL k t κ z) :
      z ∈ column a b \ P := by
    refine ⟨mkCol hl.le (by dsimp [b]; linarith), ?_⟩
    rintro (hp | hp)
    · exact Edge_prep_off_okL hk hap hbp hr hz hp
    · rcases hpRight hp with h | h <;> dsimp [κ'] at * <;> linarith [h.1]
  have smallR {z} (hl : κ + 2 * w < rep z.1) (hr : rep z.1 < b) :
      z ∈ column a b \ P := by
    refine ⟨mkCol (by dsimp [a]; linarith) hr.le, ?_⟩
    rintro (hp | hp)
    · rcases hpLeft hp with h | h <;> linarith [h.2]
    · rcases hpRight hp with h | h <;> dsimp [κ', b] at * <;> linarith [h.1]
  have smallL' {z} (hl : c < rep z.1) (hr : rep z.1 < κ' - w) (hz : Edge_okL k t κ' z) :
      z ∈ column c d \ P := by
    refine ⟨mkCol hl.le (by dsimp [d]; linarith), ?_⟩
    rintro (hp | hp)
    · rcases hpLeft hp with h | h <;> dsimp [c, κ'] at * <;> linarith [h.2]
    · exact Edge_prep_off_okL hk hap' hbp' hr hz hp
  have smallR' {z} (hl : κ' + 2 * w < rep z.1) (hr : rep z.1 < d) :
      z ∈ column c d \ P := by
    refine ⟨mkCol (by dsimp [c]; linarith) hr.le, ?_⟩
    rintro (hp | hp)
    · rcases hpLeft hp with h | h <;> dsimp [κ'] at * <;> linarith [h.2]
    · rcases hpRight hp with h | h <;> linarith [h.2]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · apply Edge_arm_column (by linarith : 0 ≤ κ - w) (by linarith)
    refine Edge_agree_trans hR.left_arm (Edge_agree_mono hY (fun z hz => ?_))
    change κ - w < rep z.1 ∧ rep z.1 < κ at hz
    refine ⟨mkCol (by linarith [hz.1]) (by linarith [hz.2]), ?_⟩
    rintro (hp | hp)
    · rcases hpLeft hp with h | h <;> linarith [hz.1, hz.2, h.1, h.2]
    · rcases hpRight hp with h | h <;> dsimp [κ'] at * <;> linarith [hz.2, h.1]
  · apply Edge_arm_column (by linarith : 0 ≤ κ + w) (by dsimp [w] at *; linarith)
    refine Edge_agree_trans hR.right_arm (Edge_agree_trans (org (Or.inl rfl) hY (fun z hz => ?_))
      (Edge_agree_of_eq_on fun z _ => hanti z))
    change κ + w < rep z.1 ∧ rep z.1 < κ + 2 * w at hz
    refine ⟨mkCol (by linarith [hz.1]) (by linarith [hz.2]), ?_⟩
    rintro (hp | hp)
    · rcases hpLeft hp with h | h <;> linarith [hz.1, h.2]
    · rcases hpRight hp with h | h <;> dsimp [κ'] at * <;> linarith [hz.2, h.1]
  · exact Edge_agree_trans (Edge_agree_mono hR.left_good fun z hz =>
      ⟨ha.trans_lt hz.1, hz.2⟩) (Edge_agree_mono hY fun z hz => smallL hz.1 hz.2.1 hz.2.2)
  · refine Edge_agree_trans (Edge_agree_mono hR.right_good fun z hz => ⟨hz.1, ?_, hz.2.2⟩)
      (Edge_agree_trans (org (Or.inl rfl) hY fun z hz => smallR hz.1 hz.2.1) (Edge_agree_of_eq_on fun z _ => hanti z))
    have hpos : 0 < edgeP k t 1 := by rw [Edge_P_eq]; positivity
    dsimp [b, κ'] at *
    linarith [hz.2.1]
  · apply Edge_arm_column (by dsimp [κ']; linarith : 0 ≤ κ' - w) (by dsimp [κ', ρ, w] at *; linarith)
    refine Edge_agree_trans hR.left_arm' (Edge_agree_trans (org (Or.inl rfl) hY' (fun z hz => ?_))
      (Edge_agree_of_eq_on fun z _ => hanti' z))
    change κ' - w < rep z.1 ∧ rep z.1 < κ' at hz
    refine ⟨mkCol (by linarith [hz.1]) (by linarith [hz.2]), ?_⟩
    rintro (hp | hp)
    · rcases hpLeft hp with h | h <;> dsimp [κ'] at * <;> linarith [hz.1, h.2]
    · rcases hpRight hp with h | h <;> linarith [hz.1, hz.2, h.1, h.2]
  · apply Edge_arm_column (by dsimp [κ']; linarith : 0 ≤ κ' + w) (by dsimp [κ', ρ, w] at *; linarith)
    refine Edge_agree_trans hR.right_arm' (Edge_agree_trans (org (Or.inr rfl) hY' (fun z hz => ?_))
      (Edge_agree_of_eq_on fun z _ => hfull z))
    change κ' + w < rep z.1 ∧ rep z.1 < κ' + 2 * w at hz
    refine ⟨mkCol (by linarith [hz.1]) (by linarith [hz.2]), ?_⟩
    rintro (hp | hp)
    · rcases hpLeft hp with h | h <;> dsimp [κ'] at * <;> linarith [hz.1, h.2]
    · rcases hpRight hp with h | h <;> linarith [hz.1, h.2]
  · refine Edge_agree_trans (Edge_agree_mono hR.left_good' fun z hz => ⟨?_, hz.2⟩)
      (Edge_agree_trans (org (Or.inl rfl) hY' fun z hz => smallL' hz.1 hz.2.1 hz.2.2)
        (Edge_agree_of_eq_on fun z _ => hanti' z))
    dsimp [c, κ'] at *
    linarith [hz.1]
  · exact Edge_agree_trans (Edge_agree_mono hR.right_good' fun z hz => ⟨hz.1, hz.2.2⟩)
      (Edge_agree_trans (org (Or.inr rfl) hY' fun z hz => smallR' hz.1 hz.2.1)
        (Edge_agree_of_eq_on fun z _ => hfull z))

end TwoThirds
