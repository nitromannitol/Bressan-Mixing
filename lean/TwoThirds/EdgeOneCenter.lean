import TwoThirds.EdgeMirrorColumns
import TwoThirds.EdgeArmProgram
import TwoThirds.EdgeStep2Colors

/-! # Correction and finishing at one center -/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

def Edge_ordinaryPart (k t : ℕ) (κ : ℝ) (i : ℕ) : Prop :=
  Edge_partL k t κ (i * (Par.e k t / 2)) ∨ Edge_partR k t κ (i * (Par.e k t / 2))

def Edge_BitsOn (k t : ℕ) (κ : ℝ) (X Z : Set TwoTorus) (bits : ℕ → ℕ → Prop) : Prop :=
  ∀ i j, Edge_ordinaryPart k t κ i →
    (bits i j → AgreeOn Z X (Edge_tile (Par.e k t) i j)) ∧
      (¬ bits i j → AgreeOn Z Xᶜ (Edge_tile (Par.e k t) i j))

def Edge_BitsWitness (k t : ℕ) (κ : ℝ) (bits : ℕ → ℕ → Prop) : Prop :=
  (∀ i j : ℕ, Edge_partL k t κ (i * (Par.e k t / 2)) → ¬ bits i j →
    ∃ z ∈ Edge_tile (Par.e k t) i j, ¬ Edge_okL k t κ z) ∧
  (∀ i j : ℕ, Edge_partR k t κ (i * (Par.e k t / 2)) → bits i j →
    ∃ z ∈ Edge_tile (Par.e k t) i j, ¬ Edge_okR k t κ (k - 2) (up (Edge_okRs k t) z))

theorem Edge_good_bits_witness {k t : ℕ} {κ : ℝ} {X Z : Set TwoTorus} {bits : ℕ → ℕ → Prop}
    (h : Edge_CenterColors k t κ X Z) (hbits : Edge_BitsOn k t κ X Z bits)
    (ha : 0 ≤ κ + Par.w k t / 2 - Par.rho k t / 4)
    (hb : κ + Par.w k t / 2 + Par.rho k t / 4 ≤ 1) :
    Edge_BitsWitness k t κ bits := by
  have he := Sec4_e_pos k t
  have hw := Edge_w_pos k t
  have hp : 0 < Par.rho k t := by rw [Edge_rho_eq, Edge_m_eq]; exact mul_pos (by positivity) hw
  constructor
  · intro i j hi hbad
    apply Edge_wrong_tile_observed he ((hbits i j (Or.inl hi)).2 hbad)
    apply Edge_agree_mono h.left_good
    rintro z ⟨hz, hgood⟩
    have h0 : 0 ≤ (i : ℝ) * (Par.e k t / 2) := mul_nonneg (Nat.cast_nonneg _) (half_pos he).le
    have h1 : (i : ℝ) * (Par.e k t / 2) + Par.e k t / 2 ≤ 1 := by
      have := hi.2
      linarith
    have hrep := Edge_rect_x h0 h1 hz
    exact ⟨hi.1.trans_lt hrep.1, hrep.2.trans_le hi.2, hgood⟩
  · intro i j hi hbad
    have hwrong : AgreeOn Z (Xᶜ)ᶜ (Edge_tile (Par.e k t) i j) := by
      simpa only [compl_compl] using (hbits i j (Or.inr hi)).1 hbad
    apply Edge_wrong_tile_observed he hwrong
    apply Edge_agree_mono h.right_good
    rintro z ⟨hz, hgood⟩
    have h0 : 0 ≤ (i : ℝ) * (Par.e k t / 2) := mul_nonneg (Nat.cast_nonneg _) (half_pos he).le
    have hrep := Edge_rect_x h0 (hi.2.trans hb) hz
    exact ⟨hi.1.trans_lt hrep.1, hrep.2.trans_le hi.2, hgood⟩

theorem Edge_okRs_grid (k t : ℕ) :
    Edge_onGrid (Par.e k t / 2) (Edge_okRs k t) := by
  have h1 : Par.e k t * ((2 ^ (145 + 5 * k) : ℕ) : ℝ) = edgeB k t 1 / 2 := by
    rw [Edge_e_eq, Edge_B_eq, Edge_m_eq]
    push_cast
    field_simp <;> ring
  have h2 : Par.e k t * ((2 ^ (143 + 6 * k) : ℕ) : ℝ) = Par.w k t / 2 := by
    rw [Edge_e_eq, Edge_m_eq]
    push_cast
    field_simp <;> ring
  have shift (n : ℕ) :
      Edge_onGrid (Par.e k t / 2) (Par.V k * (Par.e k t * (n : ℝ)) / 2) := by
    refine ⟨2 ^ (24 + 2 * k) * (n : ℤ), ?_⟩
    rw [Edge_V_eq, Edge_m_eq, show 24 + 2 * k = 24 + (k + k) by omega]
    push_cast
    rw [pow_add, pow_add]
    ring
  unfold Edge_okRs
  rw [← h1, ← h2]
  exact Edge_onGrid_add (shift _) (shift _)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 1200 in
/-- The local correction is chosen from the ordinary bits. It then works
for any agreeing input with those bits and the two arm colors. -/
theorem Edge_one_center (h23 : lemma_2_3_statement) :
    ∃ C > (0 : ℝ), ∀ k J t : ℕ, 3 ≤ k → t < J → ∀ κ : ℝ,
    Edge_onGrid (Par.e k t / 2) κ →
    let w := Par.w k t
    let ρ := Par.rho k t
    let H := Par.H k t
    let a := κ + w / 2 - ρ / 4
    let b := κ + w / 2 + ρ / 4
    0 ≤ a → b ≤ 1 →
    ∀ (X : Set TwoTorus) (bits : ℕ → ℕ → Prop),
    (X = stripes H ∨ X = (stripes H)ᶜ) →
    (∀ i j, bits i (j + 2 ^ (168 + 8 * k)) ↔ bits i j) →
    Edge_BitsWitness k t κ bits →
    ∃ ss : List Step,
      (∀ μ, Step.move μ ∈ ss → μ.Valid) ∧
      (∀ S, Step.call S ∈ ss → IsInput k (t + Par.Q k) S ∧ Edge_alignedCall k t S) ∧
      (ss.map Step.cost).sum ≤ C * w * (Par.Lambda k : ℝ) ^ 3 ∧
      (ss.map (Step.width k (t + Par.Q k))).sum = 2 * w ∧
      ∀ R, IsRefine k J (t + Par.Q k) R → ∀ Y : Set TwoTorus,
        AgreeOn Y X (Edge_leftArm κ w) → AgreeOn Y Xᶜ (Edge_rightArm κ w) →
        AgreeOn Y (Par.F k J) (Edge_core κ w) → Edge_BitsOn k t κ X Y bits →
        let Z := compose (run R ss Y) '' Y
        (∀ μ ∈ run R ss Y, μ.Valid) ∧
        AgreeOn Z (Par.F k J) (column (κ - w) (κ + 2 * w)) ∧
        AgreeOn Z X (column a (κ - w)) ∧ AgreeOn Z Xᶜ (column (κ + 2 * w) b) ∧
        (∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < a → compose (run R ss Y) z = z) ∧
        (∀ z : TwoTorus, b < rep z.1 → compose (run R ss Y) z = down H z) := by
  obtain ⟨Cp, hCp, prepare⟩ := Edge_arm_prep lemma_2_2_b
  obtain ⟨Cf, hCf, finish⟩ := Edge_arm_program h23
  obtain ⟨Cx, hCx, exchange⟩ := Edge_correction_exchanges lemma_2_2_a
  refine ⟨Cp + Cf + 3 * Cx * 64 * 3080, by positivity, fun k J t hk ht κ gκ => ?_⟩
  dsimp only
  intro ha hb X bits hX hperiod hbad
  classical
  let w := Par.w k t
  let H := Par.H k t
  let ρ := Par.rho k t
  let a := κ + w / 2 - ρ / 4
  let b := κ + w / 2 + ρ / 4
  let e := Par.e k t
  let s := e / 2
  let N := EdgeCover.N k t
  let M : ℕ := 2 ^ (168 + 8 * k)
  have hw : 0 < w := Edge_w_pos k t
  have he : 0 < e := Sec4_e_pos k t
  have hs : 0 < s := half_pos he
  have hρ : 64 * w ≤ ρ := by
    dsimp [ρ, w]
    rw [Edge_rho_eq]
    have hm : (1 : ℝ) ≤ Par.m k := by rw [Edge_m_eq]; exact one_le_pow₀ (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hm hw.le
    norm_num
    linarith
  change 0 ≤ κ + w / 2 - ρ / 4 at ha
  change κ + w / 2 + ρ / 4 ≤ 1 at hb
  have hκw : 0 ≤ κ - w := by linarith only [ha, hρ, hw]
  have hκ0 : 0 ≤ κ := by linarith only [hκw, hw]
  have hR0 : 0 ≤ κ + w := by linarith only [hκ0, hw]
  have hR1 : κ + 2 * w ≤ 1 := by linarith only [hb, hρ, hw]
  have hR3 : κ + 3 * w ≤ 1 := by linarith only [hb, hρ, hw]
  have hκ1 : κ ≤ 1 := by linarith only [hR1, hw]
  have hκw1 : κ + w ≤ 1 := by linarith only [hR1, hw]
  have hleftGap : a ≤ κ - w := by dsimp [a]; linarith only [hρ, hw]
  have hrightGap : κ + 3 * w ≤ b := by dsimp [b]; linarith only [hρ, hw]
  have hrightArmGap : κ + 2 * Par.w k t ≤ b := by
    change κ + 2 * w ≤ b
    linarith only [hrightGap, hw]
  have hN : (N : ℝ) * s = 1 := EdgeCover.N_tile k t
  have hM : 0 < M := by dsimp [M]; positivity
  have hMN : 2 * M ∣ N := by
    refine ⟨2 ^ (t + k), ?_⟩
    dsimp [M, N, EdgeCover.N]
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have hMH : (M : ℝ) * s = H / 2 := by
    dsimp [M, s, e, H]
    rw [Edge_fine_grid_H]
    ring
  have gw₂ : Edge_onGrid s (w / 2) := by
    change Edge_onGrid s (Par.w k t / 2)
    rw [← Edge_arm_width_eq k t]
    refine ⟨2 ^ (144 + 6 * k), ?_⟩
    push_cast
    ring
  have gw : Edge_onGrid s w := by
    convert Edge_onGrid_add gw₂ gw₂ using 1 <;> ring
  have gρ : Edge_onGrid s (ρ / 4) := by
    refine ⟨2 ^ 23 * 2 ^ k * ((2 ^ (144 + 6 * k) : ℕ) : ℤ), ?_⟩
    dsimp [ρ, s, e]
    rw [Edge_rho_eq, Edge_m_eq, ← Edge_arm_width_eq k t]
    push_cast
    ring
  have ga : Edge_onGrid s a := Edge_onGrid_sub (Edge_onGrid_add gκ gw₂) gρ
  have gb : Edge_onGrid s b := Edge_onGrid_add (Edge_onGrid_add gκ gw₂) gρ
  have gL := Edge_onGrid_sub gκ gw
  have gR := Edge_onGrid_add gκ gw
  have gR' : Edge_onGrid s (κ + 2 * w) := by
    convert Edge_onGrid_add gR gw using 1 <;> ring
  obtain ⟨c, hc⟩ := Edge_grid_natural hs (by dsimp [w, ρ] at *; linarith : 0 ≤ κ + w / 2)
    (Edge_onGrid_add gκ gw₂)
  let C := 2 * c - 1
  let left (i : ℕ) := Edge_partL k t κ ((i : ℝ) * s)
  let right (i : ℕ) := Edge_partR k t κ ((i : ℝ) * s)
  let bit (i j : ℕ) : Bool := decide (bits i j)
  have hbit i j : bit i (j + M) = bit i j := by
    simp only [bit, decide_eq_decide]
    exact hperiod i j
  obtain ⟨mirror, mirror'⟩ := Edge_mirror_parts he hc.symm hN ha hb
  have hdj : ∀ i, ¬ (left i ∧ right i) := by
    rintro i ⟨h₁, h₂⟩
    linarith [h₁.2, h₂.1]
  have hleft : ∀ i, left i → i ≤ C ∧ i < N ∧ C - i < N ∧ ¬ left (C - i) := by
    intro i hi
    obtain ⟨hc, hi', hm, hr⟩ := mirror i hi
    exact ⟨hc, hi', hm, fun hl => hdj (C - i) ⟨hl, hr⟩⟩
  obtain ⟨Q, hQ, hQA, hcover⟩ := EdgeCover.cover_correct hk hc.symm (Edge_okRs_grid k t) ha hb
  obtain ⟨b₁, b₂, b₃, hvx, hcx, hfx, hkeep, hcorrect⟩ := exchange e N M C he hN hM hMN left bit Q
    hleft hbit (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1, (hQ q hq).2.2.1⟩) (by
      intro i j hi hj hwrong
      obtain ⟨hci, hin, hmn, hmr⟩ := mirror i hi
      apply hcover i j hin hmn hci hj
      rcases hwrong with hw | hw
      · exact Or.inl (hbad.1 i j hi (by simpa [bit] using hw))
      · exact Or.inr (hbad.2 (C - i) j hmr (by simpa [bit] using hw)))
  have hConst : ∀ ms ∈ [b₁, b₂, b₃], Edge_arms_unchanged κ w ms := by
    intro ms hms Y
    have same {α β : ℝ} (hα : κ - w ≤ α) (hβ : β ≤ κ + 2 * w)
        (hab : α ≤ β) (gα : Edge_onGrid s α) (gβ : Edge_onGrid s β) :
        AgreeOn (compose ms '' Y) Y (column α β) := by
      apply Edge_agree_aligned_column he hN (hκw.trans hα) (hβ.trans hR1) hab gα gβ
      intro i j hil hir hi hj
      change α ≤ (i : ℝ) * s at hil
      change (i : ℝ) * s + s ≤ β at hir
      have hnoL : ¬ left i := fun h => by
        have hl : (i : ℝ) * s + s ≤ κ - w := h.2
        linarith only [hl, hil, hα, hs]
      have hnoM : ¬ left (C - i) := by
        intro hm
        obtain ⟨hle, -, -, hm'⟩ := mirror (C - i) hm
        have hC : (C : ℝ) * s = 2 * κ + w - s := by
          unfold C
          rw [Nat.cast_sub (show 1 ≤ 2 * c by
            by_contra! hh
            have : c = 0 := by omega
            simp [this] at hc
            dsimp [w, ρ] at *
            linarith)]
          push_cast
          linear_combination -2 * hc
        have hm : (i : ℝ) * s ≤ (C : ℝ) * s := by linarith only [hir, hβ, hC, hκw]
        have hCi : i ≤ C := by exact_mod_cast (le_of_mul_le_mul_right hm hs)
        rw [Nat.sub_sub_self hCi] at hm'
        have hr : κ + 2 * w ≤ (i : ℝ) * s := hm'.1
        linarith only [hr, hir, hβ, hs]
      exact hkeep ms hms Y i j hi hj hnoL hnoM
    exact ⟨same le_rfl (by linarith) (by linarith) gL gκ, same (by linarith) (by linarith) (by linarith) gκ gR,
      same (by linarith) le_rfl (by linarith) gR gR'⟩
  obtain ⟨prep, hvp, hcp, hfp, hprep⟩ := prepare k t hk κ X hX (by dsimp [w, ρ] at *; linarith)
    (by dsimp [w, ρ] at *; linarith)
  obtain ⟨sf, hvf, hinf, hcalls, hwf, hcf, hrf⟩ := finish k J t hk ht κ
    (by dsimp [w, ρ] at *; linarith) (by dsimp [w, ρ] at *; linarith)
    b₁ b₂ b₃ (fun μ h => (hvx μ h).2)
    (hConst _ (by simp)) (hConst _ (by simp)) (hConst _ (by simp))
  let ss := prep.map Step.move ++ sf
  refine ⟨ss, fun μ hm => ?_, fun S hm => ?_, ?_, ?_, fun R hR Y hYL hYR hYC hYB => ?_⟩
  · have hh : μ ∈ prep ∨ Step.move μ ∈ sf := by simpa [ss] using hm
    exact hh.elim (hvp μ) (hvf μ)
  · have hh : Step.call S ∈ sf := by simpa [ss] using hm
    exact ⟨hinf S hh, hcalls S hh gκ⟩
  · have hL0 : (1 : ℝ) ≤ Par.Lambda k := by
      exact_mod_cast (show 1 ≤ Par.Lambda k by unfold Par.Lambda; omega)
    have hsum : (Q.map fun q => Cx * (q.2.2 : ℝ) ^ 2 * ((2 : ℝ) ^ q.2.2 * s) ^ 2).sum ≤
        (Cx * (8 * (Par.Lambda k : ℝ)) ^ 2) * (Q.map (EdgeCover.area e)).sum := by
      have sum (l : List EdgeCover.Box) (hl : ∀ q ∈ l, q ∈ Q) :
          (l.map fun q => Cx * (q.2.2 : ℝ) ^ 2 * ((2 : ℝ) ^ q.2.2 * s) ^ 2).sum ≤
            (Cx * (8 * (Par.Lambda k : ℝ)) ^ 2) * (l.map (EdgeCover.area e)).sum := by
        induction l with
        | nil => simp
        | cons q l ih =>
          simp only [List.map_cons, List.sum_cons, mul_add]
          have hqf : (q.2.2 : ℝ) ≤ 8 * (Par.Lambda k : ℝ) := by
            exact_mod_cast (hQ q (hl q List.mem_cons_self)).2.2.2.1
          exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hqf _) hCx.le) (sq_nonneg _))
            (ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)))
      exact sum Q (fun _ h => h)
    have hcost := mul_le_mul_of_nonneg_left hQA (by positivity : 0 ≤ Cx * (8 * (Par.Lambda k : ℝ)) ^ 2)
    have hfund : Cf * (Par.Lambda k : ℝ) * w ≤ Cf * w * (Par.Lambda k : ℝ) ^ 3 := by
      have h := mul_le_mul_of_nonneg_left (le_self_pow₀ hL0 (by norm_num : 3 ≠ 0)) (mul_nonneg hCf.le hw.le)
      simpa only [mul_right_comm Cf] using h
    have hbudget :
        3 * ((Cx * (8 * (Par.Lambda k : ℝ)) ^ 2) * (3080 * w * (Par.Lambda k : ℝ))) =
          (3 * Cx * 64 * 3080) * w * (Par.Lambda k : ℝ) ^ 3 := by ring
    simp only [ss, List.map_append, List.sum_append, Edge_moves_cost]
    change totalCost prep + _ ≤ (Cp + Cf + 3 * Cx * 64 * 3080) * w * (Par.Lambda k : ℝ) ^ 3
    rw [show (Cp + Cf + 3 * Cx * 64 * 3080) * w * (Par.Lambda k : ℝ) ^ 3 =
      Cp * w * (Par.Lambda k : ℝ) ^ 3 + Cf * w * (Par.Lambda k : ℝ) ^ 3 +
        (3 * Cx * 64 * 3080) * w * (Par.Lambda k : ℝ) ^ 3 by ring]
    have hcorr := mul_le_mul_of_nonneg_left (hsum.trans hcost) (by norm_num : (0 : ℝ) ≤ 3)
    rw [hbudget] at hcorr
    linarith only [hcp, hcx, hcf, hfund, hcorr]
  · simp only [ss, List.map_append, List.sum_append, Edge_moves_width, zero_add, hwf]
  · let Yp := compose prep '' Y
    obtain ⟨hPL, hPR, hPY⟩ := hprep Y hYL hYR
    have keep_grid (i j : ℕ) (hi : Edge_ordinaryPart k t κ i) :
        AgreeOn Yp Y (Edge_tile e i j) := by
      refine Edge_agree_mono hPY fun z hz hIn => ?_
      have ix : 0 ≤ (i : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hs.le
      have hx : (i : ℝ) * s + s ≤ 1 := by
        rcases hi with h | h
        · have hl : (i : ℝ) * s + s ≤ κ - w := h.2
          exact hl.trans (by linarith only [hκ1, hw])
        · exact h.2.trans hb
      have hr := Edge_rect_x ix hx hz
      have offL := (Edge_column_iff_off_seam hκw hκ1 (ix.trans_lt hr.1)).1
      have offR := (Edge_column_iff_off_seam hR0 hR1 (ix.trans_lt hr.1)).1
      change (i : ℝ) * s < rep z.1 ∧ rep z.1 < (i : ℝ) * s + s at hr
      rcases hIn with hzL | hzR <;> rcases hi with hi | hi
      · have hl : (i : ℝ) * s + s ≤ κ - w := hi.2
        linarith only [hl, (offL hzL).1, hr.2]
      · have hr' : κ + 2 * w ≤ (i : ℝ) * s := hi.1
        linarith only [hr', (offL hzL).2, hr.1, hw]
      · have hl : (i : ℝ) * s + s ≤ κ - w := hi.2
        linarith only [hl, (offR hzR).1, hr.2, hw]
      · have hr' : κ + 2 * w ≤ (i : ℝ) * s := hi.1
        linarith only [hr', (offR hzR).2, hr.1]
    have hPC : AgreeOn Yp (Par.F k J) (Edge_core κ w) := by
      apply Edge_agree_trans _ hYC
      apply Edge_arm_column hκ0 hκw1
      apply Edge_agree_mono hPY
      intro z hz h
      rcases h with h | h
      · have hcol := (Edge_column_iff_off_seam hκw hκ1 (hκ0.trans_lt hz.1)).1 h
        linarith [hcol.2, hz.1]
      · have hcol := (Edge_column_iff_off_seam hR0 hR1 (hκ0.trans_lt hz.1)).1 h
        linarith [hcol.1, hz.2]
    obtain ⟨hV, hF, hFL, hFR, Z2, Z4, hImages, hImage⟩ := hrf R hR Yp hPL hPC hPR
    have hrun : run R ss Y = prep ++ run R sf Yp := by
      exact Edge_run_moves R sf prep Y
    have himg : compose (run R ss Y) '' Y = compose b₃ '' Z4 := by rw [hrun, Edge_image2, hImage]
    have good (i : ℕ) (hi : left i) :
        (∀ j, AgreeOn (compose b₃ '' Z4) X (Edge_tile e i j)) ∧
          (∀ j, AgreeOn (compose b₃ '' Z4) Xᶜ (Edge_tile e (C - i) j)) := by
      obtain ⟨_, _, _, hi'⟩ := mirror i hi
      have pair : Edge_pairAgreement e i (C - i) X Yp (Edge_pairBits C bit i) := by
        constructor <;> intro j
        · have ht := hYB i j (Or.inl hi)
          by_cases hb : bits i j
          · simpa [Edge_pairBits, bit, hb] using Edge_agree_trans (keep_grid i j (Or.inl hi)) (ht.1 hb)
          · simpa [Edge_pairBits, bit, hb] using Edge_agree_trans (keep_grid i j (Or.inl hi)) (ht.2 hb)
        · have ht := hYB (C - i) j (Or.inr hi')
          by_cases hb : bits (C - i) j
          · simpa [Edge_pairBits, bit, hb] using Edge_agree_trans (keep_grid _ j (Or.inr hi')) (ht.1 hb)
          · simpa [Edge_pairBits, bit, hb] using Edge_agree_trans (keep_grid _ j (Or.inr hi')) (ht.2 hb)
      have finishRel {A B : Set TwoTorus} {l r : ℝ} (hL : AgreeOn B A {z | 0 < rep z.1 ∧ rep z.1 < l})
          (hR : AgreeOn B {z | up (H / 2) z ∈ A} {z | r < rep z.1})
          (hl : κ - w ≤ l) (hr : r ≤ κ + 2 * w) :
          Edge_pairFinishRel e (H / 2) i (C - i) A B := by
        constructor
        · intro j
          exact Edge_agree_mono hL (fun z hz => by
            have ix : 0 ≤ (i : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hs.le
            have hx := Edge_rect_x ix (hi.2.trans (by linarith only [hκ1, hw])) hz
            exact ⟨ix.trans_lt hx.1, hx.2.trans_le (hi.2.trans hl)⟩)
        · intro j
          exact Edge_agree_mono hR (fun z hz => by
            have hx := Edge_rect_x (mul_nonneg (Nat.cast_nonneg _) hs.le) (hi'.2.trans hb) hz
            exact (hr.trans hi'.1).trans_lt hx.1)
      have beforeRel := finishRel hImages.1 hImages.2.1 le_rfl (by linarith)
      have afterRel := finishRel hImages.2.2.1 hImages.2.2.2 (by linarith) le_rfl
      exact hcorrect H X Yp Z2 Z4 hMH hX (Edge_large_stripe_anti k t hX) i hi pair beforeRel afterRel
    have fixp {z : TwoTorus} (hz : 0 < rep z.1 ∧ rep z.1 < a ∨ b < rep z.1) : compose prep z = z := by
      apply hfp z
      exact Edge_not_mem_column hκw hR3
        (hz.imp (fun h => ⟨h.1, h.2.trans_le hleftGap⟩) (fun h => hrightGap.trans_lt h))
    have fixx {z : TwoTorus} (hz : 0 < rep z.1 ∧ rep z.1 < a ∨ b < rep z.1)
        (ms : List Move) (hm : ms ∈ [b₁, b₂, b₃]) : compose ms z = z := by
      apply hfx ms hm z
      intro q hq
      obtain ⟨_, _, _, _, hl, hr⟩ := hQ q hq
      exact Edge_not_mem_column (mul_nonneg (Nat.cast_nonneg _) hs.le) (hr.trans hb)
        (hz.imp (fun h => ⟨h.1, h.2.trans_le hl⟩) (fun h => hr.trans_lt h))
    refine ⟨fun μ hm => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrun] at hm
      exact (List.mem_append.1 hm).elim (hvp μ) (hV μ)
    · rw [himg, ← hImage]; exact hF
    · rw [himg]
      apply Edge_agree_aligned_column he hN ha (by linarith only [hκ1, hw]) hleftGap ga gL
      intro i j hi hi' _ _
      exact (good i ⟨hi, hi'⟩).1 j
    · rw [himg]
      apply Edge_agree_aligned_column he hN (by linarith only [hκ0, hw]) hb
        hrightArmGap gR' gb
      intro i j hi hi' _ _
      have hir : right i := ⟨hi, hi'⟩
      obtain ⟨hci, _, _, hl⟩ := mirror' i hir
      have h := (good (C - i) hl).2 j
      rwa [Nat.sub_sub_self hci] at h
    · intro z h0 hz
      rw [hrun, compose_append, fixp (Or.inl ⟨h0, hz⟩)]
      exact hFL z h0 (hz.trans_le hleftGap) (fun ms hm => fixx (Or.inl ⟨h0, hz⟩) ms hm)
    · intro z hz
      rw [hrun, compose_append, fixp (Or.inr hz)]
      exact hFR z (hrightArmGap.trans_lt hz) (fun ms hm z' hz' =>
        fixx (Or.inr (by rwa [hz'])) ms hm)

end TwoThirds
