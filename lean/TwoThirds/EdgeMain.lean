import TwoThirds.EdgeAssemblySupport
import TwoThirds.EdgeOneCenter
import TwoThirds.Path

/-! # Lemma 3.1 and the aligned form used in Section 4 -/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

set_option maxHeartbeats 1500000 in
theorem lemma_3_1_strong (h21 : lemma_2_1_statement) : Sec4_lemma_3_1_strong := by
  obtain ⟨C1, hC1, first⟩ := step_1_spec h21 lemma_2_2_a lemma_2_2_b
  obtain ⟨C2, hC2, core⟩ := Edge_step2_complementarity h21
  obtain ⟨C3, hC3, correct⟩ := Edge_one_center lemma_2_3
  refine ⟨C1 + C2 + 2 * C3, by positivity, 3, fun k J t hk ht c₀ hc ha hd X hX => ?_⟩
  let w := Par.w k t
  let ρ := Par.rho k t
  let H := Par.H k t
  let κ := c₀ - w / 2
  let κ' := κ + ρ
  let a := κ + w / 2 - ρ / 4
  let b := κ + w / 2 + ρ / 4
  let c := κ' + w / 2 - ρ / 4
  let d := κ' + w / 2 + ρ / 4
  let p := edgeP k t (k - 2)
  have ec₀ : κ + w / 2 = c₀ := by dsimp [κ]; ring
  have ec₁ : κ' + w / 2 = c₀ + ρ := by dsimp [κ', κ]; ring
  have ea : a = c₀ - ρ / 4 := by dsimp [a]; rw [ec₀]
  have eb : b = c₀ + ρ / 4 := by dsimp [b]; rw [ec₀]
  have ec : c = c₀ + ρ - ρ / 4 := by dsimp [c]; rw [ec₁]
  have ed : d = c₀ + ρ + ρ / 4 := by dsimp [d]; rw [ec₁]
  have hw : 0 < w := Edge_w_pos k t
  have hρ : 64 * w ≤ ρ := by
    dsimp [w, ρ]
    rw [Edge_rho_eq]
    have hm : (1 : ℝ) ≤ Par.m k := by rw [Edge_m_eq]; exact one_le_pow₀ (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hm hw.le
    norm_num
    linarith
  have hp : 0 < p := by dsimp [p]; rw [Edge_P_eq]; positivity
  have hp₁ : 0 < edgeP k t 1 := by rw [Edge_P_eq]; positivity
  have hρp : 2 * p < ρ / 1000 := Edge_P_small k t
  have hρ0 : 0 < ρ := Sec4_rho_pos k t
  have ha' : 0 ≤ a := by rwa [ea]
  have hd' : d ≤ 1 := by rwa [ed]
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hbc : b < c := by dsimp [b, c, κ']; linarith
  have hcd : c ≤ d := by dsimp [c, d]; linarith
  have hb0 : 0 ≤ b := ha'.trans hab
  have hb : b ≤ 1 := hbc.le.trans (hcd.trans hd')
  have hc' : 0 ≤ c := hb0.trans hbc.le
  have hc_one : c ≤ 1 := hcd.trans hd'
  have haL : a ≤ κ - w - 2 * p := by dsimp [a]; linarith
  have hLb : κ + 2 * w + p ≤ b := by dsimp [b]; linarith
  have hcR : c ≤ κ' - w - 2 * p := by dsimp [c]; linarith
  have hRd : κ' + 2 * w + p ≤ d := by dsimp [d]; linarith
  have hκ₀ : 0 ≤ κ - w - 2 * p := ha'.trans haL
  have hκ₁ : κ' + w ≤ 1 := by linarith
  have gκ : Edge_onGrid (w / 2) κ := by
    obtain ⟨i, hi⟩ := hc
    exact ⟨i - 1, by dsimp [κ]; rw [hi]; push_cast; ring⟩
  obtain ⟨gf, gf'⟩ := Edge_center_fineGrid k t gκ
  obtain ⟨X0, hX0, hL, hR⟩ : ∃ X0 : Set TwoTorus,
      (X0 = stripes H ∨ X0 = (stripes H)ᶜ) ∧ AgreeOn X X0 (column a b) ∧ AgreeOn X X0ᶜ (column c d) := by
    rcases hX with h | h
    · exact ⟨stripes H, Or.inl rfl, by rw [ea, eb]; exact h.1, by rw [ec, ed]; exact h.2⟩
    · exact ⟨(stripes H)ᶜ, Or.inr rfl, by rw [ea, eb]; exact h.1,
        by rw [ec, ed, compl_compl]; exact h.2⟩
  obtain ⟨m1, hv1, hc1, hfix1, hp1, hp2, hOff⟩ := first k t hk κ X0 X hX0
    (by change w + 2 * p ≤ κ; linarith) hκ₁
    (Edge_agree_mono hL (Edge_grid_column_mono (by dsimp [a]; linarith) (by dsimp [b]; linarith)))
    (Edge_agree_mono hR (Edge_grid_column_mono (by dsimp [c]; linarith) (by dsimp [d]; linarith)))
  let Y := compose m1 '' X
  have hPrepared (V : Set TwoTorus) :
      AgreeOn Y X (V \ (Edge_preparedRegion k t κ ∪ Edge_preparedRegion k t κ')) := by
    apply Edge_agree_mono hOff
    intro z hz
    have h := (Edge_preparedRegion_compl k t κ κ' z).1 hz.2
    exact ⟨h.1, h.2⟩
  have hYL : AgreeOn Y X0 (column a b \ (Edge_preparedRegion k t κ ∪ Edge_preparedRegion k t κ')) :=
    Edge_agree_trans (hPrepared _) (Edge_agree_mono hL sdiff_subset)
  have hYR : AgreeOn Y X0ᶜ (column c d \ (Edge_preparedRegion k t κ ∪ Edge_preparedRegion k t κ')) :=
    Edge_agree_trans (hPrepared _) (Edge_agree_mono hR sdiff_subset)
  obtain ⟨fallback, hFallback⟩ := Edge_any_refine k J t ht.le
  obtain ⟨s2, ops, bits, hper, hbits, hv2, hin2, hc2, hw2, hrun2⟩ :=
    core k J t hk ht ⟨fallback, hFallback⟩ κ gκ ha' hd' X0 Y hX0 hp1 hp2 hYL hYR
  have colorWitness (R : Input → Set TwoTorus → List Move) (hR : IsRefine k J (t + Par.Q k) R) :
      Edge_BitsOn k t κ X0 (compose (run R s2 Y) '' Y) bits ∧
        Edge_BitsOn k t κ' X0 (compose (run R s2 Y) '' Y) bits := by
    have he := (hrun2 R hR).2.1.2
    have good (i j : ℕ) (hi : Edge_ordinaryPart k t κ i ∨ Edge_ordinaryPart k t κ' i) :=
      hbits i j (by unfold Edge_ordinaryPart at hi; tauto)
    refine ⟨?_, ?_⟩ <;> intro i j hpart <;>
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      apply Edge_agree_trans (Edge_agree_mono he (subset_univ _))
    · exact (good i j (Or.inl hpart)).1 h
    · exact (good i j (Or.inl hpart)).2 h
    · exact (good i j (Or.inr hpart)).1 h
    · exact (good i j (Or.inr hpart)).2 h
  have raw (R : Input → Set TwoTorus → List Move) (hR : IsRefine k J (t + Par.Q k) R) :
      Edge_CoreRaw k t κ κ' Y (compose (run R s2 Y) '' Y) (compose (run R s2 Y)) :=
    (hrun2 R hR).2.2.2.2.1
  have refcolors (R : Input → Set TwoTorus → List Move) (hR : IsRefine k J (t + Par.Q k) R) :=
    Edge_step2_colors hk hX0 (raw R hR) ha' hd' hYL hYR
  obtain ⟨bitsL, bitsR⟩ := colorWitness fallback hFallback
  obtain ⟨colorL, colorR⟩ := refcolors fallback hFallback
  have obsL := Edge_good_bits_witness colorL bitsL ha' hb
  have obsR := Edge_good_bits_witness colorR bitsR hc' hd'
  obtain ⟨s3, hv3, hin3, hc3, hw3, hrun3⟩ := correct k J t hk ht κ gf ha' hb X0 bits hX0 hper obsL
  obtain ⟨s4, hv4, hin4, hc4, hw4, hrun4⟩ := correct k J t hk ht κ' gf' hc' hd' X0 bits hX0 hper obsR
  let ss := m1.map Step.move ++ s2 ++ s3 ++ s4
  have hcall (S : Input) (h : Step.call S ∈ ss) : IsInput k (t + Par.Q k) S ∧ Edge_alignedCall k t S := by
    have hh : Step.call S ∈ s2 ∨ Step.call S ∈ s3 ∨ Step.call S ∈ s4 := by
      simp [ss] at h
      tauto
    exact hh.elim (hin2 S) (fun h => h.elim (hin3 S) (hin4 S))
  refine ⟨ss, ?_, fun S h => ?_, ?_, ?_, fun R hRef => ?_⟩
  · intro μ hμ
    have hh : μ ∈ m1 ∨ Step.move μ ∈ s2 ∨ Step.move μ ∈ s3 ∨ Step.move μ ∈ s4 := by
      simp [ss] at hμ
      tauto
    exact hh.elim (hv1 μ) fun h => h.elim (hv2 μ) fun h => h.elim (hv3 μ) (hv4 μ)
  · exact ⟨(hcall S h).1, (hcall S h).2.1, (hcall S h).2.2⟩
  · simp only [ss, List.map_append, List.sum_append, Edge_moves_cost]
    linarith
  · simp only [ss, List.map_append, List.sum_append, Edge_moves_width, hw2, hw3, hw4]
    ring
  obtain ⟨R', hR', hEq⟩ := Edge_extend_refine (aligned := Sec4_Aligned k (t + Par.Q k)) hFallback
    (fun S Y hAl hS hY => hRef S Y hS hAl hY)
  rw [← hEq ss (fun S hS => (hcall S hS).2.1) X]
  let m2 := run R' s2 Y
  let Z := compose m2 '' Y
  let m3 := run R' s3 Z
  let Z3 := compose m3 '' Z
  let m4 := run R' s4 Z3
  let Z4 := compose m4 '' Z3
  have hsrun : run R' ss X = m1 ++ m2 ++ m3 ++ m4 := by
    simp only [ss, List.append_assoc]
    rw [Edge_run_moves]
    change m1 ++ run R' (s2 ++ (s3 ++ s4)) Y = _
    rw [Edge_run_append]
    change m1 ++ (m2 ++ run R' (s3 ++ s4) Z) = _
    rw [Edge_run_append]
  obtain ⟨hV2, -, hF2, hF2', hraw, -⟩ := hrun2 R' hR'
  obtain ⟨hZL, hZR⟩ := refcolors R' hR'
  obtain ⟨hbitL, hbitR⟩ := colorWitness R' hR'
  obtain ⟨hV3, hF3, hGL, hGR, hfl3, hfr3⟩ := hrun3 R' hR' Z hZL.left_arm hZL.right_arm hF2 hbitL
  have hO3 := image_outside (compose_aeBij slideAeBij_holds _ hV3) hfl3 hfr3 Z
  have hZ3' : AgreeOn Z3 {z | up H z ∈ Z} (column c d) :=
    Edge_agree_lines ((finite_singleton ((1 : ℝ) : UnitAddCircle)).insert (b : UnitAddCircle)) hO3.2
      (fun z hz => Edge_column_right hb0 hbc.le hd' hz)
  have keep' {V : Set TwoTorus} {α β : ℝ} (hα : c ≤ α) (hβ : β ≤ d) (h : AgreeOn Z V (column α β))
      (hV : ∀ z, up H z ∈ V ↔ z ∈ V) :
      AgreeOn Z3 V (column α β) :=
    Edge_full_shift_col (Edge_agree_mono hZ3' (Edge_grid_column_mono hα hβ)) h hV
  have h3F' := keep' (α := κ') (β := κ' + w) (by linarith) (by linarith)
    hF2' (Edge_full_final ht)
  have h3L' := keep' (α := κ' - w) (β := κ') (by linarith) (by linarith)
    hZR.left_arm (Edge_full_coarse hX0)
  have h3R' := keep' (α := κ' + w) (β := κ' + 2 * w) (by linarith) (by linarith)
    hZR.right_arm (fun z => not_congr (Edge_full_coarse hX0 z))
  have h3bits := Edge_bits_full_shift hX0 hper hbitR hZ3' (fun _ _ hi => Edge_part_inside hi)
  obtain ⟨hV4, hF4, hGL', hGR', hfl4, hfr4⟩ := hrun4 R' hR' Z3 h3L' h3R' h3F' h3bits
  have hO4 := image_outside (compose_aeBij slideAeBij_holds _ hV4) hfl4 hfr4 Z3
  have keepL {V : Set TwoTorus} {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ c) (h : AgreeOn Z3 V (column α β)) :
      AgreeOn Z4 V (column α β) := Edge_finish_agree_left hα hβ hc_one hO4.1 h
  have hkeepF := keepL (α := κ - w) (β := κ + 2 * w) (by linarith)
    (by linarith) hF3
  have hkeepGL := keepL (α := a) (β := κ - w) ha' (by linarith) hGL
  have hkeepGR := keepL (α := κ + 2 * w) (β := b) (by linarith) hbc.le hGR
  have himg : compose (run R' ss X) '' X = Z4 := by rw [hsrun, Edge_image2, Edge_image2, Edge_image2]
  have hvAll : ∀ μ ∈ run R' ss X, μ.Valid := by
    intro μ hμ
    rw [hsrun] at hμ
    simp only [List.mem_append] at hμ
    rcases hμ with ((hm | hm) | hm) | hm
    exacts [hv1 μ hm, hV2 μ hm, hV3 μ hm, hV4 μ hm]
  have hfAll := compose_aeBij slideAeBij_holds _ hvAll
  have hfix_outer (z : TwoTorus) (hz : (0 < rep z.1 ∧ rep z.1 < a) ∨ d < rep z.1) :
      compose m1 z = z := by
    apply hfix1 z
    exact Edge_not_mem_column hκ₀ hκ₁
      (hz.elim (fun h => Or.inl ⟨h.1, h.2.trans_le haL⟩)
       (fun h => Or.inr (by linarith)))
  have hleft z (h0 : 0 < rep z.1) (hz : rep z.1 < a) : compose (run R' ss X) z = z := by
    rw [hsrun, compose_append, compose_append, compose_append, hfix_outer z (Or.inl ⟨h0, hz⟩),
      hraw.left z h0 (by change rep z.1 < κ - w - 2 * p + edgeP k t 1; linarith),
      hfl3 z h0 hz, hfl4 z h0 (hz.trans_le (hab.trans hbc.le))]
  have hright z (hz : d < rep z.1) : compose (run R' ss X) z = down (3 * H) z := by
    rw [hsrun, compose_append, compose_append, compose_append, hfix_outer z (Or.inr hz),
      hraw.right z (hRd.trans_lt hz),
      hfr3 (down H z) ((hbc.le.trans hcd).trans_lt hz), hfr4 (down H (down H z)) hz,
      Edge_down_down, Edge_down_down]
    congr 1
    ring
  have gap (z : TwoTorus) (hz : z ∈ {z | b < rep z.1 ∧ rep z.1 < c}) :
      compose (m2 ++ m3 ++ m4) z = down (3 * H / 2) z := by
    rw [compose_append, compose_append, hraw.middle z
      (hLb.trans_lt hz.1)
      (by change rep z.1 < κ' - w - 2 * p + edgeP k t 1; linarith [hz.2]),
      hfr3 (down (H / 2) z) hz.1,
      hfl4 (down H (down (H / 2) z)) (hb0.trans_lt hz.1) hz.2, Edge_down_down]
    congr 1
    ring
  have hgm : AgreeOn Z4 {z | up (3 * H / 2) z ∈ X} {z | b < rep z.1 ∧ rep z.1 < c} := by
    have hV : ∀ μ ∈ m2 ++ m3 ++ m4, μ.Valid := by
      intro μ h
      simp only [List.mem_append] at h
      rcases h with (h | h) | h
      exacts [hV2 μ h, hV3 μ h, hV4 μ h]
    have he : compose (m2 ++ m3 ++ m4) '' Y = Z4 := by rw [Edge_image2, Edge_image2]
    rw [← he]
    refine Edge_agree_trans (Edge_image_on_shift_region (compose_aeBij slideAeBij_holds _ hV)
      ((measurable_rep.comp measurable_fst) measurableSet_Ioo) (fun _ _ => Iff.rfl) gap) ?_
    apply Edge_agree_up (3 * H / 2) (fun z => Iff.rfl)
    apply Edge_agree_mono hOff
    intro z hz
    refine (Edge_preparedRegion_compl k t κ κ' z).1 ?_
    rintro (h | h)
    · rcases Edge_prep_x hk (by change w + 2 * p ≤ κ; linarith)
        (by change κ + w < 1; linarith) h with hs | hs <;> linarith [hs.2, hz.1]
    · rcases Edge_prep_x hk (by change w + 2 * p ≤ κ'; linarith)
        (by change κ' + w < 1; linarith) h with hs | hs <;> linarith [hs.1, hz.2]
  have hTarget := Edge_final_target hfAll hX0 ha' hd' hρ hL hR
    (himg.symm ▸ hkeepGL) (himg.symm ▸ hkeepGR) (himg.symm ▸ hGL') (himg.symm ▸ hGR')
      hleft (himg.symm ▸ hgm) hright
  change AgreeOn (compose (run R' ss X) '' X) (edgeTarget (κ + w / 2) (κ' + w / 2) w H X)
    (column (κ - w) (κ + 2 * w) ∪ column (κ' - w) (κ' + 2 * w))ᶜ at hTarget
  change AgreeOn Z4 (Par.F k J) (column (κ' - w) (κ' + 2 * w)) at hF4
  have eL : κ - w = c₀ - 3 * w / 2 := by dsimp [κ]; ring
  have eR : κ + 2 * w = c₀ + 3 * w / 2 := by dsimp [κ]; ring
  have eL' : κ' - w = c₀ + ρ - 3 * w / 2 := by dsimp [κ', κ]; ring
  have eR' : κ' + 2 * w = c₀ + ρ + 3 * w / 2 := by dsimp [κ', κ]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [himg]
    simpa only [eL, eR, eL', eR'] using Edge_agree_union hkeepF hF4
  · simpa only [ec₀, ec₁, eL, eR, eL', eR'] using hTarget
  · rw [← ea]
    exact hleft
  · rw [← ed]
    exact hright

theorem lemma_3_1 : lemma_3_1_statement :=
  Sec4_lemma_3_1_of_strong (lemma_3_1_strong lemma_2_1)

end TwoThirds
