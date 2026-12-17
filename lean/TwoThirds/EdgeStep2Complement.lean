import TwoThirds.EdgeStep2Area
import TwoThirds.EdgeStep3Tiles
import TwoThirds.EdgeOrdinaryBits
import TwoThirds.EdgeStep2Regions
import TwoThirds.SlideAeBijProof
import TwoThirds.Lemma22
import TwoThirds.Refine

/-! # Complementarity of the ordinary material in the actual core program -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

/-- The reserve complement in Step 1 includes the complements of the two
supply columns. -/
theorem Edge_preparedRegion_compl (k t : ℕ) (κ κ' : ℝ) (z : TwoTorus) :
    z ∉ Edge_preparedRegion k t κ ∪ Edge_preparedRegion k t κ' ↔
      Edge_sqOff k t κ κ' (k - 2) z ∧
      z ∉ column (κ + Par.w k t - edgeB k t 1) (κ + Par.w k t) ∪
          column (κ' + Par.w k t - edgeB k t 1) (κ' + Par.w k t) := by
  simp only [Edge_preparedRegion, Edge_openBand, mem_union, mem_iUnion₂, Finset.mem_range]
  constructor
  · intro hz
    refine ⟨?_, fun h => hz (h.elim (fun ha => Or.inl (Or.inl ha)) (fun hb => Or.inr (Or.inl hb)))⟩
    intro i hi q hq
    exact ⟨fun h => hz (Or.inl (Or.inr ⟨i, hi, q, hq, h⟩)),
      fun h => hz (Or.inr (Or.inr ⟨i, hi, q, hq, h⟩))⟩
  · rintro ⟨hsq, hcol⟩ (h | h)
    · rcases h with ha | ⟨i, hi, q, hq, h⟩
      · exact hcol (Or.inl ha)
      · exact (hsq i hi q hq).1 h
    · rcases h with hb | ⟨i, hi, q, hq, h⟩
      · exact hcol (Or.inr hb)
      · exact (hsq i hi q hq).2 h

/-- The large stripes and their complement both reverse after the half period. -/
theorem Edge_large_stripe_anti (k t : ℕ) {X0 : Set TwoTorus}
    (hx : X0 = stripes (Par.H k t) ∨ X0 = (stripes (Par.H k t))ᶜ) (z : TwoTorus) :
    up (Par.H k t / 2) z ∈ X0 ↔ z ∉ X0 := by
  have hN : Par.H k t * ((2 ^ (t + k) : ℕ) : ℝ) = 1 := by
    simp only [Par.H, Par.m, one_div, inv_pow, pow_add]
    push_cast
    field_simp <;> ring
  rcases hx with rfl | rfl
  · exact up_mem_stripes hN z
  · simp [mem_compl_iff, up_mem_stripes hN z]

/-- The center and all of its width-`w` offsets lie on the finer tile grid. -/
theorem Edge_center_fineGrid (k t : ℕ) {κ : ℝ}
    (hκ : Edge_onGrid (Par.w k t / 2) κ) :
    Edge_onGrid (Par.e k t / 2) κ ∧
      Edge_onGrid (Par.e k t / 2) (κ + Par.rho k t) := by
  obtain ⟨i, hi⟩ := hκ
  let n : ℕ := 2 ^ (144 + 6 * k)
  have hw : Par.e k t * (n : ℝ) = Par.w k t := Edge_arm_width_eq k t
  have base : Edge_onGrid (Par.e k t / 2) κ := by
    refine ⟨i * n, ?_⟩
    rw [hi, ← hw]
    push_cast
    ring
  have rho : Edge_onGrid (Par.e k t / 2) (Par.rho k t) := by
    refine ⟨2 * 2 ^ 24 * 2 ^ k * n, ?_⟩
    rw [Edge_rho_eq, Edge_m_eq, ← hw]
    push_cast
    ring
  exact ⟨base, Edge_onGrid_add base rho⟩

structure Edge_CoreRaw (k t : ℕ) (κ κ' : ℝ) (Y Z : Set TwoTorus) (f : TwoTorus → TwoTorus) : Prop where
  left : ∀ z : TwoTorus, 0 < rep z.1 →
    rep z.1 < κ - Par.w k t - 2 * edgeP k t (k - 2) + edgeP k t 1 → f z = z
  right : ∀ z : TwoTorus, κ' + 2 * Par.w k t + edgeP k t (k - 2) < rep z.1 →
    f z = down (Par.H k t) z
  middle : ∀ z : TwoTorus, κ + 2 * Par.w k t + edgeP k t (k - 2) < rep z.1 →
    rep z.1 < κ' - Par.w k t - 2 * edgeP k t (k - 2) + edgeP k t 1 → f z = down (Par.H k t / 2) z
  left_arm : AgreeOn Z Y (Edge_armInterior (κ - Par.w k t) κ)
  right_arm : AgreeOn Z {z | up (Par.H k t / 2) z ∈ Y} (Edge_armInterior (κ + Par.w k t) (κ + 2 * Par.w k t))
  left_arm' : AgreeOn Z {z | up (Par.H k t / 2) z ∈ Y} (Edge_armInterior (κ' - Par.w k t) κ')
  right_arm' : AgreeOn Z {z | up (Par.H k t) z ∈ Y} (Edge_armInterior (κ' + Par.w k t) (κ' + 2 * Par.w k t))
  left_good : AgreeOn Z Y {z | 0 < rep z.1 ∧ rep z.1 < κ - Par.w k t ∧ Edge_okL k t κ z}
  right_good : AgreeOn Z {z | up (Par.H k t / 2) z ∈ Y}
    {z | κ + 2 * Par.w k t < rep z.1 ∧
      rep z.1 < κ' - Par.w k t - 2 * edgeP k t (k - 2) + edgeP k t 1 ∧
      Edge_okR k t κ (k - 2) (up (Edge_okRs k t) z)}
  left_good' : AgreeOn Z {z | up (Par.H k t / 2) z ∈ Y}
    {z | κ + 2 * Par.w k t + edgeP k t (k - 2) < rep z.1 ∧ rep z.1 < κ' - Par.w k t ∧ Edge_okL k t κ' z}
  right_good' : AgreeOn Z {z | up (Par.H k t) z ∈ Y}
    {z | κ' + 2 * Par.w k t < rep z.1 ∧ Edge_okR k t κ' (k - 2) (up (Edge_okRs k t) z)}

/-- At the end of the actual two-core program, equal-color pairs outside
the finished cores have measure zero in the two ordinary columns. -/
theorem Edge_step2_complementarity (h21 : lemma_2_1_statement) :
    ∃ C > (0 : ℝ), ∀ k J t : ℕ, 3 ≤ k → t < J →
    (∃ R : Input → Set TwoTorus → List Move, IsRefine k J (t + Par.Q k) R) → ∀ κ : ℝ,
    Edge_onGrid (Par.w k t / 2) κ →
    let w := Par.w k t
    let ρ := Par.rho k t
    let κ' := κ + ρ
    let a := κ + w / 2 - ρ / 4
    let b := κ + w / 2 + ρ / 4
    let c := κ' + w / 2 - ρ / 4
    let d := κ' + w / 2 + ρ / 4
    0 ≤ a → d ≤ 1 →
    ∀ X0 Y : Set TwoTorus, (X0 = stripes (Par.H k t) ∨ X0 = (stripes (Par.H k t))ᶜ) →
    Edge_prep k t κ 0 Y → Edge_prep k t κ' (Par.H k t / 2) Y →
    AgreeOn Y X0 (column a b \ (Edge_preparedRegion k t κ ∪ Edge_preparedRegion k t κ')) →
    AgreeOn Y X0ᶜ (column c d \ (Edge_preparedRegion k t κ ∪ Edge_preparedRegion k t κ')) →
    ∃ (ss : List Step) (ops : List EdgeAction) (bits : ℕ → ℕ → Prop),
      (∀ i j, bits i (j + 2 ^ (168 + 8 * k)) ↔ bits i j) ∧
      (∀ i j : ℕ, Edge_partL k t κ (i * (Par.e k t / 2)) ∨ Edge_partR k t κ (i * (Par.e k t / 2)) ∨
          Edge_partL k t κ' (i * (Par.e k t / 2)) ∨ Edge_partR k t κ' (i * (Par.e k t / 2)) →
        (bits i j → AgreeOn (Edge_trace k J t ops Y) X0 (Edge_tile (Par.e k t) i j)) ∧
        (¬ bits i j → AgreeOn (Edge_trace k J t ops Y) X0ᶜ (Edge_tile (Par.e k t) i j))) ∧
      (∀ μ, Step.move μ ∈ ss → μ.Valid) ∧
      (∀ S, Step.call S ∈ ss → IsInput k (t + Par.Q k) S ∧ Edge_alignedCall k t S) ∧
      (ss.map Step.cost).sum ≤ C * w * (Par.Lambda k : ℝ) ^ 3 ∧
      (ss.map (Step.width k (t + Par.Q k))).sum = 2 * w ∧
      ∀ R, IsRefine k J (t + Par.Q k) R →
      let Z := compose (run R ss Y) '' Y
      (∀ μ ∈ run R ss Y, μ.Valid) ∧
      Edge_trace_matches k J t ops Y Z ∧
      AgreeOn Z (Par.F k J) (column κ (κ + w)) ∧
      AgreeOn Z (Par.F k J) (column κ' (κ' + w)) ∧
      Edge_CoreRaw k t κ κ' Y Z (compose (run R ss Y)) ∧
      volume (Edge_sameColor (Par.H k t / 2) Z ∩
        ((column a b ∪ column c d) \ (column κ (κ + w) ∪ column κ' (κ' + w)))) = 0 := by
  obtain ⟨C, hC, hstep⟩ := step_2_spec slideAeBij_holds h21 lemma_2_3 lemma_2_2_a
  refine ⟨C, hC, fun k J t hk ht hEx κ hκ => ?_⟩
  dsimp only
  intro ha hd X0 Y hX hprep hprep' hY hY'
  have hw := Edge_w_pos k t
  have hρ := Edge_P_small k t
  have hp : 0 < edgeP k t (k - 2) := by rw [Edge_P_eq]; positivity
  have hp₁ : 0 < edgeP k t 1 := by rw [Edge_P_eq]; positivity
  have hscale : 64 * Par.w k t ≤ Par.rho k t := by
    rw [Edge_rho_eq]
    have hm : (1 : ℝ) ≤ Par.m k := by rw [Edge_m_eq]; exact one_le_pow₀ (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hm hw.le
    norm_num
    linarith
  obtain ⟨gκ, gκ'⟩ := Edge_center_fineGrid k t hκ
  obtain ⟨ss, hv, hin, hcost, hwidth, hcalls, ops, hsafe, hgrid, hrun⟩ :=
    hstep k J t (by omega) hk κ (κ + Par.rho k t) (by linarith)
      (by linarith) (by linarith)
  let w := Par.w k t
  let ρ := Par.rho k t
  let κ' := κ + ρ
  let a := κ + w / 2 - ρ / 4
  let b := κ + w / 2 + ρ / 4
  let c := κ' + w / 2 - ρ / 4
  let d := κ' + w / 2 + ρ / 4
  let E := column a b ∪ column c d
  let core := column κ (κ + w) ∪ column κ' (κ' + w)
  let N := 2 ^ (t + 9 * k + 169)
  have hN : (N : ℝ) * (Par.e k t / 2) = 1 := Edge_fine_grid_scale k t
  have he : 0 < Par.e k t := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]
    positivity
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hwin : column (κ - w - 2 * edgeP k t (k - 2)) (κ + 2 * w + edgeP k t (k - 2)) ⊆ E :=
    (Edge_grid_column_mono (by dsimp [a, w, ρ]; linarith) (by dsimp [b, w, ρ]; linarith)).trans
      subset_union_left
  have hwin' : column (κ' - w - 2 * edgeP k t (k - 2)) (κ' + 2 * w + edgeP k t (k - 2)) ⊆ E :=
    (Edge_grid_column_mono (by dsimp [c, w, ρ]; linarith) (by dsimp [d, w, ρ]; linarith)).trans
      subset_union_right
  have hW : Edge_onGrid (Par.e k t / 2) (w / 2) := by
    dsimp [w]
    rw [← Edge_arm_width_eq k t]
    refine ⟨2 ^ (144 + 6 * k), ?_⟩
    push_cast
    ring
  have hρG : Edge_onGrid (Par.e k t / 2) (ρ / 4) := by
    refine ⟨2 ^ 23 * 2 ^ k * ((2 ^ (144 + 6 * k) : ℕ) : ℤ), ?_⟩
    dsimp [ρ]
    rw [Edge_rho_eq, Edge_m_eq, ← Edge_arm_width_eq k t]
    push_cast
    ring
  have hG := Edge_initial_grid_patterns (J := J) gκ gκ'
    (Edge_whole_column_of_grid he hN (Edge_onGrid_sub (Edge_onGrid_add gκ hW) hρG)
      (Edge_onGrid_add (Edge_onGrid_add gκ hW) hρG))
    (Edge_whole_column_of_grid he hN (Edge_onGrid_sub (Edge_onGrid_add gκ' hW) hρG)
      (Edge_onGrid_add (Edge_onGrid_add gκ' hW) hρG))
    hX hprep hprep' hY hY'
  have hmodel : Edge_grid_patterns (Par.e k t) (Par.F k J) (Edge_trace k J t ops Y) E :=
    Edge_trace_grid_patterns hN hNpos (fun _ _ => Iff.rfl) (Edge_F_tile_period k J t ht) hG
      (hgrid N E hN hwin hwin' gκ gκ')
  have hactual (R : Input → Set TwoTorus → List Move) (hR : IsRefine k J (t + Par.Q k) R) :
      volume (Edge_sameColor (Par.H k t / 2) (compose (run R ss Y) '' Y) ∩ (E \ core)) = 0 := by
    obtain ⟨hV, hTrace, hF, hF', hL, hR', hM, -⟩ := hrun R hR Y hprep hprep'
    dsimp [E, core, a, b, c, d, κ', ρ, w]
    apply Edge_step2_area ht ha (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) hd (compose_aeBij slideAeBij_holds _ hV)
      (fun z h0 hz => hL z h0 (by linarith)) (fun z hz₁ hz₂ => hM z (by linarith) (by linarith))
      (fun z hz => hR' z (by linarith)) hF hF' hTrace hsafe
    exact Edge_initial_sameColor_le hk (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (Edge_large_stripe_anti k t hX) hY hY'
  obtain ⟨R₀, hR₀⟩ := hEx
  have hnull : volume (Edge_sameColor (Par.H k t / 2) (Edge_trace k J t ops Y) ∩ (E \ core)) = 0 := by
    have h := (hrun R₀ hR₀ Y hprep hprep').2.1.2
    have same := Edge_sameColor_congr (s := Par.H k t / 2) (E := E \ core)
      (fun _ => Iff.rfl) (Edge_agree_mono h (subset_univ _))
    have eq : (Edge_sameColor (Par.H k t / 2) (compose (run R₀ ss Y) '' Y) ∩ (E \ core) : Set TwoTorus) =ᵐ[volume]
        (Edge_sameColor (Par.H k t / 2) (Edge_trace k J t ops Y) ∩ (E \ core) : Set TwoTorus) := by
      filter_upwards [Edge_ae_of_agree same] with z hz
      exact propext (and_congr_left hz)
    rw [← measure_congr eq]
    exact hactual R₀ hR₀
  let part (i : ℕ) :=
    Edge_partL k t κ (i * (Par.e k t / 2)) ∨ Edge_partR k t κ (i * (Par.e k t / 2)) ∨
    Edge_partL k t κ' (i * (Par.e k t / 2)) ∨ Edge_partR k t κ' (i * (Par.e k t / 2))
  have htile : ∀ i j, part i → Edge_tile (Par.e k t) i j ⊆ E \ core := by
    intro i j hi z hz
    let x := (i : ℝ) * (Par.e k t / 2)
    change Edge_partL k t κ x ∨ Edge_partR k t κ x ∨ Edge_partL k t κ' x ∨ Edge_partR k t κ' x at hi
    have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) (half_pos he).le
    have h₀ : x + Par.e k t / 2 ≤ 1 := by
      rcases hi with h | h | h | h <;> simp only [Edge_partL, Edge_partR, κ', ρ] at h <;> linarith [h.2]
    have hzrep := Edge_rect_x hx h₀ hz
    have hxrep : 0 < rep z.1 := hx.trans_lt hzrep.1
    have h₁ : z ∈ column κ (κ + w) ↔ κ ≤ rep z.1 ∧ rep z.1 ≤ κ + w :=
      Edge_column_iff_off_seam (by dsimp [a, w, ρ] at *; linarith) (by dsimp [w]; linarith) hxrep
    have h₂ : z ∈ column κ' (κ' + w) ↔ κ' ≤ rep z.1 ∧ rep z.1 ≤ κ' + w :=
      Edge_column_iff_off_seam (by dsimp [κ', ρ]; linarith) (by dsimp [κ', ρ, w]; linarith) hxrep
    have hleft : ∀ {A B : ℝ}, A ≤ rep z.1 → rep z.1 ≤ B → z ∈ column A B :=
      fun hA hB => ⟨rep z.1, ⟨hA, hB⟩, coe_rep _⟩
    change (z ∈ column a b ∨ z ∈ column c d) ∧ ¬ (z ∈ column κ (κ + w) ∨ z ∈ column κ' (κ' + w))
    rw [h₁, h₂, not_or]
    dsimp [a, b, c, d, κ', ρ, w]
    rcases hi with h | h | h | h <;> simp only [Edge_partL, Edge_partR, κ', ρ] at h
    · exact ⟨Or.inl (hleft (by linarith [h.1, hzrep.1]) (by linarith [h.2, hzrep.2])),
        fun h' => by linarith [h'.1, h.2, hzrep.2], fun h' => by linarith [h'.1, h.2, hzrep.2]⟩
    · exact ⟨Or.inl (hleft (by linarith [h.1, hzrep.1]) (by linarith [h.2, hzrep.2])),
        fun h' => by linarith [h'.2, h.1, hzrep.1], fun h' => by linarith [h'.1, h.2, hzrep.2]⟩
    · exact ⟨Or.inr (hleft (by linarith [h.1, hzrep.1]) (by linarith [h.2, hzrep.2])),
        fun h' => by linarith [h'.2, h.1, hzrep.1], fun h' => by linarith [h'.1, h.2, hzrep.2]⟩
    · exact ⟨Or.inr (hleft (by linarith [h.1, hzrep.1]) (by linarith [h.2, hzrep.2])),
        fun h' => by linarith [h'.2, h.1, hzrep.1], fun h' => by linarith [h'.2, h.1, hzrep.1]⟩
  obtain ⟨bits, hper, hbits⟩ := Edge_ordinary_bits ht hX (Edge_large_stripe_anti k t hX)
    (fun i j hij => hmodel i j (hij.trans diff_subset)) htile hnull
  refine ⟨ss, ops, bits, hper, hbits, hv, fun S h => ⟨hin S h, hcalls S h gκ gκ'⟩, hcost, hwidth,
    fun R hR => ?_⟩
  obtain ⟨hV, hTrace, hF, hF', hL, hR', hM, hAL, hAR, hAL', hAR', hGL, hGR, hGL', hGR'⟩ :=
    hrun R hR Y hprep hprep'
  exact ⟨hV, hTrace, hF, hF', ⟨hL, hR', hM, hAL, hAR, hAL', hAR', hGL, hGR, hGL', hGR'⟩, hactual R hR⟩

end TwoThirds
