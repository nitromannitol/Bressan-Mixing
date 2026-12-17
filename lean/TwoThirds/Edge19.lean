import TwoThirds.Edge18

/-! # Lemma 3.1, Step 2: one core (tex 282-288). -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-- The supplies of the rounds `i < N` fill `[κ + w - b_{2^(m+1)}, κ + w - b_2/2]`. -/
theorem Edge_supply_chain {X Z : Set TwoTorus} (k t : ℕ) (κ : ℝ) (N : ℕ)
    (h : ∀ i < N, AgreeOn X Z
      (column (κ + Par.w k t - edgeB k t (i + 1)) (κ + Par.w k t - edgeB k t (i + 1) / 2))) :
    ∀ m < N, AgreeOn X Z
      (column (κ + Par.w k t - edgeB k t (m + 1)) (κ + Par.w k t - edgeB k t 1 / 2))
  | 0, h0 => h 0 h0
  | m + 1, hm => by
    have h1 := h (m + 1) hm
    rw [Edge_B_two k t (m + 1), show 2 * edgeB k t (m + 1) / 2 = edgeB k t (m + 1) by ring] at h1
    rw [Edge_B_two k t (m + 1)]
    exact Edge_column_cat h1 (Edge_supply_chain k t κ N h m (by omega))

/-- Step 2 at one core `[κ, κ + w]` (tex 282-288): the rounds for `a = 2, …, m/4`
(`Edge_core_iter`), then the finishes of the last column `[κ, κ + w/2]` and of the `2δ` kept from
Step 1. Before: the reserved squares and the `4δ` at the right edge of the core are prepared.
After: the core agrees with `F`, every point left of the reserved columns is fixed, and every point
right of `κ + 2w + p_{m/4}` moves down by `Vw/2 = H/2`. The calls have total active width `w`, and
the other moves cost `O(w Λ³)`. -/
theorem core_step (hS : SlideAeBij) (h21 : lemma_2_1_statement) (h23 : lemma_2_3_statement)
    (h22a : lemma_2_2_a_statement) : ∃ C > (0 : ℝ), ∀ (k J t : ℕ), t ≤ J + Par.Q k → 3 ≤ k →
    ∀ κ : ℝ, Par.w k t + 2 * edgeP k t (k - 2) ≤ κ → κ + 2 * Par.w k t + edgeP k t (k - 2) ≤ 1 →
    ∃ ss : List Step, (∀ μ, Step.move μ ∈ ss → μ.Valid) ∧
      (∀ S, Step.call S ∈ ss → IsInput k (t + Par.Q k) S) ∧
      (ss.map Step.cost).sum ≤ C * Par.w k t * (Par.Lambda k : ℝ) ^ 3 ∧
      (ss.map (Step.width k (t + Par.Q k))).sum = Par.w k t ∧
      (∀ S, Step.call S ∈ ss → Edge_onGrid (Par.e k t / 2) κ → Edge_alignedCall k t S) ∧
      ∃ ops : List EdgeAction,
      (∀ op ∈ ops, op.ColorSafe k t (Par.H k t / 2) univ) ∧
      (∀ (ng : ℕ) (E : Set TwoTorus), (ng : ℝ) * (Par.e k t / 2) = 1 →
        column (κ - Par.w k t - 2 * edgeP k t (k - 2))
          (κ + 2 * Par.w k t + edgeP k t (k - 2)) ⊆ E →
        Edge_onGrid (Par.e k t / 2) κ →
        ∀ op ∈ ops, op.GridSafe k t E) ∧
      ((ops.map (EdgeAction.width k t)).sum = Par.w k t) ∧
      (∀ op ∈ ops, op.ArmSafe k t (κ - Par.w k t) κ (κ + Par.w k t) (κ + 2 * Par.w k t)) ∧
      ∀ R : Input → Set TwoTorus → List Move, IsRefine k J (t + Par.Q k) R → ∀ Y : Set TwoTorus,
      (∀ i < k - 2, ∀ q : ℕ, q < 2 ^ (t + k + (k - i - 1) + 1) → AgreeOn Y (stripes (Par.e k t))
        (rect (κ - Par.w k t - 2 * edgeP k t (i + 1) + edgeP k t 1) (q * edgeD k t (i + 1))
          (edgeP k t (i + 1)) (edgeP k t (i + 1)))) →
      AgreeOn Y (stripes (Par.e k t)) (column (κ + Par.w k t - edgeB k t 1) (κ + Par.w k t)) →
      (∀ μ ∈ run R ss Y, μ.Valid) ∧
      Edge_trace_matches k J t ops Y (compose (run R ss Y) '' Y) ∧
      AgreeOn (compose (run R ss Y) '' Y) (Par.F k J) (column κ (κ + Par.w k t)) ∧
      (∀ z : TwoTorus, 0 < rep z.1 →
        rep z.1 < κ - Par.w k t - 2 * edgeP k t (k - 2) + edgeP k t 1 →
        compose (run R ss Y) z = z) ∧
      (∀ z : TwoTorus, κ + 2 * Par.w k t + edgeP k t (k - 2) < rep z.1 →
        compose (run R ss Y) z = down (Par.H k t / 2) z) ∧
      AgreeOn (compose (run R ss Y) '' Y) Y {z | 0 < rep z.1 ∧ rep z.1 < κ - Par.w k t ∧
        ∀ i < k - 2, z ∉ Edge_band (κ - Par.w k t - 2 * edgeP k t (i + 1) + edgeP k t 1)
            (2 * edgeP k t (i + 1)) (edgeD k t (i + 1)) (2 ^ (t + k + (k - i - 1) + 1)) ∧
          (∀ j < 11 + k, z ∉ Edge_errL (κ - Par.w k t) (edgeP k t (i + 1)) (edgeP k t (i + 1))
            (2 ^ (11 + k)) (2 ^ (t + k + (k - i - 1) + 1)) j) ∧
          z ∉ column (κ - Par.w k t - edgeB k t (i + 1)) (κ - Par.w k t)} ∧
      AgreeOn (compose (run R ss Y) '' Y) {z | up (Par.H k t / 2) z ∈ Y}
        {z | κ + 2 * Par.w k t < rep z.1 ∧ Edge_okR k t κ (k - 2)
          (up (Par.V k * (edgeB k t 1 / 2) / 2 + Par.V k * (Par.w k t / 2) / 2) z)} := by
  obtain ⟨C1, hC1, hI⟩ := Edge_core_iter hS h21 h23 h22a
  obtain ⟨CF, hCF, hF⟩ := finish_parts hS h23 h22a
  refine ⟨C1 + CF, by linarith, fun k J t ht hk κ hκ0 hκ1 => ?_⟩
  have hW0 := Edge_w_pos k t
  have hk2 : 2 ≤ k := by omega
  have hb1 : edgeB k t 1 = 4 * edgeDelta k t := by simp only [edgeB]; ring
  have hb1W : edgeB k t 1 ≤ Par.w k t := Edge_B_le k t 1 (by omega)
  have hb10 := Edge_B_nonneg k t 1
  have hfill := Edge_fill k t hk2
  have hPm : 0 < edgeP k t (k - 2) := by rw [Edge_P_eq]; exact mul_pos (by positivity) hW0
  have hr1 : edgeP k t 1 ≤ edgeP k t (k - 2) := Edge_P_mono k t (by omega)
  have hBlast : edgeB k t (k - 2 + 1) = Par.w k t := by
    rw [Edge_B_eq, Edge_m_eq]
    have e : (2 : ℝ) * 2 ^ (k - 2 + 1) = 2 ^ k := by rw [← pow_succ']; congr 1; omega
    rw [e]; field_simp
  have hBhalf : edgeB k t (k - 3 + 1) = Par.w k t / 2 := by
    have e := Edge_B_two k t (k - 3 + 1)
    rw [show k - 3 + 1 + 1 = k - 2 + 1 by omega, hBlast] at e
    linarith
  have hen1 : Par.e k t * ((2 ^ (143 + 6 * k) : ℕ) : ℝ) = Par.w k t / 2 := by
    push_cast; rw [Edge_e_eq, Edge_m_eq]; field_simp; ring
  have hen2 : Par.e k t * ((2 ^ (145 + 5 * k) : ℕ) : ℝ) = edgeB k t 1 / 2 := by
    push_cast; rw [Edge_e_eq, Edge_B_eq, Edge_m_eq]; field_simp; ring
  have hDsum : ∑ i ∈ Finset.range (k - 2), edgeD k t (i + 1) =
      Par.V k * (∑ i ∈ Finset.range (k - 2), edgeB k t (i + 1)) / 4 := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [Edge_D_eq', edgeB]; ring
  have hH : Par.H k t = Par.V k * Par.w k t := by
    rw [Edge_H_eq, Edge_rho_eq, Edge_V_eq]; ring
  -- the pieces
  obtain ⟨ssI, hvI, hinI, hcI, hwI, hCallsI, opsI, hSafeI, hGridI, hWidthOpsI, hArmI, hRI⟩ := hI k J t ht hk κ hκ0 hκ1 (k - 2) le_rfl
  obtain ⟨ms1, nc1, hv1, hc1, -, hIn1, hAW1, hR1⟩ := hF k J t κ (2 ^ (143 + 6 * k)) hk2
    Nat.one_le_two_pow (by linarith) (by rw [hen1]; linarith)
  obtain ⟨ms2, nc2, hv2, hc2, -, hIn2, hAW2, hR2⟩ := hF k J t (κ + Par.w k t - edgeB k t 1 / 2)
    (2 ^ (145 + 5 * k)) hk2 Nat.one_le_two_pow (by linarith) (by rw [hen2]; linarith)
  rw [hen1] at hc1
  rw [hen2] at hc2
  refine ⟨ssI ++ ((ms1.map Step.move ++ [Step.call [bareSegment κ nc1]]) ++
    (ms2.map Step.move ++ [Step.call [bareSegment (κ + Par.w k t - edgeB k t 1 / 2) nc2]])),
    fun μ h => ?_, fun S h => ?_, ?_, ?_, ?_,
    opsI ++ [.finish κ (2 ^ (143 + 6 * k))] ++
      [.finish (κ + Par.w k t - edgeB k t 1 / 2) (2 ^ (145 + 5 * k))],
    ?_, ?_, ?_, ?_, fun R hRf Y hYs hYk => ?_⟩
  · have : Step.move μ ∈ ssI ∨ μ ∈ ms1 ∨ μ ∈ ms2 := by simp at h; tauto
    rcases this with h | h | h
    exacts [hvI μ h, (hv1 μ h).2, (hv2 μ h).2]
  · have : Step.call S ∈ ssI ∨ S = [bareSegment κ nc1] ∨
        S = [bareSegment (κ + Par.w k t - edgeB k t 1 / 2) nc2] := by simp at h; tauto
    rcases this with h | h | h
    · exact hinI S h
    · rw [h]; exact hIn1
    · rw [h]; exact hIn2
  · simp only [List.map_append, List.sum_append, Edge_moves_cost]
    have hcall : ∀ x n, (([Step.call [bareSegment x n]] : List Step).map Step.cost).sum = 0 :=
      fun x n => by simp [Step.cost]
    rw [hcall, hcall]
    have hΛ : ((Par.Lambda k : ℕ) : ℝ) = 24 + k := by simp only [Par.Lambda]; push_cast; ring
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have a1 : ((k - 2 : ℕ) : ℝ) ≤ (Par.Lambda k : ℝ) := by
      exact_mod_cast (show k - 2 ≤ Par.Lambda k by simp only [Par.Lambda]; omega)
    have a2 : (k : ℝ) + 12 ≤ (Par.Lambda k : ℝ) := by rw [hΛ]; linarith
    have a3 : ((k : ℝ) + 12) ^ 2 ≤ (Par.Lambda k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) a2 2
    have a4 : ((k - 2 : ℕ) : ℝ) * ((k : ℝ) + 12) ^ 2 ≤ (Par.Lambda k : ℝ) * (Par.Lambda k : ℝ) ^ 2 :=
      mul_le_mul a1 a3 (by positivity) (by positivity)
    have a5 := mul_le_mul_of_nonneg_left a4 (mul_nonneg hC1.le hW0.le)
    have hΛ1 : (1 : ℝ) ≤ (Par.Lambda k : ℝ) := by rw [hΛ]; linarith
    have a6 : (k : ℝ) + 1 ≤ (Par.Lambda k : ℝ) ^ 3 :=
      le_trans (by linarith) (le_self_pow₀ hΛ1 (by norm_num))
    have a7 : ((k : ℝ) + 1) * (Par.w k t / 2 + edgeB k t 1 / 2) ≤
        (Par.Lambda k : ℝ) ^ 3 * Par.w k t :=
      mul_le_mul a6 (by linarith) (by linarith) (by positivity)
    have a8 := mul_le_mul_of_nonneg_left a7 hCF.le
    linarith
  · simp only [List.map_append, List.sum_append, Edge_moves_width]
    have hcall : ∀ x n, (([Step.call [bareSegment x n]] : List Step).map
        (Step.width k (t + Par.Q k))).sum = activeWidth k (t + Par.Q k) [bareSegment x n] :=
      fun x n => by simp [Step.width]
    rw [hcall, hcall, hAW1, hAW2, hwI, hen1, hen2, ← Finset.sum_div]
    linarith
  · intro S h hκ
    have hwGrid : Edge_onGrid (Par.e k t / 2) (Par.w k t) := by
      rw [← Edge_arm_width_eq k t]
      exact Edge_onGrid_e _ _
    have hx : Edge_onGrid (Par.e k t / 2) (κ + Par.w k t) := Edge_onGrid_add hκ hwGrid
    have hS : Step.call S ∈ ssI ∨ S = [bareSegment κ nc1] ∨
        S = [bareSegment (κ + Par.w k t - edgeB k t 1 / 2) nc2] := by
      simp at h
      tauto
    rcases hS with hS | rfl | rfl
    · exact hCallsI S hS hx
    · exact Edge_bare_call_grid hκ Nat.one_le_two_pow hAW1
    · have hy : Edge_onGrid (Par.e k t / 2) (edgeB k t 1 / 2) := by
        rw [← hen2]
        exact Edge_onGrid_e _ _
      exact Edge_bare_call_grid (Edge_onGrid_sub hx hy) Nat.one_le_two_pow hAW2
  · intro op hop
    simp only [List.mem_append, List.mem_singleton] at hop
    rcases hop with (hop | rfl) | rfl
    · exact hSafeI op hop
    · exact ⟨by linarith, by rw [hen1]; linarith⟩
    · exact ⟨by linarith, by rw [hen2]; linarith⟩
  · intro ng E hNG hE hκ op hop
    have hwGrid : Edge_onGrid (Par.e k t / 2) (Par.w k t) := by
      rw [← Edge_arm_width_eq k t]
      exact Edge_onGrid_e _ _
    have hx := Edge_onGrid_add hκ hwGrid
    simp only [List.mem_append, List.mem_singleton] at hop
    rcases hop with (hop | rfl) | rfl
    · exact hGridI ng E hNG hE hx op hop
    · exact Edge_finish_gridSafe (by linarith) (by rw [hen1]; linarith) hκ
    · have hy : Edge_onGrid (Par.e k t / 2) (edgeB k t 1 / 2) := by
        rw [← hen2]
        exact Edge_onGrid_e _ _
      exact Edge_finish_gridSafe (by linarith) (by rw [hen2]; linarith) (Edge_onGrid_sub hx hy)
  · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      EdgeAction.width, hWidthOpsI, hen1, hen2, ← Finset.sum_div]
    linarith
  · intro op hop
    simp only [List.mem_append, List.mem_singleton] at hop
    rcases hop with (hop | rfl) | rfl
    · exact hArmI op hop
    · exact ⟨by linarith, by linarith, le_rfl, by rw [hen1]; linarith, by rw [hen1]; linarith⟩
    · exact ⟨by linarith, by linarith, by linarith, by rw [hen2]; linarith, by rw [hen2]; linarith⟩
  -- the sets
  obtain ⟨hVI, hTraceI, -, hsup, hkept, hFI, hLI, hRtI, hELI, hERI⟩ := hRI R hRf Y hYs hYk
  obtain ⟨Y1, hY1⟩ : ∃ Y1, Y1 = compose (run R ssI Y) '' Y := ⟨_, rfl⟩
  rw [← hY1] at hELI hERI
  have hY1p : AgreeOn Y1 (stripes (Par.e k t))
      (column κ (κ + Par.e k t * ((2 ^ (143 + 6 * k) : ℕ) : ℝ))) := by
    rw [hen1, hY1]
    rw [hBlast, show κ + Par.w k t - Par.w k t = κ by ring,
      show κ + Par.w k t - Par.w k t / 2 = κ + Par.w k t / 2 by ring] at hsup
    exact hsup
  obtain ⟨hV1, hF1, hL1, hR1', -, hKR1⟩ := hR1 R hRf Y1 hY1p
  obtain ⟨Y2, hY2⟩ : ∃ Y2, Y2 = compose (Edge_fin R ms1 κ nc1 Y1) '' Y1 := ⟨_, rfl⟩
  have hY2p : AgreeOn Y2 (stripes (Par.e k t)) (column (κ + Par.w k t - edgeB k t 1 / 2)
      (κ + Par.w k t - edgeB k t 1 / 2 + Par.e k t * ((2 ^ (145 + 5 * k) : ℕ) : ℝ))) := by
    rw [hen2, show κ + Par.w k t - edgeB k t 1 / 2 + edgeB k t 1 / 2 = κ + Par.w k t by ring, hY2]
    exact hKR1 _ _ _ (by rw [hen1]; linarith) (by linarith)
      (fun z => Edge_shift_stripes_e k t _ z) (by rw [hY1]; exact hkept)
  obtain ⟨hV2, hF2, hL2, hR2', hKL2, -⟩ := hR2 R hRf Y2 hY2p
  have hrun : run R (ssI ++ ((ms1.map Step.move ++ [Step.call [bareSegment κ nc1]]) ++
      (ms2.map Step.move ++ [Step.call [bareSegment (κ + Par.w k t - edgeB k t 1 / 2) nc2]]))) Y =
      run R ssI Y ++ (Edge_fin R ms1 κ nc1 Y1 ++
        Edge_fin R ms2 (κ + Par.w k t - edgeB k t 1 / 2) nc2 Y2) := by
    rw [Edge_run_append, Edge_run_append, ← hY1, hY2]; rfl
  have himg : compose (run R (ssI ++ ((ms1.map Step.move ++ [Step.call [bareSegment κ nc1]]) ++
      (ms2.map Step.move ++ [Step.call [bareSegment (κ + Par.w k t - edgeB k t 1 / 2) nc2]]))) Y) ''
      Y = compose (Edge_fin R ms2 (κ + Par.w k t - edgeB k t 1 / 2) nc2 Y2) '' Y2 := by
    rw [hrun, Edge_image2, Edge_image2, ← hY1, ← hY2]
  rw [himg]
  refine ⟨fun μ h => ?_, ?_, ?_, fun z h0 h1 => ?_, fun z h => ?_, ?_, ?_⟩
  · rw [hrun] at h
    simp only [List.mem_append] at h
    rcases h with h | h | h
    exacts [hVI μ h, hV1 μ h, hV2 μ h]
  · have one := image_outside (compose_aeBij hS _ hV1) hL1 hR1' Y1
    have two := image_outside (compose_aeBij hS _ hV2) hL2 hR2' Y2
    have first := Edge_fin_target (by linarith : 0 ≤ κ)
      (by rw [hen1]; linarith : κ + Par.e k t * ((2 ^ (143 + 6 * k) : ℕ) : ℝ) < 1)
      hF1 one.1 one.2
    have last := Edge_fin_target
      (by linarith : 0 ≤ κ + Par.w k t - edgeB k t 1 / 2)
      (by rw [hen2]; linarith : κ + Par.w k t - edgeB k t 1 / 2 +
        Par.e k t * ((2 ^ (145 + 5 * k) : ℕ) : ℝ) < 1)
      hF2 two.1 two.2
    have firstFit : Edge_trace_matches k J t [.finish κ (2 ^ (143 + 6 * k))] Y1 Y2 := by
      rw [hY2]
      exact Edge_trace_matches_finish hY1p first
    exact Edge_trace_matches_append (Edge_trace_matches_append (by rwa [hY1]) firstFit)
      (Edge_trace_matches_finish hY2p last)
  · -- `F` on `[κ, κ + w/2]`, on the supplies, and on the kept `2δ`
    have hA : AgreeOn (compose (Edge_fin R ms2 (κ + Par.w k t - edgeB k t 1 / 2) nc2 Y2) '' Y2)
        (Par.F k J) (column κ (κ + Par.w k t / 2)) := by
      rw [hen1] at hF1
      exact hKL2 _ _ _ (by linarith) (by linarith) (by rw [hY2]; exact hF1)
    have hch := Edge_supply_chain k t κ (k - 2) hFI (k - 3) (by omega)
    rw [hBhalf, show κ + Par.w k t - Par.w k t / 2 = κ + Par.w k t / 2 by ring, ← hY1] at hch
    have hB : AgreeOn (compose (Edge_fin R ms2 (κ + Par.w k t - edgeB k t 1 / 2) nc2 Y2) '' Y2)
        (Par.F k J) (column (κ + Par.w k t / 2) (κ + Par.w k t - edgeB k t 1 / 2)) := by
      have h2 := hKR1 _ _ _ (by rw [hen1]) (by linarith)
        (fun z => Edge_shift_stripes_F k J t _ ht z) hch
      exact hKL2 _ _ _ (by linarith) le_rfl (by rw [hY2]; exact h2)
    rw [hen2, show κ + Par.w k t - edgeB k t 1 / 2 + edgeB k t 1 / 2 = κ + Par.w k t by ring] at hF2
    exact Edge_column_cat (Edge_column_cat hA hB) hF2
  · have hpt : compose (run R (ssI ++ ((ms1.map Step.move ++ [Step.call [bareSegment κ nc1]]) ++
        (ms2.map Step.move ++ [Step.call [bareSegment (κ + Par.w k t - edgeB k t 1 / 2) nc2]]))) Y) z
        = compose (Edge_fin R ms2 (κ + Par.w k t - edgeB k t 1 / 2) nc2 Y2)
          (compose (Edge_fin R ms1 κ nc1 Y1) (compose (run R ssI Y) z)) := by
      rw [hrun, compose_append, compose_append]
    rw [hpt, hLI z h0 h1, hL1 z h0 (by linarith), hL2 z h0 (by linarith)]
  · have hpt : compose (run R (ssI ++ ((ms1.map Step.move ++ [Step.call [bareSegment κ nc1]]) ++
        (ms2.map Step.move ++ [Step.call [bareSegment (κ + Par.w k t - edgeB k t 1 / 2) nc2]]))) Y) z
        = compose (Edge_fin R ms2 (κ + Par.w k t - edgeB k t 1 / 2) nc2 Y2)
          (compose (Edge_fin R ms1 κ nc1 Y1) (compose (run R ssI Y) z)) := by
      rw [hrun, compose_append, compose_append]
    rw [hpt, hRtI z h, hR1' _ (by show _ < rep z.1; rw [hen1]; linarith),
      hR2' _ (by show _ < rep z.1; rw [hen2]; linarith), Edge_down_down, Edge_down_down]
    congr 1
    rw [hen1, hen2, hDsum, hH]
    linear_combination (Par.V k / 4) * hfill + (Par.V k / 4) * hb1
  · -- tex 300, left of the arm: the two finishes fix it
    have hO2 := (image_outside (compose_aeBij hS _ hV2) hL2 hR2' Y2).1
    have hO1 := (image_outside (compose_aeBij hS _ hV1) hL1 hR1' Y1).1
    rw [← hY2] at hO1
    exact Edge_agree_trans (Edge_agree_mono hO2 fun z hz => ⟨hz.1, by linarith [hz.2.1]⟩)
      (Edge_agree_trans (Edge_agree_mono hO1 fun z hz => ⟨hz.1, by linarith [hz.2.1]⟩) hELI)
  · -- right of the arm: the sets of the rounds move down with the two finishes
    have hO2 := (image_outside (compose_aeBij hS _ hV2) hL2 hR2' Y2).2
    have hO1 := (image_outside (compose_aeBij hS _ hV1) hL1 hR1' Y1).2
    rw [hen2] at hO2
    rw [hen1, ← hY2] at hO1
    have hTot : Par.V k * (edgeB k t 1 / 2) / 2 + Par.V k * (Par.w k t / 2) / 2 +
        ∑ i ∈ Finset.range (k - 2), edgeD k t (i + 1) = Par.H k t / 2 := by
      rw [hDsum, hH]
      linear_combination (Par.V k / 4) * hfill + (Par.V k / 4) * hb1
    refine Edge_agree_trans (Edge_agree_mono hO2 fun z hz => by show _ < rep z.1; linarith [hz.1])
      (Edge_agree_trans (Edge_agree_mono (Edge_agree_upPre (Par.V k * (edgeB k t 1 / 2) / 2) hO1)
        fun z hz => by show _ < rep z.1; linarith [hz.1])
      (Edge_agree_trans (Edge_agree_of_eq_on fun z _ => ?_)
      (Edge_agree_trans (Edge_agree_mono (Edge_agree_upPre
          (Par.V k * (edgeB k t 1 / 2) / 2 + Par.V k * (Par.w k t / 2) / 2) hERI)
        fun z hz => ⟨hz.1, hz.2⟩) (Edge_agree_of_eq_on fun z _ => ?_))))
    · show up (Par.V k * (Par.w k t / 2) / 2) (up (Par.V k * (edgeB k t 1 / 2) / 2) z) ∈ Y1 ↔
        up (Par.V k * (edgeB k t 1 / 2) / 2 + Par.V k * (Par.w k t / 2) / 2) z ∈ Y1
      rw [Edge_up_add]
    · show up (∑ i ∈ Finset.range (k - 2), edgeD k t (i + 1))
          (up (Par.V k * (edgeB k t 1 / 2) / 2 + Par.V k * (Par.w k t / 2) / 2) z) ∈ Y ↔
        up (Par.H k t / 2) z ∈ Y
      rw [Edge_up_add, hTot]

end TwoThirds
