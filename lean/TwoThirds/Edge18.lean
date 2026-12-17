import TwoThirds.Edge17

/-! # Lemma 3.1, Step 2: the rounds for `a = 2, 4, …, m/4` at one core (tex 282-288). -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-! ## Scales -/

theorem Edge_W1 (k t : ℕ) : Par.w k t * 2 ^ (t + 3 * k + 24) = 1 := by
  simp only [Par.w, Par.rho, Par.H, Par.K, Par.m, one_div, inv_pow]
  field_simp
  ring

theorem Edge_B_two (k t i : ℕ) : edgeB k t (i + 1) = 2 * edgeB k t i := by
  simp only [edgeB]; ring

theorem Edge_B_nonneg (k t i : ℕ) : 0 ≤ edgeB k t i :=
  mul_nonneg (by positivity) (div_nonneg (Edge_w_pos k t).le (Edge_m_pos k).le)

theorem Edge_B_mono (k t : ℕ) {i j : ℕ} (h : i ≤ j) : edgeB k t i ≤ edgeB k t j := by
  simp only [edgeB]
  have hδ : 0 ≤ edgeDelta k t := div_nonneg (Edge_w_pos k t).le (Edge_m_pos k).le
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) h) hδ
  linarith

theorem Edge_P_mono (k t : ℕ) {i j : ℕ} (h : i ≤ j) : edgeP k t i ≤ edgeP k t j := by
  rw [Edge_P_eq, Edge_P_eq]
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) h)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ 12) (Edge_w_pos k t).le)
  linarith

theorem Edge_P_double (k t : ℕ) {i j : ℕ} (h : i < j) : 2 * edgeP k t i ≤ edgeP k t j := by
  have e : edgeP k t (i + 1) = 2 * edgeP k t i := by rw [Edge_P_eq, Edge_P_eq]; ring
  rw [← e]; exact Edge_P_mono k t h

/-- The relations of `Edge_round` for `a = 2^(i+1)`, `g = k - i - 1`. -/
theorem Edge_round_facts (k t i : ℕ) (hi : i + 2 ≤ k) :
    edgeB k t (i + 1) * 2 ^ (k - i - 1) = 2 * Par.w k t ∧
    edgeP k t (i + 1) = 2 ^ (11 + k) * edgeB k t (i + 1) ∧
    edgeP k t (i + 1) = 2 ^ i * edgeP k t 1 ∧
    edgeD k t (i + 1) = 2 ^ (11 + k) * edgeP k t (i + 1) ∧
    Par.e k t * 2 ^ (i + 146 + 5 * k) = edgeB k t (i + 1) := by
  have hX : (2 : ℝ) ^ (i + 1) * 2 ^ (k - i - 1) = 2 ^ k := by rw [← pow_add]; congr 1; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Edge_B_eq, Edge_m_eq, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    linear_combination (2 * Par.w k t) * hX
  · rw [Edge_P_eq, Edge_B_eq, Edge_m_eq]; field_simp <;> ring
  · rw [Edge_P_eq, Edge_P_eq]; ring
  · rw [Edge_D_eq, Edge_P_eq, Edge_m_eq]; ring
  · rw [Edge_e_eq, Edge_B_eq, Edge_m_eq]; field_simp <;> ring

/-- A square of side `s` with left edge `x ≥ 0` lies left of `X ≥ x + s`. -/
theorem Edge_rect_strip {x y s X : ℝ} (hx : 0 ≤ x) (hX : x + s ≤ X) (hX1 : X ≤ 1) {z : TwoTorus}
    (hz : z ∈ rect x y s s) : z ∈ {z : TwoTorus | 0 < rep z.1 ∧ rep z.1 < X} := by
  obtain ⟨a, b, ⟨h1, h2⟩, -, rfl⟩ := exists_of_mem_rect hz
  show 0 < rep (pt a b).1 ∧ rep (pt a b).1 < X
  simp only [pt]
  rw [rep_coe_of_mem ⟨by linarith, by linarith⟩]
  exact ⟨by linarith, by linarith⟩

/-! ## Where the rounds leave wrong tiles right of the arm (tex 300) -/

/-- Right of the arm, the point `z` (after `n` rounds) is off the rectangles of the halvings of
the rounds `i < n`, each moved down by `p_i` (the finish of its rest) and by the shifts `D_{i'}`
of the later rounds `i' > i` (tex 300: "moved down by later finishes on their side"). -/
def Edge_okR (k t : ℕ) (κ : ℝ) : ℕ → TwoTorus → Prop
  | 0, _ => True
  | n + 1, z => Edge_okR k t κ n (up (edgeD k t (n + 1)) z) ∧
      ∀ j < 11 + k, up (edgeP k t (n + 1)) z ∉ Edge_errR (κ + 2 * Par.w k t) (edgeP k t (n + 1))
        (edgeP k t (n + 1)) (2 ^ (11 + k)) (2 ^ (t + k + (k - n - 1) + 1)) j (11 + k)

theorem Edge_okR_succ {k t : ℕ} {κ : ℝ} {n : ℕ} {z : TwoTorus} :
    Edge_okR k t κ (n + 1) z ↔ Edge_okR k t κ n (up (edgeD k t (n + 1)) z) ∧
      ∀ j < 11 + k, up (edgeP k t (n + 1)) z ∉ Edge_errR (κ + 2 * Par.w k t) (edgeP k t (n + 1))
        (edgeP k t (n + 1)) (2 ^ (11 + k)) (2 ^ (t + k + (k - n - 1) + 1)) j (11 + k) :=
  Iff.rfl

/-! ## The rounds -/

/-- The first `n` rounds of Step 2 at the core `[κ, κ + w]` (tex 282-288), `a = 2^(i+1)` for
`i < n ≤ k - 2`. Before them, the reserved squares of all rounds and the `4δ = b_2` at the right
edge of the core are prepared (Step 1). After them: the reserved squares of the later rounds are
still prepared, the supply `[κ + w - b, κ + w - b/2]` of the next round (`b = b_{2^(n+1)}`) and the
kept `2δ` are prepared, the supplies of the rounds made so far agree with `F`, every point left of
the reserved columns is fixed, and every point right of `κ + 2w + p_{m/4}` moves down by
`∑_{i<n} D_{2^(i+1)}`. -/
theorem Edge_core_iter (hS : SlideAeBij) (h21 : lemma_2_1_statement) (h23 : lemma_2_3_statement)
    (h22a : lemma_2_2_a_statement) : ∃ C > (0 : ℝ), ∀ (k J t : ℕ), t ≤ J + Par.Q k → 3 ≤ k →
    ∀ κ : ℝ, Par.w k t + 2 * edgeP k t (k - 2) ≤ κ → κ + 2 * Par.w k t + edgeP k t (k - 2) ≤ 1 →
    ∀ n : ℕ, n ≤ k - 2 → ∃ ss : List Step, (∀ μ, Step.move μ ∈ ss → μ.Valid) ∧
      (∀ S, Step.call S ∈ ss → IsInput k (t + Par.Q k) S) ∧
      (ss.map Step.cost).sum ≤ n * (C * ((k : ℝ) + 12) ^ 2 * Par.w k t) ∧
      (ss.map (Step.width k (t + Par.Q k))).sum = ∑ i ∈ Finset.range n, edgeB k t (i + 1) / 2 ∧
      (∀ S, Step.call S ∈ ss → Edge_onGrid (Par.e k t / 2) (κ + Par.w k t) →
        Edge_alignedCall k t S) ∧
      ∃ ops : List EdgeAction,
      (∀ op ∈ ops, op.ColorSafe k t (Par.H k t / 2) univ) ∧
      (∀ (ng : ℕ) (E : Set TwoTorus), (ng : ℝ) * (Par.e k t / 2) = 1 →
        column (κ - Par.w k t - 2 * edgeP k t (k - 2))
          (κ + 2 * Par.w k t + edgeP k t (k - 2)) ⊆ E →
        Edge_onGrid (Par.e k t / 2) (κ + Par.w k t) →
        ∀ op ∈ ops, op.GridSafe k t E) ∧
      ((ops.map (EdgeAction.width k t)).sum = ∑ i ∈ Finset.range n, edgeB k t (i + 1) / 2) ∧
      (∀ op ∈ ops, op.ArmSafe k t (κ - Par.w k t) κ (κ + Par.w k t) (κ + 2 * Par.w k t)) ∧
      ∀ R : Input → Set TwoTorus → List Move, IsRefine k J (t + Par.Q k) R → ∀ Y : Set TwoTorus,
      (∀ i < k - 2, ∀ q : ℕ, q < 2 ^ (t + k + (k - i - 1) + 1) → AgreeOn Y (stripes (Par.e k t))
        (rect (κ - Par.w k t - 2 * edgeP k t (i + 1) + edgeP k t 1) (q * edgeD k t (i + 1))
          (edgeP k t (i + 1)) (edgeP k t (i + 1)))) →
      AgreeOn Y (stripes (Par.e k t)) (column (κ + Par.w k t - edgeB k t 1) (κ + Par.w k t)) →
      (∀ μ ∈ run R ss Y, μ.Valid) ∧
      Edge_trace_matches k J t ops Y (compose (run R ss Y) '' Y) ∧
      (∀ i, n ≤ i → i < k - 2 → ∀ q : ℕ, q < 2 ^ (t + k + (k - i - 1) + 1) →
        AgreeOn (compose (run R ss Y) '' Y) (stripes (Par.e k t))
        (rect (κ - Par.w k t - 2 * edgeP k t (i + 1) + edgeP k t 1) (q * edgeD k t (i + 1))
          (edgeP k t (i + 1)) (edgeP k t (i + 1)))) ∧
      AgreeOn (compose (run R ss Y) '' Y) (stripes (Par.e k t))
        (column (κ + Par.w k t - edgeB k t (n + 1)) (κ + Par.w k t - edgeB k t (n + 1) / 2)) ∧
      AgreeOn (compose (run R ss Y) '' Y) (stripes (Par.e k t))
        (column (κ + Par.w k t - edgeB k t 1 / 2) (κ + Par.w k t)) ∧
      (∀ i < n, AgreeOn (compose (run R ss Y) '' Y) (Par.F k J)
        (column (κ + Par.w k t - edgeB k t (i + 1)) (κ + Par.w k t - edgeB k t (i + 1) / 2))) ∧
      (∀ z : TwoTorus, 0 < rep z.1 →
        rep z.1 < κ - Par.w k t - 2 * edgeP k t (k - 2) + edgeP k t 1 →
        compose (run R ss Y) z = z) ∧
      (∀ z : TwoTorus, κ + 2 * Par.w k t + edgeP k t (k - 2) < rep z.1 →
        compose (run R ss Y) z = down (∑ i ∈ Finset.range n, edgeD k t (i + 1)) z) ∧
      AgreeOn (compose (run R ss Y) '' Y) Y {z | 0 < rep z.1 ∧ rep z.1 < κ - Par.w k t ∧
        ∀ i < n, z ∉ Edge_band (κ - Par.w k t - 2 * edgeP k t (i + 1) + edgeP k t 1)
            (2 * edgeP k t (i + 1)) (edgeD k t (i + 1)) (2 ^ (t + k + (k - i - 1) + 1)) ∧
          (∀ j < 11 + k, z ∉ Edge_errL (κ - Par.w k t) (edgeP k t (i + 1)) (edgeP k t (i + 1))
            (2 ^ (11 + k)) (2 ^ (t + k + (k - i - 1) + 1)) j) ∧
          z ∉ column (κ - Par.w k t - edgeB k t (i + 1)) (κ - Par.w k t)} ∧
      AgreeOn (compose (run R ss Y) '' Y)
        {z | up (∑ i ∈ Finset.range n, edgeD k t (i + 1)) z ∈ Y}
        {z | κ + 2 * Par.w k t < rep z.1 ∧ Edge_okR k t κ n z} := by
  obtain ⟨C, hC, hRd⟩ := Edge_round hS h21 h23 h22a
  refine ⟨C, hC, fun k J t ht hk κ hκ0 hκ1 n => ?_⟩
  have hW0 := Edge_w_pos k t
  have hr0 : 0 < edgeP k t 1 := by rw [Edge_P_eq]; exact mul_pos (by positivity) hW0
  have hb1 := Edge_B_nonneg k t 1
  induction n with
  | zero =>
    intro _
    refine ⟨[], by simp, by simp, by simp, by simp, by simp, [], by simp, by simp, by simp, by simp, fun R hRf Y hYs hYk => ?_⟩
    have h0 : compose (run R [] Y) '' Y = Y := by ext z; simp [run, compose]
    rw [h0]
    refine ⟨by simp [run], ⟨trivial, Edge_agree_of_eq_on (fun _ _ => Iff.rfl)⟩, fun i _ hi q hq => hYs i hi q hq,
      Edge_agree_mono hYk (Edge_column_sub le_rfl (by linarith)),
      Edge_agree_mono hYk (Edge_column_sub (by linarith) le_rfl),
      fun i hi => absurd hi (Nat.not_lt_zero _), fun z _ _ => rfl, fun z _ => ?_,
      Edge_agree_of_eq_on fun _ _ => Iff.rfl,
      Edge_agree_of_eq_on fun z _ => by rw [Finset.sum_range_zero, Edge_up_zero]⟩
    simp only [Finset.sum_range_zero, Edge_down_zero]
    rfl
  | succ n ih =>
    intro hn
    obtain ⟨ss, hv, hin, hc, hw, hCalls, ops, hSafe, hGrid, hWidthOps, hArm, hR⟩ := ih (by omega)
    obtain ⟨hbg, hpb, hpr, hDp, heb⟩ := Edge_round_facts k t n (by omega)
    have hPmax : edgeP k t (n + 1) ≤ edgeP k t (k - 2) := Edge_P_mono k t (by omega)
    have hbn := Edge_B_nonneg k t (n + 1)
    obtain ⟨sr, hvr, hinr, hcr, hwr, hCallsr, opsr, hSafeR, hGridR, hWidthOpsR, hArmR, hRr⟩ := hRd k J t ht n (k - n - 1) (by omega) (by omega)
      (Par.w k t) (edgeB k t (n + 1)) (edgeP k t (n + 1)) (edgeP k t 1) (edgeD k t (n + 1)) κ hW0
      (Edge_W1 k t) hbg hpb hpr hDp heb (by linarith) (by linarith)
    refine ⟨ss ++ sr, fun μ h => (List.mem_append.1 h).elim (hv μ) (hvr μ),
      fun S h => (List.mem_append.1 h).elim (hin S) (hinr S), ?_, ?_,
      fun S h => (List.mem_append.1 h).elim (hCalls S) (hCallsr S), ops ++ opsr, ?_, ?_, ?_, ?_, fun R hRf Y hYs hYk => ?_⟩
    · rw [List.map_append, List.sum_append]; push_cast; linarith
    · rw [List.map_append, List.sum_append, hw, hwr, Finset.sum_range_succ]
    · intro op hop
      rcases List.mem_append.1 hop with hop | hop
      · exact hSafe op hop
      · obtain ⟨m, hm⟩ := Edge_D_dvd k t (n + 1) (by omega)
        have hsW : Par.H k t / 2 = ((2 ^ (2 * k + 22) : ℕ) : ℝ) * (2 * Par.w k t) := by
          push_cast
          rw [Edge_H_eq, Edge_rho_eq, Edge_m_eq, show 2 * k + 22 = k + k + 22 by omega,
            pow_add, pow_add]
          ring
        exact hSafeR _ m (2 ^ (2 * k + 22)) hm hsW op hop
    · intro ng E hNG hE hκ op hop
      rcases List.mem_append.1 hop with hop | hop
      · exact hGrid ng E hNG hE hκ op hop
      have hW : Edge_onGrid (Par.e k t / 2) (Par.w k t) := by
        rw [← Edge_arm_width_eq k t]
        exact Edge_onGrid_e _ _
      have hr : Edge_onGrid (Par.e k t / 2) (edgeP k t 1) := by
        rw [Edge_P_eq, ← pow_add]
        norm_num [show (1 + 12 : ℕ) = 13 by decide]
        exact Edge_onGrid_nat_mul 8192 hW
      exact hGridR ng E hNG ((Edge_grid_column_mono (by linarith) (by linarith)).trans hE)
        hκ hW hr op hop
    · rw [List.map_append, List.sum_append, hWidthOps, hWidthOpsR, Finset.sum_range_succ]
    · intro op hop
      rcases List.mem_append.1 hop with hop | hop
      · exact hArm op hop
      · have hb := Edge_B_le k t (n + 1 + 1) (by omega)
        rw [Edge_B_two] at hb
        exact hArmR (by linarith) op hop
    obtain ⟨hV, hTrace, hres, hsup, hkept, hF, hL, hRt, hEL, hER⟩ := hR R hRf Y hYs hYk
    obtain ⟨Y1, hY1⟩ : ∃ Y1, Y1 = compose (run R ss Y) '' Y := ⟨_, rfl⟩
    rw [← hY1] at hEL hER
    obtain ⟨hVr, hTraceR, hPr, hFr, hKr, hLr, hRr, hELr, hERr⟩ := hRr R hRf Y1
      (by rw [hY1]; exact hres n le_rfl (by omega)) (by rw [hY1]; exact hsup)
    have hrun : run R (ss ++ sr) Y = run R ss Y ++ run R sr Y1 := by
      rw [Edge_run_append, ← hY1]
    have himg : compose (run R (ss ++ sr) Y) '' Y = compose (run R sr Y1) '' Y1 := by
      rw [hrun, Edge_image2, ← hY1]
    have hpt : ∀ z, compose (run R (ss ++ sr) Y) z =
        compose (run R sr Y1) (compose (run R ss Y) z) := fun z => by rw [hrun, compose_append]
    have hstrip := (image_outside (compose_aeBij hS _ hVr) hLr hRr Y1).1
    rw [himg]
    refine ⟨fun μ h => ?_, ?_, fun i hi hi2 q hq => ?_, ?_, ?_, fun i hi => ?_, fun z h0 h1 => ?_,
      fun z h => ?_, ?_, ?_⟩
    · rw [hrun] at h
      exact (List.mem_append.1 h).elim (hV μ) (hVr μ)
    · exact Edge_trace_matches_append (by rwa [hY1]) hTraceR
    · have hprev : AgreeOn Y1 (stripes (Par.e k t))
          (rect (κ - Par.w k t - 2 * edgeP k t (i + 1) + edgeP k t 1) (q * edgeD k t (i + 1))
            (edgeP k t (i + 1)) (edgeP k t (i + 1))) := by
        rw [hY1]; exact hres i (by omega) hi2 q hq
      have hPi : edgeP k t (i + 1) ≤ edgeP k t (k - 2) := Edge_P_mono k t (by omega)
      have hP2 : 2 * edgeP k t (n + 1) ≤ edgeP k t (i + 1) := Edge_P_double k t (by omega)
      have hrn : edgeP k t 1 ≤ edgeP k t (n + 1) := Edge_P_mono k t (by omega)
      refine Edge_agree_trans (Edge_agree_mono hstrip fun z hz => ?_) hprev
      exact Edge_rect_strip (by linarith) (by linarith) (by linarith) hz
    · rw [Edge_B_two k t (n + 1), show 2 * edgeB k t (n + 1) / 2 = edgeB k t (n + 1) by ring]
      exact hPr
    · have h1 : edgeB k t 1 ≤ edgeB k t (n + 1) := Edge_B_mono k t (by omega)
      exact hKr _ _ _ (by linarith) (by linarith) (fun m z => Edge_shift_stripes_e k t m z)
        (by rw [hY1]; exact hkept)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · have h1 : 2 * edgeB k t (i + 1) ≤ edgeB k t (n + 1) := by
          rw [← Edge_B_two]; exact Edge_B_mono k t (by omega)
        have h2 := Edge_B_nonneg k t (i + 1)
        exact hKr _ _ _ (by linarith) (by linarith) (fun m z => Edge_shift_stripes_F k J t m ht z)
          (by rw [hY1]; exact hF i h)
      · exact hFr
    · rw [hpt, hL z h0 h1, hLr z h0 (by linarith)]
    · rw [hpt, hRt z h, hRr _ (by show _ < rep z.1; linarith), Edge_down_down,
        Finset.sum_range_succ]
    · -- tex 300, left of the arm: the union of the sets of the rounds
      exact Edge_agree_trans (Edge_agree_mono hELr fun z hz => ⟨hz.1, hz.2.1,
          (hz.2.2 n (Nat.lt_succ_self n)).1, (hz.2.2 n (Nat.lt_succ_self n)).2.1,
          (hz.2.2 n (Nat.lt_succ_self n)).2.2⟩)
        (Edge_agree_mono hEL fun z hz => ⟨hz.1, hz.2.1, fun i hi => hz.2.2 i (by omega)⟩)
    · -- right of the arm: the earlier sets move down with the round
      refine Edge_agree_trans (Edge_agree_mono hERr fun z hz => ⟨hz.1, (Edge_okR_succ.1 hz.2).2⟩)
        (Edge_agree_trans (Edge_agree_mono (Edge_agree_upPre (edgeD k t (n + 1)) hER)
          fun z hz => ⟨hz.1, (Edge_okR_succ.1 hz.2).1⟩) (Edge_agree_of_eq_on fun z _ => ?_))
      show up (∑ i ∈ Finset.range n, edgeD k t (i + 1)) (up (edgeD k t (n + 1)) z) ∈ Y ↔
        up (∑ i ∈ Finset.range (n + 1), edgeD k t (i + 1)) z ∈ Y
      rw [Edge_up_add, Finset.sum_range_succ, add_comm (edgeD k t (n + 1))]

end TwoThirds
