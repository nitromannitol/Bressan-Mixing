import TwoThirds.EdgeStep3Columns

/-! # The two arm finishes interleaved with the correction exchanges -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

def Edge_leftArm (κ w : ℝ) : Set TwoTorus := column (κ - w) κ
def Edge_core (κ w : ℝ) : Set TwoTorus := column κ (κ + w)
def Edge_rightArm (κ w : ℝ) : Set TwoTorus := column (κ + w) (κ + 2 * w)

/-- Every horizontal phase preserves the two arms and the core as sets up
to null sets. It can still use permutation squares that intersect them. -/
def Edge_arms_unchanged (κ w : ℝ) (ms : List Move) : Prop :=
  ∀ Y : Set TwoTorus,
    AgreeOn (compose ms '' Y) Y (Edge_leftArm κ w) ∧
    AgreeOn (compose ms '' Y) Y (Edge_core κ w) ∧
    AgreeOn (compose ms '' Y) Y (Edge_rightArm κ w)

/-- The exterior effects of the two arm finishes, before and after the
middle exchange. -/
def Edge_arm_finish_images (κ w H : ℝ) (Z1 Z2 Z3 Z4 : Set TwoTorus) : Prop :=
  AgreeOn Z2 Z1 {z | 0 < rep z.1 ∧ rep z.1 < κ - w} ∧
  AgreeOn Z2 {z | up (H / 2) z ∈ Z1} {z | κ < rep z.1} ∧
  AgreeOn Z4 Z3 {z | 0 < rep z.1 ∧ rep z.1 < κ + w} ∧
  AgreeOn Z4 {z | up (H / 2) z ∈ Z3} {z | κ + 2 * w < rep z.1}

set_option maxHeartbeats 600000 in
/-- The program between arm preparation and the end of Step 3. Its two
children consume the full arms, and the three exchange phases preserve
their patterns until each finish executes. -/
theorem Edge_arm_program (h23 : lemma_2_3_statement) :
    ∃ C > (0 : ℝ), ∀ k J t : ℕ, 3 ≤ k → t < J → ∀ κ : ℝ,
    let w := Par.w k t
    let H := Par.H k t
    w ≤ κ → κ + 2 * w ≤ 1 →
    ∀ before middle after : List Move, (∀ μ ∈ before ++ middle ++ after, μ.Valid) →
    Edge_arms_unchanged κ w before → Edge_arms_unchanged κ w middle → Edge_arms_unchanged κ w after →
    ∃ ss : List Step, (∀ μ, Step.move μ ∈ ss → μ.Valid) ∧
      (∀ S, Step.call S ∈ ss → IsInput k (t + Par.Q k) S) ∧
      (∀ S, Step.call S ∈ ss → Edge_onGrid (Par.e k t / 2) κ → Edge_alignedCall k t S) ∧
      (ss.map (Step.width k (t + Par.Q k))).sum = 2 * w ∧
      (ss.map Step.cost).sum ≤ totalCost (before ++ middle ++ after) + C * (Par.Lambda k : ℝ) * w ∧
      ∀ R, IsRefine k J (t + Par.Q k) R → ∀ Y : Set TwoTorus,
        AgreeOn Y (stripes (Par.e k t)) (Edge_leftArm κ w) →
        AgreeOn Y (Par.F k J) (Edge_core κ w) →
        AgreeOn Y (stripes (Par.e k t)) (Edge_rightArm κ w) →
        (∀ μ ∈ run R ss Y, μ.Valid) ∧
        AgreeOn (compose (run R ss Y) '' Y) (Par.F k J) (column (κ - w) (κ + 2 * w)) ∧
        (∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < κ - w →
          (∀ ms ∈ [before, middle, after], compose ms z = z) →
          compose (run R ss Y) z = z) ∧
        (∀ z : TwoTorus, κ + 2 * w < rep z.1 →
          (∀ ms ∈ [before, middle, after], ∀ z', z'.1 = z.1 → compose ms z' = z') →
          compose (run R ss Y) z = down H z) ∧
        ∃ Z2 Z4 : Set TwoTorus,
          Edge_arm_finish_images κ w H (compose before '' Y) Z2 (compose middle '' Z2) Z4 ∧
          compose (run R ss Y) '' Y = compose after '' Z4 := by
  obtain ⟨C, hC, hfin⟩ := Edge_finish_arm h23
  refine ⟨2 * C, by linarith, fun k J t hk ht κ => ?_⟩
  dsimp only
  intro hκ₀ hκ₁ before middle after hv hbefore hmiddle hafter
  let w := Par.w k t
  let L := Par.Lambda k
  let left := κ - w
  let right := κ + w
  have hw : 0 < w := Edge_w_pos k t
  have heqL : left + w = κ := by dsimp [left]; ring
  have heqR : right + w = κ + 2 * w := by dsimp [right]; ring
  obtain ⟨msL, ncL, hvL, hcL, hInL, hwL, -, hL⟩ :=
    hfin k J t (by omega) left (by dsimp [left, w]; linarith) (by rw [heqL]; linarith)
  obtain ⟨msR, ncR, hvR, hcR, hInR, hwR, -, hR⟩ :=
    hfin k J t (by omega) right (by dsimp [right, w]; linarith) (by rw [heqR]; exact hκ₁)
  let sL := msL.map Step.move ++ [Step.call [bareSegment left ncL]]
  let sR := msR.map Step.move ++ [Step.call [bareSegment right ncR]]
  let ss := before.map Step.move ++ sL ++ middle.map Step.move ++ sR ++ after.map Step.move
  have hcalls (S : Input) (h : Step.call S ∈ ss) :
      S = [bareSegment left ncL] ∨ S = [bareSegment right ncR] := by
    simpa [ss, sL, sR] using h
  refine ⟨ss, ?_, fun S h => ?_, fun S h hκ => ?_, ?_, ?_,
    fun R hRf Y hY₁ hYC hY₂ => ?_⟩
  · intro μ hμ
    have hh : μ ∈ before ++ middle ++ after ∨ μ ∈ msL ∨ μ ∈ msR := by
      simp [ss, sL, sR] at hμ
      simp only [List.mem_append]
      tauto
    rcases hh with h | h | h
    exacts [hv μ h, hvL μ h, hvR μ h]
  · rcases hcalls S h with rfl | rfl
    exacts [hInL, hInR]
  · have hwidth : Par.e k t * ((2 ^ (144 + 6 * k) : ℕ) : ℝ) = w := Edge_arm_width_eq k t
    have hgrid : Edge_onGrid (Par.e k t / 2) w := by
      rw [← hwidth]
      exact Edge_onGrid_e _ _
    rcases hcalls S h with rfl | rfl
    · exact Edge_bare_call_grid (Edge_onGrid_sub hκ hgrid) Nat.one_le_two_pow (hwL.trans hwidth.symm)
    · exact Edge_bare_call_grid (Edge_onGrid_add hκ hgrid) Nat.one_le_two_pow (hwR.trans hwidth.symm)
  · simp only [ss, sL, sR, List.map_append, List.sum_append, Edge_moves_width, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Step.width, hwL, hwR]
    ring
  · simp only [ss, sL, sR, List.map_append, List.sum_append, Edge_moves_cost, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Step.cost, totalCost_append]
    have hLC : C * (L : ℝ) * w + C * (L : ℝ) * w = 2 * C * (Par.Lambda k : ℝ) * Par.w k t := by
      dsimp [L, w]
      ring
    rw [← hLC]
    linarith
  let Z1 := compose before '' Y
  have hZ1L := Edge_agree_trans (hbefore Y).1 hY₁
  have hZ1C := Edge_agree_trans (hbefore Y).2.1 hYC
  have hZ1R := Edge_agree_trans (hbefore Y).2.2 hY₂
  let Z2 := compose (Edge_fin R msL left ncL Z1) '' Z1
  obtain ⟨hVL, hFL, hLLp, hLRp, hLL, hLR⟩ :=
    hL R hRf Z1 (by rw [heqL]; exact hZ1L)
  rw [heqL] at hFL hLR hLRp
  have hZ2C : AgreeOn Z2 (Par.F k J) (Edge_core κ w) :=
    Edge_finish_keep_right (by linarith : 0 ≤ κ) le_rfl (by linarith) hLR hZ1C (Edge_F_shift_H k J t ht)
  have hZ2R : AgreeOn Z2 (stripes (Par.e k t)) (Edge_rightArm κ w) :=
    Edge_finish_keep_right (by linarith : 0 ≤ κ) (by linarith) hκ₁ hLR hZ1R (Edge_shift_stripes_H k t)
  let Z3 := compose middle '' Z2
  have hZ3L := Edge_agree_trans (hmiddle Z2).1 hFL
  have hZ3C := Edge_agree_trans (hmiddle Z2).2.1 hZ2C
  have hZ3R := Edge_agree_trans (hmiddle Z2).2.2 hZ2R
  let Z4 := compose (Edge_fin R msR right ncR Z3) '' Z3
  obtain ⟨hVR, hFR, hRLp, hRRp, hRL, hRR⟩ :=
    hR R hRf Z3 (by rw [heqR]; exact hZ3R)
  rw [heqR] at hFR hRR hRRp
  have hZ4L : AgreeOn Z4 (Par.F k J) (Edge_leftArm κ w) :=
    Edge_finish_agree_left (by dsimp [w]; linarith) (by dsimp [right]; linarith)
      (by dsimp [right, w]; linarith) hRL hZ3L
  have hZ4C : AgreeOn Z4 (Par.F k J) (Edge_core κ w) :=
    Edge_finish_agree_left (by linarith) le_rfl (by dsimp [right, w]; linarith) hRL hZ3C
  have runEq : run R ss Y = before ++ Edge_fin R msL left ncL Z1 ++ middle ++
      Edge_fin R msR right ncR Z3 ++ after := by
    have tail (X : Set TwoTorus) : run R (after.map Step.move) X = after := by
      simpa [run] using Edge_run_moves R [] after X
    simp only [ss, List.append_assoc]
    rw [Edge_run_moves]
    change before ++ run R (sL ++ _) Z1 = _
    rw [Edge_run_append]
    change before ++ (Edge_fin R msL left ncL Z1 ++ run R (middle.map Step.move ++ _) Z2) = _
    rw [Edge_run_moves]
    change before ++ (Edge_fin R msL left ncL Z1 ++ (middle ++ run R (sR ++ _) Z3)) = _
    rw [Edge_run_append, tail]
    rfl
  have imageEq : compose (run R ss Y) '' Y = compose after '' Z4 := by
    rw [runEq, Edge_image2, Edge_image2, Edge_image2, Edge_image2]
  refine ⟨?_, ?_, ?_, ?_, ⟨Z2, Z4, ⟨hLL, hLR, hRL, hRR⟩, imageEq⟩⟩
  · intro μ hμ
    rw [runEq] at hμ
    simp only [List.mem_append] at hμ
    rcases hμ with (((h | h) | h) | h) | h
    · exact hv μ (by simp [h])
    · exact hVL μ h
    · exact hv μ (by simp [h])
    · exact hVR μ h
    · exact hv μ (by simp [h])
  · rw [imageEq]
    exact Edge_column_cat (Edge_column_cat (Edge_agree_trans (hafter Z4).1 hZ4L)
      (Edge_agree_trans (hafter Z4).2.1 hZ4C)) (Edge_agree_trans (hafter Z4).2.2 hFR)
  · intro z h0 hz hfix
    rw [runEq, compose_append, compose_append, compose_append, compose_append,
      hfix before (by simp), hLLp z h0 hz, hfix middle (by simp),
      hRLp z h0 (by dsimp [left, right] at *; linarith), hfix after (by simp)]
  · intro z hz hfix
    rw [runEq, compose_append, compose_append, compose_append, compose_append,
      hfix before (by simp) z rfl, hLRp z (by linarith),
      hfix middle (by simp) (down (Par.H k t / 2) z) rfl,
      hRRp _ (by exact hz), hfix after (by simp) (down (Par.H k t / 2) (down (Par.H k t / 2) z)) rfl,
      Edge_down_down, show Par.H k t / 2 + Par.H k t / 2 = Par.H k t by ring]

end TwoThirds
