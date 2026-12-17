import TwoThirds.Edge19

/-! # Lemma 3.1, Step 2 at both centers (tex 282-288).

"We fill the core at `c`, and then the core at `c'`, with prepared columns, and finish them. We
describe this at `c`; at `c'` we use the same moves, after the shift by `3H/2` from `c`, which maps
prepared columns to prepared columns" (tex 282). The moves of `core_step` do not depend on the set;
at `c'` the material of Step 1 has been moved down by `H/2` by the core at `c`, so it is asked for at
the heights moved up by `H/2`, which is a multiple of `e`. -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-! ## Helpers -/

/-- `H/2 = 2^(167+8k) e`, so the move up by `H/2` maps `A_e` to itself. -/
theorem Edge_shift_stripes_H (k t : ℕ) (z : TwoTorus) :
    up (Par.H k t / 2) z ∈ stripes (Par.e k t) ↔ z ∈ stripes (Par.e k t) := by
  have hj : Par.H k t / 2 = (((2 ^ (167 + 8 * k) : ℕ) : ℤ) : ℝ) * Par.e k t := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; push_cast; field_simp; ring
  rw [hj]
  exact Edge_up_stripes (M := 2 ^ (t + 2 * k + 7 * (24 + k)))
    (by rw [← Edge_inv_e k t]; exact one_div_mul_cancel (by positivity)) _ z

theorem Edge_up_rect {x y w h c : ℝ} {z : TwoTorus} (hz : z ∈ rect x y w h) :
    up c z ∈ rect x (y + c) w h := by
  obtain ⟨a, b, ⟨h1, h2⟩, ⟨h3, h4⟩, rfl⟩ := exists_of_mem_rect hz
  have e : up c (pt a b) = pt a (b + c) :=
    Prod.ext rfl (by show ((b : ℝ) : UnitAddCircle) + ((c : ℝ) : UnitAddCircle) = ((b + c : ℝ) :
      UnitAddCircle); rw [AddCircle.coe_add])
  rw [e]
  exact pt_mem_rect h1 h2 (by linarith) (by linarith)

/-- A rectangle with left edge `x ≥ X` lies right of `X`. -/
theorem Edge_rect_right {x y s h X : ℝ} (hx : X ≤ x) (hx0 : 0 ≤ x) (hx1 : x + s ≤ 1)
    {z : TwoTorus} (hz : z ∈ rect x y s h) : X < rep z.1 := by
  obtain ⟨a, b, ⟨h1, h2⟩, -, rfl⟩ := exists_of_mem_rect hz
  show X < rep (pt a b).1
  simp only [pt]
  rw [rep_coe_of_mem ⟨by linarith, by linarith⟩]
  linarith

/-- The material of Step 1 at the core `[κ, κ + w]`, prepared at the heights moved up by `s`: the
reserved squares of the rounds and the `4δ` at the right edge of the core. -/
def Edge_prep (k t : ℕ) (κ s : ℝ) (Y : Set TwoTorus) : Prop :=
  (∀ i < k - 2, ∀ q : ℕ, q < 2 ^ (t + k + (k - i - 1) + 1) → AgreeOn Y (stripes (Par.e k t))
    (rect (κ - Par.w k t - 2 * edgeP k t (i + 1) + edgeP k t 1) (q * edgeD k t (i + 1) + s)
      (edgeP k t (i + 1)) (edgeP k t (i + 1)))) ∧
  AgreeOn Y (stripes (Par.e k t)) (column (κ + Par.w k t - edgeB k t 1) (κ + Par.w k t))

/-- Left of the arm of the core `[κ, κ + w]`, off the wrong tiles of its rounds (tex 300). -/
def Edge_okL (k t : ℕ) (κ : ℝ) (z : TwoTorus) : Prop :=
  ∀ i < k - 2, z ∉ Edge_band (κ - Par.w k t - 2 * edgeP k t (i + 1) + edgeP k t 1)
      (2 * edgeP k t (i + 1)) (edgeD k t (i + 1)) (2 ^ (t + k + (k - i - 1) + 1)) ∧
    (∀ j < 11 + k, z ∉ Edge_errL (κ - Par.w k t) (edgeP k t (i + 1)) (edgeP k t (i + 1))
      (2 ^ (11 + k)) (2 ^ (t + k + (k - i - 1) + 1)) j) ∧
    z ∉ column (κ - Par.w k t - edgeB k t (i + 1)) (κ - Par.w k t)

/-! ## Step 2 -/

/-- Step 2 (tex 282-288): `core_step` at the core `[κ, κ + w]`, then at `[κ', κ' + w]`. Both cores
agree with `F` after it; every point left of the reserved columns of the first core is fixed and
every point right of `κ' + 2w + p_{m/4}` moves down by `H`. Off the wrong tiles of tex 300, the
left and right parts of the two centers agree with the set, moved down by `H/2` between the cores
and by `H` right of the second. -/
theorem step_2_spec (hS : SlideAeBij) (h21 : lemma_2_1_statement) (h23 : lemma_2_3_statement)
    (h22a : lemma_2_2_a_statement) : ∃ C > (0 : ℝ), ∀ (k J t : ℕ), t ≤ J + Par.Q k → 3 ≤ k →
    ∀ κ κ' : ℝ, Par.w k t + 2 * edgeP k t (k - 2) ≤ κ →
    κ + 2 * Par.w k t + edgeP k t (k - 2) < κ' - Par.w k t - 2 * edgeP k t (k - 2) + edgeP k t 1 →
    κ' + 2 * Par.w k t + edgeP k t (k - 2) ≤ 1 →
    ∃ ss : List Step, (∀ μ, Step.move μ ∈ ss → μ.Valid) ∧
      (∀ S, Step.call S ∈ ss → IsInput k (t + Par.Q k) S) ∧
      (ss.map Step.cost).sum ≤ C * Par.w k t * (Par.Lambda k : ℝ) ^ 3 ∧
      (ss.map (Step.width k (t + Par.Q k))).sum = 2 * Par.w k t ∧
      (∀ S, Step.call S ∈ ss → Edge_onGrid (Par.e k t / 2) κ →
        Edge_onGrid (Par.e k t / 2) κ' → Edge_alignedCall k t S) ∧
      ∃ ops : List EdgeAction,
      (∀ op ∈ ops, op.ColorSafe k t (Par.H k t / 2) univ) ∧
      (∀ (ng : ℕ) (E : Set TwoTorus), (ng : ℝ) * (Par.e k t / 2) = 1 →
        column (κ - Par.w k t - 2 * edgeP k t (k - 2))
          (κ + 2 * Par.w k t + edgeP k t (k - 2)) ⊆ E →
        column (κ' - Par.w k t - 2 * edgeP k t (k - 2))
          (κ' + 2 * Par.w k t + edgeP k t (k - 2)) ⊆ E →
        Edge_onGrid (Par.e k t / 2) κ → Edge_onGrid (Par.e k t / 2) κ' →
        ∀ op ∈ ops, op.GridSafe k t E) ∧
      ∀ R : Input → Set TwoTorus → List Move, IsRefine k J (t + Par.Q k) R → ∀ Y : Set TwoTorus,
      Edge_prep k t κ 0 Y → Edge_prep k t κ' (Par.H k t / 2) Y →
      (∀ μ ∈ run R ss Y, μ.Valid) ∧
      Edge_trace_matches k J t ops Y (compose (run R ss Y) '' Y) ∧
      AgreeOn (compose (run R ss Y) '' Y) (Par.F k J) (column κ (κ + Par.w k t)) ∧
      AgreeOn (compose (run R ss Y) '' Y) (Par.F k J) (column κ' (κ' + Par.w k t)) ∧
      (∀ z : TwoTorus, 0 < rep z.1 →
        rep z.1 < κ - Par.w k t - 2 * edgeP k t (k - 2) + edgeP k t 1 →
        compose (run R ss Y) z = z) ∧
      (∀ z : TwoTorus, κ' + 2 * Par.w k t + edgeP k t (k - 2) < rep z.1 →
        compose (run R ss Y) z = down (Par.H k t) z) ∧
      (∀ z : TwoTorus, κ + 2 * Par.w k t + edgeP k t (k - 2) < rep z.1 →
        rep z.1 < κ' - Par.w k t - 2 * edgeP k t (k - 2) + edgeP k t 1 →
        compose (run R ss Y) z = down (Par.H k t / 2) z) ∧
      AgreeOn (compose (run R ss Y) '' Y) Y (Edge_armInterior (κ - Par.w k t) κ) ∧
      AgreeOn (compose (run R ss Y) '' Y) {z | up (Par.H k t / 2) z ∈ Y}
        (Edge_armInterior (κ + Par.w k t) (κ + 2 * Par.w k t)) ∧
      AgreeOn (compose (run R ss Y) '' Y) {z | up (Par.H k t / 2) z ∈ Y}
        (Edge_armInterior (κ' - Par.w k t) κ') ∧
      AgreeOn (compose (run R ss Y) '' Y) {z | up (Par.H k t) z ∈ Y}
        (Edge_armInterior (κ' + Par.w k t) (κ' + 2 * Par.w k t)) ∧
      AgreeOn (compose (run R ss Y) '' Y) Y
        {z | 0 < rep z.1 ∧ rep z.1 < κ - Par.w k t ∧ Edge_okL k t κ z} ∧
      AgreeOn (compose (run R ss Y) '' Y) {z | up (Par.H k t / 2) z ∈ Y}
        {z | κ + 2 * Par.w k t < rep z.1 ∧
          rep z.1 < κ' - Par.w k t - 2 * edgeP k t (k - 2) + edgeP k t 1 ∧
          Edge_okR k t κ (k - 2)
            (up (Par.V k * (edgeB k t 1 / 2) / 2 + Par.V k * (Par.w k t / 2) / 2) z)} ∧
      AgreeOn (compose (run R ss Y) '' Y) {z | up (Par.H k t / 2) z ∈ Y}
        {z | κ + 2 * Par.w k t + edgeP k t (k - 2) < rep z.1 ∧ rep z.1 < κ' - Par.w k t ∧
          Edge_okL k t κ' z} ∧
      AgreeOn (compose (run R ss Y) '' Y) {z | up (Par.H k t) z ∈ Y}
        {z | κ' + 2 * Par.w k t < rep z.1 ∧ Edge_okR k t κ' (k - 2)
          (up (Par.V k * (edgeB k t 1 / 2) / 2 + Par.V k * (Par.w k t / 2) / 2) z)} := by
  obtain ⟨C, hC, hc⟩ := core_step hS h21 h23 h22a
  refine ⟨2 * C, by linarith, fun k J t ht hk κ κ' hκ0 hsep hκ1 => ?_⟩
  have hW0 := Edge_w_pos k t
  have hp1 : 0 < edgeP k t 1 := by rw [Edge_P_eq]; exact mul_pos (by positivity) hW0
  have hr1 : edgeP k t 1 ≤ edgeP k t (k - 2) := Edge_P_mono k t (by omega)
  have hb1W : edgeB k t 1 ≤ Par.w k t := Edge_B_le k t 1 (by omega)
  obtain ⟨s1, hv1, hin1, hc1, hw1, hCalls1, ops1, hSafe1, hGrid1, hWidth1, hArm1, hR1⟩ := hc k J t ht hk κ hκ0 (by linarith)
  obtain ⟨s2, hv2, hin2, hc2, hw2, hCalls2, ops2, hSafe2, hGrid2, hWidth2, hArm2, hR2⟩ := hc k J t ht hk κ' (by linarith) hκ1
  refine ⟨s1 ++ s2, fun μ h => (List.mem_append.1 h).elim (hv1 μ) (hv2 μ),
    fun S h => (List.mem_append.1 h).elim (hin1 S) (hin2 S), ?_, ?_,
    fun S h hκ hκ' => (List.mem_append.1 h).elim (fun h => hCalls1 S h hκ) (fun h => hCalls2 S h hκ'),
    ops1 ++ ops2, fun op hop => (List.mem_append.1 hop).elim (hSafe1 op) (hSafe2 op),
    fun ng E hNG hE hE' hκ hκ' op hop =>
      (List.mem_append.1 hop).elim (hGrid1 ng E hNG hE hκ op) (hGrid2 ng E hNG hE' hκ' op),
    fun R hRf Y hP hP' => ?_⟩
  · rw [List.map_append, List.sum_append]; linarith
  · rw [List.map_append, List.sum_append, hw1, hw2]; ring
  obtain ⟨hV1, hTrace1, hF1, hL1, hRt1, hEL1, hER1⟩ := hR1 R hRf Y
    (fun i hi q hq => by simpa only [add_zero] using hP.1 i hi q hq) hP.2
  obtain ⟨Y1, hY1⟩ : ∃ Y1, Y1 = compose (run R s1 Y) '' Y := ⟨_, rfl⟩
  have hO := (image_outside (compose_aeBij hS _ hV1) hL1 hRt1 Y).2
  rw [← hY1] at hF1 hEL1 hER1 hO
  -- the material at `κ'` is still prepared, moved down by `H/2`
  have hq1 : ∀ i < k - 2, ∀ q : ℕ, q < 2 ^ (t + k + (k - i - 1) + 1) →
      AgreeOn Y1 (stripes (Par.e k t))
        (rect (κ' - Par.w k t - 2 * edgeP k t (i + 1) + edgeP k t 1) (q * edgeD k t (i + 1))
          (edgeP k t (i + 1)) (edgeP k t (i + 1))) := fun i hi q hq => by
    have hPi : edgeP k t (i + 1) ≤ edgeP k t (k - 2) := Edge_P_mono k t (by omega)
    have hrn : edgeP k t 1 ≤ edgeP k t (i + 1) := Edge_P_mono k t (by omega)
    refine Edge_agree_trans (Edge_agree_mono hO fun z hz => Edge_rect_right (by linarith)
      (by linarith) (by linarith) hz) (Edge_agree_trans (Edge_agree_mono
        (Edge_agree_upPre (Par.H k t / 2) (hP'.1 i hi q hq)) fun z hz => Edge_up_rect hz)
        (Edge_agree_of_eq_on fun z _ => Edge_shift_stripes_H k t z))
  have hq2 : AgreeOn Y1 (stripes (Par.e k t))
      (column (κ' + Par.w k t - edgeB k t 1) (κ' + Par.w k t)) :=
    Edge_agree_trans (Edge_agree_mono hO fun z hz => by
        have := ((mem_column_iff (by linarith) (by linarith) z).1 hz).1
        show _ < rep z.1; linarith)
      (Edge_agree_trans (Edge_agree_mono (Edge_agree_upPre (Par.H k t / 2) hP'.2)
        fun z hz => hz) (Edge_agree_of_eq_on fun z _ => Edge_shift_stripes_H k t z))
  obtain ⟨hV2, hTrace2, hF2, hL2, hRt2, hEL2, hER2⟩ := hR2 R hRf Y1 hq1 hq2
  have hO2 := (image_outside (compose_aeBij hS _ hV2) hL2 hRt2 Y1).1
  have hrun : run R (s1 ++ s2) Y = run R s1 Y ++ run R s2 Y1 := by
    rw [Edge_run_append, ← hY1]
  have himg : compose (run R (s1 ++ s2) Y) '' Y = compose (run R s2 Y1) '' Y1 := by
    rw [hrun, Edge_image2, ← hY1]
  have hpt : ∀ z, compose (run R (s1 ++ s2) Y) z = compose (run R s2 Y1) (compose (run R s1 Y) z) :=
    fun z => by rw [hrun, compose_append]
  have hH : Par.V k * Par.w k t = Par.H k t := by rw [Edge_H_eq, Edge_rho_eq, Edge_V_eq]; ring
  have hArms1 := Edge_trace_arm_images (J := J) (Y := Y) hArm1
  have hArms2 := Edge_trace_arm_images (J := J) (Y := Y1) hArm2
  rw [hWidth1, hH] at hArms1
  rw [hWidth2, hH] at hArms2
  have ha1 := Edge_agree_trans (Edge_agree_mono hTrace1.2 (subset_univ _)) hArms1.1
  have ha2 := Edge_agree_trans (Edge_agree_mono hTrace1.2 (subset_univ _)) hArms1.2
  rw [← hY1] at ha1 ha2
  have ha3 := Edge_agree_trans (Edge_agree_mono hTrace2.2 (subset_univ _)) hArms2.1
  have ha4 := Edge_agree_trans (Edge_agree_mono hTrace2.2 (subset_univ _)) hArms2.2
  rw [himg]
  refine ⟨fun μ h => ?_, ?_, ?_, hF2, fun z h0 h1 => ?_, fun z h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrun] at h
    exact (List.mem_append.1 h).elim (hV1 μ) (hV2 μ)
  · exact Edge_trace_matches_append (by rwa [hY1]) hTrace2
  · refine Edge_agree_trans (Edge_agree_mono hO2 fun z hz => ?_) hF1
    have := (mem_column_iff (by linarith) (by linarith) z).1 hz
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · rw [hpt, hL1 z h0 h1, hL2 z h0 (by linarith)]
  · rw [hpt, hRt1 z (by linarith), hRt2 _ (by show _ < rep z.1; linarith), Edge_down_down,
      show Par.H k t / 2 + Par.H k t / 2 = Par.H k t by ring]
  · intro z hz₁ hz₂
    rw [hpt, hRt1 z hz₁]
    exact hL2 (down (Par.H k t / 2) z) (by show 0 < rep z.1; linarith) hz₂
  · exact Edge_agree_trans (Edge_agree_mono hO2 fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩) ha1
  · exact Edge_agree_trans (Edge_agree_mono hO2 fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩) ha2
  · exact Edge_agree_trans ha3 (Edge_agree_mono hO fun z hz => by
      show κ + 2 * Par.w k t + edgeP k t (k - 2) < rep z.1
      linarith [hz.1])
  · refine Edge_agree_trans ha4 (Edge_agree_trans (Edge_agree_mono
      (Edge_agree_upPre (Par.H k t / 2) hO) fun z hz => ?_) (Edge_agree_of_eq_on fun z _ => ?_))
    · show κ + 2 * Par.w k t + edgeP k t (k - 2) < rep z.1
      linarith [hz.1]
    · show up (Par.H k t / 2) (up (Par.H k t / 2) z) ∈ Y ↔ up (Par.H k t) z ∈ Y
      rw [Edge_up_add, show Par.H k t / 2 + Par.H k t / 2 = Par.H k t by ring]
  · exact Edge_agree_trans (Edge_agree_mono hO2 fun z hz => ⟨hz.1, by linarith [hz.2.1]⟩) hEL1
  · exact Edge_agree_trans (Edge_agree_mono hO2 fun z hz => ⟨by linarith [hz.1], hz.2.1⟩)
      (Edge_agree_mono hER1 fun z hz => ⟨hz.1, hz.2.2⟩)
  · exact Edge_agree_trans (Edge_agree_mono hEL2 fun z hz => ⟨by linarith [hz.1], hz.2.1, hz.2.2⟩)
      (Edge_agree_mono hO fun z hz => hz.1)
  · refine Edge_agree_trans hER2 (Edge_agree_trans (Edge_agree_mono
      (Edge_agree_upPre (Par.H k t / 2) hO) fun z hz => by show _ < rep z.1; linarith [hz.1])
      (Edge_agree_of_eq_on fun z _ => ?_))
    show up (Par.H k t / 2) (up (Par.H k t / 2) z) ∈ Y ↔ up (Par.H k t) z ∈ Y
    rw [Edge_up_add, show Par.H k t / 2 + Par.H k t / 2 = Par.H k t by ring]

end TwoThirds
