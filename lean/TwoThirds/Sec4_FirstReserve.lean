import TwoThirds.Sec4_ReservePrepare
import TwoThirds.Sec4_ReservePattern
import TwoThirds.Sec4_TrimData

/-!
# Preparing a reserve pair and finishing its left reserve

The left reserve is finished as soon as both reserves have been prepared. The right
reserve stays prepared because the exterior shift is a whole number of periods.
There is one child at index `t + Q`, of active width `g_t`.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

theorem Sec4_g_shift_H (k t : ℕ) :
    Sec4_Mul (Par.H k t) (Par.V k * Par.g k t / 2) := by
  let a := Nat.clog 2 (400 * Par.Lambda k)
  have ha : 2 ≤ a := by
    apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    dsimp [Par.Lambda]
    omega
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le ha
  refine ⟨(2 ^ b : ℕ), ?_⟩
  rw [Par.g]
  change Par.V k * ((2 : ℝ) ^ a * (Par.w k t / 2)) / 2 =
    (((2 ^ b : ℕ) : ℤ) : ℝ) * Par.H k t
  rw [hb, pow_add, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, ← Sec4_Vw]
  norm_num
  ring

/-- The prepare phase for one pair of reserves followed by the finish of its left reserve. -/
theorem Sec4_finishLeftReserveOn (h21 : lemma_2_1_statement) :
    ∃ C > (0 : ℝ), ∀ {k J t : ℕ} {G : Input} {D : Segment} {j : ℕ}
      {flip : Bool} {Y : Set TwoTorus},
      5 ≤ k → t < J → Sec4_GroupInput k t G → D ∈ G → j < 2 * D.n →
      AgreeOn Y (Sec4_orient (Sec4_reserveFlip flip j) (stripes (Par.H k t / 2)))
        (column (Sec4_reserveLeft k t D j) (Sec4_reserveLeft k t D j + Par.g k t)) →
      AgreeOn Y (Sec4_orient (Sec4_reserveFlip flip j) (stripes (Par.H k t / 2)))ᶜ
        (column (Sec4_reserveRight k t D j) (Sec4_reserveRight k t D j + Par.g k t)) →
      ∃ ss : List RStep,
        (∀ μ, RStep.move μ ∈ ss → μ.Valid) ∧
        (∀ u S, RStep.call u S ∈ ss → u = t + Par.Q k ∧
          IsInput k u S ∧ Sec4_Aligned k u S ∧ S.length = 1 ∧
          (∀ E ∈ S, ∀ i < E.n, E.b i = 0) ∧ Par.e k t ≤ activeWidth k u S) ∧
        (ss.map Sec4_stepCost).sum ≤ C * (Par.Lambda k : ℝ) * Sec4_reserveDistance k t D j ∧
        (ss.map (RStep.width k)).sum = Par.g k t ∧
        ∀ R, Sec4_IsRefineAl k J (t + Par.Q k) (R (t + Par.Q k)) →
          let x := Sec4_reserveLeft k t D j
          let x' := Sec4_reserveRight k t D j
          let g := Par.g k t
          let L := column x (x + g)
          let R' := column x' (x' + g)
          let d := Par.V k * g / 2
          let Z := compose (runR R ss Y) '' Y
          Sec4_callsAgree k J R ss Y ∧ (∀ μ ∈ runR R ss Y, μ.Valid) ∧
          Sec4_Exterior x (x' + g) d (runR R ss Y) ∧
          AgreeOn Z (Par.F k J) L ∧ AgreeOn Z (stripes (Par.e k t)) R' ∧
          AgreeOn Z {z | up d z ∈ Y} ((L ∪ R')ᶜ ∩ {z | x + g < rep z.1}) := by
  obtain ⟨C, hC, hfin⟩ := Sec4_finishPrepared
  refine ⟨150 + C, by linarith, ?_⟩
  intro k J t G D j flip Y hk ht hG hD hj hL hR
  let x := Sec4_reserveLeft k t D j
  let x' := Sec4_reserveRight k t D j
  let q := Sec4_reserveDistance k t D j
  let g := Par.g k t
  let Δ := x' - x
  have hg : 0 < g := Sec4_g_pos k t
  obtain ⟨_, hxD, hDr, hholes⟩ := hG.1.2.1 D hD
  have hsmall (i : ℕ) (hi : i < D.n) :
      Sec4_Mul (Par.w k t) (D.b i) ∧ 0 ≤ D.b i ∧ D.b i ≤ Par.rho k t / 1024 :=
    ⟨(hholes i hi).1, (hholes i hi).2.1, (hG.2.2.1 D hD).2 i hi⟩
  have qg : g ≤ q := by
    have ha := (Sec4_dHalf_bounds hsmall hj.le).2.1
    have hb := (Sec4_dHalf_bounds hsmall (by omega : j + 1 ≤ 2 * D.n)).2.1
    dsimp [q, Sec4_reserveDistance, g]
    linarith
  have hΔ : Δ = 2 * q + g := by dsimp [Δ, x, x', q, g, Sec4_reserveRight, Sec4_reserveLeft]; ring
  have hx : 0 ≤ x := by
    have hp := (Sec4_reserve_inside hk hsmall hj).1
    have hc := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (by linarith [Sec4_rho_pos k t] : 0 ≤ Par.rho k t / 2)
    exact (add_nonneg hxD hc).trans hp.le
  have hxx' : x + Δ = x' := by dsimp [Δ]; ring
  have hxd : x' + g ≤ 1 := by
    have hp := (Sec4_reserve_inside hk hsmall hj).2
    have hjN : (j : ℝ) + 1 ≤ 2 * D.n := by exact_mod_cast hj
    change D.left + D.n * Par.rho k t ≤ 1 at hDr
    linarith [mul_le_mul_of_nonneg_right hjN (by linarith [Sec4_rho_pos k t] : 0 ≤ Par.rho k t / 2)]
  have hgap : g ≤ Δ := by rw [hΔ]; linarith
  have hLR : x + g ≤ x' := by linarith
  have hxg : x + g ≤ 1 := by linarith
  have hxg₀ : 0 ≤ x + g := by linarith
  have heg := (Sec4_half_w_mul_e k t).trans (Sec4_g_mul_half_w k t)
  have heρ : Sec4_Mul (Par.rho k (t + Par.Q k)) (Par.e k t) :=
    (show Sec4_Mul (Par.rho k (t + Par.Q k)) (2 * Par.rho k (t + Par.Q k)) from ⟨2, by simp⟩).trans
      (Sec4_rhoQ_e k t)
  have hxa := (heρ.trans (Sec4_half_w_mul_e k t)).trans
    (Sec4_reserve_centers_aligned (hG.2.1 D hD) hsmall hj).1
  obtain ⟨m, hVm, hCm, hEm, hmL, hmR, hmO⟩ := Sec4_prepareReservePair h21 hk hx
    (by rwa [hxx']) hgap (Sec4_reserveFlip flip j) Y hL (by rwa [hxx'])
  rw [hxx'] at hEm hmR hmO
  obtain ⟨p, S, hVp, hCp, hS, hSA, hSL, hSB, hSW, hSmin, _, _, _, hP⟩ :=
    hfin (J := J) (by omega) hg hx hxg heg hxa
  let u := t + Par.Q k
  let sp := Sec4_movesProgram p ++ [RStep.call u S]
  let sm := Sec4_movesProgram m
  refine ⟨sm ++ sp, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ hμ
    simp [sm, sp, Sec4_movesProgram, RStep.move.injEq] at hμ
    exact hμ.elim (hVm μ) (hVp μ)
  · intro v T hT
    simp [sm, sp, Sec4_movesProgram] at hT
    obtain ⟨rfl, rfl⟩ := hT
    exact ⟨rfl, hS, hSA, hSL, hSB, by rwa [hSW]⟩
  · simp only [sm, sp, List.map_append, List.sum_append, Sec4_movesProgram_cost,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Sec4_stepCost, add_zero]
    have hΛ := Cost_one_le_Lambda k
    have h₁ := mul_le_mul_of_nonneg_left qg (show 0 ≤ (Par.Lambda k : ℝ) by linarith)
    have h₂ := mul_le_mul_of_nonneg_left qg (mul_nonneg hC.le (show 0 ≤ (Par.Lambda k : ℝ) by linarith))
    nlinarith [hΔ, hCm, hCp]
  · simp [sm, sp, List.map_append, Sec4_movesProgram_width, RStep.width]
    exact hSW
  · intro R hR
    let Z := compose m '' Y
    obtain ⟨hpA, hpV, hpF, hpE⟩ := hP R Z hR hmL
    have hmr : runR R sm Y = m := by simpa [sm, runR] using Sec4_runR_prepend R [] m Y
    have hma : Sec4_callsAgree k J R sm Y := by
      have h := Sec4_callsAgree_prepend k J R [] m Y
      simpa only [sm, List.append_nil, Sec4_callsAgree] using h.mpr trivial
    simp only [Sec4_callsAgree_append, Sec4_runR_append, hmr, hma, true_and, Sec4_compose_append_image]
    refine ⟨hpA, ?_, ?_, hpF, ?_, ?_⟩
    · intro μ hμ
      exact (List.mem_append.mp hμ).elim (hVm μ) (hpV μ)
    · simpa only [zero_add] using hEm.append (hpE.enlarge le_rfl (by linarith))
    · exact hpE.agreeRight_of_period hpV hxg₀ hLR hxd
        (Sec4_preserve_e (Sec4_prepared_shift_e heg)) hmR
    · have ho := (image_outside (compose_aeBij' _ hpV) hpE.1 hpE.2 Z).2
      have hg' : ∀ z : TwoTorus,
          up (Par.V k * g / 2) z ∈ (column x (x + g) ∪ column x' (x' + g))ᶜ ↔
            z ∈ (column x (x + g) ∪ column x' (x' + g))ᶜ := fun _ => Iff.rfl
      exact Edge_agree_trans (Edge_agree_mono ho inter_subset_right)
        (Edge_agree_mono (Edge_agree_up _ hg' hmO) inter_subset_left)

/-- The reserve pair of a recut cell in a group immediately after mending. -/
theorem Sec4_finishLeftReserve (h21 : lemma_2_1_statement) :
    ∃ C > (0 : ℝ), ∀ {k J t : ℕ} {G : Input} {D : Segment} {j : ℕ}
      {flip : Bool} {Y : Set TwoTorus},
      5 ≤ k → t < J → Sec4_GroupInput k t G → D ∈ G → j < 2 * D.n →
      Sec4_AfterMends k J t G flip Y →
      ∃ ss : List RStep,
        (∀ μ, RStep.move μ ∈ ss → μ.Valid) ∧
        (∀ u S, RStep.call u S ∈ ss → u = t + Par.Q k ∧
          IsInput k u S ∧ Sec4_Aligned k u S ∧ S.length = 1 ∧
          (∀ E ∈ S, ∀ i < E.n, E.b i = 0) ∧ Par.e k t ≤ activeWidth k u S) ∧
        (ss.map Sec4_stepCost).sum ≤ C * (Par.Lambda k : ℝ) * Sec4_reserveDistance k t D j ∧
        (ss.map (RStep.width k)).sum = Par.g k t ∧
        ∀ R, Sec4_IsRefineAl k J (t + Par.Q k) (R (t + Par.Q k)) →
          let x := Sec4_reserveLeft k t D j
          let x' := Sec4_reserveRight k t D j
          let g := Par.g k t
          let L := column x (x + g)
          let R' := column x' (x' + g)
          let d := Par.V k * g / 2
          let Z := compose (runR R ss Y) '' Y
          Sec4_callsAgree k J R ss Y ∧ (∀ μ ∈ runR R ss Y, μ.Valid) ∧
          Sec4_Exterior x (x' + g) d (runR R ss Y) ∧
          AgreeOn Z (Par.F k J) L ∧ AgreeOn Z (stripes (Par.e k t)) R' ∧
          AgreeOn Z {z | up d z ∈ Y} ((L ∪ R')ᶜ ∩ {z | x + g < rep z.1}) := by
  obtain ⟨C, hC, h⟩ := Sec4_finishLeftReserveOn h21
  refine ⟨C, hC, ?_⟩
  intro k J t G D j flip Y hk ht hG hD hj hY
  obtain ⟨hL, hR⟩ := Sec4_reserve_patterns hk hG hY hD hj
  exact h hk ht hG hD hj hL hR

end TwoThirds
