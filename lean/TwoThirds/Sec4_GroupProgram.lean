import TwoThirds.Sec4_GroupBudget
import TwoThirds.Sec4_Span

/-!
# Assembling the program of one group

The edge, slide-and-mend and gather phases run in their paper order, and the final
call is on the recut group of index `t + 1`. The phase widths give the exact width
of the actual children in this part of the refinement program.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- A phase using only finish calls at the prescribed index. -/
structure Sec4_FinishPhase (k t : ℕ) (G : Input)
    (R : ℕ → Input → Set TwoTorus → List Move) (X : Set TwoTorus)
    (B cost : ℝ) (ss : List RStep) : Prop where
  child : ∀ u S, RStep.call u S ∈ ss → u = t + Par.Q k ∧
    IsInput k u S ∧ Sec4_Aligned k u S ∧ S.length = 1 ∧ Par.e k t ≤ activeWidth k u S
  width : (ss.map (RStep.width k)).sum = B
  own : (ss.map Sec4_stepCost).sum ≤ cost
  valid : ∀ μ ∈ runR R ss X, μ.Valid
  exterior : Sec4_Exterior (spanLeft G) (spanRight k t G) (Par.V k * B / 2) (runR R ss X)

def Sec4_EdgesPhase : Prop :=
  ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ {k J t : ℕ} {G : Input}
    {R : ℕ → Input → Set TwoTorus → List Move} {X : Set TwoTorus},
    k₀ ≤ k → t < J → Sec4_GroupInput k t G → Agrees k J t G X →
    Sec4_IsRefineAl k J (t + Par.Q k) (R (t + Par.Q k)) →
    (∀ T Y, IsInput k (t + Par.Q k) T → Sec4_Aligned k (t + Par.Q k) T →
      ∀ μ ∈ R (t + Par.Q k) T Y, μ.Valid) →
    ∃ ss flip, Sec4_FinishPhase k t G R X (Sec4_edgesWidth k t G)
      (C * (Par.w k t * (Par.Lambda k : ℝ) ^ 3 * ChargeCells G)) ss ∧
      Sec4_AfterEdges k J t G flip (compose (runR R ss X) '' X)

def Sec4_MendPhase : Prop :=
  ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ k J t : ℕ, k₀ ≤ k → t < J →
    ∀ (G : Input) (flip : Bool) (X : Set TwoTorus), Sec4_GroupInput k t G →
    Sec4_AfterEdges k J t G flip X →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧
      Sec4_Exterior (spanLeft G) (spanRight k t G) 0 ms ∧
      Sec4_AfterMends k J t G flip (compose ms '' X) ∧
      totalCost ms ≤ C * ((spanRight k t G - spanLeft G) / Par.m k +
        Par.H k t + Sec4_groupGapWidth k t G)

def Sec4_GatherPhase : Prop :=
  ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ {k J t : ℕ} {G : Input}
    {R : ℕ → Input → Set TwoTorus → List Move} {X : Set TwoTorus} {flip : Bool},
    k₀ ≤ k → t < J → Sec4_GroupInput k t G → Sec4_AfterMends k J t G flip X →
    Sec4_IsRefineAl k J (t + Par.Q k) (R (t + Par.Q k)) →
    ∃ ss, Sec4_FinishPhase k t G R X (Sec4_reservesWidth k t G)
      (C * ((Par.Lambda k : ℝ) * Sec4_reserveDistanceSum k t G)) ss ∧
      Agrees k J (t + 1) (Sec4_nextGroup k t G) (compose (runR R ss X) '' X)

/-- The next group has exactly the original horizontal span. -/
theorem Sec4_nextGroup_span (k t : ℕ) (G : Input) :
    spanLeft (Sec4_nextGroup k t G) = spanLeft G ∧
      spanRight k (t + 1) (Sec4_nextGroup k t G) = spanRight k t G := by
  constructor
  · simp only [spanLeft, Sec4_nextGroup, List.map_map, Function.comp_def, Sec4_nextSegment]
  · simp only [spanRight, Sec4_nextGroup, List.map_map, Function.comp_def, Sec4_nextSegment_right]

theorem Sec4_finishPhase_next_nil {k t : ℕ} {ss : List RStep}
    (h : ∀ u S, RStep.call u S ∈ ss → u = t + Par.Q k) :
    ss.filterMap (ChargeNext t) = [] := by
  have hQ : Par.Q k ≠ 1 := by simp [Sec4_Q_eq]
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have ht := ih (fun u S hS => h u S (List.mem_cons_of_mem _ hS))
    cases s with
    | move μ => exact ht
    | call u S =>
      have hu := h u S List.mem_cons_self
      have hn : u ≠ t + 1 := by omega
      simpa [ChargeNext, hn] using ht

theorem Sec4_finishCharge_le_width {k t : ℕ} {ss : List RStep}
    (h : ∀ u S, RStep.call u S ∈ ss → IsInput k u S) :
    (ss.map (ChargeFinish k t)).sum ≤ (ss.map (RStep.width k)).sum := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    have ht := ih (fun u S hS => h u S (List.mem_cons_of_mem _ hS))
    cases s with
    | move μ => simpa [ChargeFinish, RStep.width] using ht
    | call u S =>
      have hu := h u S List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, ChargeFinish, RStep.width]
      split
      · exact add_le_add (ChargeHoles_le hu) ht
      · exact add_le_add (Sec4_activeWidth_nonneg hu) ht

theorem Sec4_movesProgram_finishCharge (k t : ℕ) (ms : List Move) :
    ((Sec4_movesProgram ms).map (ChargeFinish k t)).sum = 0 := by
  induction ms with
  | nil => rfl
  | cons μ ms ih => simpa [Sec4_movesProgram, ChargeFinish] using ih

structure Sec4_GroupProgram (C : ℝ) (k J t : ℕ) (G : Input)
    (R : ℕ → Input → Set TwoTorus → List Move) (X : Set TwoTorus) (ss : List RStep) : Prop where
  child : ∀ u T, RStep.call u T ∈ ss → IsInput k u T ∧ Sec4_Aligned k u T ∧
    (u = t + 1 ∨ (u = t + Par.Q k ∧ T.length = 1 ∧ Par.e k t ≤ activeWidth k u T))
  width : (ss.map (RStep.width k)).sum = activeWidth k t G
  retained : ss.filterMap (ChargeNext t) = [Sec4_nextGroup k t G]
  initial : (ss.map (ChargeFinish k t)).sum ≤ ChargeBirth k t G
  own : (ss.map Sec4_stepCost).sum ≤ C * ChargeGroup k t G
  valid : ∀ μ ∈ runR R ss X, μ.Valid
  finish : PropA k J t G X (runR R ss X)
  exterior : PropB k t G (runR R ss X)

theorem Sec4_group_program (hEdges : Sec4_EdgesPhase) (hMend : Sec4_MendPhase)
    (hGather : Sec4_GatherPhase) :
    ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ {k J t : ℕ} {G : Input}
      {R : ℕ → Input → Set TwoTorus → List Move} {X : Set TwoTorus},
      k₀ ≤ k → t < J → Sec4_GroupInput k t G → Agrees k J t G X →
      (∀ u, t < u → u ≤ J + Par.Q k → Sec4_IsRefineAl k J u (R u)) →
      (∀ T Y, IsInput k (t + Par.Q k) T → Sec4_Aligned k (t + Par.Q k) T →
        ∀ μ ∈ R (t + Par.Q k) T Y, μ.Valid) →
      ∃ ss, Sec4_GroupProgram C k J t G R X ss := by
  obtain ⟨Cₑ, hpₑ, kₑ, hedges⟩ := hEdges
  obtain ⟨Cₘ, hpₘ, kₘ, hmend⟩ := hMend
  obtain ⟨Cg, hpg, kg, hgather⟩ := hGather
  let C := Cₑ + 2 * Cₘ + 3212 * Cg
  refine ⟨C, by dsimp [C]; positivity, max 5 (max kₑ (max kₘ kg)), ?_⟩
  intro k J t G R X hk ht hG hX hR hvalid
  have hkₑ : kₑ ≤ k := by omega
  have hkₘ : kₘ ≤ k := by omega
  have hkg : kg ≤ k := by omega
  have hQ : 1 < Par.Q k := by simp [Sec4_Q_eq]
  have hR' := hR (t + Par.Q k) (by omega) (by omega)
  obtain ⟨se, flip, he, hE⟩ := hedges hkₑ ht hG hX hR' hvalid
  let Y := compose (runR R se X) '' X
  obtain ⟨m, hmV, hmE, hM, hmC⟩ := hmend k J t hkₘ ht G flip Y hG hE
  let Z := compose m '' Y
  obtain ⟨sg, hg, hG'⟩ := hgather hkg ht hG hM hR'
  let G' := Sec4_nextGroup k t G
  have hIn : IsInput k (t + 1) G' :=
    Sec4_nextGroup_input (by omega) hG.1 (fun D hD => (hG.2.2.1 D hD).2)
  have hAl : Sec4_Aligned k (t + 1) G' := Sec4_nextGroup_aligned hG.2.1
  let W := compose (runR R sg Z) '' Z
  let l := R (t + 1) G' W
  obtain ⟨hlV, hlA, hlB⟩ := hR (t + 1) (by omega) (by omega) G' W hIn hAl hG'
  obtain ⟨hl, hr⟩ := Sec4_nextGroup_span k t G
  unfold PropA at hlA
  unfold PropB at hlB
  change spanLeft G' = spanLeft G at hl
  change spanRight k (t + 1) G' = spanRight k t G at hr
  rw [hl, hr] at hlA hlB
  let sm := Sec4_movesProgram m
  let sn := [RStep.call (t + 1) G']
  have hmR : runR R sm Y = m := by simpa [sm, runR] using Sec4_runR_prepend R [] m Y
  have hnR : runR R sn W = l := by simp [sn, l, runR]
  have hmRun : runR R (se ++ sm) X = runR R se X ++ m := by
    rw [Sec4_runR_append]
    change runR R se X ++ runR R sm Y = _
    rw [hmR]
  have hmImage : compose (runR R (se ++ sm) X) '' X = Z := by
    rw [hmRun, Sec4_compose_append_image]
  have hgRun : runR R ((se ++ sm) ++ sg) X = (runR R se X ++ m) ++ runR R sg Z := by
    rw [Sec4_runR_append, hmImage, hmRun]
  have hgImage : compose (runR R ((se ++ sm) ++ sg) X) '' X = W := by
    rw [hgRun, Sec4_compose_append_image, Sec4_compose_append_image]
  have hRun : runR R (((se ++ sm) ++ sg) ++ sn) X =
      ((runR R se X ++ m) ++ runR R sg Z) ++ l := by
    rw [Sec4_runR_append, hgImage, hgRun, hnR]
  have hbal := Sec4_group_widths k t G fun D hD => (hG.2.2.1 D hD).1
  have hqneq : t + 1 ≠ t + Par.Q k := by omega
  refine ⟨((se ++ sm) ++ sg) ++ sn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u T hu
    simp only [List.mem_append] at hu
    rcases hu with ((hu | hu) | hu) | hu
    · have ⟨ht, hI, hA, hL, hW⟩ := he.child u T hu
      exact ⟨hI, hA, Or.inr ⟨ht, hL, hW⟩⟩
    · simp [sm, Sec4_movesProgram] at hu
    · have ⟨ht, hI, hA, hL, hW⟩ := hg.child u T hu
      exact ⟨hI, hA, Or.inr ⟨ht, hL, hW⟩⟩
    · simp [sn] at hu
      obtain ⟨rfl, rfl⟩ := hu
      exact ⟨hIn, hAl, Or.inl rfl⟩
  · simp only [List.map_append, List.sum_append, sm, sn, Sec4_movesProgram_width, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, RStep.width, add_zero, he.width, hg.width]
    linarith
  · simp only [List.filterMap_append, sm, sn]
    rw [Sec4_finishPhase_next_nil (fun u S hS => (he.child u S hS).1),
      Sec4_finishPhase_next_nil (fun u S hS => (hg.child u S hS).1)]
    simp [Sec4_movesProgram, ChargeNext, List.filterMap_map, G']
  · have h1 := Sec4_finishCharge_le_width (t := t) (fun u T hT => (he.child u T hT).2.1)
    have h2 := Sec4_finishCharge_le_width (t := t) (fun u T hT => (hg.child u T hT).2.1)
    rw [he.width] at h1
    rw [hg.width] at h2
    simp only [List.map_append, List.sum_append, sm, sn, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, ChargeFinish, if_neg hqneq, add_zero]
    rw [Sec4_movesProgram_finishCharge, add_zero]
    exact (add_le_add h1 h2).trans (Sec4_group_finish_width_le k t G)
  · simp only [List.map_append, List.sum_append, sm, sn, Sec4_movesProgram_cost,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Sec4_stepCost, add_zero]
    have hρ := (Sec4_rho_pos k t).le
    have hm := Cost_one_le_m k
    have hgap := Sec4_groupGapWidth_nonneg hG.1
    have hgap' := div_le_self hgap hm
    have hpass := Sec4_reserveDistanceCost_le hG.1
    have hs := Sec4_groupSpan_width k t G hG.1.1
    rw [hs, add_div, ← div_mul_eq_mul_div] at hmC
    have hcells := ChargeCells_nonneg G
    have hA := mul_nonneg (div_nonneg hρ (zero_le_one.trans hm)) hcells
    have hB : 0 ≤ Par.w k t * (Par.Lambda k : ℝ) ^ 3 * ChargeCells G :=
      mul_nonneg (mul_nonneg (Sec4_w_pos k t).le (pow_nonneg (Nat.cast_nonneg _) _)) hcells
    have hD : 0 ≤ (Par.Lambda k : ℝ) * ChargeHoles G :=
      mul_nonneg (Nat.cast_nonneg _) (Sec4_chargeHoles_nonneg hG.1)
    have hH := (Sec4_H_pos k t).le
    have h₁ : Par.w k t * (Par.Lambda k : ℝ) ^ 3 * ChargeCells G ≤ ChargeGroup k t G := by
      unfold ChargeGroup
      linarith only [hA, hD, hH, hgap]
    have h₂ : Par.rho k t / Par.m k * ChargeCells G + Sec4_groupGapWidth k t G / Par.m k +
        Par.H k t + Sec4_groupGapWidth k t G ≤ 2 * ChargeGroup k t G := by
      unfold ChargeGroup
      linarith only [hA, hB, hD, hH, hgap']
    have h₃ : (Par.Lambda k : ℝ) * Sec4_reserveDistanceSum k t G ≤ 3212 * ChargeGroup k t G := by
      unfold ChargeGroup
      linarith only [hpass, hA, hD, hH, hgap]
    dsimp [C]
    nlinarith only [he.own, hmC, hg.own, mul_le_mul_of_nonneg_left h₁ hpₑ.le,
      mul_le_mul_of_nonneg_left h₂ hpₘ.le, mul_le_mul_of_nonneg_left h₃ hpg.le]
  · rw [hRun]
    intro μ hμ
    simp only [List.mem_append] at hμ
    rcases hμ with ((hμ | hμ) | hμ) | hμ
    · exact he.valid μ hμ
    · exact hmV μ hμ
    · exact hg.valid μ hμ
    · exact hlV μ hμ
  · unfold PropA
    rw [hRun]
    simpa only [Sec4_compose_append_image] using hlA
  · rw [hRun]
    have hlB' : Sec4_Exterior (spanLeft G) (spanRight k t G)
        (Par.V k * activeWidth k (t + 1) G' / 2) l := hlB
    have hh := ((he.exterior.append hmE).append hg.exterior).append hlB'
    have hs : Par.V k * Sec4_edgesWidth k t G / 2 + 0 +
          Par.V k * Sec4_reservesWidth k t G / 2 +
          Par.V k * activeWidth k (t + 1) G' / 2 =
        Par.V k * activeWidth k t G / 2 := by
      linear_combination (Par.V k / 2) * hbal
    rw [hs] at hh
    exact hh

end TwoThirds
