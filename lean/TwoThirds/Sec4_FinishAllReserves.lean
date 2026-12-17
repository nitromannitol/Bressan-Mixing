import TwoThirds.PlaceData
import TwoThirds.Sec4_PrepareAll
import TwoThirds.Sec4_ReserveRemainder

/-!
# Finishing all right reserves

After the compressions, the other colors of the recut cells already have their
final positions. Complete the prepared suffixes and obtain the exact entry
state for the last two column exchanges per cell.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

def Sec4_recutColumn (k t : ℕ) (p : Segment × ℕ) : Set TwoTorus :=
  column (Sec4_recutLeft k t p.1 p.2) (Sec4_recutLeft k t p.1 (p.2 + 1))

def Sec4_centerColumn (k t : ℕ) (p : Segment × ℕ) : Set TwoTorus :=
  let l := Sec4_recutCenter k t p.1 p.2
  let d := dHalf (Par.w k t) p.1.n p.1.b (p.2 + 1)
  column (l - d) (l + d)

def Sec4_rightCursor (k t : ℕ) (p : Segment × ℕ) (n : ℕ) : ℝ :=
  Sec4_reserveRight k t p.1 p.2 + n * (2 * Par.w k t)

theorem Sec4_rightCursor_bounds {k t : ℕ} {p : Segment × ℕ} {n : ℕ} (hn : n ≤ 4 * Par.Lambda k) :
    Sec4_reserveRight k t p.1 p.2 ≤ Sec4_rightCursor k t p n ∧
      Sec4_rightCursor k t p n ≤ Sec4_reserveRight k t p.1 p.2 + Par.g k t := by
  have hw := (Sec4_w_pos k t).le
  have hΛ := Cost_one_le_Lambda k
  have hΛw := mul_le_mul_of_nonneg_right hΛ hw
  have hn' : (n : ℝ) ≤ 4 * (Par.Lambda k : ℝ) := by exact_mod_cast hn
  have hu := mul_le_mul_of_nonneg_right hn' (by linarith : 0 ≤ 2 * Par.w k t)
  unfold Sec4_rightCursor
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by linarith)),
    by nlinarith only [Sec4_g_lower k t, hΛw, hw, hu]⟩

theorem Sec4_centerColumn_subcell {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    {p : Segment × ℕ} (hp : p ∈ Sec4_recutCells G) :
    Sec4_centerColumn k t p ⊆ Sec4_recutColumn k t p := by
  obtain ⟨hD, hj⟩ := Sec4_mem_recutCells.mp hp
  have h := (Sec4_dHalf_bounds (Sec4_group_halfWidths hG hD) (by omega : p.2 + 1 ≤ 2 * p.1.n)).2.2
  have hρ := Sec4_rho_pos k t
  apply Sec4_column_mono
  · rw [Sec4_recutLeft_center]
    linarith
  · rw [Sec4_recutLeft_succ, Sec4_recutLeft_center]
    linarith

structure Sec4_RightReserveState (k J t : ℕ) (G : Input) (flip : Bool)
    (counts : Segment × ℕ → ℕ) (done : List (Segment × ℕ)) (X : Set TwoTorus) : Prop where
  gaps : Sec4_finishedGaps k J t G X
  center : ∀ p ∈ Sec4_recutCells G, AgreeOn X (Par.F k J) (Sec4_centerColumn k t p)
  left : ∀ p ∈ Sec4_recutCells G, AgreeOn X (Par.F k J) (Sec4_leftReserveColumn k t p)
  ordinary : ∀ p ∈ Sec4_recutCells G, AgreeOn X (Sec4_recutColor k t p.1 flip)
    (Sec4_recutColumn k t p \ (Sec4_centerColumn k t p ∪ Sec4_reserveColumns k t p))
  finished : ∀ p ∈ done, AgreeOn X (Par.F k J) (Sec4_rightReserveColumn k t p)
  pending : ∀ p ∈ Sec4_recutCells G, p ∉ done →
    let x := Sec4_reserveRight k t p.1 p.2
    let a := Sec4_rightCursor k t p (counts p)
    AgreeOn X (Par.F k J) (column x a) ∧ AgreeOn X (stripes (Par.e k t)) (column a (x + Par.g k t))

theorem Sec4_RightReserveState.placeReady {k J t : ℕ} {G : Input} {flip : Bool}
    {counts : Segment × ℕ → ℕ} {done : List (Segment × ℕ)} {X : Set TwoTorus}
    (h : Sec4_RightReserveState k J t G flip counts done X)
    (hall : ∀ p ∈ Sec4_recutCells G, p ∈ done) : PlaceReady k J t G flip X := by
  refine ⟨h.gaps, ?_⟩
  intro D hD j hj
  have hm : (D, j) ∈ Sec4_recutCells G := Sec4_mem_recutCells.mpr ⟨hD, hj⟩
  refine ⟨h.center (D, j) hm, h.left (D, j) hm, h.finished (D, j) (hall _ hm), ?_⟩
  simpa only [Sec4_recutColumn, Sec4_recutColor, Sec4_centerColumn, Sec4_reserveColumns,
    Sec4_leftReserveColumn, Sec4_rightReserveColumn, Prod.fst, Prod.snd, union_assoc] using
    h.ordinary (D, j) hm

theorem Sec4_RightReserveState.afterFinish {k J t : ℕ} {G : Input} {flip : Bool}
    (hk : 5 ≤ k) (ht : t ≤ J + Par.Q k) (hG : Sec4_GroupInput k t G)
    {counts : Segment × ℕ → ℕ} (hc : ∀ p ∈ Sec4_recutCells G, counts p ≤ 4 * Par.Lambda k)
    {done : List (Segment × ℕ)} (hd : ∀ p ∈ done, p ∈ Sec4_recutCells G)
    {p : Segment × ℕ} (hp : p ∈ Sec4_recutCells G) {X : Set TwoTorus} {ms : List Move}
    (hX : Sec4_RightReserveState k J t G flip counts done X)
    (hv : ∀ μ ∈ ms, μ.Valid)
    (he : Sec4_Exterior (Sec4_rightCursor k t p (counts p)) (Sec4_reserveRight k t p.1 p.2 + Par.g k t)
      (Par.V k * (Par.g k t - counts p * (2 * Par.w k t)) / 2) ms)
    (hF : AgreeOn (compose ms '' X) (Par.F k J) (Sec4_rightReserveColumn k t p)) :
    Sec4_RightReserveState k J t G flip counts (p :: done) (compose ms '' X) := by
  have he' := he.enlarge (Sec4_rightCursor_bounds (hc p hp)).1 le_rfl
  have keep {E P : Set TwoTorus} (hE : E ⊆ (Sec4_rightReserveColumn k t p)ᶜ)
      (hEp : Sec4_VerticalPeriodic (Par.H k t) E) (hPp : Sec4_VerticalPeriodic (Par.H k t) P)
      (hX : AgreeOn X P E) : AgreeOn (compose ms '' X) P E :=
    he'.preserve_off_column hv hE hEp hPp Sec4_reserve_shift_of_cursor hX
  have hf := Sec4_periodic_F ht
  have avoid {q : Segment × ℕ} (hq : q ∈ Sec4_recutCells G) (hne : q ≠ p) :
      Sec4_reserveColumns k t q ⊆ (Sec4_rightReserveColumn k t p)ᶜ := fun z hz hr =>
    (Set.disjoint_left.mp (Sec4_reserves_disjoint hk hG hq hp hne)) hz (Or.inr hr)
  have cellAvoid {q : Segment × ℕ} (hq : q ∈ Sec4_recutCells G) (hne : q ≠ p) :
      Sec4_recutColumn k t q ⊆ (Sec4_rightReserveColumn k t p)ᶜ :=
    (Sec4_otherCell_avoid_reserves hk hG hp hq hne).trans (compl_subset_compl.mpr subset_union_right)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun q hq => keep
      ((Sec4_reserves_avoid_gap hk hG hp hq).trans (compl_subset_compl.mpr subset_union_right))
      (Sec4_periodic_column _ _ _) hf (hX.gaps q hq)
  · intro q hq
    by_cases h : q = p
    · subst q
      have hs : Sec4_centerColumn k t p ⊆ (Sec4_rightReserveColumn k t p)ᶜ := by
        intro z hz hr
        obtain ⟨hD, hj⟩ := Sec4_mem_recutCells.mp hp
        obtain ⟨_, hx, hy, _⟩ := hG.1.2.1 p.1 hD
        have hsmall := Sec4_group_halfWidths hG hD
        have hρ := Sec4_rho_pos k t
        have hg := Sec4_g_pos k t
        have hdp := (Sec4_dHalf_bounds hsmall (by omega : p.2 + 1 ≤ 2 * p.1.n)).2
        obtain ⟨hlo, hhi⟩ := Sec4_recutLeft_bounds (k := k) (t := t) hj
        have ⟨_, _, _, _, _, _, hR, _, hright, _⟩ := Sec4_movedHalves_bounds hk hsmall hj
        rw [Sec4_recutLeft_center] at hlo
        have hl₀ : 0 ≤ Sec4_recutCenter k t p.1 p.2 -
            dHalf (Par.w k t) p.1.n p.1.b (p.2 + 1) := by linarith [hdp.2]
        have hr₀ : 0 ≤ Sec4_reserveRight k t p.1 p.2 := by linarith [hdp.1]
        have hr₁ := hR.trans_le (hhi.trans hy)
        have hc₁ : Sec4_recutCenter k t p.1 p.2 +
            dHalf (Par.w k t) p.1.n p.1.b (p.2 + 1) ≤ 1 := by linarith
        have hzr := (Sec4_column_rep_iff hr₀ hr₁ z).mp hr
        exact Edge_not_mem_column hl₀ hc₁ (Or.inr (by linarith [hzr.1])) hz
      exact keep hs (Sec4_periodic_column _ _ _) hf (hX.center p hp)
    · exact keep ((Sec4_centerColumn_subcell hG hq).trans (cellAvoid hq h))
        (Sec4_periodic_column _ _ _) hf (hX.center q hq)
  · intro q hq
    by_cases h : q = p
    · subst q
      exact keep (Sec4_reserveLeft_avoidRight hk hG hp) (Sec4_periodic_column _ _ _) hf (hX.left p hp)
    · exact keep (subset_union_left.trans (avoid hq h)) (Sec4_periodic_column _ _ _) hf (hX.left q hq)
  · intro q hq
    have hE : (Sec4_recutColumn k t q \ (Sec4_centerColumn k t q ∪ Sec4_reserveColumns k t q)) ⊆
        (Sec4_rightReserveColumn k t p)ᶜ := by
      by_cases h : q = p
      · subst q
        exact fun z hz he => hz.2 (Or.inr (Or.inr he))
      · exact sdiff_subset.trans (cellAvoid hq h)
    exact keep hE ((Sec4_periodic_column _ _ _).diff
      ((Sec4_periodic_column _ _ _).union (Sec4_periodic_reserveColumns k t q)))
      (Sec4_periodic_recutChecker k t q.1.left flip) (hX.ordinary q hq)
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hF
    by_cases h : q = p
    · subst q
      exact hF
    · exact keep (subset_union_right.trans (avoid (hd q hq) h))
        (Sec4_periodic_column _ _ _) hf (hX.finished q hq)
  · intro q hq hnot
    have hne : q ≠ p := fun h => hnot (List.mem_cons.mpr (Or.inl h))
    obtain ⟨hpre, hsuf⟩ := hX.pending q hq (fun h => hnot (List.mem_cons_of_mem _ h))
    obtain ⟨ha, hb⟩ := Sec4_rightCursor_bounds (hc q hq)
    have hq' := subset_union_right.trans (avoid hq hne)
    exact ⟨keep ((Sec4_column_mono le_rfl hb).trans hq') (Sec4_periodic_column _ _ _) hf hpre,
      keep ((Sec4_column_mono ha le_rfl).trans hq') (Sec4_periodic_column _ _ _)
        (Sec4_periodic_prepared k t) hsuf⟩

end TwoThirds
