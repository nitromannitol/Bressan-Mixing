import TwoThirds.GroupMendMaps
import TwoThirds.GroupMendLayout

/-!
The mends of a group are the two endpoint exchanges and one exchange for each internal gap.
Their supporting intervals are disjoint. The resulting sequence is an involution almost
everywhere and admits a local reading rule on each interval.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace TwoThirds

open Superexponential (TwoTorus column)

abbrev GroupMend_Piece (G : Input) := Bool ⊕ GroupMend_Gaps G

def GroupMend_low (k t : ℕ) (G : Input) : GroupMend_Piece G → ℝ
  | .inl false => spanLeft G
  | .inl true => spanRight k t G - Par.rho k t / 4
  | .inr i => GroupMend_gapL k t G i - Par.rho k t / 4

def GroupMend_high (k t : ℕ) (G : Input) : GroupMend_Piece G → ℝ
  | .inl false => spanLeft G + Par.rho k t / 4
  | .inl true => spanRight k t G
  | .inr i => GroupMend_gapR G i + Par.rho k t / 4

def GroupMend_pieceMap (k t : ℕ) (G : Input) : GroupMend_Piece G → TwoTorus → TwoTorus
  | .inl side => GroupMend_endMap (Par.H k t) (Par.rho k t / 4)
      (GroupMend_low k t G (.inl side)) side (2 ^ (t + k))
  | .inr i => GroupMend_gapMap (Par.H k t) (Par.rho k t / 4)
      (GroupMend_gapL k t G i) (GroupMend_gapR G i)

def GroupMend_pieceCost (k t : ℕ) (G : Input) : GroupMend_Piece G → ℝ
  | .inl _ => 2 * Par.H k t
  | .inr i => 20 * (GroupMend_gapR G i - GroupMend_gapL k t G i)

theorem GroupMend_span_width {k t : ℕ} {G : Input} (hG : IsInput k t G) :
    spanLeft G + Par.rho k t ≤ spanRight k t G := by
  obtain ⟨D, hD, _, _, hL, _⟩ := GroupMend_spanEnds hG.1 k t
  rw [← hL]
  exact (GroupMend_segment_width hG hD).trans ((GroupMend_span_bounds hG).2.2 _ hD).2

theorem GroupMend_piece_bounds {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    (i : GroupMend_Piece G) :
    spanLeft G ≤ GroupMend_low k t G i ∧ GroupMend_high k t G i ≤ spanRight k t G := by
  have hW := GroupMend_span_width hG.1
  have hρ := Sec4_rho_pos k t
  rcases i with b | i
  · cases b <;> simp only [GroupMend_low, GroupMend_high] <;> constructor <;> linarith
  · obtain ⟨h0, h1, _, _⟩ := GroupMend_gap_bounds hG i
    simp only [GroupMend_low, GroupMend_high]
    constructor <;> linarith

theorem GroupMend_piece_sep {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    {i j : GroupMend_Piece G} (hij : i ≠ j) :
    GroupMend_high k t G i ≤ GroupMend_low k t G j ∨
      GroupMend_high k t G j ≤ GroupMend_low k t G i := by
  have hW := GroupMend_span_width hG.1
  have hρ := Sec4_rho_pos k t
  rcases i with i | i <;> rcases j with j | j
  · cases i <;> cases j
    · exact (hij rfl).elim
    · left; simp only [GroupMend_low, GroupMend_high]; linarith
    · right; simp only [GroupMend_low, GroupMend_high]; linarith
    · exact (hij rfl).elim
  · obtain ⟨h0, h1, _, _⟩ := GroupMend_gap_bounds hG j
    cases i <;> simp only [GroupMend_low, GroupMend_high]
    · left; linarith
    · right; linarith
  · obtain ⟨h0, h1, _, _⟩ := GroupMend_gap_bounds hG i
    cases j <;> simp only [GroupMend_low, GroupMend_high]
    · right; linarith
    · left; linarith
  · have hne : i ≠ j := fun eq => hij (congrArg Sum.inr eq)
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (GroupMend_gap_gap hG.1 h)
    · exact Or.inr (GroupMend_gap_gap hG.1 h)

theorem GroupMend_piece_program {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    (i : GroupMend_Piece G) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧ totalCost ms ≤ GroupMend_pieceCost k t G i ∧
      (∀ z ∉ column (GroupMend_low k t G i) (GroupMend_high k t G i), compose ms z = z) ∧
      compose ms =ᵐ[volume] GroupMend_pieceMap k t G i := by
  let H := Par.H k t
  let a := Par.rho k t / 4
  have hH : 0 < H := Sec4_H_pos k t
  have hρ := Sec4_rho_pos k t
  have ha : 0 < a := by dsimp [a]; positivity
  have haH : a ≤ H / 4 := by dsimp [a, H]; rw [Sec4_H_mrho]; nlinarith [Cost_one_le_m k]
  have hN : ((2 ^ (t + k) : ℕ) : ℝ) * H = 1 := by
    dsimp [H]; rw [Sec4_H_pow, Nat.cast_pow, Nat.cast_ofNat]; field_simp
  have hM : 0 < (2 ^ k : ℕ) := by positivity
  have he : H = 4 * ((2 ^ k : ℕ) : ℝ) * a := by
    dsimp [H, a]; rw [Sec4_H_mrho, Par.m, Nat.cast_pow, Nat.cast_ofNat]; ring
  rcases i with b | i
  · obtain ⟨ms, hv, hc, hfix, hae⟩ :=
      GroupMend_end_moves hH ha haH hN (x := GroupMend_low k t G (.inl b)) b
    refine ⟨ms, fun μ hμ => (hv μ hμ).2, hc, ?_, hae⟩
    cases b
    · exact hfix
    · simpa only [a, GroupMend_low, GroupMend_high, sub_add_cancel] using hfix
  · have ⟨hl, hr, hgap, _⟩ := GroupMend_gap_bounds hG i
    have ⟨hL, hR, _⟩ := GroupMend_span_bounds hG.1
    obtain ⟨ms, hv, hc, hfix, hae⟩ :=
      GroupMend_gap_moves ha hM he hN hgap (by dsimp [a]; linarith) (by dsimp [a]; linarith)
    exact ⟨ms, fun μ hμ => (hv μ hμ).2, hc, hfix, hae⟩

theorem GroupMend_piece_involutive {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    (i : GroupMend_Piece G) : Function.Involutive (GroupMend_pieceMap k t G i) := by
  rcases i with b | i
  · apply GroupMend_endMap_involutive (Sec4_H_pos k t)
    rw [Sec4_H_pow, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  · have ⟨hl, hr, hgap, _⟩ := GroupMend_gap_bounds hG i
    have ⟨hL, hR, _⟩ := GroupMend_span_bounds hG.1
    have hρ := Sec4_rho_pos k t
    exact GroupMend_gapMap_involutive (by positivity) (by linarith) hgap (by linarith)

theorem GroupMend_piece_fix {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    (i : GroupMend_Piece G) {z : TwoTorus} (hz : z ∉ GroupMend_band
      (GroupMend_low k t G i) (GroupMend_high k t G i)) : GroupMend_pieceMap k t G i z = z := by
  have hρ := Sec4_rho_pos k t
  have ⟨hL, hR, _⟩ := GroupMend_span_bounds hG.1
  have ⟨ha, hb⟩ := GroupMend_piece_bounds hG i
  rcases i with b | i
  · have ha' := hL.trans ha
    have hb' := hb.trans hR
    cases b
    · exact GroupMend_endMap_fix ha' hb' false _ hz
    · apply GroupMend_endMap_fix ha' (by simpa [GroupMend_low, GroupMend_high] using hb') true _
      simpa [GroupMend_low, GroupMend_high] using hz
  · obtain ⟨_, _, hgap, _⟩ := GroupMend_gap_bounds hG i
    exact GroupMend_gapMap_fix (by positivity) hgap hz

theorem GroupMend_pieces_cost (k t : ℕ) (G : Input) :
    ∑ i : GroupMend_Piece G, GroupMend_pieceCost k t G i =
      4 * Par.H k t + 20 * Sec4_groupGapWidth k t G := by
  rw [Fintype.sum_sum_type]
  have hEnds : (∑ b : Bool, GroupMend_pieceCost k t G (.inl b)) = 4 * Par.H k t := by
    simp [GroupMend_pieceCost]
    ring
  rw [hEnds]
  congr 1
  simp only [GroupMend_pieceCost, ← Finset.mul_sum, Sec4_groupGapWidth]
  congr 1
  let L := G.zip G.tail
  change (∑ i : Fin L.length, ((L[i.val]).2.left - (L[i.val]).1.right k t)) = _
  rw [← List.sum_ofFn]
  congr 1
  change List.ofFn ((fun p : Segment × Segment => p.2.left - p.1.right k t) ∘
    fun i : Fin L.length => L[i.val]) = _
  rw [← List.map_ofFn, List.ofFn_getElem]

/-- The full set of group mends, with a local rule for reading the transported set. -/
theorem GroupMend_program {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G) (X : Set TwoTorus) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧
      Sec4_Exterior (spanLeft G) (spanRight k t G) 0 ms ∧
      totalCost ms ≤ 4 * Par.H k t + 20 * Sec4_groupGapWidth k t G ∧
      ∀ᵐ z : TwoTorus, (z ∈ compose ms '' X ↔ compose ms z ∈ X) ∧
        (∀ i : GroupMend_Piece G, z ∈ GroupMend_band (GroupMend_low k t G i) (GroupMend_high k t G i) →
          compose ms z = GroupMend_pieceMap k t G i z) ∧
        ((∀ i : GroupMend_Piece G, z ∉ GroupMend_band (GroupMend_low k t G i) (GroupMend_high k t G i)) →
          compose ms z = z) := by
  choose ms hv hc hfix hae using GroupMend_piece_program hG
  let L : List (GroupMend_Piece G) := Finset.univ.toList
  let B (i : GroupMend_Piece G) := GroupMend_band (GroupMend_low k t G i) (GroupMend_high k t G i)
  let M := L.flatMap ms
  have hL (i : GroupMend_Piece G) : i ∈ L := by simp [L]
  have hv' : ∀ μ ∈ M, μ.Valid := fun μ hμ =>
    let ⟨i, _, hi⟩ := List.mem_flatMap.1 hμ
    hv i μ hi
  have hmap (i : GroupMend_Piece G) : MapsTo (GroupMend_pieceMap k t G i) (B i) (B i) := by
    intro z hz
    by_contra! hnot
    have he := GroupMend_piece_fix hG i hnot
    rw [GroupMend_piece_involutive hG i z] at he
    exact hnot (by rwa [← he])
  have hd : L.Pairwise fun i j => Disjoint (B i) (B j) := by
    refine (Finset.nodup_toList _).imp ?_
    intro i j hne
    rw [disjoint_left]
    intro z hz hz'
    have h1 := hz.1
    have h2 := hz.2
    have h3 := hz'.1
    have h4 := hz'.2
    rcases GroupMend_piece_sep hG hne with h | h <;> linarith
  have he := GroupMend_parallel L B (GroupMend_pieceMap k t G) ms hd
    (fun i _ => hv i) (fun i _ => hmap i) (fun i _ _ hz => GroupMend_piece_fix hG i hz) (fun i _ => hae i)
  have he' : ∀ᵐ z : TwoTorus, (∀ i, z ∈ B i → compose M z = GroupMend_pieceMap k t G i z) ∧
      ((∀ i, z ∉ B i) → compose M z = z) :=
    he.mono fun _ hz => ⟨fun i => hz.1 i (hL i), fun hn => hz.2 fun i _ => hn i⟩
  have hinv : ∀ᵐ z : TwoTorus, compose M (compose M z) = z := by
    filter_upwards [he', (MovesM_compose_mp M hv').quasiMeasurePreserving.ae he'] with z hz hz'
    by_cases h : ∃ i, z ∈ B i
    · obtain ⟨i, hi⟩ := h
      have ep := hz.1 i hi
      have ep' := hz'.1 i (ep.symm ▸ hmap i hi)
      rw [ep', ep, GroupMend_piece_involutive hG i]
    · have hn := not_exists.1 h
      rw [hz.2 hn, hz.2 hn]
  refine ⟨M, hv', ?_, ?_, ?_⟩
  · have ⟨hl, hr, _⟩ := GroupMend_span_bounds hG.1
    apply Sec4_Exterior.of_fix hl hr
    intro z hz
    apply GroupMend_fixed L ms z
    intro i _
    apply hfix
    rintro ⟨u, hu, he⟩
    obtain ⟨hi0, hi1⟩ := GroupMend_piece_bounds hG i
    exact hz ⟨u, ⟨hi0.trans hu.1, hu.2.trans hi1⟩, he⟩
  · rw [← GroupMend_pieces_cost]
    unfold M
    rw [totalCost_flatMap, ← List.sum_toFinset _ (Finset.nodup_toList _)]
    simpa [L] using Finset.sum_le_sum (s := (Finset.univ : Finset (GroupMend_Piece G))) (fun i _ => hc i)
  · filter_upwards [GroupMend_image_read hv' hinv X, he'] with z hz ha
    exact ⟨hz, ha⟩

end TwoThirds
