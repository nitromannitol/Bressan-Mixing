import TwoThirds.GroupMendGapEffect
import TwoThirds.GroupMendEndEffect
import TwoThirds.GroupMendSplit

/-!
On a segment, a mend changes only an outgoing strip. The other points read from the same
segment after the slide. For an outgoing strip next to a gap the read is instead in the
adjacent segment's bordering strip.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace TwoThirds

open Superexponential (TwoTorus)

theorem GroupMend_regular_mend_fixed {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    {D : Segment} (hD : D ∈ G) {z w : TwoTorus} (hz : z ∈ GroupMend_band D.left (D.right k t))
    (hs : if z ∈ rowsR (Par.H k t) then D.left < rep z.1 - Par.rho k t / 4
      else rep z.1 + Par.rho k t / 4 < D.right k t)
    (hpiece : ∀ i : GroupMend_Piece G,
      z ∈ GroupMend_band (GroupMend_low k t G i) (GroupMend_high k t G i) →
        w = GroupMend_pieceMap k t G i z)
    (hfix : (∀ i : GroupMend_Piece G,
      z ∉ GroupMend_band (GroupMend_low k t G i) (GroupMend_high k t G i)) → w = z) : w = z := by
  by_cases h : ∃ i : GroupMend_Piece G,
      z ∈ GroupMend_band (GroupMend_low k t G i) (GroupMend_high k t G i)
  · obtain ⟨i, hi⟩ := h
    rw [hpiece i hi]
    let a := Par.rho k t / 4
    let H := Par.H k t
    have ha : 0 < a := div_pos (Sec4_rho_pos k t) (by norm_num)
    change (if z ∈ rowsR H then D.left < rep z.1 - a
      else rep z.1 + a < D.right k t) at hs
    have ⟨hd0, hd1⟩ := (GroupMend_span_bounds hG.1).2.2 D hD
    have hN : ((2 ^ (t + k) : ℕ) : ℝ) * H = 1 := by
      dsimp [H]; rw [Sec4_H_pow, Nat.cast_pow, Nat.cast_ofNat]; field_simp
    have hH : 0 < H := Sec4_H_pos k t
    rcases i with side | i
    · cases side
      · by_cases hr : z ∈ rowsR H
        · have hc : rep z.1 < spanLeft G + a := hi.2
          rw [if_pos hr] at hs
          linarith
        · exact GroupMend_endMap_fix_other_rows hH hN false (by simp [hr])
      · by_cases hr : z ∈ rowsR H
        · exact GroupMend_endMap_fix_other_rows hH hN true (by simp [hr])
        · have hc : spanRight k t G - a < rep z.1 := hi.1
          rw [if_neg hr] at hs
          linarith
    · let L := GroupMend_gapL k t G i
      let R := GroupMend_gapR G i
      have ⟨_, _, hgap, _⟩ := GroupMend_gap_bounds hG i
      change a ≤ R - L at hgap
      have hnear := GroupMend_gap_near_segment hG.1 hD hz i hi
      change GroupMend_gapMap H a L R z = z
      rcases hnear with hD' | hD'
      · have hx : rep z.1 < L := by simpa only [L, GroupMend_gapL, ← hD'] using hz.2
        have hsafe : z ∉ rowsR H → rep z.1 < L - a := by
          intro hr
          rw [if_neg hr] at hs
          have e : L = D.right k t := by dsimp [L, GroupMend_gapL]; rw [← hD']
          rw [e]; linarith
        by_cases hr : z ∈ rowsR H
        · simp [GroupMend_gapMap, hr, swapColumns, hx.not_gt, show ¬R < rep z.1 by linarith]
        · simp [GroupMend_gapMap, hr, swapColumns, (hsafe hr).not_gt,
            show ¬R - a < rep z.1 by linarith]
      · have hx : R < rep z.1 := by simpa only [R, GroupMend_gapR, ← hD'] using hz.1
        have hsafe : z ∈ rowsR H → R + a < rep z.1 := by
          intro hr
          rw [if_pos hr] at hs
          have e : R = D.left := by dsimp [R, GroupMend_gapR]; rw [← hD']
          rw [e]; linarith
        by_cases hr : z ∈ rowsR H
        · simp [GroupMend_gapMap, hr, swapColumns, (hsafe hr).not_gt,
            show ¬rep z.1 < L + a by linarith]
        · simp [GroupMend_gapMap, hr, swapColumns, show R - a + a = R by ring,
            show L - a + a = L by ring, show ¬rep z.1 < L by linarith, hx.not_gt]
  · exact hfix (not_exists.1 h)

theorem GroupMend_regular_source {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    {D : Segment} (hD : D ∈ G) {z : TwoTorus} (hz : z ∈ GroupMend_band D.left (D.right k t))
    (hs : if z ∈ rowsR (Par.H k t) then D.left < rep z.1 - Par.rho k t / 4
      else rep z.1 + Par.rho k t / 4 < D.right k t) :
    let H := Par.H k t
    let a := Par.rho k t / 4
    let p := GroupMend_source H a z
    p.2 = z.2 ∧ p ∈ GroupMend_band D.left (D.right k t) ∧
      (∀ {flip : Bool} {X : Set TwoTorus},
        z ∈ GroupMend_read (spanLeft G) (spanRight k t G) H a flip X ↔ p ∈ X) ∧
      (if z ∈ rowsR H then rep p.1 = rep z.1 - a else rep p.1 = rep z.1 + a) := by
  let H := Par.H k t
  let a := Par.rho k t / 4
  let p := GroupMend_source H a z
  have ha : 0 < a := div_pos (Sec4_rho_pos k t) (by norm_num)
  change (if z ∈ rowsR H then D.left < rep z.1 - a
    else rep z.1 + a < D.right k t) at hs
  change p.2 = z.2 ∧ p ∈ GroupMend_band D.left (D.right k t) ∧
    (∀ {flip : Bool} {X : Set TwoTorus},
      z ∈ GroupMend_read (spanLeft G) (spanRight k t G) H a flip X ↔ p ∈ X) ∧
    (if z ∈ rowsR H then rep p.1 = rep z.1 - a else rep p.1 = rep z.1 + a)
  have ⟨hl, hr, hspan⟩ := GroupMend_span_bounds hG.1
  have ⟨hL, hR⟩ := hspan D hD
  have hx0 := hz.1
  have hx1 := hz.2
  by_cases h : z ∈ rowsR H
  · rw [if_pos h] at hs
    simp only [p, GroupMend_source, if_pos h]
    have hc := GroupMend_sub_coords (z := z) (d := a) (by linarith) (by linarith)
    exact ⟨hc.2, ⟨by rw [hc.1]; exact hs, by rw [hc.1]; linarith⟩,
      GroupMend_read_inside_R h (hL.trans_lt hs), hc.1⟩
  · rw [if_neg h] at hs
    simp only [p, GroupMend_source, if_neg h]
    have hc := GroupMend_add_coords (z := z) (d := a) (by linarith) (by linarith)
    exact ⟨hc.2, ⟨by rw [hc.1]; linarith, by rw [hc.1]; exact hs⟩,
      GroupMend_read_inside_L h (hs.trans_le hR), hc.1⟩

theorem GroupMend_segment_left_gap_source {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    (i : GroupMend_Gaps G) {z : TwoTorus}
    (hz : z ∈ GroupMend_band (GroupMend_gapR G i) (GroupMend_gapR G i + Par.rho k t / 4))
    (hr : z ∈ rowsR (Par.H k t)) :
    let Y := GroupMend_gapR G i
    let X := GroupMend_gapL k t G i
    let a := Par.rho k t / 4
    let w := GroupMend_pieceMap k t G (.inr i) z
    let p := w - pt a 0
    p = z + pt (-(Y - X) - a) 0 ∧ p.2 = z.2 ∧ p ∈ GroupMend_band (X - a) X ∧ w ∈ GroupMend_band (spanLeft G) (spanRight k t G) ∧
      ∀ {flip : Bool} {S : Set TwoTorus},
        w ∈ GroupMend_read (spanLeft G) (spanRight k t G) (Par.H k t) a flip S ↔ p ∈ S := by
  let Y := GroupMend_gapR G i
  let X := GroupMend_gapL k t G i
  let a := Par.rho k t / 4
  let w := GroupMend_pieceMap k t G (.inr i) z
  let p := w - pt a 0
  change p = z + pt (-(Y - X) - a) 0 ∧ p.2 = z.2 ∧ p ∈ GroupMend_band (X - a) X ∧
    w ∈ GroupMend_band (spanLeft G) (spanRight k t G) ∧
    ∀ {flip : Bool} {S : Set TwoTorus},
      w ∈ GroupMend_read (spanLeft G) (spanRight k t G) (Par.H k t) a flip S ↔ p ∈ S
  have ha : 0 < a := div_pos (Sec4_rho_pos k t) (by norm_num)
  obtain ⟨hl, hr', hg, _⟩ := GroupMend_gap_bounds hG i
  obtain ⟨h0, h1, _⟩ := GroupMend_span_bounds hG.1
  have he : w = z - pt (Y - X) 0 := GroupMend_gapMove_toLeft hg hz.1 hz.2 hr
  have hz0 := hz.1
  have hz1 := hz.2
  change Y < rep z.1 at hz0
  change rep z.1 < Y + a at hz1
  change spanLeft G + 2 * a ≤ X - a at hl
  change Y + a ≤ spanRight k t G - 2 * a at hr'
  change a ≤ Y - X at hg
  have hw := GroupMend_sub_coords (z := z) (d := Y - X) (by linarith) (by linarith)
  rw [← he] at hw
  have hp := GroupMend_sub_coords (z := w) (d := a) (by rw [hw.1]; linarith) (by rw [hw.1]; linarith)
  refine ⟨?_, hp.2.trans hw.2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · dsimp [p]
    rw [he, sub_sub, ← pt_add, add_zero, ← grp_pt_neg]
    rw [show -(Y - X + a) = -(Y - X) - a by ring]
  · rw [hp.1, hw.1]; linarith
  · rw [hp.1, hw.1]; linarith
  · rw [hw.1]; linarith
  · rw [hw.1]; linarith
  · exact GroupMend_read_inside_R ((GroupMend_horizontal_rows hw.2).2 hr) (by rw [hw.1]; linarith)

theorem GroupMend_segment_right_gap_source {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    (i : GroupMend_Gaps G) {z : TwoTorus}
    (hz : z ∈ GroupMend_band (GroupMend_gapL k t G i - Par.rho k t / 4) (GroupMend_gapL k t G i))
    (hr : z ∉ rowsR (Par.H k t)) :
    let Y := GroupMend_gapR G i
    let X := GroupMend_gapL k t G i
    let a := Par.rho k t / 4
    let w := GroupMend_pieceMap k t G (.inr i) z
    let p := w + pt a 0
    p = z + pt (Y - X + a) 0 ∧ p.2 = z.2 ∧ p ∈ GroupMend_band Y (Y + a) ∧ w ∈ GroupMend_band (spanLeft G) (spanRight k t G) ∧
      ∀ {flip : Bool} {S : Set TwoTorus},
        w ∈ GroupMend_read (spanLeft G) (spanRight k t G) (Par.H k t) a flip S ↔ p ∈ S := by
  let Y := GroupMend_gapR G i
  let X := GroupMend_gapL k t G i
  let a := Par.rho k t / 4
  let w := GroupMend_pieceMap k t G (.inr i) z
  let p := w + pt a 0
  change p = z + pt (Y - X + a) 0 ∧ p.2 = z.2 ∧ p ∈ GroupMend_band Y (Y + a) ∧
    w ∈ GroupMend_band (spanLeft G) (spanRight k t G) ∧
    ∀ {flip : Bool} {S : Set TwoTorus},
      w ∈ GroupMend_read (spanLeft G) (spanRight k t G) (Par.H k t) a flip S ↔ p ∈ S
  have ha : 0 < a := div_pos (Sec4_rho_pos k t) (by norm_num)
  obtain ⟨hl, hr', hg, _⟩ := GroupMend_gap_bounds hG i
  obtain ⟨h0, h1, _⟩ := GroupMend_span_bounds hG.1
  have he : w = z + pt (Y - X) 0 := GroupMend_gapMove_toRight hg hz.1 hz.2 hr
  have hz0 := hz.1
  have hz1 := hz.2
  change X - a < rep z.1 at hz0
  change rep z.1 < X at hz1
  change spanLeft G + 2 * a ≤ X - a at hl
  change Y + a ≤ spanRight k t G - 2 * a at hr'
  change a ≤ Y - X at hg
  have hw := GroupMend_add_coords (z := z) (d := Y - X) (by linarith) (by linarith)
  rw [← he] at hw
  have hp := GroupMend_add_coords (z := w) (d := a) (by rw [hw.1]; linarith) (by rw [hw.1]; linarith)
  refine ⟨?_, hp.2.trans hw.2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · dsimp [p]
    rw [he, add_assoc, ← pt_add, add_zero]
  · rw [hp.1, hw.1]; linarith
  · rw [hp.1, hw.1]; linarith
  · rw [hw.1]; linarith
  · rw [hw.1]; linarith
  · exact GroupMend_read_inside_L (mt (GroupMend_horizontal_rows hw.2).1 hr) (by rw [hw.1]; linarith)

end TwoThirds
