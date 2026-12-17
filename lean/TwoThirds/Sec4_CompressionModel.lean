import TwoThirds.Sec4_ReassemblyColor
import TwoThirds.Sec4_SegmentProfile

/-!
# Checker color at consecutive centers

The two opposite-side exchanges carry the old finished slots on the right
cell to the centered slots of its left neighbor. Both exchanges preserve
the recut checker color.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus stripes)

theorem Sec4_compressionModel {k t : ℕ} (hk : 5 ≤ k) {G : Input}
    (hG : Sec4_GroupInput k t G) {D : Segment} (hD : D ∈ G) {j : ℕ} (hj : j + 1 < 2 * D.n)
    (flip : Bool) :
    let l := Sec4_recutCenter k t D j
    let d := dHalf (Par.w k t) D.n D.b (j + 1)
    let d' := dHalf (Par.w k t) D.n D.b (j + 2)
    let f := compressTarget (Par.H k t) l (Par.rho k t / 2) d d'
    Sec4_Exchanges f (Sec4_beforeCompressSlots k t D (j + 1)) (Sec4_shiftedRightSlots k t D j) ∧
      (∀ z, f z ∈ Sec4_recutColor k t D flip ↔ z ∈ Sec4_recutColor k t D flip) ∧
      ∀ z, (f z).2 = z.2 := by
  intro l d d' f
  let H := Par.H k t
  let r := Par.rho k t / 2
  let l' := Sec4_recutCenter k t D (j + 1)
  let L := Sec4_movedHalfLeft l' d d'
  let U := Sec4_movedHalfRight l' d d'
  let fL := swapColumns (rowsR H) L l d
  let fR := swapColumns (rowsR H) U (l - d) d
  let A := Sec4_openSlot L d (rowsR H)
  let B := Sec4_openSlot U d (rowsR H)
  let T := Sec4_openSlot (l - d) d (rowsR H)
  let S := Sec4_openSlot l d (rowsR H)
  have hs := Sec4_group_halfWidths hG hD
  have hD' := hG.1.2.1 D hD
  have hρ := Sec4_rho_pos k t
  have hLL := Sec4_recutCenter_succ k t D j
  change l' = l + r at hLL
  have hd := (Sec4_dHalf_bounds hs hj.le).2
  have hd' := (Sec4_dHalf_bounds hs (by omega : j + 2 ≤ 2 * D.n)).2
  change 0 ≤ d ∧ d ≤ Par.rho k t / 2 / 512 at hd
  change 0 ≤ d' ∧ d' ≤ Par.rho k t / 2 / 512 at hd'
  have hprev := Sec4_recutLeft_bounds (k := k) (t := t) (by omega : j < 2 * D.n)
  have hnext := Sec4_recutLeft_bounds (k := k) (t := t) hj
  have hL : Sec4_recutLeft k t D j < l - d := by
    rw [Sec4_recutLeft_center]
    change Sec4_recutCenter k t D j - Par.rho k t / 4 < Sec4_recutCenter k t D j - d
    linarith [hd.2]
  have hR : l + d < Sec4_recutLeft k t D (j + 1) := by
    rw [Sec4_recutLeft_succ, Sec4_recutLeft_center]
    change l + d < l - Par.rho k t / 4 + Par.rho k t / 2
    linarith [hd.2]
  have hbound := Sec4_movedHalves_bounds hk hs hj
  obtain ⟨hx, hxl, hla, hld, hlb, hry, hy, _, _, _⟩ := hbound
  change Sec4_recutLeft k t D (j + 1) < Sec4_reserveLeft k t D (j + 1) at hx
  change Sec4_reserveLeft k t D (j + 1) + Par.g k t < L at hxl
  change L + d ≤ l' - d at hla
  change l' + d ≤ U at hlb
  change U + d < Sec4_reserveRight k t D (j + 1) at hry
  have hg := Sec4_g_pos k t
  have ha : 0 ≤ l - d := (hD'.2.1.trans hprev.1).trans hL.le
  have ha' : 0 ≤ l := by linarith [hd.1]
  have hb : 0 ≤ L := by linarith [hD'.2.1, hnext.1]
  have hb' : 0 ≤ U := by linarith [hd.1]
  have hc : U + d ≤ 1 := by linarith [hnext.2, hD'.2.2.1]
  have hc' : L + d ≤ 1 := by linarith [hnext.2, hD'.2.2.1]
  have hT₁ : l + d ≤ 1 := hR.le.trans (hprev.2.trans hD'.2.2.1)
  have hSlotL : l + d ≤ L := by linarith
  have hSlotR : l - d + d ≤ U := by linarith
  have fLspec : Sec4_Exchanges fL A S :=
    Sec4_swapColumns_exchanges (Sec4_rowsR_snd H) (Or.inr hSlotL) hb ha' hc' hT₁
  have fRspec : Sec4_Exchanges fR B T :=
    Sec4_swapColumns_exchanges (Sec4_rowsR_snd H) (Or.inr hSlotR) hb' ha hc (by linarith [hd.1])
  have dis : Disjoint (B ∪ T) (A ∪ S) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    rcases hz with h | h <;> rcases hz' with h' | h' <;>
      have h0 := h.2.1 <;> have h1 := h.2.2 <;>
      have h2 := h'.2.1 <;> have h3 := h'.2.2 <;> linarith [hd.1]
  have hF : f = fL ∘ fR := by
    funext z
    unfold f fL fR compressTarget L U Sec4_movedHalfLeft Sec4_movedHalfRight
    rw [hLL]
    rfl
  have hboth := fRspec.comp fLspec dis
  have hRside {z : TwoTorus} (hz : z ∈ B) :
      z ∈ Sec4_recutColor k t D flip ↔
        z ∈ Sec4_orient (Sec4_reserveFlip flip j) (stripes (H / 2)) := by
    have h0 : U < rep z.1 := hz.2.1
    have h1 : rep z.1 < U + d := hz.2.2
    have h := Sec4_recutChecker_right (j := j + 1) (D := D) (k := k) (t := t) flip
      (show l' ≤ rep z.1 by linarith [hd.1])
      (show rep z.1 < Sec4_recutLeft k t D (j + 1 + 1) by linarith)
    simpa only [Sec4_reserveFlip_succ, Bool.not_not] using h
  have hLside {z : TwoTorus} (hz : z ∈ T) :
      z ∈ Sec4_recutColor k t D flip ↔
        z ∈ Sec4_orient (Sec4_reserveFlip flip j) (stripes (H / 2)) := by
    have h0 : l - d < rep z.1 := hz.2.1
    have h1 : rep z.1 < l - d + d := hz.2.2
    exact Sec4_recutChecker_left flip (show Sec4_recutLeft k t D j ≤ rep z.1 by linarith)
      (show rep z.1 < l by linarith)
  have hLside' {z : TwoTorus} (hz : z ∈ A) :
      z ∈ Sec4_recutColor k t D flip ↔
        z ∈ Sec4_orient (!Sec4_reserveFlip flip j) (stripes (H / 2)) := by
    have h0 : L < rep z.1 := hz.2.1
    have h1 : rep z.1 < L + d := hz.2.2
    have h := Sec4_recutChecker_left (j := j + 1) (D := D) (k := k) (t := t) flip
      (show Sec4_recutLeft k t D (j + 1) ≤ rep z.1 by linarith)
      (show rep z.1 < l' by linarith [hd.1])
    simpa only [Sec4_reserveFlip_succ] using h
  have hRside' {z : TwoTorus} (hz : z ∈ S) :
      z ∈ Sec4_recutColor k t D flip ↔
        z ∈ Sec4_orient (!Sec4_reserveFlip flip j) (stripes (H / 2)) := by
    have h0 : l < rep z.1 := hz.2.1
    have h1 : rep z.1 < l + d := hz.2.2
    exact Sec4_recutChecker_right flip h0.le (h1.trans hR)
  have hcolorL := fLspec.sameColor (fun z => Sec4_swapColumns_snd (rowsR H) L l d z)
    (Sec4_orient_rows_snd (H / 2) (!Sec4_reserveFlip flip j))
    (fun _ hz => hz.elim hLside' hRside')
  have hcolorR := fRspec.sameColor (fun z => Sec4_swapColumns_snd (rowsR H) U (l - d) d z)
    (Sec4_orient_rows_snd (H / 2) (Sec4_reserveFlip flip j))
    (fun _ hz => hz.elim hRside hLside)
  rw [hF]
  refine ⟨?_, fun z => (hcolorL (fR z)).trans (hcolorR z), fun z =>
    (Sec4_swapColumns_snd (rowsR H) L l d (fR z)).trans (Sec4_swapColumns_snd (rowsR H) U (l - d) d z)⟩
  change Sec4_Exchanges (fL ∘ fR) (A ∪ B) (T ∪ S)
  simpa only [union_comm B A] using hboth

end TwoThirds
