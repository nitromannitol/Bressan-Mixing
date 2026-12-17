import TwoThirds.Sec4_DisplaceHalves
import TwoThirds.Sec4_ReassemblyColor
import TwoThirds.Sec4_SegmentProfile

/-!
# The color profile of one displacement

Each half of the old finished material on the selected rows goes to a
column on the same side of its center. The checker color has the same
orientation in the two columns, so their exchange preserves that color.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus)

theorem Sec4_displacementModel {k t : ℕ} (hk : 5 ≤ k) {G : Input}
    (hG : Sec4_GroupInput k t G) {D : Segment} (hD : D ∈ G) {j : ℕ} (hj : j < 2 * D.n) (flip : Bool) :
    let l := Sec4_recutCenter k t D j
    let d := dHalf (Par.w k t) D.n D.b j
    let d' := dHalf (Par.w k t) D.n D.b (j + 1)
    let f := Sec4_displaceHalves (Par.H k t) l d d'
    Sec4_Exchanges f (Sec4_oldRightSlots k t D j) (Sec4_beforeCompressSlots k t D j) ∧
      (∀ z, f z ∈ Sec4_recutColor k t D flip ↔ z ∈ Sec4_recutColor k t D flip) ∧
      ∀ z, (f z).2 = z.2 := by
  intro l d d' f
  let H := Par.H k t
  let L := Sec4_movedHalfLeft l d d'
  let U := Sec4_movedHalfRight l d d'
  let fL := swapColumns (rowsR H) L (l - d) d
  let fR := swapColumns (rowsR H) l U d
  let L₀ := Sec4_openSlot (l - d) d (rowsR H)
  let L₁ := Sec4_openSlot L d (rowsR H)
  let R₀ := Sec4_openSlot l d (rowsR H)
  let R₁ := Sec4_openSlot U d (rowsR H)
  have hD' := hG.1.2.1 D hD
  have ⟨hB, hT⟩ := Sec4_recutLeft_bounds (k := k) (t := t) hj
  obtain ⟨hx, hxl, hla, hld, hlb, hry, hy, _, _, _⟩ :=
    Sec4_movedHalves_bounds hk (Sec4_group_halfWidths hG hD) hj
  have hd := (Sec4_dHalf_bounds (Sec4_group_halfWidths hG hD) hj.le).2.1
  have hg := Sec4_g_pos k t
  have hL₀ : 0 ≤ L := by dsimp [L, l, d, d']; linarith [hD'.2.1]
  have hL₁ : L + d ≤ 1 := by dsimp [L, l, d, d']; linarith [hD'.2.2.1]
  have hl₀ : 0 ≤ l := by dsimp [L, l, d, d'] at *; linarith
  have hl₁ : l + d ≤ 1 := by dsimp [U, l, d, d'] at *; linarith
  have hr₁ : U + d ≤ 1 := by dsimp [U, l, d, d'] at *; linarith
  have hfL : Sec4_Exchanges fL L₀ L₁ :=
    (Sec4_swapColumns_exchanges (Sec4_rowsR_snd H) (Or.inl hla) hL₀ (by linarith)
      hL₁ (by linarith)).symm
  have hfR : Sec4_Exchanges fR R₀ R₁ :=
    Sec4_swapColumns_exchanges (Sec4_rowsR_snd H) (Or.inl hlb) hl₀ (by linarith) hl₁ hr₁
  have hL {z : TwoTorus} (hz : z ∈ L₀ ∪ L₁) : Sec4_recutLeft k t D j ≤ rep z.1 ∧ rep z.1 < l := by
    rcases hz with h | h
    · have h₀ : l - d < rep z.1 := h.2.1
      have h₁ : rep z.1 < l - d + d := h.2.2
      change L + d ≤ l - d at hla
      change Sec4_recutLeft k t D j < Sec4_reserveLeft k t D j at hx
      change Sec4_reserveLeft k t D j + Par.g k t < L at hxl
      exact ⟨by linarith, by linarith⟩
    · have h₀ : L < rep z.1 := h.2.1
      have h₁ : rep z.1 < L + d := h.2.2
      change L + d ≤ l - d at hla
      change Sec4_recutLeft k t D j < Sec4_reserveLeft k t D j at hx
      change Sec4_reserveLeft k t D j + Par.g k t < L at hxl
      exact ⟨by linarith, by linarith⟩
  have hR {z : TwoTorus} (hz : z ∈ R₀ ∪ R₁) :
      l ≤ rep z.1 ∧ rep z.1 < Sec4_recutLeft k t D (j + 1) := by
    change l + d ≤ U at hlb
    change U + d < Sec4_reserveRight k t D j at hry
    change Sec4_reserveRight k t D j + Par.g k t < Sec4_recutLeft k t D (j + 1) at hy
    rcases hz with h | h
    · have h₀ : l < rep z.1 := h.2.1
      have h₁ : rep z.1 < l + d := h.2.2
      exact ⟨h₀.le, by linarith⟩
    · have h₀ : U < rep z.1 := h.2.1
      have h₁ : rep z.1 < U + d := h.2.2
      exact ⟨by linarith, by linarith⟩
  have hdis : Disjoint (L₀ ∪ L₁) (R₀ ∪ R₁) :=
    Set.disjoint_left.mpr fun z hl hr => (not_lt_of_ge (hR hr).1) (hL hl).2
  have hmodel := hfL.comp hfR hdis
  have hFL := hfL.sameColor (fun z => Sec4_swapColumns_snd (rowsR H) L (l - d) d z)
    (Sec4_orient_rows_snd (H / 2) (Sec4_reserveFlip flip j))
    (fun _ hz => Sec4_recutChecker_left flip (hL hz).1 (hL hz).2)
  have hFR := hfR.sameColor (fun z => Sec4_swapColumns_snd (rowsR H) l U d z)
    (Sec4_orient_rows_snd (H / 2) (!Sec4_reserveFlip flip j))
    (fun _ hz => Sec4_recutChecker_right flip (hR hz).1 (hR hz).2)
  exact ⟨hmodel, fun z => (hFR (fL z)).trans (hFL z),
    fun z => (Sec4_swapColumns_snd (rowsR H) l U d (fL z)).trans (Sec4_swapColumns_snd (rowsR H) L (l - d) d z)⟩

end TwoThirds
