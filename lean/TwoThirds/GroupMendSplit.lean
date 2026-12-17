import TwoThirds.GroupMendColors
import TwoThirds.GroupMendLayout

/-!
A finished column at the ith old edge reads onto the (i-1)st recut center on ℒ and the ith
recut center on ℛ. The width of either end edge is zero, so none of these pieces needs an
outgoing read at a segment's end.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace TwoThirds

open Superexponential (TwoTorus column)

def GroupMend_horizontalGridFree (a : ℝ) (z : TwoTorus) : Prop :=
  ∀ j : ℤ, z.1 ≠ ((((j : ℝ) * a : ℝ)) : UnitAddCircle)

def GroupMend_verticalGridFree (q : ℝ) (z : TwoTorus) : Prop :=
  ∀ j : ℤ, z.2 ≠ ((((j : ℝ) * q : ℝ)) : UnitAddCircle)

theorem GroupMend_gridFree_ae (a q : ℝ) :
    ∀ᵐ z : TwoTorus, GroupMend_horizontalGridFree a z ∧ GroupMend_verticalGridFree q z := by
  have hX (j : ℤ) : volume {z : TwoTorus | z.1 = ((((j : ℝ) * a : ℝ)) : UnitAddCircle)} = 0 := by
    simpa using volume_lines (finite_singleton ((((j : ℝ) * a : ℝ)) : UnitAddCircle))
      (finite_empty (α := UnitAddCircle))
  have hY (j : ℤ) : volume {z : TwoTorus | z.2 = ((((j : ℝ) * q : ℝ)) : UnitAddCircle)} = 0 := by
    simpa using volume_lines (finite_empty (α := UnitAddCircle))
      (finite_singleton ((((j : ℝ) * q : ℝ)) : UnitAddCircle))
  have hX' : ∀ᵐ z : TwoTorus, GroupMend_horizontalGridFree a z :=
    ae_all_iff.2 fun j => measure_eq_zero_iff_ae_notMem.1 (hX j)
  have hY' : ∀ᵐ z : TwoTorus, GroupMend_verticalGridFree q z :=
    ae_all_iff.2 fun j => measure_eq_zero_iff_ae_notMem.1 (hY j)
  exact hX'.and hY'

theorem GroupMend_grid_ne {a v : ℝ} {z : TwoTorus} (hz : GroupMend_horizontalGridFree a z)
    (hv : Sec4_Mul a v) : rep z.1 ≠ v := by
  obtain ⟨j, rfl⟩ := hv
  intro e
  exact hz j (by rw [← e, coe_rep])

theorem GroupMend_grid_pos {a : ℝ} {z : TwoTorus} (hz : GroupMend_horizontalGridFree a z) :
    0 < rep z.1 := lt_of_le_of_ne (rep_mem _).1 (GroupMend_grid_ne hz (Sec4_Mul.zero _)).symm

theorem GroupMend_rho_mul_a (k t : ℕ) : Sec4_Mul (Par.rho k t / 4) (Par.rho k t) :=
  ⟨4, by push_cast; ring⟩

theorem GroupMend_aligned_endpoints {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    {D : Segment} (hD : D ∈ G) :
    Sec4_Mul (Par.rho k t / 4) D.left ∧ Sec4_Mul (Par.rho k t / 4) (D.right k t) := by
  have hl := (GroupMend_rho_mul_a k t).trans (hG.2.1 D hD)
  refine ⟨hl, hl.add ((GroupMend_rho_mul_a k t).zmul D.n)⟩

def GroupMend_source (H a : ℝ) (z : TwoTorus) : TwoTorus :=
  if z ∈ rowsR H then z - pt a 0 else z + pt a 0

theorem GroupMend_split_widths {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    {D : Segment} (hD : D ∈ G) {j : ℕ} (hj : j < 2 * D.n) :
    let dL := dHalf (Par.w k t) D.n D.b (j + 1)
    let dR := dHalf (Par.w k t) D.n D.b j
    let c := Sec4_recutCenter k t D j
    let a := Par.rho k t / 4
    0 ≤ dL ∧ dL < a ∧ 0 ≤ dR ∧ dR < a ∧
      D.left + a ≤ c ∧ c ≤ D.right k t - a := by
  have hsmall (i : ℕ) (hi : i < D.n) : Sec4_Mul (Par.w k t) (D.b i) ∧
      0 ≤ D.b i ∧ D.b i ≤ Par.rho k t / 1024 :=
    ⟨((hG.1.2.1 D hD).2.2.2 i hi).1, ((hG.1.2.1 D hD).2.2.2 i hi).2.1, (hG.2.2.1 D hD).2 i hi⟩
  have ⟨_, hdL0, hdL1⟩ := Sec4_dHalf_bounds hsmall (show j + 1 ≤ 2 * D.n by omega)
  have ⟨_, hdR0, hdR1⟩ := Sec4_dHalf_bounds hsmall hj.le
  have hρ := Sec4_rho_pos k t
  have hj1 : (j : ℝ) + 1 ≤ 2 * D.n := by exact_mod_cast hj
  dsimp only
  refine ⟨hdL0, by linarith, hdR0, by linarith, ?_, ?_⟩
  · unfold Sec4_recutCenter
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hρ.le]
  · unfold Sec4_recutCenter Segment.right
    nlinarith [mul_le_mul_of_nonneg_right hj1 hρ.le]

theorem GroupMend_split_safe {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    {D : Segment} (hD : D ∈ G) {j : ℕ} (hj : j < 2 * D.n) {z : TwoTorus}
    (hgrid : GroupMend_horizontalGridFree (Par.rho k t / 4) z)
    (hz : z ∈ Sec4_splitFinished k t D j) :
    z ∈ GroupMend_band D.left (D.right k t) ∧
      (if z ∈ rowsR (Par.H k t) then
        D.left < rep z.1 - Par.rho k t / 4
      else rep z.1 + Par.rho k t / 4 < D.right k t) := by
  let a := Par.rho k t / 4
  let c := Sec4_recutCenter k t D j
  let dL := dHalf (Par.w k t) D.n D.b (j + 1)
  let dR := dHalf (Par.w k t) D.n D.b j
  obtain ⟨hdL0, hdL1, hdR0, hdR1, hc0, hc1⟩ := GroupMend_split_widths hG hD hj
  change 0 ≤ dL at hdL0
  change dL < a at hdL1
  change 0 ≤ dR at hdR0
  change dR < a at hdR1
  change D.left + a ≤ c at hc0
  change c ≤ D.right k t - a at hc1
  have h0 := (hG.1.2.1 D hD).2.1
  have h1 := (hG.1.2.1 D hD).2.2.1
  have hz0 := GroupMend_grid_pos hgrid
  have ⟨hml, hmr⟩ := GroupMend_aligned_endpoints hG hD
  have hneL : rep z.1 ≠ D.left + a := GroupMend_grid_ne hgrid (hml.add (Sec4_Mul.refl a))
  have hneR : rep z.1 ≠ D.right k t - a := GroupMend_grid_ne hgrid (hmr.sub (Sec4_Mul.refl a))
  change (z ∈ column (c - dL) (c + dL) ∧ z ∉ rowsR (Par.H k t)) ∨
    (z ∈ column (c - dR) (c + dR) ∧ z ∈ rowsR (Par.H k t)) at hz
  rcases hz with ⟨hz, hrow⟩ | ⟨hz, hrow⟩
  · obtain ⟨zh0, zh1⟩ := GroupMend_mem_column_bounds (by linarith) (by linarith) hz hz0
    rw [if_neg hrow]
    change _ ∧ rep z.1 + a < _
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have hle : rep z.1 ≤ D.right k t - a := by
      by_cases hlast : j + 1 = 2 * D.n
      · have hd : dL = 0 := by simp [dL, dHalf, hlast]
        linarith
      · have hj' : (j : ℝ) + 2 ≤ 2 * D.n := by exact_mod_cast (show j + 2 ≤ 2 * D.n by omega)
        dsimp [c, Sec4_recutCenter, Segment.right, a] at *
        nlinarith [mul_le_mul_of_nonneg_right hj' (Sec4_rho_pos k t).le]
    exact (by linarith [lt_of_le_of_ne hle hneR])
  · obtain ⟨zh0, zh1⟩ := GroupMend_mem_column_bounds (by linarith) (by linarith) hz hz0
    rw [if_pos hrow]
    change _ ∧ _ < rep z.1 - a
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have hle : D.left + a ≤ rep z.1 := by
      by_cases hj0 : j = 0
      · have hd : dR = 0 := by simp [dR, dHalf, hj0]
        linarith
      · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj0
        dsimp [c, Sec4_recutCenter, a] at *
        nlinarith [mul_le_mul_of_nonneg_right hj' (Sec4_rho_pos k t).le]
    exact (by linarith [lt_of_le_of_ne hle hneL.symm])

theorem GroupMend_split_read {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    {D : Segment} (hD : D ∈ G) {j : ℕ} (hj : j < 2 * D.n) {z : TwoTorus}
    (hz0 : 0 < rep z.1)
    (hs : GroupMend_source (Par.H k t) (Par.rho k t / 4) z ∈ GroupMend_band D.left (D.right k t))
    (hrep : if z ∈ rowsR (Par.H k t) then
      rep (GroupMend_source (Par.H k t) (Par.rho k t / 4) z).1 = rep z.1 - Par.rho k t / 4
      else rep (GroupMend_source (Par.H k t) (Par.rho k t / 4) z).1 = rep z.1 + Par.rho k t / 4) :
    z ∈ Sec4_splitFinished k t D j ↔
      GroupMend_source (Par.H k t) (Par.rho k t / 4) z ∈ Sec4_edgeFinished k t D
        (if z ∈ rowsR (Par.H k t) then j else j + 1) := by
  let s := GroupMend_source (Par.H k t) (Par.rho k t / 4) z
  let a := Par.rho k t / 4
  let c := Sec4_recutCenter k t D j
  let dL := dHalf (Par.w k t) D.n D.b (j + 1)
  let dR := dHalf (Par.w k t) D.n D.b j
  obtain ⟨hn, hDL, hDR, hb⟩ := hG.1.2.1 D hD
  have hs0 : 0 < rep s.1 := hDL.trans_lt hs.1
  have hsmall (i : ℕ) (hi : i < D.n) : Sec4_Mul (Par.w k t) (D.b i) ∧
      0 ≤ D.b i ∧ D.b i ≤ Par.rho k t / 1024 :=
    ⟨(hb i hi).1, (hb i hi).2.1, (hG.2.2.1 D hD).2 i hi⟩
  obtain ⟨hdL0, hdL1, hdR0, hdR1, hc0, hc1⟩ := GroupMend_split_widths hG hD hj
  have col_iff {p : TwoTorus} {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hp : 0 < rep p.1) :
      p ∈ column l r ↔ l ≤ rep p.1 ∧ rep p.1 ≤ r :=
    ⟨fun h => GroupMend_mem_column_bounds hl hr h hp, fun h => ⟨rep p.1, h, coe_rep _⟩⟩
  by_cases hR : z ∈ rowsR (Par.H k t)
  · rw [if_pos hR] at hrep ⊢
    have ec : D.left + (j : ℝ) * (Par.rho k t / 2) = c - a := by
      dsimp [c, Sec4_recutCenter, a]; ring
    obtain ⟨_, _, e0, e1⟩ := GroupMend_edge_column hn hsmall hj.le
    have he0 : 0 ≤ c - a - dR := by dsimp [c, Sec4_recutCenter, a, dR] at *; linarith
    have he1 : c - a + dR ≤ 1 := by dsimp [c, Sec4_recutCenter, a, dR] at *; linarith
    simp only [Sec4_splitFinished, hR, mem_union, mem_inter_iff, mem_compl_iff,
      not_true_eq_false, and_false, and_true, false_or]
    rw [Sec4_edgeFinished, ec, col_iff (by linarith) (by linarith) hz0, col_iff he0 he1 hs0]
    rw [hrep]
    change (c - dR ≤ rep z.1 ∧ rep z.1 ≤ c + dR) ↔
      c - a - dR ≤ rep z.1 - a ∧ rep z.1 - a ≤ c - a + dR
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · rw [if_neg hR] at hrep ⊢
    have ec : D.left + ((j + 1 : ℕ) : ℝ) * (Par.rho k t / 2) = c + a := by
      dsimp [c, Sec4_recutCenter, a]; push_cast; ring
    obtain ⟨_, _, e0, e1⟩ := GroupMend_edge_column hn hsmall (show j + 1 ≤ 2 * D.n by omega)
    have he0 : 0 ≤ c + a - dL := by dsimp [c, Sec4_recutCenter, a, dL] at *; push_cast at *; linarith
    have he1 : c + a + dL ≤ 1 := by dsimp [c, Sec4_recutCenter, a, dL] at *; push_cast at *; linarith
    simp only [Sec4_splitFinished, hR, mem_union, mem_inter_iff, mem_compl_iff,
      not_false_eq_true, and_false, and_true, or_false]
    rw [Sec4_edgeFinished, ec, col_iff (by linarith) (by linarith) hz0, col_iff he0 he1 hs0]
    rw [hrep]
    change (c - dL ≤ rep z.1 ∧ rep z.1 ≤ c + dL) ↔
      c + a - dL ≤ rep z.1 + a ∧ rep z.1 + a ≤ c + a + dL
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

end TwoThirds
