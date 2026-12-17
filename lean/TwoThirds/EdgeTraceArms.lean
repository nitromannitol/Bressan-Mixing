import TwoThirds.EdgeTraceColors
import TwoThirds.EdgeShiftRegions
import TwoThirds.EdgeExteriorArea

/-! # Exact provenance of the arms between the Step 2 exchanges -/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column)

def EdgeAction.width (k t : ℕ) : EdgeAction → ℝ
  | .swap .. => 0
  | .finish _ n => Par.e k t * n

def Edge_armInterior (a b : ℝ) : Set TwoTorus := {z | a < rep z.1 ∧ rep z.1 < b}

/-- A core action may change the material between the arms. On the open
arms themselves a swap fixes every point and a finish has its known exterior effect. -/
def EdgeAction.ArmSafe (k t : ℕ) (a l r b : ℝ) : EdgeAction → Prop
  | .swap A B _ => Disjoint (Edge_armInterior a l ∪ Edge_armInterior r b) (A ∪ B)
  | .finish x n => 0 ≤ a ∧ 0 ≤ x ∧ l ≤ x ∧ x + Par.e k t * n ≤ r ∧ x + Par.e k t * n < 1

theorem Edge_armSafe_mono {k t : ℕ} {a l r b a' l' r' b' : ℝ} {op : EdgeAction}
    (ha : a ≤ a') (hl : l' ≤ l) (hr : r ≤ r') (hb : b' ≤ b) (h : op.ArmSafe k t a l r b) :
    op.ArmSafe k t a' l' r' b' := by
  cases op with
  | swap A B d =>
    exact h.mono_left fun z hz => hz.elim
      (fun h => Or.inl ⟨ha.trans_lt h.1, h.2.trans_le hl⟩)
      (fun h => Or.inr ⟨hr.trans_lt h.1, h.2.trans_le hb⟩)
  | finish x n =>
    exact ⟨h.1.trans ha, h.2.1, hl.trans h.2.2.1, h.2.2.2.1.trans hr, h.2.2.2.2⟩

theorem Edge_armSwap_of_columns {k t : ℕ} {a l r b x y w h : ℝ} {A B : Set TwoTorus}
    {d : TwoTorus} (hA : A ⊆ column x (x + w)) (hB : B ⊆ column y (y + h))
    (hx0 : 0 ≤ x) (hx1 : x + w ≤ 1) (hy0 : 0 ≤ y) (hy1 : y + h ≤ 1)
    (ha : 0 ≤ a) (har : a ≤ r) (hlb : l ≤ b)
    (hAl : x + w ≤ a ∨ (l ≤ x ∧ x + w ≤ r) ∨ b ≤ x)
    (hBl : y + h ≤ a ∨ (l ≤ y ∧ y + h ≤ r) ∨ b ≤ y) :
    (EdgeAction.swap A B d).ArmSafe k t a l r b := by
  refine Set.disjoint_left.2 fun z hz hab => ?_
  have h0 : 0 < rep z.1 := hz.elim (fun h => ha.trans_lt h.1)
    (fun h => (ha.trans har).trans_lt h.1)
  rcases hab with hab | hab
  · have hs := (Edge_column_iff_off_seam hx0 hx1 h0).1 (hA hab)
    rcases hAl with hl' | ⟨hl', hr'⟩ | hr' <;> rcases hz with hz | hz <;>
      rcases hz with ⟨hz₁, hz₂⟩ <;> linarith [hs.1, hs.2]
  · have hs := (Edge_column_iff_off_seam hy0 hy1 h0).1 (hB hab)
    rcases hBl with hl' | ⟨hl', hr'⟩ | hr' <;> rcases hz with hz | hz <;>
      rcases hz with ⟨hz₁, hz₂⟩ <;> linarith [hs.1, hs.2]

theorem Edge_union_rect_column {x w h : ℝ} {Y : ℝ → Prop} :
    (⋃ y, ⋃ (_ : Y y), rect x y w h) ⊆ column x (x + w) := by
  intro z hz
  obtain ⟨y, -, hz⟩ := mem_iUnion₂.1 hz
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_of_mem_rect hz
  exact ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩

theorem Edge_square_armSafe {k t : ℕ} {x X u a l r b : ℝ} {ys : List ℝ}
    (hx0 : 0 ≤ x) (hx1 : x + u ≤ a) (hX0 : b ≤ x + X) (hX1 : x + X + u ≤ 1)
    (ha : 0 ≤ a) (har : a ≤ r) (hlb : l ≤ b) (hab : a ≤ b) (hu : 0 ≤ u) :
    (Edge_square_action x X u ys).ArmSafe k t a l r b := by
  exact Edge_armSwap_of_columns (x := x) (y := x + X) (w := u) (h := u)
    Edge_union_rect_column Edge_union_rect_column hx0 (by linarith)
    (by linarith) hX1 ha har hlb (Or.inl hx1) (Or.inr (Or.inr hX0))

theorem EdgeAction.arm_images {k J t : ℕ} {op : EdgeAction} {Y : Set TwoTorus} {a l r b : ℝ}
    (h : op.ArmSafe k t a l r b) :
    AgreeOn (op.image k J t Y) Y (Edge_armInterior a l) ∧
      AgreeOn (op.image k J t Y)
        {z | up (Par.V k * op.width k t / 2) z ∈ Y} (Edge_armInterior r b) := by
  cases op with
  | swap A B d =>
    have hfix {z} (hz : z ∈ Edge_armInterior a l ∪ Edge_armInterior r b) :
        exchange A B d z = z :=
      Edge_ex_out (fun hA => Set.disjoint_left.1 h hz (Or.inl hA))
        (fun hB => Set.disjoint_left.1 h hz (Or.inr hB))
    refine ⟨Edge_agree_of_eq_on (fun z hz => ?_), Edge_agree_of_eq_on (fun z hz => ?_)⟩
    · change exchange A B d z ∈ Y ↔ z ∈ Y
      rw [hfix (Or.inl hz)]
    · change exchange A B d z ∈ Y ↔ up (Par.V k * 0 / 2) z ∈ Y
      rw [hfix (Or.inr hz), mul_zero, zero_div, show up 0 z = z by simp [up]]
  | finish x n =>
    rcases h with ⟨ha, hx, hl, hr, hx1⟩
    exact ⟨Edge_agree_of_eq_on fun z hz =>
      Edge_finTarget_left hx hx1 (ha.trans_lt hz.1) (hz.2.trans_le hl),
      Edge_agree_of_eq_on fun z hz => Edge_finTarget_right hx hx1 (hr.trans_lt hz.1)⟩

/-- Iterating the core actions leaves the left arm unchanged and shifts the
right arm by the sum of the flights of the prepared-column finishes. -/
theorem Edge_trace_arm_images {k J t : ℕ} {ops : List EdgeAction} {Y : Set TwoTorus} {a l r b : ℝ}
    (h : ∀ op ∈ ops, op.ArmSafe k t a l r b) :
    AgreeOn (Edge_trace k J t ops Y) Y (Edge_armInterior a l) ∧
      AgreeOn (Edge_trace k J t ops Y)
        {z | up (Par.V k * (ops.map (EdgeAction.width k t)).sum / 2) z ∈ Y}
        (Edge_armInterior r b) := by
  induction ops generalizing Y with
  | nil =>
    exact ⟨Edge_agree_of_eq_on (fun _ _ => Iff.rfl), Edge_agree_of_eq_on
      (fun z _ => by simp [Edge_trace, Edge_up_zero])⟩
  | cons op ops ih =>
    have h₁ := op.arm_images (J := J) (Y := Y) (h op (List.mem_cons_self ..))
    have h₂ := ih (Y := op.image k J t Y) (fun o ho => h o (List.mem_cons_of_mem _ ho))
    refine ⟨Edge_agree_trans h₂.1 h₁.1, Edge_agree_trans h₂.2 (Edge_agree_trans
      (Edge_agree_mono (Edge_agree_upPre _ h₁.2) (fun _ hz => hz))
      (Edge_agree_of_eq_on fun z _ => ?_))⟩
    change up (Par.V k * op.width k t / 2) (up (Par.V k * (ops.map (EdgeAction.width k t)).sum / 2) z) ∈ Y ↔
      up (Par.V k * (op.width k t + (ops.map (EdgeAction.width k t)).sum) / 2) z ∈ Y
    rw [Edge_up_add]
    congr 2 <;> ring

end TwoThirds
