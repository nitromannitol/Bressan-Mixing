import TwoThirds.GroupEdgeRead
import TwoThirds.GroupMendSplit

/-! The count of passed edge boundaries differs from the cell index by an even number. -/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus)

theorem GroupEdge_count_append (ρ : ℝ) (cs ds : List ℝ) (x : ℝ) :
    GroupEdge_count ρ (cs ++ ds) x = GroupEdge_count ρ cs x + GroupEdge_count ρ ds x := by
  simp [GroupEdge_count]

theorem GroupEdge_count_const (ρ x : ℝ) (cs : List ℝ) (q : ℕ)
    (h : ∀ c ∈ cs, GroupEdge_cross ρ c x = q) :
    GroupEdge_count ρ cs x = cs.length * q := by
  induction cs with
  | nil => simp [GroupEdge_count]
  | cons c cs ih =>
    change GroupEdge_cross ρ c x + GroupEdge_count ρ cs x = (cs.length + 1) * q
    rw [h c List.mem_cons_self, ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    simp [Nat.add_mul, add_comm]

theorem GroupEdge_count_segment {ρ α x : ℝ} (hρ : 0 < ρ) {j : ℕ}
    (h0 : α + (j : ℝ) * (ρ / 2) < x)
    (h1 : x < α + ((j : ℝ) + 1) * (ρ / 2)) (n : ℕ) :
    GroupEdge_count ρ ((List.range n).map (fun i : ℕ => α + (2 * (i : ℝ) + 1) * ρ)) x =
      min (j / 2) (2 * n) := by
  have hpred (m : ℕ) : α + (m : ℝ) * ρ < x ↔ m ≤ j / 2 := by
    constructor
    · intro hm
      by_contra! hn
      have hl : (j : ℝ) + 1 ≤ 2 * m := by
        exact_mod_cast (show j + 1 ≤ 2 * m by omega)
      nlinarith [mul_le_mul_of_nonneg_right hl hρ.le]
    · intro hm
      have hl : 2 * (m : ℝ) ≤ j := by exact_mod_cast (show 2 * m ≤ j by omega)
      nlinarith [mul_le_mul_of_nonneg_right hl hρ.le]
  have hcross (i : ℕ) :
      GroupEdge_cross ρ (α + (2 * (i : ℝ) + 1) * ρ) x =
        (if 2 * i + 1 ≤ j / 2 then 1 else 0) + (if 2 * i + 2 ≤ j / 2 then 1 else 0) := by
    have e0 : α + (2 * (i : ℝ) + 1) * ρ = α + ((2 * i + 1 : ℕ) : ℝ) * ρ := by push_cast; ring
    have e1 : α + ((2 * i + 1 : ℕ) : ℝ) * ρ + ρ = α + ((2 * i + 2 : ℕ) : ℝ) * ρ := by
      push_cast; ring
    unfold GroupEdge_cross
    simp only [e1, e0, hpred]
  induction n with
  | zero => simp [GroupEdge_count]
  | succ n ih =>
    rw [List.range_succ, List.map_append, GroupEdge_count_append]
    change _ + (GroupEdge_cross ρ (α + (2 * (n : ℝ) + 1) * ρ) x + 0) = _
    rw [ih, hcross]
    split_ifs <;> omega

theorem GroupEdge_count_in_segment {k t : ℕ} {G : Input} {D : Segment} {x : ℝ}
    (hsep : G.Pairwise (fun A B => A.right k t < B.left))
    (hodd : ∀ A ∈ G, Odd A.n) (hD : D ∈ G) (hx0 : D.left < x) (hx1 : x < D.right k t) :
    ∃ n : ℕ, GroupEdge_count (Par.rho k t) (GroupEdge_centers k t G) x =
      GroupEdge_count (Par.rho k t) (GroupEdge_centers k t [D]) x + 2 * n := by
  let ρ := Par.rho k t
  have hρ : 0 < ρ := Sec4_rho_pos k t
  induction G with
  | nil => simp at hD
  | cons A G ih =>
    have e : GroupEdge_centers k t (A :: G) =
        GroupEdge_centers k t [A] ++ GroupEdge_centers k t G := by
      simp [GroupEdge_centers]
    have hsep' := List.pairwise_cons.1 hsep
    have hodd' : ∀ B ∈ G, Odd B.n := fun B hB => hodd B (List.mem_cons_of_mem _ hB)
    rw [e, GroupEdge_count_append]
    rcases List.mem_cons.1 hD with rfl | hD
    · have hall : ∀ c ∈ GroupEdge_centers k t G, GroupEdge_cross ρ c x = 0 := by
        intro c hc
        obtain ⟨B, hB, i, hi, rfl⟩ := GroupEdge_mem_centers.1 hc
        have hl := (Sec4_edgeCenter_bounds (k := k) (t := t) hi (hodd' B hB)).1
        have hs := hsep'.1 B hB
        change B.left ≤ Sec4_edgeCenter k t B i - ρ / 4 at hl
        have h1 : ¬Sec4_edgeCenter k t B i < x := by linarith
        have h2 : ¬Sec4_edgeCenter k t B i + ρ < x := by linarith
        simp [GroupEdge_cross, h1, h2]
      rw [GroupEdge_count_const _ _ _ _ hall]
      exact ⟨0, by simp⟩
    · have hall : ∀ c ∈ GroupEdge_centers k t [A], GroupEdge_cross ρ c x = 2 := by
        intro c hc
        obtain ⟨B, hB, i, hi, rfl⟩ := GroupEdge_mem_centers.1 hc
        have eB : B = A := by simpa using hB
        subst B
        have hr := (Sec4_edgeCenter_bounds (k := k) (t := t) hi (hodd A List.mem_cons_self)).2
        have hs := hsep'.1 D hD
        change Sec4_edgeCenter k t A i + ρ + ρ / 4 ≤ A.right k t at hr
        have h1 : Sec4_edgeCenter k t A i < x := by linarith
        have h2 : Sec4_edgeCenter k t A i + ρ < x := by linarith
        simp [GroupEdge_cross, h1, h2]
      obtain ⟨n, hn⟩ := ih hsep'.2 hodd' hD
      rw [GroupEdge_count_const _ _ _ _ hall, hn]
      exact ⟨n + (GroupEdge_centers k t [A]).length, by omega⟩

theorem GroupEdge_halfCell {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    {D : Segment} (hD : D ∈ G) {z : TwoTorus}
    (hz : z ∈ GroupMend_band D.left (D.right k t))
    (hgrid : GroupMend_horizontalGridFree (Par.rho k t / 4) z) :
    ∃ j < 2 * D.n,
      D.left + (j : ℝ) * (Par.rho k t / 2) < rep z.1 ∧
      rep z.1 < D.left + ((j : ℝ) + 1) * (Par.rho k t / 2) := by
  let r := Par.rho k t / 2
  let j := ⌊(rep z.1 - D.left) / r⌋₊
  have hr : 0 < r := div_pos (Sec4_rho_pos k t) (by norm_num)
  have hx := hz.1
  have hx' := hz.2
  have hd0 : 0 ≤ (rep z.1 - D.left) / r := div_nonneg (by linarith) hr.le
  have hd1 : (rep z.1 - D.left) / r < (2 * D.n : ℕ) := by
    apply (div_lt_iff₀ hr).2
    unfold Segment.right at hx'
    push_cast
    dsimp [r]
    linarith
  have hj : j < 2 * D.n := (Nat.floor_lt hd0).2 hd1
  have h0 : D.left + (j : ℝ) * r ≤ rep z.1 := by
    have h := (le_div_iff₀ hr).1 (Nat.floor_le hd0)
    linarith
  have h1 : rep z.1 < D.left + ((j : ℝ) + 1) * r := by
    have h := (div_lt_iff₀ hr).1 (Nat.lt_floor_add_one ((rep z.1 - D.left) / r))
    linarith
  have ha : Sec4_Mul (Par.rho k t / 4) r := ⟨2, by dsimp [r]; push_cast; ring⟩
  have hne := GroupMend_grid_ne hgrid ((GroupMend_aligned_endpoints hG hD).1.add (ha.zmul j))
  exact ⟨j, hj, lt_of_le_of_ne h0 (fun h => hne (by
    push_cast
    exact h.symm)), h1⟩

theorem GroupEdge_count_parity {k t : ℕ} {G : Input} (hG : Sec4_GroupInput k t G)
    {D : Segment} (hD : D ∈ G) {z : TwoTorus}
    (hz : z ∈ GroupMend_band D.left (D.right k t))
    (hgrid : GroupMend_horizontalGridFree (Par.rho k t / 4) z) :
    ∃ j < 2 * D.n, ∃ n : ℕ,
      GroupEdge_count (Par.rho k t) (GroupEdge_centers k t G) (rep z.1) = j / 2 + 2 * n ∧
      D.left + (j : ℝ) * (Par.rho k t / 2) < rep z.1 ∧
      rep z.1 < D.left + ((j : ℝ) + 1) * (Par.rho k t / 2) := by
  obtain ⟨j, hj, h0, h1⟩ := GroupEdge_halfCell hG hD hz hgrid
  obtain ⟨n, hn⟩ := GroupEdge_count_in_segment hG.1.2.2 (fun A hA => (hG.2.2.1 A hA).1)
    hD hz.1 hz.2
  have h := GroupEdge_count_segment (Sec4_rho_pos k t) h0 h1 (D.n / 2)
  obtain ⟨m, hm⟩ := (hG.2.2.1 D hD).1
  have he : min (j / 2) (2 * (D.n / 2)) = j / 2 := min_eq_left (by omega)
  rw [he] at h
  rw [hn]
  refine ⟨j, hj, n, ?_, h0, h1⟩
  rw [show GroupEdge_centers k t [D] = (List.range (D.n / 2)).map
    (fun i : ℕ => D.left + (2 * (i : ℝ) + 1) * Par.rho k t) by
      simp [GroupEdge_centers, Sec4_edgeCenter], h]

end TwoThirds
