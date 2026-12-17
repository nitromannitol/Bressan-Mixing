import Mathlib.Data.List.SplitBy
import TwoThirds.Sec4_Trim
import TwoThirds.Sec4_Reserve

/-!
# Groups of retained segments

Consecutive retained segments belong to the same group exactly when their gap is less
than `H_t`. Edge pairs stay in their segment, and recutting doubles the number of cells
without moving any segment endpoints. All newly made half-widths satisfy the input
conditions at the next index.
-/

noncomputable section

namespace TwoThirds

/-- Groups of consecutive segments, split at gaps at least one period high. -/
def Sec4_groups (k t : ℕ) (S : Input) : List Input :=
  S.splitBy fun D D' => decide (D'.left - D.right k t < Par.H k t)

theorem Sec4_groups_flatten (k t : ℕ) (S : Input) : (Sec4_groups k t S).flatten = S :=
  List.flatten_splitBy _ _

theorem Sec4_group_ne_nil {k t : ℕ} {S G : Input} (hG : G ∈ Sec4_groups k t S) :
    G ≠ [] :=
  List.ne_nil_of_mem_splitBy hG

theorem Sec4_group_mem {k t : ℕ} {S G : Input} (hG : G ∈ Sec4_groups k t S)
    {D : Segment} (hD : D ∈ G) : D ∈ S := by
  rw [← Sec4_groups_flatten k t S]
  exact List.mem_flatten.mpr ⟨G, hG, hD⟩

theorem Sec4_group_smallGaps {k t : ℕ} {S G : Input} (hG : G ∈ Sec4_groups k t S) :
    G.IsChain fun D D' => D'.left - D.right k t < Par.H k t := by
  have h := List.isChain_of_mem_splitBy hG
  simpa using h

/-- Integrality of the width of any gap between aligned segments. -/
theorem Sec4_aligned_gap {k t : ℕ} {S : Input} (hS : Sec4_Aligned k t S)
    {D D' : Segment} (hD : D ∈ S) (hD' : D' ∈ S) :
    Sec4_Mul (Par.rho k t) (D'.left - D.right k t) := by
  have hr : Sec4_Mul (Par.rho k t) (D.right k t) := by
    apply Sec4_Mul.add (hS D hD)
    exact ⟨D.n, by simp⟩
  exact Sec4_Mul.sub (hS D' hD') hr

theorem Sec4_aligned_gap_lower {k t : ℕ} {S : Input} (hS : Sec4_Aligned k t S)
    {D D' : Segment} (hD : D ∈ S) (hD' : D' ∈ S) (hgap : D.right k t < D'.left) :
    Par.rho k t ≤ D'.left - D.right k t := by
  obtain ⟨j, hj⟩ := Sec4_aligned_gap hS hD hD'
  have hp : 0 < (j : ℝ) := pos_of_mul_pos_left (hj ▸ sub_pos.mpr hgap) (Sec4_rho_pos k t).le
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show (1 : ℤ) ≤ j by exact_mod_cast hp)
  rw [hj]
  exact le_mul_of_one_le_left (Sec4_rho_pos k t).le hj1

/-- The left centers of the edge pairs placed in a retained segment. The other center is
one cell width to its right. -/
def Sec4_edgeCenter (k t : ℕ) (D : Segment) (i : ℕ) : ℝ :=
  D.left + (2 * (i : ℝ) + 1) * Par.rho k t

theorem Sec4_edgeCenter_bounds {k t : ℕ} {D : Segment} {i : ℕ}
    (hi : i < D.n / 2) (hn : Odd D.n) :
    D.left ≤ Sec4_edgeCenter k t D i - Par.rho k t / 4 ∧
      Sec4_edgeCenter k t D i + Par.rho k t + Par.rho k t / 4 ≤ D.right k t := by
  have hρ := Sec4_rho_pos k t
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hin : 2 * i + 3 ≤ D.n := by
    obtain ⟨n, h⟩ := hn
    omega
  have hr : (2 : ℝ) * i + 3 ≤ D.n := by exact_mod_cast hin
  unfold Sec4_edgeCenter Segment.right
  constructor
  · nlinarith [mul_nonneg hi0 hρ.le]
  · nlinarith [mul_le_mul_of_nonneg_right hr hρ.le]

theorem Sec4_edgeCenter_aligned {k t : ℕ} {D : Segment} {i : ℕ}
    (hD : Sec4_Mul (Par.rho k t) D.left) :
    Sec4_Mul (Par.w k t / 2) (Sec4_edgeCenter k t D i) := by
  have hρ : Sec4_Mul (Par.w k t / 2) (Par.rho k t) := by
    rw [Sec4_w_pow, Sec4_rho_pow, Sec4_half_pow]
    exact Sec4_Mul_pow2 (by omega)
  apply hρ.trans
  exact hD.add ⟨2 * i + 1, by push_cast; ring⟩

theorem Sec4_dHalf_bounds {k t : ℕ} {D : Segment} (hs : ∀ j < D.n,
      Sec4_Mul (Par.w k t) (D.b j) ∧ 0 ≤ D.b j ∧ D.b j ≤ Par.rho k t / 1024)
    {i : ℕ} (hi : i ≤ 2 * D.n) :
    IsHalfWidth k t (dHalf (Par.w k t) D.n D.b i) := by
  have hw := Sec4_w_pos k t
  have hρ := Sec4_rho_pos k t
  unfold dHalf
  split
  · exact ⟨Sec4_Mul.zero _, le_rfl, by positivity⟩
  rename_i hpos
  split
  · refine ⟨⟨3, by push_cast; ring⟩, by positivity, ?_⟩
    have hk : (3072 : ℝ) ≤ Par.K k := by
      rw [Par.K]
      norm_num
      linarith [Cost_one_le_m k]
    rw [Sec4_rho_Kw]
    nlinarith [mul_le_mul_of_nonneg_right hk hw.le]
  · obtain ⟨hmul, h0, hsmall⟩ := hs ((i - 1) / 2) (by omega)
    have hm : Sec4_Mul (Par.w k t / 2) (Par.w k t) := ⟨2, by push_cast; ring⟩
    exact ⟨hm.trans hmul, h0, by linarith⟩

/-- The new half-widths from (3.8) meet the bounds in (3.1). -/
theorem Sec4_nextSegment_holes {k t : ℕ} (hk : 5 ≤ k) {D : Segment}
    (hs : ∀ j < D.n,
      Sec4_Mul (Par.w k t) (D.b j) ∧ 0 ≤ D.b j ∧ D.b j ≤ Par.rho k t / 1024)
    (j : ℕ) (hj : j < (Sec4_nextSegment k t D).n) :
    Sec4_Mul (Par.w k (t + 1)) ((Sec4_nextSegment k t D).b j) ∧
      0 ≤ (Sec4_nextSegment k t D).b j ∧
      (Sec4_nextSegment k t D).b j ≤ Par.rho k (t + 1) / 16 := by
  have hj' : j + 1 ≤ 2 * D.n := hj
  have h := Sec4_dHalf_bounds hs hj'
  change Sec4_Mul _ (_ + _) ∧ 0 ≤ _ + _ ∧ _ + _ ≤ _
  rw [Sec4_w_succ, Sec4_rho_succ]
  exact ⟨Sec4_Mul.add h.1 (Sec4_g_mul_half_w k t), add_nonneg h.2.1 (Sec4_g_pos k t).le,
    by linarith [h.2.2, Sec4_g_upper hk t, Sec4_rho_pos k t]⟩

/-- The next-index child of a group has the same segment spans. -/
def Sec4_nextGroup (k t : ℕ) (G : Input) : Input := G.map (Sec4_nextSegment k t)

theorem Sec4_nextGroup_input {k t : ℕ} (hk : 5 ≤ k) {G : Input} (hG : IsInput k t G)
    (hs : ∀ D ∈ G, ∀ j < D.n, D.b j ≤ Par.rho k t / 1024) :
    IsInput k (t + 1) (Sec4_nextGroup k t G) := by
  refine ⟨by simpa [Sec4_nextGroup] using hG.1, ?_, ?_⟩
  · intro D hD
    obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
    obtain ⟨hn, hl, hr, hb⟩ := hG.2.1 E hE
    refine ⟨by simp only [Sec4_nextSegment]; omega, hl, ?_, ?_⟩
    · simpa only [Sec4_nextSegment_right] using hr
    · exact Sec4_nextSegment_holes hk fun j hj => ⟨(hb j hj).1, (hb j hj).2.1, hs E hE j hj⟩
  · rw [Sec4_nextGroup, List.pairwise_map]
    exact hG.2.2.imp fun {D D'} h => by
      change (Sec4_nextSegment k t D).right k (t + 1) < D'.left
      rwa [Sec4_nextSegment_right]

theorem Sec4_nextGroup_aligned {k t : ℕ} {G : Input} (hG : Sec4_Aligned k t G) :
    Sec4_Aligned k (t + 1) (Sec4_nextGroup k t G) := by
  intro D hD
  obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hD
  exact (Sec4_Aligned.mono hG 1) E hE

end TwoThirds
