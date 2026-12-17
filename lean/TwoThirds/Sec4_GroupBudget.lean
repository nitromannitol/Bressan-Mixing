import TwoThirds.ChargeWeight
import TwoThirds.Sec4_EdgeProgram
import TwoThirds.Sec4_GatherData

/-!
# Width and cost of the phases of one group

The edge pairs and the two reserves per recut cell account for all calls of
index `t + Q` in a group. The retained group's child accounts for the rest.
The reserve distances sum to a bound in the old half-widths and new material.
-/

noncomputable section

namespace TwoThirds

def Sec4_edgesWidth (k t : ℕ) (G : Input) : ℝ :=
  (G.map fun D => ((D.n / 2 : ℕ) : ℝ) * (6 * Par.w k t)).sum

def Sec4_reservesWidth (k t : ℕ) (G : Input) : ℝ :=
  (G.map fun D => (2 * D.n : ℕ) * (2 * Par.g k t)).sum

def Sec4_reserveDistanceSum (k t : ℕ) (G : Input) : ℝ :=
  (G.map fun D => ∑ j ∈ Finset.range (2 * D.n), Sec4_reserveDistance k t D j).sum

theorem Sec4_group_widths (k t : ℕ) (G : Input)
    (hG : ∀ D ∈ G, Odd D.n) :
    activeWidth k (t + 1) (Sec4_nextGroup k t G) + Sec4_edgesWidth k t G +
      Sec4_reservesWidth k t G = activeWidth k t G :=
  Sec4_group_width_balance k t G hG

theorem Sec4_edgesWidth_le (k t : ℕ) (G : Input) :
    Sec4_edgesWidth k t G ≤ 3 * Par.w k t * ChargeCells G := by
  induction G with
  | nil => simp [Sec4_edgesWidth, ChargeCells]
  | cons D G ih =>
    have hn : 2 * ((D.n / 2 : ℕ) : ℝ) ≤ D.n := by
      exact_mod_cast (show 2 * (D.n / 2) ≤ D.n by omega)
    simp only [Sec4_edgesWidth, ChargeCells, List.map_cons, List.sum_cons] at ih ⊢
    nlinarith [mul_le_mul_of_nonneg_right hn (Sec4_w_pos k t).le]

theorem Sec4_reservesWidth_eq (k t : ℕ) (G : Input) :
    Sec4_reservesWidth k t G = 4 * Par.g k t * ChargeCells G := by
  induction G with
  | nil => simp [Sec4_reservesWidth, ChargeCells]
  | cons D G ih =>
    simp only [Sec4_reservesWidth, ChargeCells, List.map_cons, List.sum_cons, Nat.cast_mul,
      Nat.cast_ofNat] at ih ⊢
    linear_combination ih

theorem Sec4_group_finish_width_le (k t : ℕ) (G : Input) :
    Sec4_edgesWidth k t G + Sec4_reservesWidth k t G ≤ ChargeBirth k t G := by
  rw [Sec4_reservesWidth_eq, ChargeBirth]
  linarith [Sec4_edgesWidth_le k t G]

private theorem Sec4_reserveDistance_segment (k t : ℕ) (D : Segment) (hn : 1 ≤ D.n) :
    ∑ j ∈ Finset.range (2 * D.n), Sec4_reserveDistance k t D j =
      8 * (∑ j ∈ Finset.range D.n, D.b j) +
        12 * ((D.n : ℝ) - 1) * Par.w k t + 8 * D.n * Par.g k t := by
  let f := dHalf (Par.w k t) D.n D.b
  have h₀ : f 0 = 0 := by simp [f, dHalf]
  have hN : f (2 * D.n) = 0 := by simp [f, dHalf]
  have hleft := Finset.sum_range_succ f (2 * D.n)
  have hright := Finset.sum_range_succ' f (2 * D.n)
  rw [hN, add_zero] at hleft
  rw [h₀, add_zero] at hright
  have hs : ∑ j ∈ Finset.range (2 * D.n), f j = ∑ j ∈ Finset.range (2 * D.n), f (j + 1) :=
    hleft.symm.trans hright
  have hd := Tree_sum_dHalf (Par.w k t) D.n D.b hn
  change (∑ j ∈ Finset.range (2 * D.n), f (j + 1)) = _ at hd
  change (∑ j ∈ Finset.range (2 * D.n), 4 * (f j + f (j + 1) + Par.g k t)) = _
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_mul]
  rw [hs, hd]
  ring

theorem Sec4_reserveDistanceSum_le {k t : ℕ} {G : Input} (h : ∀ D ∈ G, 1 ≤ D.n) :
    Sec4_reserveDistanceSum k t G ≤
      8 * ChargeHoles G + (12 * Par.w k t + 8 * Par.g k t) * ChargeCells G := by
  induction G with
  | nil => simp [Sec4_reserveDistanceSum, ChargeHoles, ChargeCells]
  | cons D G ih =>
    have hD := Sec4_reserveDistance_segment k t D (h D List.mem_cons_self)
    have ih := ih (fun E hE => h E (List.mem_cons_of_mem _ hE))
    simp only [Sec4_reserveDistanceSum, ChargeHoles, ChargeCells, List.map_cons, List.sum_cons] at ih ⊢
    linarith [Sec4_w_pos k t]

theorem Sec4_reserveDistanceCost_le {k t : ℕ} {G : Input} (h : IsInput k t G) :
    (Par.Lambda k : ℝ) * Sec4_reserveDistanceSum k t G ≤
      8 * ((Par.Lambda k : ℝ) * ChargeHoles G) +
        3212 * (Par.w k t * (Par.Lambda k : ℝ) ^ 3 * ChargeCells G) := by
  have hΛ := Cost_one_le_Lambda k
  have hg := Cost_g_le k t
  have hw := Sec4_w_pos k t
  have hN := ChargeCells_nonneg G
  have hd := Sec4_reserveDistanceSum_le (k := k) (t := t) (fun D hD => (h.2.1 D hD).1)
  have hm := mul_le_mul_of_nonneg_left hd (show 0 ≤ (Par.Lambda k : ℝ) by linarith)
  have hg' := mul_le_mul_of_nonneg_right hg
    (mul_nonneg (show 0 ≤ (Par.Lambda k : ℝ) by linarith) hN)
  have h1 : (Par.Lambda k : ℝ) ≤ (Par.Lambda k : ℝ) ^ 3 :=
    le_self_pow₀ hΛ (by norm_num)
  have h2 : (Par.Lambda k : ℝ) ^ 2 ≤ (Par.Lambda k : ℝ) ^ 3 :=
    pow_le_pow_right₀ hΛ (by norm_num)
  have h1' := mul_le_mul_of_nonneg_right h1 (mul_nonneg hw.le hN)
  have h2' := mul_le_mul_of_nonneg_right h2 (mul_nonneg hw.le hN)
  nlinarith only [hm, hg', h1', h2']

/-- The width of a span consists of the widths of its segments and of its internal gaps. -/
theorem Sec4_groupSpan_width (k t : ℕ) (G : Input) (hne : G ≠ []) :
    spanRight k t G - spanLeft G =
      Par.rho k t * ChargeCells G + Sec4_groupGapWidth k t G := by
  induction G with
  | nil => exact (hne rfl).elim
  | cons D G ih =>
    cases G with
    | nil => simp [spanRight, spanLeft, ChargeCells, Sec4_groupGapWidth, Segment.right, mul_comm]
    | cons E G =>
      have ht := ih (List.cons_ne_nil E G)
      have hL : spanLeft (E :: G) = E.left := rfl
      have hR : spanRight k t (D :: E :: G) = spanRight k t (E :: G) := rfl
      rw [hR, show spanLeft (D :: E :: G) = D.left from rfl]
      simp only [ChargeCells, List.map_cons, List.sum_cons, Sec4_groupGapWidth, List.tail_cons,
        List.zip_cons_cons] at ht ⊢
      rw [hL] at ht
      unfold Segment.right at ht ⊢
      linarith

theorem Sec4_groupGapWidth_nonneg {k t : ℕ} {G : Input} (h : IsInput k t G) :
    0 ≤ Sec4_groupGapWidth k t G := by
  have chain := h.2.2.isChain
  clear h
  induction G with
  | nil => simp [Sec4_groupGapWidth]
  | cons D G ih =>
    cases G with
    | nil => simp [Sec4_groupGapWidth]
    | cons E G =>
      obtain ⟨h₁, h₂⟩ := List.isChain_cons_cons.mp chain
      have he : Sec4_groupGapWidth k t (D :: E :: G) =
          E.left - D.right k t + Sec4_groupGapWidth k t (E :: G) := by
        simp [Sec4_groupGapWidth]
      rw [he]
      exact add_nonneg (sub_nonneg.mpr h₁.le) (ih h₂)

theorem Sec4_chargeHoles_nonneg {k t : ℕ} {G : Input} (h : IsInput k t G) :
    0 ≤ ChargeHoles G := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hx
  exact Finset.sum_nonneg fun j hj => ((h.2.1 D hD).2.2.2 j (Finset.mem_range.mp hj)).2.1

end TwoThirds
