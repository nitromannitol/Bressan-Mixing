import TwoThirds.Charge
import TwoThirds.Sec4_Lifetimes

/-! ## Finite sums of capped widths

When the index advances, the first term of a weight is released and only one
small term is added. Combining several gaps cannot increase their total weight.
-/

noncomputable section
namespace TwoThirds

theorem ChargeHoles_le {k t : ℕ} {S : Input} (hS : IsInput k t S) :
    ChargeHoles S ≤ activeWidth k t S := by
  apply List.sum_le_sum
  intro D hD
  apply Finset.sum_le_sum
  intro j hj
  linarith [((hS.2.1 D hD).2.2.2 j (Finset.mem_range.mp hj)).2.2, Sec4_rho_pos k t]

theorem ChargeCells_le {k t : ℕ} {S : Input} (hS : IsInput k t S) :
    Par.rho k t * ChargeCells S ≤ 8 / 7 * activeWidth k t S := by
  rw [mul_comm, ChargeCells, ← List.sum_map_mul_right]
  exact Sec4_cells_width_le hS

theorem ChargeCells_nonneg (S : Input) : 0 ≤ ChargeCells S := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨D, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.cast_nonneg _

def ChargeCap (s : ℕ → ℝ) (n t : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, min x (s (t + i))

theorem ChargeCap.nonneg {s : ℕ → ℝ} {n t : ℕ} {x : ℝ}
    (hs : ∀ u, 0 < s u) (hx : 0 ≤ x) : 0 ≤ ChargeCap s n t x :=
  Finset.sum_nonneg fun _ _ => le_min hx (hs _).le

theorem ChargeCap.upper (s : ℕ → ℝ) (n t : ℕ) (x : ℝ) : ChargeCap s n t x ≤ n * x := by
  simpa [ChargeCap, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.range n) fun i _ => min_le_left x (s (t + i)))

theorem ChargeCap.zero {s : ℕ → ℝ} (n t : ℕ) (hs : ∀ u, 0 < s u) :
    ChargeCap s n t 0 = 0 := le_antisymm (by simpa using ChargeCap.upper s n t 0)
  (ChargeCap.nonneg hs le_rfl)

theorem ChargeCap.subadd {s : ℕ → ℝ} {x y : ℝ} (hs : ∀ u, 0 < s u)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (n t : ℕ) :
    ChargeCap s n t (x + y) ≤ ChargeCap s n t x + ChargeCap s n t y := by
  rw [ChargeCap, ChargeCap, ChargeCap, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := hs (t + i)
  rcases le_total x (s (t + i)) with h₁ | h₁ <;>
    rcases le_total y (s (t + i)) with h₂ | h₂
  · rw [min_eq_left h₁, min_eq_left h₂]
    exact min_le_left _ _
  · rw [min_eq_left h₁, min_eq_right h₂]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left hx)
  · rw [min_eq_right h₁, min_eq_left h₂]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right hy)
  · rw [min_eq_right h₁, min_eq_right h₂]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right h.le)

theorem ChargeCap.step (s : ℕ → ℝ) (n t : ℕ) (x : ℝ) :
    ChargeCap s n (t + 1) x + min x (s t) ≤ ChargeCap s n t x + s (t + n) := by
  have e := Finset.sum_range_succ' (fun i => min x (s (t + i))) n
  rw [Finset.sum_range_succ] at e
  have eq : (fun i => min x (s (t + (i + 1)))) = (fun i => min x (s (t + 1 + i))) := by
    funext i
    rw [show t + (i + 1) = t + 1 + i by omega]
  rw [eq] at e
  simp only [Nat.add_zero] at e
  unfold ChargeCap
  rw [← e]
  exact add_le_add le_rfl (min_le_right _ _)

def ChargeHole (k t : ℕ) (b : ℝ) : ℝ :=
  1000000 * (Par.Lambda k : ℝ) ^ 2 * b +
    (Par.Lambda k : ℝ) * ChargeCap (Par.rho k) (Par.Lambda k) t b

def ChargeColumns (k t : ℕ) (S : Input) : ℝ :=
  (S.map fun D => ∑ j ∈ Finset.range D.n, ChargeHole k t (D.b j)).sum

def ChargeGaps (k t : ℕ) (S : Input) : ℝ :=
  ((S.zip S.tail).map fun p => ChargeCap (Par.H k) k t (p.2.left - p.1.right k t)).sum

def ChargePotential (k t : ℕ) (S : Input) : ℝ :=
  ChargeColumns k t S + 100 * (Par.Lambda k : ℝ) ^ 2 * Par.rho k t * S.length +
    4 * Par.H k t + 4 * ChargeGaps k t S

theorem ChargeHole.lower {k t : ℕ} {b : ℝ} (hb : 0 ≤ b) :
    1000000 * (Par.Lambda k : ℝ) ^ 2 * b ≤ ChargeHole k t b :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (ChargeCap.nonneg (Sec4_rho_pos k) hb))

theorem ChargeHole.nonneg {k t : ℕ} {b : ℝ} (hb : 0 ≤ b) : 0 ≤ ChargeHole k t b :=
  le_trans (by positivity) (ChargeHole.lower hb)

theorem ChargeHole.upper (k t : ℕ) (b : ℝ) :
    ChargeHole k t b ≤ 1000001 * (Par.Lambda k : ℝ) ^ 2 * b := by
  unfold ChargeHole
  linarith only [mul_le_mul_of_nonneg_left (ChargeCap.upper (Par.rho k) (Par.Lambda k) t b)
    (Nat.cast_nonneg (Par.Lambda k) : (0 : ℝ) ≤ Par.Lambda k)]

theorem ChargeHole.zero (k t : ℕ) : ChargeHole k t 0 = 0 := by
  simp [ChargeHole, ChargeCap.zero _ _ (Sec4_rho_pos k)]

theorem ChargeHole.inherit {k t : ℕ} {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ Par.rho k t) :
    ChargeHole k (t + 1) (b + Par.g k t) + (Par.Lambda k : ℝ) * b ≤
    ChargeHole k t b + (Par.Lambda k : ℝ) * Par.w k t +
      1000001 * (Par.Lambda k : ℝ) ^ 2 * Par.g k t := by
  have e := ChargeCap.step (Par.rho k) (Par.Lambda k) t b
  rw [min_eq_left hb', Sec4_rho_add_lambda] at e
  have sub := ChargeCap.subadd (Sec4_rho_pos k) hb (Sec4_g_pos k t).le (Par.Lambda k) (t+1)
  have hL : (0 : ℝ) ≤ Par.Lambda k := Nat.cast_nonneg _
  have hg := ChargeHole.upper k (t+1) (Par.g k t)
  unfold ChargeHole at hg ⊢
  linarith only [hg, mul_le_mul_of_nonneg_left e hL, mul_le_mul_of_nonneg_left sub hL]

end TwoThirds
