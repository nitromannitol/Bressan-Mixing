import TwoThirds.LastColumns

/-! # Refining the two ordinary parts of each cell -/

noncomputable section
open Set MeasureTheory
namespace TwoThirds.Last

open Superexponential (TwoTorus stripes column)

variable {k J t : ℕ} {D : Segment} {X : Set TwoTorus}

def Good (k t : ℕ) (D : Segment) : Prop :=
  1 ≤ D.n ∧ 0 ≤ D.left ∧ D.right k t ≤ 1 ∧
    ∀ j < D.n, (∃ i : ℤ, D.b j = i * Par.w k t) ∧ 0 ≤ D.b j ∧ D.b j ≤ Par.rho k t / 16

def Colors (k t : ℕ) (D : Segment) (X : Set TwoTorus) : Prop :=
  AgreeOn X (checker (Par.H k t) (Par.rho k t) D.left) (ordinaryPart k t D) ∨
  AgreeOn X (checker (Par.H k t) (Par.rho k t) D.left)ᶜ (ordinaryPart k t D)

theorem cell_bound (g : Good k t D) {j : ℕ} (hj : j ≤ D.n) :
    D.left + j * Par.rho k t ≤ 1 := by
  apply le_trans _ g.2.2.1
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hj)
    (Cost_rho_pos k t).le) _

/-- Strict inequalities avoid the exceptional vertical lines even for zero-width holes. -/
theorem ordinary (g : Good k t D) {j : ℕ} (hj : j < D.n) {z : TwoTorus}
    (hl : D.left + j * Par.rho k t < rep z.1)
    (hr : rep z.1 < D.left + (j + 1 : ℝ) * Par.rho k t)
    (ho : rep z.1 < D.left + j * Par.rho k t + Par.rho k t / 2 - D.b j ∨
      D.left + j * Par.rho k t + Par.rho k t / 2 + D.b j < rep z.1) :
    z ∈ ordinaryPart k t D := by
  have hp := Cost_rho_pos k t
  have h₀ := g.2.1
  have hj' : (j : ℝ) + 1 ≤ D.n := by exact_mod_cast hj
  refine ⟨inside (by linarith [mul_nonneg (Nat.cast_nonneg j) hp.le])
    (hr.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right hj' hp.le) _)), ?_⟩
  intro h
  obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp h
  have hi' := cell_bound g hi
  push_cast at hi'
  have hb := (g.2.2.2 i hi).2.2
  have hpos : 0 ≤ (i : ℝ) * Par.rho k t := by positivity
  unfold finishedColumn at hz'
  rw [mem_column_iff (by linarith) (by linarith)] at hz'
  obtain ⟨h₁,h₂⟩ := hz'
  rcases lt_trichotomy i j with h | rfl | h
  · have he : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right he hp.le]
  · rcases ho with h | h <;> linarith
  · have he : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right he hp.le]

theorem stripe_color (h : Colors k t D X) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (i : ℕ) (hseg : ∀ z : TwoTorus, a < rep z.1 → rep z.1 < b →
      z ∈ ordinaryPart k t D ∧
      ⌊(rep z.1 - D.left) / Par.rho k t + 1 / 2⌋ = (i : ℤ)) :
    AgreeOn X (stripes (Par.H k t)) (column a b) ∨
      AgreeOn X (stripes (Par.H k t))ᶜ (column a b) := by
  have aux (z : TwoTorus) (hl : a < rep z.1) (hr : rep z.1 < b) :
      z ∈ checker (Par.H k t) (Par.rho k t) D.left ↔
        (z ∈ stripes (Par.H k t) ↔ Even (i : ℤ)) := by
    rw [checker, mem_setOf, (hseg z hl hr).2, mem_stripes_iff, Int.even_add]
  rcases h with h | h <;> by_cases hi : Even (i : ℤ)
  · left
    apply ae_iff_agree.mp
    filter_upwards [interior ha hb, ae_iff_agree.mpr h] with z hz hx hz'
    obtain ⟨hl,hr⟩ := hz hz'
    simpa only [aux z hl hr, hi, iff_true] using hx (hseg z hl hr).1
  · right
    apply ae_iff_agree.mp
    filter_upwards [interior ha hb, ae_iff_agree.mpr h] with z hz hx hz'
    obtain ⟨hl,hr⟩ := hz hz'
    simpa only [aux z hl hr, hi, iff_false, mem_compl_iff] using hx (hseg z hl hr).1
  · right
    apply ae_iff_agree.mp
    filter_upwards [interior ha hb, ae_iff_agree.mpr h] with z hz hx hz'
    obtain ⟨hl,hr⟩ := hz hz'
    simpa only [mem_compl_iff, aux z hl hr, hi, iff_true] using hx (hseg z hl hr).1
  · left
    apply ae_iff_agree.mp
    filter_upwards [interior ha hb, ae_iff_agree.mpr h] with z hz hx hz'
    obtain ⟨hl,hr⟩ := hz hz'
    simpa only [mem_compl_iff, aux z hl hr, hi, iff_false, not_not] using hx (hseg z hl hr).1


def depth (k J t : ℕ) : ℕ := J + Par.Q k + 2 * k + 11 * (24 + k) - (t + k)

def rate (k J t : ℕ) : ℝ := 13 * Par.V k + 12 * depth k J t

theorem height (k t : ℕ) : Par.H k t = 1 / ((2 ^ (t + k) : ℕ) : ℝ) := by
  push_cast
  rw [Par.H, Par.m, one_div_pow, div_div, ← pow_add]

theorem width_cost (k t : ℕ) :
    Par.H k t ≤ Par.V k * (Par.rho k t / 2 - Par.rho k t / 16) := by
  have hK : 16 ≤ Par.K k := by
    rw [Par.K]
    linarith [Cost_one_le_m k]
  rw [Edge_H_eq, Par.V]
  have hp := Cost_rho_pos k t
  have hm := Cost_m_pos k
  nlinarith only [mul_le_mul_of_nonneg_right hK (mul_pos hm hp).le, mul_pos hm hp]

theorem finish_strip (ht : t ≤ J + Par.Q k) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hw : Par.rho k t / 2 - Par.rho k t / 16 ≤ b - a)
    (h : AgreeOn X (stripes (Par.H k t)) (column a b) ∨
      AgreeOn X (stripes (Par.H k t))ᶜ (column a b)) :
    Done X (Par.F k J) a b (rate k J t * (b - a)) := by
  have hV : 0 ≤ Par.V k := mul_nonneg (Cost_m_pos k).le (Cost_K_pos k).le
  have hτ : Par.tau k J = Par.H k t / 2 ^ depth k J t := by
    rw [tau_eq, height]
    push_cast
    rw [div_div, ← pow_add, depth, Nat.add_sub_of_le (by omega)]
  rw [Par.F, hτ]
  exact rows Nat.one_le_two_pow (by unfold depth; omega) (height k t) ha
    (by linarith [Cost_rho_pos k t]) hb
    ((width_cost k t).trans (mul_le_mul_of_nonneg_left hw hV)) h

theorem cell (ht : t ≤ J + Par.Q k) (g : Good k t D) (h : Colors k t D X)
    {j : ℕ} (hj : j < D.n) (hf : AgreeOn X (Par.F k J) (finishedColumn k t D j)) :
    Done X (Par.F k J) (D.left + j * Par.rho k t) (D.left + (j + 1 : ℝ) * Par.rho k t)
      (rate k J t * (Par.rho k t - 2 * D.b j)) := by
  let a := D.left + j * Par.rho k t
  let b := a + Par.rho k t / 2 - D.b j
  let c := a + Par.rho k t / 2 + D.b j
  let d := D.left + (j + 1 : ℝ) * Par.rho k t
  have hp := Cost_rho_pos k t
  obtain ⟨_,h₀,h₁⟩ := g.2.2.2 j hj
  have ha : 0 ≤ a := add_nonneg g.2.1 (by positivity)
  have hd : d ≤ 1 := by simpa [d] using cell_bound g hj
  have he : d = a + Par.rho k t := by unfold d a; ring
  have hab : a ≤ b := by unfold b; linarith
  have hbc : b ≤ c := by unfold b c; linarith
  have hcd : c ≤ d := by unfold c; linarith
  have hb := hbc.trans (hcd.trans hd)
  have hc := ha.trans (hab.trans hbc)
  have L := finish_strip ht ha hb (by unfold b; linarith) (stripe_color h ha hb j (by
    intro z hl hr
    refine ⟨ordinary g hj hl (hr.trans_le (hbc.trans hcd)) (.inl hr), Int.floor_eq_iff.mpr ?_⟩
    push_cast
    rw [← sub_le_iff_le_add, le_div_iff₀ hp, ← lt_sub_iff_add_lt, div_lt_iff₀ hp]
    unfold b a at hr
    unfold a at hl
    constructor <;> linarith))
  have R := finish_strip ht hc hd (by unfold c; linarith) (stripe_color h hc hd (j+1) (by
    intro z hl hr
    refine ⟨ordinary g hj ((hab.trans hbc).trans_lt hl) hr (.inr hl), Int.floor_eq_iff.mpr ?_⟩
    push_cast
    rw [← sub_le_iff_le_add, le_div_iff₀ hp, ← lt_sub_iff_add_lt, div_lt_iff₀ hp]
    unfold c a at hl
    unfold d at hr
    constructor <;> linarith))
  have M : Done X (Par.F k J) b c 0 := Done.id hf
  have H := Done.join ha (hab.trans hbc) hcd hd (Done.join ha hab hbc (hcd.trans hd) L M) R
  rw [show rate k J t * (b-a) + 0 + rate k J t * (d-c) =
       rate k J t * (Par.rho k t - 2 * D.b j) by rw [he]; unfold b c; ring] at H
  exact H

end TwoThirds.Last
