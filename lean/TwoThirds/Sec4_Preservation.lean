import TwoThirds.Sec4_Slide
import TwoThirds.Sec4_TrimData
import TwoThirds.Sec4_CellPattern

/-!
# Preservation between calls within a refinement

Finished cells and groups translate the torus on their right by whole periods. This
leaves the original checkerboard on later cells, and the final pattern on gaps that
separate the calls. The same exterior specification preserves completed cells on
the left.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

private theorem Sec4_H_inv_nat (k t : ℕ) :
    Par.H k t * ((2 ^ (t + k) : ℕ) : ℝ) = 1 := by
  rw [Sec4_H_pow, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem Sec4_period_rows {k t : ℕ} {d : ℝ} (hd : Sec4_Mul (Par.H k t) d) (z : TwoTorus) :
    up d z ∈ stripes (Par.H k t) ↔ z ∈ stripes (Par.H k t) := by
  obtain ⟨i, rfl⟩ := hd
  exact Edge_up_stripes (Sec4_H_inv_nat k t) i z

theorem Sec4_period_checker {k t : ℕ} {d α : ℝ} (hd : Sec4_Mul (Par.H k t) d)
    (z : TwoTorus) :
    up d z ∈ checker (Par.H k t) (Par.rho k t) α ↔
      z ∈ checker (Par.H k t) (Par.rho k t) α := by
  obtain ⟨i, rfl⟩ := hd
  let H := Par.H k t
  have hi : (i : ℝ) * H = ((2 * i : ℤ) : ℝ) * H / 2 := by push_cast; ring
  change Even (⌊2 * rep (up (i * H) z).2 / H⌋ + ⌊(rep z.1 - α) / Par.rho k t + 1 / 2⌋) ↔
    Even (⌊2 * rep z.2 / H⌋ + ⌊(rep z.1 - α) / Par.rho k t + 1 / 2⌋)
  rw [hi, Sec4_up_floor (Sec4_H_pos k t) (Sec4_H_inv_nat k t)]
  have he (a : ℤ) : Even (2 * i - 2 * a) := ⟨i - a, by ring⟩
  simp only [Int.even_add, he, iff_true, H]

theorem Sec4_H_shift_tau {k J t : ℕ} {d : ℝ} (ht : t ≤ J + Par.Q k)
    (hd : Sec4_Mul (Par.H k t) d) : Sec4_Mul (Par.tau k J) d := by
  have hH : Sec4_Mul (Par.H k t / 2) (Par.H k t) := ⟨2, by push_cast; ring⟩
  exact ((Sec4_tau_H ht).trans hH).trans hd

theorem Sec4_period_orient {d : ℝ} {P : Set TwoTorus} (h : ∀ z, up d z ∈ P ↔ z ∈ P)
    (flip : Bool) (z : TwoTorus) :
    up d z ∈ Sec4_orient flip P ↔ z ∈ Sec4_orient flip P := by
  cases flip <;> simp [Sec4_orient, h]

theorem Sec4_period_compl {d : ℝ} {P : Set TwoTorus} (h : ∀ z, up d z ∈ P ↔ z ∈ P)
    (z : TwoTorus) : up d z ∈ Pᶜ ↔ z ∈ Pᶜ := not_congr (h z)

theorem Sec4_Exterior.keepColumn {x y d a b : ℝ} {ms : List Move}
    (he : Sec4_Exterior x y d ms) (hv : ∀ μ ∈ ms, μ.Valid)
    (h₀ : 0 ≤ a) (h₁ : b ≤ 1) (hx : x ≤ 1) (hy : 0 ≤ y)
    (hside : b ≤ x ∨ y ≤ a) {X P : Set TwoTorus} (h : AgreeOn X P (column a b))
    (hp : ∀ z, up d z ∈ P ↔ z ∈ P) :
    AgreeOn (compose ms '' X) P (column a b) := by
  rcases hside with hl | hr
  · exact he.agreeLeft hv h₀ hl hx h
  · exact he.agreeRight_of_period hv hy hr h₁ hp h

/-- A completed cell preserves the three pieces of any other cell. -/
theorem Sec4_Exterior.keepCell {k J t : ℕ} {x y d : ℝ} {ms : List Move}
    (he : Sec4_Exterior x y d ms) (hv : ∀ μ ∈ ms, μ.Valid) (hx : x ≤ 1) (hy : 0 ≤ y)
    (ht : t ≤ J + Par.Q k) (hd : Sec4_Mul (Par.H k t) d)
    {D : Segment} {j : ℕ} (hx₀ : 0 ≤ Sec4_cellLeft k t D j)
    (hx₁ : Sec4_cellLeft k t D j + Par.rho k t ≤ 1)
    (hholes : 0 ≤ D.b j ∧ D.b j ≤ Par.rho k t / 16)
    (hside : Sec4_cellLeft k t D j + Par.rho k t ≤ x ∨ y ≤ Sec4_cellLeft k t D j)
    {X : Set TwoTorus} {flip : Bool} (h : Sec4_CellPattern k J t D j flip X) :
    Sec4_CellPattern k J t D j flip (compose ms '' X) := by
  let a := Sec4_cellLeft k t D j
  let B := Par.rho k t / 2 - D.b j
  let a' := a + Par.rho k t / 2 + D.b j
  let b := a + Par.rho k t
  have hg := Sec4_rho_pos k t
  have hB : 0 ≤ B := by dsimp [B]; linarith [hholes.2]
  have hB' : a + B ≤ a' := by dsimp [B, a']; linarith [hholes.1]
  have ha' : a' ≤ b := by dsimp [a', b]; linarith [hholes.2]
  have ha : a ≤ a' := (le_add_of_nonneg_right hB).trans hB'
  have hb' : a + B ≤ b := hB'.trans ha'
  have hp := Sec4_period_orient (Sec4_period_rows hd) (Sec4_reserveFlip flip j)
  have hf := Sec4_preserve_F (Sec4_H_shift_tau ht hd)
  obtain ⟨hl, hr, hm⟩ := h
  refine ⟨he.keepColumn hv hx₀ (hb'.trans hx₁) hx hy ?_ hl hp,
    he.keepColumn hv (hx₀.trans ha) hx₁ hx hy ?_ hr (Sec4_period_compl hp),
    he.keepColumn hv (hx₀.trans (le_add_of_nonneg_right hB)) (ha'.trans hx₁) hx hy ?_ hm hf⟩
  · exact hside.imp (hb'.trans ·) id
  · exact hside.imp id (·.trans ha)
  · exact hside.imp (ha'.trans ·) (·.trans (le_add_of_nonneg_right hB))

end TwoThirds
