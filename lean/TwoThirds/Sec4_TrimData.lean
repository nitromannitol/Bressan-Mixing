import TwoThirds.Sec4_GroupPattern
import TwoThirds.Sec4_Exterior

/-!
# Grid sizes and periods for a finished cell

The two prepared halves have the same positive width in `e_t ℤ` and start on the
child grid. Finishing them gives exterior displacement in `H_t ℤ`. Finishing just
one prepared part preserves the prepared and finished patterns on every disjoint
column.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

/-- The left edge of cell `j`. -/
def Sec4_cellLeft (k t : ℕ) (D : Segment) (j : ℕ) : ℝ :=
  D.left + j * Par.rho k t

theorem Sec4_cellLeft_bounds {k t : ℕ} {D : Segment} (h0 : 0 ≤ D.left)
    (hr : D.right k t ≤ 1) {j : ℕ} (hj : j < D.n) :
    0 ≤ Sec4_cellLeft k t D j ∧ Sec4_cellLeft k t D j + Par.rho k t ≤ 1 := by
  have hcnt : (j : ℝ) + 1 ≤ D.n := by exact_mod_cast hj
  unfold Sec4_cellLeft
  have hp := (Sec4_rho_pos k t).le
  refine ⟨add_nonneg h0 (mul_nonneg (Nat.cast_nonneg _) hp), ?_⟩
  unfold Segment.right at hr
  linarith [mul_le_mul_of_nonneg_right hcnt hp]

theorem Sec4_trimHalves_grid {k t : ℕ} {x b : ℝ} (hx : Sec4_Mul (Par.rho k t) x)
    (hb : Sec4_Mul (Par.w k t) b) :
    Sec4_Mul (Par.e k t) (Par.rho k t / 2 - b) ∧
      Sec4_Mul (Par.rho k (t + Par.Q k)) x ∧
      Sec4_Mul (Par.rho k (t + Par.Q k)) (x + Par.rho k t / 2 + b) := by
  have hρ := Sec4_rho_mul k t (Par.Q k)
  have hhalf := (Sec4_e_w k t).trans (Sec4_w_rho k t)
  have he : Sec4_Mul (Par.rho k (t + Par.Q k)) (Par.e k t) :=
    (show Sec4_Mul (Par.rho k (t + Par.Q k)) (2 * Par.rho k (t + Par.Q k)) from ⟨2, by simp⟩).trans
      (Sec4_rhoQ_e k t)
  have hb' := (Sec4_e_w k t).trans hb
  refine ⟨hhalf.sub hb', hρ.trans hx, ?_⟩
  exact (hρ.trans hx).add (he.trans hhalf) |>.add (he.trans hb')

theorem Sec4_V_half_int (k : ℕ) :
    Par.V k / 2 = ((2 ^ (2 * k + 23) : ℕ) : ℝ) := by
  rw [Sec4_V_pow, Nat.cast_pow, Nat.cast_ofNat,
    show 2 * k + 24 = (2 * k + 23) + 1 by omega, pow_succ]
  ring

theorem Sec4_prepared_shift_e {k t : ℕ} {B : ℝ}
    (hB : Sec4_Mul (Par.e k t) B) :
    Sec4_Mul (Par.e k t) (Par.V k * B / 2) := by
  obtain ⟨n, hn⟩ := hB
  refine ⟨(2 ^ (2 * k + 23) : ℕ) * n, ?_⟩
  rw [hn, Int.cast_mul, Int.cast_natCast, ← Sec4_V_half_int]
  ring

theorem Sec4_prepared_shift_tau {k J t : ℕ} {B : ℝ}
    (ht : t ≤ J) (hB : Sec4_Mul (Par.e k t) B) :
    Sec4_Mul (Par.tau k J) (Par.V k * B / 2) := by
  obtain ⟨i, hi⟩ := hB
  convert (Sec4_tau_Ve ht).zmul i using 1
  rw [hi]
  ring

theorem Sec4_trimmed_shift_H {k t : ℕ} {b : ℝ} (hb : Sec4_Mul (Par.w k t) b) :
    Sec4_Mul (Par.H k t) (Par.V k * (Par.rho k t - 2 * b) / 2) := by
  have h := (Sec4_w_rho k t).sub hb
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  have he : Par.rho k t - 2 * b = 2 * (i * Par.w k t) := by linarith
  rw [he, ← Sec4_Vw]
  ring

theorem Sec4_preserve_e {k t : ℕ} {d : ℝ} (hd : Sec4_Mul (Par.e k t) d)
    (z : TwoTorus) : up d z ∈ stripes (Par.e k t) ↔ z ∈ stripes (Par.e k t) := by
  obtain ⟨n, rfl⟩ := hd
  apply Edge_up_stripes (M := 2 ^ (t + 9 * k + 168))
  rw [Sec4_e_pow, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem Sec4_preserve_F {k J : ℕ} {d : ℝ} (hd : Sec4_Mul (Par.tau k J) d)
    (z : TwoTorus) : up d z ∈ Par.F k J ↔ z ∈ Par.F k J := by
  obtain ⟨n, rfl⟩ := hd
  apply Edge_up_stripes (M := 2 ^ (J + 33 * k + 744))
  rw [Sec4_tau_pow, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem Sec4_Exterior.agreeRight_of_period {x y d α β : ℝ} {ms : List Move}
    (he : Sec4_Exterior x y d ms) (hv : ∀ μ ∈ ms, μ.Valid)
    (hy : 0 ≤ y) (hα : y ≤ α) (hβ : β ≤ 1) {X P : Set TwoTorus}
    (hp : ∀ z, up d z ∈ P ↔ z ∈ P) (h : AgreeOn X P (column α β)) :
    AgreeOn (compose ms '' X) P (column α β) := by
  have hh := he.agreeRight hv hy hα hβ h
  rwa [show {z | up d z ∈ P} = P from Set.ext hp] at hh

end TwoThirds
