import TwoThirds.Sec4_FirstReserve
import TwoThirds.Sec4_Span

/-!
# Reassembly geometry at one center

The moved halves and the final positions of both reserves are strictly inside
the same recut cell. Two successive cells therefore provide exactly the span
and the reserve coordinates of the compression call.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

def Sec4_recutLeft (k t : ℕ) (D : Segment) (j : ℕ) : ℝ :=
  D.left + j * (Par.rho k t / 2)

theorem Sec4_recutLeft_center (k t : ℕ) (D : Segment) (j : ℕ) :
    Sec4_recutLeft k t D j = Sec4_recutCenter k t D j - Par.rho k t / 4 := by
  unfold Sec4_recutLeft Sec4_recutCenter
  ring

theorem Sec4_recutLeft_succ (k t : ℕ) (D : Segment) (j : ℕ) :
    Sec4_recutLeft k t D (j + 1) = Sec4_recutLeft k t D j + Par.rho k t / 2 := by
  unfold Sec4_recutLeft
  push_cast
  ring

theorem Sec4_recutCenter_succ (k t : ℕ) (D : Segment) (j : ℕ) :
    Sec4_recutCenter k t D (j + 1) = Sec4_recutCenter k t D j + Par.rho k t / 2 := by
  unfold Sec4_recutCenter
  push_cast
  ring

theorem Sec4_recutLeft_bounds {k t : ℕ} {D : Segment} {j : ℕ} (hj : j < 2 * D.n) :
    D.left ≤ Sec4_recutLeft k t D j ∧ Sec4_recutLeft k t D (j + 1) ≤ D.right k t := by
  have hρ := (Sec4_rho_pos k t).le
  have hh : 0 ≤ Par.rho k t / 2 := div_nonneg hρ (by norm_num)
  have hj' : (j : ℝ) + 1 ≤ 2 * D.n := by exact_mod_cast hj
  rw [Sec4_recutLeft_succ, Sec4_recutLeft, Segment.right]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by positivity)),
    by linarith [mul_le_mul_of_nonneg_right hj' hh]⟩

/-- The two displaced halves of the old finished column on `rowsR H`. -/
def Sec4_movedHalfLeft (l d d' : ℝ) : ℝ := l - 2 * d - d'

def Sec4_movedHalfRight (l d d' : ℝ) : ℝ := l + d + d'

theorem Sec4_movedHalves_bounds {k t : ℕ} (hk : 5 ≤ k) {D : Segment}
    (hD : ∀ i < D.n,
      Sec4_Mul (Par.w k t) (D.b i) ∧ 0 ≤ D.b i ∧ D.b i ≤ Par.rho k t / 1024)
    {j : ℕ} (hj : j < 2 * D.n) :
    let l := Sec4_recutCenter k t D j
    let d := dHalf (Par.w k t) D.n D.b j
    let d' := dHalf (Par.w k t) D.n D.b (j + 1)
    let q := Sec4_reserveDistance k t D j
    let g := Par.g k t
    let x := Sec4_reserveLeft k t D j
    let y := Sec4_reserveRight k t D j
    Sec4_recutLeft k t D j < x ∧ x + g < Sec4_movedHalfLeft l d d' ∧
    Sec4_movedHalfLeft l d d' + d ≤ l - d ∧ l ≤ l + d ∧
    l + d ≤ Sec4_movedHalfRight l d d' ∧ Sec4_movedHalfRight l d d' + d < y ∧
    y + g < Sec4_recutLeft k t D (j + 1) ∧
    x + g ≤ l - d' - g ∧ l + d' + g ≤ y ∧ d + d' ≤ q := by
  intro l d d' q g x y
  have hρ := Sec4_rho_pos k t
  have hg := Sec4_g_pos k t
  have hd := (Sec4_dHalf_bounds hD hj.le).2.1
  have hd' := (Sec4_dHalf_bounds hD (by omega : j + 1 ≤ 2 * D.n)).2.1
  have hq := (Sec4_reserve_distance_bounds hk hD hj).2.2
  rw [Sec4_recutLeft_succ, Sec4_recutLeft_center]
  dsimp only [x, y, q, g, l, d, d', Sec4_reserveLeft, Sec4_reserveRight, Sec4_reserveDistance,
    Sec4_movedHalfRight, Sec4_movedHalfLeft] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The fraction of a right reserve consumed by one use of the compression primitive
is a multiple of both the finish width unit and the period width unit. -/
theorem Sec4_compression_use_grid (k t : ℕ) (n : ℕ) :
    Sec4_Mul (Par.e k t) (n * (2 * Par.w k t)) ∧
      Sec4_Mul (Par.H k t) (Par.V k * (n * (2 * Par.w k t)) / 2) := by
  refine ⟨?_, ⟨n, ?_⟩⟩
  · obtain ⟨i, hi⟩ := Sec4_e_w k t
    refine ⟨2 * n * i, ?_⟩
    push_cast
    rw [hi]
    ring
  · push_cast
    rw [show Par.V k * ((n : ℝ) * (2 * Par.w k t)) / 2 = n * (Par.V k * Par.w k t) by ring,
      Sec4_Vw]

theorem Sec4_reserve_shift_of_cursor {k t : ℕ} {n : ℕ} :
    Sec4_Mul (Par.H k t) (Par.V k * (Par.g k t - n * (2 * Par.w k t)) / 2) := by
  convert (Sec4_g_shift_H k t).sub (Sec4_compression_use_grid k t n).2 using 1
  ring

end TwoThirds
