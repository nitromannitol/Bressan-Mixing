import TwoThirds.FlowSlideHam
import Superexponential.Ambrosio.TurnUnique

/-!
# The Hamiltonian of the slide in centred coordinates (card 08b)

`FlowSlide_Hc` is the Hamiltonian of the other writer, with the exact bodies of the card:
`Y = ctr (x + W/2) (y + h/2) 0 p ∈ [-1/2, 1/2)²` are the coordinates centred at the centre of the
rectangle, and `Hc = σ a max 0 (min (h/2 - |Y₁|) (h (W/2 - |Y₀|)/a))`.

`FlowSlide_H_eq_Hc`: for `0 < a ≤ h ≤ 1` and `0 < W ≤ 1`, `FlowSlide_H = FlowSlide_Hc` everywhere. With
`u = fract (p₀ - x)`, `Y₀ = u - W/2 - n` for an integer `n`; if `u ∈ (0, W)` then `n = 0`, and otherwise
`|Y₀| ≥ W/2` (`FlowSlide_coord`); the same for `v`, `Y₁` and `h`. Inside the rectangle both sides are
`σ a slideLev W h a u v`, since `min (v, h - v) = h/2 - |v - h/2|`; outside (or on its boundary) both are `0`.

`FlowSlide_ham_ae_c` is `FlowSlide_ham_ae` with `FlowSlide_Hc` and `EuclideanSpace.single` written out.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus Plane project pl)
open Superexponential.Ambrosio.Turn (ctr)

/-- The centred coordinates of the other writer. -/
def FlowSlide_Yh (x y W h : ℝ) (p : Plane) : Plane := ctr (x + W / 2) (y + h / 2) 0 p

/-- The Hamiltonian of the other writer. -/
def FlowSlide_Hc (x y W h a : ℝ) (cw : Bool) (p : Plane) : ℝ :=
  (if cw then 1 else -1) * (a * max 0 (min (h / 2 - |FlowSlide_Yh x y W h p 1|)
    (h * (W / 2 - |FlowSlide_Yh x y W h p 0|) / a)))

theorem FlowSlide_minabs (c t : ℝ) : min t (c - t) = c / 2 - |t - c / 2| := by
  rcases le_total t (c / 2) with e | e
  · rw [min_eq_left (show t ≤ c - t by linarith), abs_of_nonpos (show t - c / 2 ≤ 0 by linarith)]
    ring
  · rw [min_eq_right (show c - t ≤ t by linarith), abs_of_nonneg (show 0 ≤ t - c / 2 by linarith)]
    ring

theorem FlowSlide_minabs2 {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (W u : ℝ) :
    min (h * u / a) (h * (W - u) / a) = h * (W / 2 - |u - W / 2|) / a := by
  rcases le_total u (W / 2) with e | e
  · have hle : h * u / a ≤ h * (W - u) / a :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hh.le) ha.le
    rw [min_eq_left hle, abs_of_nonpos (show u - W / 2 ≤ 0 by linarith)]
    ring
  · have hle : h * (W - u) / a ≤ h * u / a :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hh.le) ha.le
    rw [min_eq_right hle, abs_of_nonneg (show 0 ≤ u - W / 2 by linarith)]
    ring

/-- One coordinate: `Y = u - L/2 - n` with `u ∈ [0, 1)` and `Y ∈ [-1/2, 1/2)`. -/
theorem FlowSlide_coord {L u Y : ℝ} {n : ℤ} (hL0 : 0 < L) (hL1 : L ≤ 1) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hY0 : -(1 / 2) ≤ Y) (hY1 : Y < 1 / 2) (hY : Y = u - L / 2 - n) :
    (0 < u ∧ u < L → Y = u - L / 2) ∧ (¬(0 < u ∧ u < L) → L / 2 - |Y| ≤ 0) := by
  constructor
  · rintro ⟨a1, a2⟩
    have h1 : (n : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < n := by linarith
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    have hn : n = 0 := by omega
    rw [hY, hn]
    simp
  · intro hn
    rcases lt_trichotomy n 0 with c | c | c
    · have hc : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have := le_abs_self Y
      linarith
    · rw [c] at hY
      push_cast at hY
      by_cases hu : u < L
      · have hu' : u ≤ 0 := by
          by_contra hc
          exact hn ⟨not_le.mp hc, hu⟩
        have := neg_le_abs Y
        linarith
      · have := le_abs_self Y
        linarith [not_lt.mp hu]
    · have hc : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have := neg_le_abs Y
      linarith

section
variable {x y W h a : ℝ} {cw : Bool}

theorem FlowSlide_Yh_zero (p : Plane) :
    ∃ n : ℤ, FlowSlide_Yh x y W h p 0 = (p 0 - x - ⌊p 0 - x⌋) - W / 2 - n := by
  refine ⟨round (p 0 - (x + W / 2)) - ⌊p 0 - x⌋, ?_⟩
  have hL : Superexponential.Ambrosio.Turn.liftCenter (x + W / 2) (y + h / 2) 0 0 = x + W / 2 := by
    simp [Superexponential.Ambrosio.Turn.liftCenter]
  rw [FlowSlide_Yh, Superexponential.Ambrosio.Turn.ctr_apply, hL]
  push_cast
  ring

theorem FlowSlide_Yh_one (p : Plane) :
    ∃ n : ℤ, FlowSlide_Yh x y W h p 1 = (p 1 - y - ⌊p 1 - y⌋) - h / 2 - n := by
  refine ⟨round (p 1 - (y + h / 2)) - ⌊p 1 - y⌋, ?_⟩
  have hL : Superexponential.Ambrosio.Turn.liftCenter (x + W / 2) (y + h / 2) 0 1 = y + h / 2 := by
    simp [Superexponential.Ambrosio.Turn.liftCenter]
  rw [FlowSlide_Yh, Superexponential.Ambrosio.Turn.ctr_apply, hL]
  push_cast
  ring

theorem FlowSlide_Yh_mem (p : Plane) (i : Fin 2) :
    FlowSlide_Yh x y W h p i ∈ Ico (-(1 / 2 : ℝ)) (1 / 2) :=
  Superexponential.Ambrosio.Turn.rep_mem_Ico _ i

/-- **The two Hamiltonians are equal everywhere.** -/
theorem FlowSlide_H_eq_Hc (ha : 0 < a) (hah : a ≤ h) (hh1 : h ≤ 1) (hW : 0 < W) (hW1 : W ≤ 1) :
    FlowSlide_H x y W h a cw = FlowSlide_Hc x y W h a cw := by
  funext p
  have hh : 0 < h := ha.trans_le hah
  obtain ⟨n0, e0⟩ := FlowSlide_Yh_zero (x := x) (y := y) (W := W) (h := h) p
  obtain ⟨n1, e1⟩ := FlowSlide_Yh_one (x := x) (y := y) (W := W) (h := h) p
  have hY0 := FlowSlide_Yh_mem (x := x) (y := y) (W := W) (h := h) p 0
  have hY1 := FlowSlide_Yh_mem (x := x) (y := y) (W := W) (h := h) p 1
  have hu0 : 0 ≤ p 0 - x - ⌊p 0 - x⌋ := by linarith [Int.floor_le (p 0 - x)]
  have hu1 : p 0 - x - ⌊p 0 - x⌋ < 1 := by linarith [Int.lt_floor_add_one (p 0 - x)]
  have hv0 : 0 ≤ p 1 - y - ⌊p 1 - y⌋ := by linarith [Int.floor_le (p 1 - y)]
  have hv1 : p 1 - y - ⌊p 1 - y⌋ < 1 := by linarith [Int.lt_floor_add_one (p 1 - y)]
  rw [FlowSlide_H, FlowSlide_Hc, FlowSlide_lc_eq, FlowSlide_sg]
  generalize FlowSlide_Yh x y W h p 0 = Y0 at *
  generalize FlowSlide_Yh x y W h p 1 = Y1 at *
  generalize p 0 - x - ⌊p 0 - x⌋ = u at *
  generalize p 1 - y - ⌊p 1 - y⌋ = v at *
  obtain ⟨c0in, c0out⟩ := FlowSlide_coord hW hW1 hu0 hu1 hY0.1 hY0.2 e0
  obtain ⟨c1in, c1out⟩ := FlowSlide_coord hh hh1 hv0 hv1 hY1.1 hY1.2 e1
  unfold FlowSlide_psi
  by_cases hb : ((u, v) : ℝ × ℝ) ∈ FlowSlide_box W h
  · rw [if_pos hb]
    simp only [FlowSlide_box, mem_prod, mem_Ioo] at hb
    obtain ⟨⟨u0, u1⟩, v0, v1⟩ := hb
    dsimp only [slideLev]
    rw [c0in ⟨u0, u1⟩, c1in ⟨v0, v1⟩, FlowSlide_minabs h v, FlowSlide_minabs2 hh ha W u]
    have hv : |v - h / 2| < h / 2 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    have hu : |u - W / 2| < W / 2 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    have hpos : 0 < min (h / 2 - |v - h / 2|) (h * (W / 2 - |u - W / 2|) / a) :=
      lt_min (by linarith) (div_pos (mul_pos hh (by linarith)) ha)
    rw [max_eq_right hpos.le]
    ring
  · rw [if_neg hb]
    simp only [FlowSlide_box, mem_prod, mem_Ioo] at hb
    have hm : min (h / 2 - |Y1|) (h * (W / 2 - |Y0|) / a) ≤ 0 := by
      by_cases h0 : 0 < u ∧ u < W
      · exact (min_le_left _ _).trans (c1out fun h1 => hb ⟨h0, h1⟩)
      · have hX := mul_le_mul_of_nonneg_left (c0out h0) hh.le
        rw [mul_zero] at hX
        refine (min_le_right _ _).trans ?_
        rw [div_le_iff₀ ha, zero_mul]
        exact hX
    rw [max_eq_left hm]
    ring

/-- `FlowSlide_ham_ae` for the other writer's Hamiltonian, with the directions written out. -/
theorem FlowSlide_ham_ae_c (ha : 0 < a) (hah : a ≤ h) (hh1 : h ≤ 1) (hW : 0 < W) (hW1 : W ≤ 1) :
    ∀ᵐ p : Plane,
      slideField x y W h a cw (project p) 0 =
          -lineDeriv ℝ (FlowSlide_Hc x y W h a cw) p (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∧
        slideField x y W h a cw (project p) 1 =
          lineDeriv ℝ (FlowSlide_Hc x y W h a cw) p (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  rw [← FlowSlide_H_eq_Hc ha hah hh1 hW hW1]
  exact FlowSlide_ham_ae ha (ha.trans_le hah)

end

end TwoThirds
