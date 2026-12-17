import TwoThirds.Sec4_Groups
import TwoThirds.SlideGroup

/-!
# The edge and slide patterns at the refinement scales

At the `j`th interval of width `r = ρ_t / 2`, the edge pairs have shifted the ordinary
material by `floor(j / 2)` increments of `3 H_t / 2`. This gives the pattern used by
`slide_group`. The slide phase is the actual product of alternating slides from the
paper at the refinement scales.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus)

theorem Sec4_up_floor {H : ℝ} {M : ℕ} (hH : 0 < H) (hM : H * (M : ℝ) = 1)
    (i : ℤ) (z : TwoTorus) :
    ⌊2 * rep (up (i * H / 2) z).2 / H⌋ =
      ⌊2 * rep z.2 / H⌋ + (i - 2 * (⌊rep z.2 + i * H / 2⌋ * (M : ℤ))) := by
  have he : (up (i * H / 2) z).2 = ((rep z.2 + i * H / 2 : ℝ) : UnitAddCircle) := by
    simp only [up, AddCircle.coe_add, coe_rep]
  rw [he, rep_coe, Int.fract]
  have hm : (M : ℝ) = 1 / H := by rw [eq_div_iff hH.ne', mul_comm]; exact hM
  have he' : 2 * (rep z.2 + i * H / 2 - (⌊rep z.2 + i * H / 2⌋ : ℤ)) / H =
      2 * rep z.2 / H + ((i - 2 * (⌊rep z.2 + i * H / 2⌋ * (M : ℤ)) : ℤ) : ℝ) := by
    push_cast
    rw [hm]
    field_simp
    ring
  rw [he', Int.floor_add_intCast]

theorem Sec4_edge_middle_iff {H r α : ℝ} {M j : ℕ} (hH : 0 < H) (hM : H * (M : ℝ) = 1)
    (hr : 0 < r) {z : TwoTorus}
    (h0 : (j : ℝ) ≤ (rep z.1 - α) / r) (h1 : (rep z.1 - α) / r < j + 1) :
    up ((j / 2 : ℕ) * (3 * H / 2)) z ∈ checker H (2 * r) α ↔ z ∈ middle H r α := by
  have hj : ⌊(rep z.1 - α) / r⌋ = (j : ℤ) := by
    apply Int.floor_eq_iff.mpr
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  have he : (rep z.1 - α) / (2 * r) + 1 / 2 = ((rep z.1 - α) / r + 1) / 2 := by
    field_simp
  have hj2 : ⌊(rep z.1 - α) / (2 * r) + 1 / 2⌋ = ((j + 1) / 2 : ℕ) := by
    have hl : (2 * ((j + 1) / 2) : ℕ) ≤ j + 1 := by omega
    have hu : j + 1 ≤ (2 * ((j + 1) / 2) + 1 : ℕ) := by omega
    have hl' : 2 * (((j + 1) / 2 : ℕ) : ℝ) ≤ j + 1 := by exact_mod_cast hl
    have hu' : (j : ℝ) + 1 ≤ 2 * (((j + 1) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hu
    rw [he]
    apply Int.floor_eq_iff.mpr
    simp only [Int.cast_natCast]
    constructor <;> linarith
  let i : ℤ := 3 * ((j / 2 : ℕ) : ℤ)
  have hi : i = 3 * ((j / 2 : ℕ) : ℤ) := rfl
  have heS : ((j / 2 : ℕ) : ℝ) * (3 * H / 2) = (i : ℝ) * H / 2 := by
    simp only [hi, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    ring
  change Even (⌊2 * rep (up _ z).2 / H⌋ + ⌊(rep z.1 - α) / (2 * r) + 1 / 2⌋) ↔
    Even (⌊2 * rep z.2 / H⌋ + ⌊(rep z.1 - α) / r⌋)
  rw [heS, Sec4_up_floor hH hM i z, hj, hj2]
  simp only [Int.even_iff, hi]
  omega

/-- The number of height-`H_t/2` rectangles in the span. -/
def Sec4_slideBands (k t : ℕ) : ℕ := 2 ^ (t + k + 1)

theorem Sec4_slideBands_height (k t : ℕ) :
    (Sec4_slideBands k t : ℝ) * (Par.H k t / 2) = 1 := by
  rw [Sec4_slideBands, Nat.cast_pow, Nat.cast_ofNat, Sec4_H_pow, Sec4_half_pow]
  field_simp

/-- The actual slide program from (3.3), with the span specified by its left edge and width. -/
def Sec4_slides (k t : ℕ) (x W : ℝ) : List Move :=
  slideGroup x W (Par.H k t / 2) (Par.rho k t / 4) (Sec4_slideBands k t)

theorem Sec4_slides_support {k t : ℕ} {x W : ℝ} (hx : 0 ≤ x) (hxW : x + W ≤ 1)
    {μ : Move} (hμ : μ ∈ Sec4_slides k t x W) {z : TwoTorus}
    (hz : rep z.1 ≤ x ∨ x + W ≤ rep z.1) :
    μ.map z = z := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hμ
  have hj1 : (j : ℝ) + 1 ≤ Sec4_slideBands k t := by
    exact_mod_cast (List.mem_range.mp hj)
  have hh0 : 0 ≤ Par.H k t / 2 := div_nonneg (Sec4_H_pos k t).le (by norm_num)
  have hheight : (j : ℝ) * (Par.H k t / 2) + Par.H k t / 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hj1 hh0
    rw [Sec4_slideBands_height] at h
    linarith
  have hno : z ∉ rect x (j * (Par.H k t / 2)) W (Par.H k t / 2) := by
    intro hi
    have hh := (grp_rect_rep hx hxW (mul_nonneg (Nat.cast_nonneg _) hh0) hheight).mp hi
    rcases hz with h | h <;> linarith [hh.1.1, hh.1.2]
  simp [gMove, Move.map, hno]

/-- The scaled version of the slide-group estimate, including its exact cost. -/
theorem Sec4_slides_cost (k t : ℕ) (x W : ℝ) :
    totalCost (Sec4_slides k t x W) = W / (2 * Par.m k) + Par.H k t / 2 := by
  have hband := Sec4_slideBands_height k t
  have hH := Sec4_H_pos k t
  have hm := Sec4_m_pos k
  have e : (Sec4_slideBands k t : ℝ) = 2 / Par.H k t := by
    rw [eq_div_iff hH.ne']
    linarith
  rw [Sec4_slides, group_cost, e, Par.rho]
  field_simp
  ring

/-- Given the uniform end rectangles from the edge phase, the slide is valid and has
the prescribed preimage on each interior band. -/
theorem Sec4_slides_spec {k t : ℕ} {x W : ℝ} (hx : 0 ≤ x) (hxW : x + W ≤ 1)
    (hW : Par.rho k t ≤ W) (X : Set TwoTorus)
    (hend : ∀ j < Sec4_slideBands k t,
      EndsOK x (j * (Par.H k t / 2)) W (Par.H k t / 2) (Par.rho k t / 4) X) :
    (∀ μ ∈ Sec4_slides k t x W, μ.Valid) ∧
      ∀ j < Sec4_slideBands k t,
        AgreeOn (compose (Sec4_slides k t x W) '' X)
          (slideRead (Par.H k t) (Par.rho k t / 4) X)
          (rect (x + Par.rho k t / 4) (j * (Par.H k t / 2))
            (W - Par.rho k t / 2) (Par.H k t / 2)) := by
  have ham : 2 * Par.m k * (Par.rho k t / 4) = Par.H k t / 2 := by
    rw [Sec4_H_mrho]
    ring
  have ha : 0 < Par.rho k t / 4 := div_pos (Sec4_rho_pos k t) (by norm_num)
  obtain ⟨hv, _, _, h⟩ := slide_group (Sec4_slideBands_height k t) (Cost_one_le_m k)
    ham ha hx hxW (by linarith) X hend
  refine ⟨hv, fun j hj => ?_⟩
  have hH : 2 * (Par.H k t / 2) = Par.H k t := by ring
  have hρ : 2 * (Par.rho k t / 4) = Par.rho k t / 2 := by ring
  simpa only [Sec4_slides, hH, hρ] using (h j hj).1

end TwoThirds
