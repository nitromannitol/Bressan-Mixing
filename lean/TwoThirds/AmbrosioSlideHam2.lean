import TwoThirds.AmbrosioSlideHam

/-!
# The Hamiltonian of the slide (tex 445-449), second part

* `AmbrosioSlide_N`: the null set (tex 449's jump set): the boundary of the rectangle `|Y₀| = W/2`,
  `|Y₁| = h/2`, the ridge `Y₁ = 0` (and the line `Y₀ = 0`, where the two triangles would meet if
  `W < a`), and the four corner segments `a(h/2 - |Y₁|) = h(W/2 - |Y₀|)`;
  `AmbrosioSlide_volume_N`: it has volume zero.
* `AmbrosioSlide_lineDeriv`: off `N`, `∂ᵥH = ∇·v` with `∇ = AmbrosioSlide_grad`, the gradient of the
  active piece: `(0, -a sgn Y₁)` on the trapezoids, `(-h sgn Y₀, 0)` on the triangles, `0` outside.
* `AmbrosioSlide_speed`: `J∇H = (-∂₂H, ∂₁H)` is `(a sgn Y₁, 0)` on the trapezoids and
  `(0, -h sgn Y₀)` on the triangles: the bottom moves left and the top right at speed `a`, the left
  side moves up and the right side down at speed `h`. This is the clockwise motion of tex 447-449 and
  of `slideLocal` with `cw = true` (Statements l. 103-122: bottom `(R - aσ, B)` leftward, left side
  `(L, B + h(σ - th))` upward). The slide with `cw = false` is the inverse motion, the flow of `-ψ`.
* `AmbrosioSlide_conserved`: part B (`AmbrosioHam_conserved`) for `H`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal

namespace TwoThirds

open Superexponential (Plane project lattice)
open Superexponential.Ambrosio (mollify IsFlow)
open Superexponential.Ambrosio.Turn

/-! ### The null set -/

/-- The boundary of the rectangle, the ridge, the middle line and the four corner segments. -/
def AmbrosioSlide_N (x y W h a : ℝ) : Set Plane :=
  {p | |AmbrosioSlide_Y x y W h p 0| = W / 2 ∨ |AmbrosioSlide_Y x y W h p 1| = h / 2 ∨
    AmbrosioSlide_Y x y W h p 0 = 0 ∨ AmbrosioSlide_Y x y W h p 1 = 0 ∨
    a * (h / 2 - |AmbrosioSlide_Y x y W h p 1|) = h * (W / 2 - |AmbrosioSlide_Y x y W h p 0|)}

theorem AmbrosioSlide_form_ne {h : ℝ} (hh : 0 < h) (s : ℝ) :
    h • coord 0 + s • coord 1 ≠ 0 := by
  intro H
  have := congrArg (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) H
  simp [coord] at this
  exact hh.ne' this

theorem AmbrosioSlide_volume_N (x y W : ℝ) {h a : ℝ} (hh : 0 < h) :
    volume (AmbrosioSlide_N x y W h a) = 0 := by
  set L := liftCenter (x + W / 2) (y + h / 2) 0
  refine volume_null_of_levels (fun k =>
    [(coord 0, L 0 + k 0 + W / 2), (coord 0, L 0 + k 0 - W / 2),
     (coord 1, L 1 + k 1 + h / 2), (coord 1, L 1 + k 1 - h / 2),
     (coord 0, L 0 + k 0), (coord 1, L 1 + k 1),
     (h • coord 0 + (-a) • coord 1, (h * W - a * h) / 2 + h * (L 0 + k 0) - a * (L 1 + k 1)),
     (h • coord 0 + a • coord 1, (h * W - a * h) / 2 + h * (L 0 + k 0) + a * (L 1 + k 1)),
     (h • coord 0 + a • coord 1, -((h * W - a * h) / 2) + h * (L 0 + k 0) + a * (L 1 + k 1)),
     (h • coord 0 + (-a) • coord 1,
       -((h * W - a * h) / 2) + h * (L 0 + k 0) - a * (L 1 + k 1))]) ?_ ?_
  · intro k Lb hLb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hLb
    rcases hLb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [coord_ne_zero 0, coord_ne_zero 0, coord_ne_zero 1, coord_ne_zero 1, coord_ne_zero 0,
      coord_ne_zero 1, AmbrosioSlide_form_ne hh _, AmbrosioSlide_form_ne hh _,
      AmbrosioSlide_form_ne hh _, AmbrosioSlide_form_ne hh _]
  · intro p hp'
    have hp : |AmbrosioSlide_Y x y W h p 0| = W / 2 ∨ |AmbrosioSlide_Y x y W h p 1| = h / 2 ∨
        AmbrosioSlide_Y x y W h p 0 = 0 ∨ AmbrosioSlide_Y x y W h p 1 = 0 ∨
        a * (h / 2 - |AmbrosioSlide_Y x y W h p 1|) =
          h * (W / 2 - |AmbrosioSlide_Y x y W h p 0|) := hp'
    refine ⟨nearest (p - L), ?_⟩
    have h0 : AmbrosioSlide_Y x y W h p 0 = p 0 - (L 0 + nearest (p - L) 0) := ctr_apply' _ _ _ p 0
    have h1 : AmbrosioSlide_Y x y W h p 1 = p 1 - (L 1 + nearest (p - L) 1) := ctr_apply' _ _ _ p 1
    generalize AmbrosioSlide_Y x y W h p 0 = Y0 at h0 hp
    generalize AmbrosioSlide_Y x y W h p 1 = Y1 at h1 hp
    rcases hp with hp | hp | hp | hp | hp
    · rcases (abs_eq (by linarith [abs_nonneg Y0] : (0 : ℝ) ≤ W / 2)).mp hp with e | e
      · exact ⟨(coord 0, L 0 + nearest (p - L) 0 + W / 2), by simp,
          by simp only [coord_apply]; linarith⟩
      · exact ⟨(coord 0, L 0 + nearest (p - L) 0 - W / 2), by simp,
          by simp only [coord_apply]; linarith⟩
    · rcases (abs_eq (by linarith [abs_nonneg Y1] : (0 : ℝ) ≤ h / 2)).mp hp with e | e
      · exact ⟨(coord 1, L 1 + nearest (p - L) 1 + h / 2), by simp,
          by simp only [coord_apply]; linarith⟩
      · exact ⟨(coord 1, L 1 + nearest (p - L) 1 - h / 2), by simp,
          by simp only [coord_apply]; linarith⟩
    · exact ⟨(coord 0, L 0 + nearest (p - L) 0), by simp, by simp only [coord_apply]; linarith⟩
    · exact ⟨(coord 1, L 1 + nearest (p - L) 1), by simp, by simp only [coord_apply]; linarith⟩
    · rcases abs_cases Y0 with ⟨a0, -⟩ | ⟨a0, -⟩ <;> rcases abs_cases Y1 with ⟨a1, -⟩ | ⟨a1, -⟩ <;>
        rw [a0, a1] at hp
      · refine ⟨(h • coord 0 + (-a) • coord 1, (h * W - a * h) / 2 +
          h * (L 0 + nearest (p - L) 0) - a * (L 1 + nearest (p - L) 1)), by simp, ?_⟩
        simp only [add_apply, smul_apply, smul_eq_mul,
          coord_apply]
        linear_combination hp - h * h0 + a * h1
      · refine ⟨(h • coord 0 + a • coord 1, (h * W - a * h) / 2 +
          h * (L 0 + nearest (p - L) 0) + a * (L 1 + nearest (p - L) 1)), by simp, ?_⟩
        simp only [add_apply, smul_apply, smul_eq_mul,
          coord_apply]
        linear_combination hp - h * h0 - a * h1
      · refine ⟨(h • coord 0 + a • coord 1, -((h * W - a * h) / 2) +
          h * (L 0 + nearest (p - L) 0) + a * (L 1 + nearest (p - L) 1)), by simp, ?_⟩
        simp only [add_apply, smul_apply, smul_eq_mul,
          coord_apply]
        linear_combination -hp - h * h0 - a * h1
      · refine ⟨(h • coord 0 + (-a) • coord 1, -((h * W - a * h) / 2) +
          h * (L 0 + nearest (p - L) 0) - a * (L 1 + nearest (p - L) 1)), by simp, ?_⟩
        simp only [add_apply, smul_apply, smul_eq_mul,
          coord_apply]
        linear_combination -hp - h * h0 + a * h1

/-! ### The gradient of the active piece -/

/-- The sign `±1` of a real number (`-1` at `0`). -/
def AmbrosioSlide_sgn (r : ℝ) : ℝ := if 0 < r then 1 else -1

theorem AmbrosioSlide_sgn_abs (r : ℝ) : |AmbrosioSlide_sgn r| = 1 := by
  unfold AmbrosioSlide_sgn; split_ifs <;> simp

theorem AmbrosioSlide_sgn_mul {r : ℝ} (hr : r ≠ 0) : 0 < AmbrosioSlide_sgn r * r := by
  unfold AmbrosioSlide_sgn
  split_ifs with h
  · linarith
  · have : r < 0 := lt_of_le_of_ne (not_lt.1 h) hr
    linarith

/-- The gradient of the active piece of `H`: `0` outside the rectangle, `(0, -a sgn Y₁)` on the
trapezoids `h/2 - |Y₁| < h(W/2 - |Y₀|)/a`, `(-h sgn Y₀, 0)` on the triangles. -/
def AmbrosioSlide_grad (x y W h a : ℝ) (p : Plane) : Plane :=
  if W / 2 < |AmbrosioSlide_Y x y W h p 0| ∨ h / 2 < |AmbrosioSlide_Y x y W h p 1| then 0
  else if h / 2 - |AmbrosioSlide_Y x y W h p 1| <
      h * (W / 2 - |AmbrosioSlide_Y x y W h p 0|) / a then
    vec 0 (-(a * AmbrosioSlide_sgn (AmbrosioSlide_Y x y W h p 1)))
  else vec (-(h * AmbrosioSlide_sgn (AmbrosioSlide_Y x y W h p 0))) 0

/-- **The line derivatives of `H` off the null set** are those of the active piece. -/
theorem AmbrosioSlide_lineDeriv (x y : ℝ) {W h a : ℝ} (hW1 : W ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
    (ha : 0 < a) {p : Plane} (hp : p ∉ AmbrosioSlide_N x y W h a) (v : Plane) :
    lineDeriv ℝ (AmbrosioSlide_H x y W h a) p v =
      AmbrosioSlide_grad x y W h a p 0 * v 0 + AmbrosioSlide_grad x y W h a p 1 * v 1 := by
  by_cases hout : W / 2 < |AmbrosioSlide_Y x y W h p 0| ∨ h / 2 < |AmbrosioSlide_Y x y W h p 1|
  · rw [AmbrosioSlide_lineDeriv_out x y W h ha hh hout v]
    simp only [AmbrosioSlide_grad, if_pos hout]
    simp
  have hN : ¬(|AmbrosioSlide_Y x y W h p 0| = W / 2 ∨ |AmbrosioSlide_Y x y W h p 1| = h / 2 ∨
      AmbrosioSlide_Y x y W h p 0 = 0 ∨ AmbrosioSlide_Y x y W h p 1 = 0 ∨
      a * (h / 2 - |AmbrosioSlide_Y x y W h p 1|) =
        h * (W / 2 - |AmbrosioSlide_Y x y W h p 0|)) := hp
  simp only [not_or] at hN
  obtain ⟨n1, n2, n3, n4, n5⟩ := hN
  obtain ⟨o0, o1⟩ := not_or.1 hout
  have h0 : |AmbrosioSlide_Y x y W h p 0| < W / 2 := lt_of_le_of_ne (not_lt.1 o0) n1
  have h1 : |AmbrosioSlide_Y x y W h p 1| < h / 2 := lt_of_le_of_ne (not_lt.1 o1) n2
  have hne : h / 2 - |AmbrosioSlide_Y x y W h p 1| ≠
      h * (W / 2 - |AmbrosioSlide_Y x y W h p 0|) / a := by
    intro H
    apply n5
    rw [H]
    have ha' := ha.ne'
    field_simp
  rcases lt_or_gt_of_ne hne with hT | hT
  · rw [AmbrosioSlide_lineDeriv_trap x y hW1 hh1 h0 h1 hT (AmbrosioSlide_sgn_abs _)
      (AmbrosioSlide_sgn_mul n4) v]
    simp only [AmbrosioSlide_grad, if_neg hout, if_pos hT]
    simp [vec]; ring
  · rw [AmbrosioSlide_lineDeriv_tri x y hW1 hh hh1 ha h0 h1 hT (AmbrosioSlide_sgn_abs _)
      (AmbrosioSlide_sgn_mul n3) v]
    simp only [AmbrosioSlide_grad, if_neg hout, if_neg (not_lt.2 hT.le)]
    simp [vec]; ring

/-- Almost everywhere, the line derivatives of `H` are those of the active piece. -/
theorem AmbrosioSlide_ae_lineDeriv (x y : ℝ) {W h a : ℝ} (hW1 : W ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
    (ha : 0 < a) : ∀ᵐ p : Plane, ∀ v, lineDeriv ℝ (AmbrosioSlide_H x y W h a) p v =
      AmbrosioSlide_grad x y W h a p 0 * v 0 + AmbrosioSlide_grad x y W h a p 1 * v 1 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (AmbrosioSlide_volume_N x y W (a := a) hh)]
    with p hp
  exact AmbrosioSlide_lineDeriv x y hW1 hh hh1 ha hp

/-- **The speeds (tex 449)**: off the null set, `J∇H = (-∂₂H, ∂₁H)` is `(a sgn Y₁, 0)` on the
trapezoids (speed `a` on the horizontal sides: leftward on the bottom, rightward on the top) and
`(0, -h sgn Y₀)` on the triangles (speed `h` on the vertical sides: upward on the left, downward on
the right), and `0` outside the rectangle. This is the clockwise motion of `slideLocal` with
`cw = true`. -/
theorem AmbrosioSlide_speed (x y : ℝ) {W h a : ℝ} (hW1 : W ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
    (ha : 0 < a) {p : Plane} (hp : p ∉ AmbrosioSlide_N x y W h a) :
    (-lineDeriv ℝ (AmbrosioSlide_H x y W h a) p (EuclideanSpace.single 1 1),
      lineDeriv ℝ (AmbrosioSlide_H x y W h a) p (EuclideanSpace.single 0 1)) =
    if W / 2 < |AmbrosioSlide_Y x y W h p 0| ∨ h / 2 < |AmbrosioSlide_Y x y W h p 1| then (0, 0)
    else if h / 2 - |AmbrosioSlide_Y x y W h p 1| <
        h * (W / 2 - |AmbrosioSlide_Y x y W h p 0|) / a then
      (a * AmbrosioSlide_sgn (AmbrosioSlide_Y x y W h p 1), 0)
    else (0, -(h * AmbrosioSlide_sgn (AmbrosioSlide_Y x y W h p 0))) := by
  rw [AmbrosioSlide_lineDeriv x y hW1 hh hh1 ha hp, AmbrosioSlide_lineDeriv x y hW1 hh hh1 ha hp]
  unfold AmbrosioSlide_grad
  split_ifs <;> simp [vec]

/-! ### Part B for the slide -/

/-- **Part B** (`AmbrosioHam_conserved`) for the Hamiltonian of the slide: a measurable bounded
field equal to `J∇H` almost everywhere has mollified flows that change `H` by at most
`2 (a + h) δ`. -/
theorem AmbrosioSlide_conserved (x y W : ℝ) {h a : ℝ} (hh : 0 < h) (ha : 0 < a) {δ : ℝ}
    (hδ : 0 < δ) {u : Plane → Plane} (hm : Measurable u) {B : ℝ} (hB : ∀ z, ‖u z‖ ≤ B)
    (hae : ∀ᵐ z, u z 0 = -lineDeriv ℝ (AmbrosioSlide_H x y W h a) z (EuclideanSpace.single 1 1) ∧
      u z 1 = lineDeriv ℝ (AmbrosioSlide_H x y W h a) z (EuclideanSpace.single 0 1))
    {φ : ℝ → Plane → Plane} (hφ : IsFlow (mollify δ u) φ) (z : Plane) :
    ∀ t ∈ Icc (0 : ℝ) 1, |AmbrosioSlide_H x y W h a (φ t z) - AmbrosioSlide_H x y W h a z| ≤
      2 * (a + h) * δ := by
  intro t ht
  have := AmbrosioHam_conserved hδ (AmbrosioSlide_lipschitz x y W hh ha) hm hB hae hφ z t ht
  rwa [Real.coe_toNNReal _ (by linarith)] at this

end TwoThirds
