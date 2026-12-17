import Mathlib.Analysis.Calculus.LineDeriv.Basic
import TwoThirds.FlowSlideFlow5

/-!
# The slide field is a Hamiltonian field almost everywhere (tex 445-449)

The Hamiltonian is `H = σ a ψ`, with `σ = ±1` (`FlowSlide_sg cw`), and ψ is the function of tex 447
in the local coordinates `(u, v) = (rep (p₀ - x), rep (p₁ - y))` (`FlowSlide_lc`). We take
`ψ = slideLev W h a u v = min (v, h - v, h u / a, h (W - u) / a)` on the open rectangle
`FlowSlide_box W h = (0, W) × (0, h)` and `0` outside it (`FlowSlide_psi`). This is the ψ of tex 447: the
minimum of the distances `v`, `h - v` to the horizontal sides and `u`, `W - u` to the vertical sides,
the latter scaled by `h / a`, extended by zero.

To avoid divisions we work with `a ψ = min (a v, a (h - v), h u, h (W - u))` (`FlowSlide_aPsi`,
`FlowSlide_psi_eq`). Off the null set `FlowSlide_Z` (the sides of the rectangle, its midlines and the
four lines through the corners where two branches tie), `a ψ` is affine near the point, and its
slope `(g₀, g₁)` matches the field: `c₀ = -σ g₁` and `c₁ = σ g₀` on the regions B, T, L, R of
`FlowSlideCore.lean`. Outside the rectangle both sides are `0` (`FlowSlide_local`). Hence
`u p 0 = -∂_{e₁} H p` and `u p 1 = ∂_{e₀} H p` for almost every `p` (`FlowSlide_ham_ae`).
-/

noncomputable section

open Set MeasureTheory Filter Topology

namespace TwoThirds

open Superexponential (TwoTorus Plane project pl)
open Superexponential.TurnFlow (toPlane cen)
open Superexponential.TurnFlowPlane (E K)
open Superexponential.Smoothing.FlowDivergence (e₀ e₁)

/-! ### ψ in local coordinates -/

/-- The four branches of `a ψ`, without division. -/
def FlowSlide_F (W h a : ℝ) (q : ℝ × ℝ) : ℝ :=
  min (min (a * q.2) (a * (h - q.2))) (min (h * q.1) (h * (W - q.1)))

open scoped Classical in
/-- The function ψ of tex 447 in local coordinates, extended by zero outside the rectangle. -/
def FlowSlide_psi (W h a : ℝ) (q : ℝ × ℝ) : ℝ :=
  if q ∈ FlowSlide_box W h then slideLev W h a q.1 q.2 else 0

open scoped Classical in
/-- `a ψ`. -/
def FlowSlide_aPsi (W h a : ℝ) (q : ℝ × ℝ) : ℝ :=
  if q ∈ FlowSlide_box W h then FlowSlide_F W h a q else 0

/-- The local coordinates `(rep (p₀ - x), rep (p₁ - y))` of `project p`. -/
def FlowSlide_lc (x y : ℝ) (p : Plane) : ℝ × ℝ :=
  (rep ((project p).1 - (x : UnitAddCircle)), rep ((project p).2 - (y : UnitAddCircle)))

/-- The Hamiltonian `H = σ a ψ`. -/
def FlowSlide_H (x y W h a : ℝ) (cw : Bool) (p : Plane) : ℝ :=
  FlowSlide_sg cw * a * FlowSlide_psi W h a (FlowSlide_lc x y p)

/-- The null set off which `a ψ` is affine near the point. -/
def FlowSlide_Z (W h a : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 1 * q.1 = 0} ∪ {q : ℝ × ℝ | 1 * q.1 = W} ∪ {q : ℝ × ℝ | (2 * h) * q.1 = h * W} ∪
    {q : ℝ × ℝ | 0 * q.1 + 1 * q.2 = 0} ∪ {q : ℝ × ℝ | 0 * q.1 + 1 * q.2 = h} ∪
    {q : ℝ × ℝ | 0 * q.1 + (2 * a) * q.2 = a * h} ∪ {q : ℝ × ℝ | h * q.1 + (-a) * q.2 = 0} ∪
    {q : ℝ × ℝ | h * q.1 + a * q.2 = a * h} ∪ {q : ℝ × ℝ | h * q.1 + a * q.2 = h * W} ∪
    {q : ℝ × ℝ | h * q.1 + (-a) * q.2 = h * W - a * h}

/-- `a ψ` is affine near `q` with slope `(g₀, g₁)`, and the field is `(-σ g₁, σ g₀)` at `q`. -/
def FlowSlide_ex (W h a σ : ℝ) (q : ℝ × ℝ) : Prop :=
  ∃ g0 g1 b : ℝ, (∀ᶠ q' in 𝓝 q, FlowSlide_aPsi W h a q' = b + g0 * q'.1 + g1 * q'.2) ∧
    FlowSlide_c0 W h (a / h) (σ * a) q = -(σ * g1) ∧ FlowSlide_c1 W h (a / h) (σ * h) q = σ * g0

section
variable {W h a : ℝ}

theorem FlowSlide_psi_eq (ha : 0 < a) (q : ℝ × ℝ) :
    a * FlowSlide_psi W h a q = FlowSlide_aPsi W h a q := by
  unfold FlowSlide_psi FlowSlide_aPsi
  split_ifs
  · unfold slideLev FlowSlide_F
    rw [mul_min_of_nonneg _ _ ha.le, mul_min_of_nonneg _ _ ha.le, mul_min_of_nonneg _ _ ha.le,
      mul_div_assoc', mul_div_cancel_left₀ _ ha.ne', mul_div_assoc', mul_div_cancel_left₀ _ ha.ne']
  · ring

theorem FlowSlide_klt (hh : 0 < h) {X Y : ℝ} : a / h * X < Y ↔ a * X < h * Y := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ hh]
  constructor <;> intro e <;> linarith

theorem FlowSlide_ltk (hh : 0 < h) {X Y : ℝ} : Y < a / h * X ↔ h * Y < a * X := by
  rw [div_mul_eq_mul_div, lt_div_iff₀ hh]
  constructor <;> intro e <;> linarith

theorem FlowSlide_ev {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {q : ℝ × ℝ}
    (hfg : f q < g q) : ∀ᶠ q' in 𝓝 q, f q' < g q' :=
  (isOpen_lt hf hg).mem_nhds hfg

theorem FlowSlide_box_ev {q : ℝ × ℝ} (hb : q ∈ FlowSlide_box W h) :
    ∀ᶠ q' in 𝓝 q, q' ∈ FlowSlide_box W h :=
  (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hb

/-! ### The four branches -/

/-- Bottom: `a ψ = a v`. -/
theorem FlowSlide_br1 (ha : 0 < a) (hh : 0 < h) (σ : ℝ) {q : ℝ × ℝ} (hb : q ∈ FlowSlide_box W h)
    (h2 : a * q.2 < a * (h - q.2)) (h3 : a * q.2 < h * q.1) (h4 : a * q.2 < h * (W - q.1)) :
    FlowSlide_ex W h a σ q := by
  have hlt : q.2 < h / 2 := lt_of_mul_lt_mul_left (by linarith : a * q.2 < a * (h / 2)) ha.le
  have k3 : a / h * q.2 < q.1 := (FlowSlide_klt hh).2 h3
  have k4 : a / h * q.2 < W - q.1 := (FlowSlide_klt hh).2 h4
  have hB : q ∈ FlowSlide_B W h (a / h) := ⟨hb.2.1, hlt, k3, by linarith⟩
  have hT : q ∉ FlowSlide_T W h (a / h) := fun hm => by obtain ⟨e, -, -, -⟩ := hm; linarith
  have hL : q ∉ FlowSlide_L W h (a / h) := fun hm => by obtain ⟨-, -, e, -⟩ := hm; linarith
  have hR : q ∉ FlowSlide_R W h (a / h) := fun hm => by obtain ⟨-, -, e, -⟩ := hm; linarith
  unfold FlowSlide_ex
  refine ⟨0, a, 0, ?_, ?_, ?_⟩
  · filter_upwards [FlowSlide_box_ev hb,
      FlowSlide_ev (f := fun q' : ℝ × ℝ => a * q'.2) (g := fun q' => a * (h - q'.2))
        (by fun_prop) (by fun_prop) h2,
      FlowSlide_ev (f := fun q' : ℝ × ℝ => a * q'.2) (g := fun q' => h * q'.1)
        (by fun_prop) (by fun_prop) h3,
      FlowSlide_ev (f := fun q' : ℝ × ℝ => a * q'.2) (g := fun q' => h * (W - q'.1))
        (by fun_prop) (by fun_prop) h4] with q' hb' e2 e3 e4
    rw [FlowSlide_aPsi, if_pos hb', FlowSlide_F, min_eq_left e2.le,
      min_eq_left (le_min e3.le e4.le)]
    ring
  · rw [FlowSlide_c0, FlowSlide_ind_in hB, FlowSlide_ind_out hT]; ring
  · rw [FlowSlide_c1, FlowSlide_ind_out hL, FlowSlide_ind_out hR]; ring

/-- Top: `a ψ = a (h - v)`. -/
theorem FlowSlide_br2 (ha : 0 < a) (hh : 0 < h) (σ : ℝ) {q : ℝ × ℝ} (hb : q ∈ FlowSlide_box W h)
    (h1 : a * (h - q.2) < a * q.2) (h3 : a * (h - q.2) < h * q.1)
    (h4 : a * (h - q.2) < h * (W - q.1)) : FlowSlide_ex W h a σ q := by
  have hgt : h / 2 < q.2 := lt_of_mul_lt_mul_left (by linarith : a * (h / 2) < a * q.2) ha.le
  have k3 : a / h * (h - q.2) < q.1 := (FlowSlide_klt hh).2 h3
  have k4 : a / h * (h - q.2) < W - q.1 := (FlowSlide_klt hh).2 h4
  have hT : q ∈ FlowSlide_T W h (a / h) := ⟨hgt, hb.2.2, k3, by linarith⟩
  have hB : q ∉ FlowSlide_B W h (a / h) := fun hm => by obtain ⟨-, e, -, -⟩ := hm; linarith
  have hL : q ∉ FlowSlide_L W h (a / h) := fun hm => by obtain ⟨-, -, -, e⟩ := hm; linarith
  have hR : q ∉ FlowSlide_R W h (a / h) := fun hm => by obtain ⟨-, -, -, e⟩ := hm; linarith
  unfold FlowSlide_ex
  refine ⟨0, -a, a * h, ?_, ?_, ?_⟩
  · filter_upwards [FlowSlide_box_ev hb,
      FlowSlide_ev (f := fun q' : ℝ × ℝ => a * (h - q'.2)) (g := fun q' => a * q'.2)
        (by fun_prop) (by fun_prop) h1,
      FlowSlide_ev (f := fun q' : ℝ × ℝ => a * (h - q'.2)) (g := fun q' => h * q'.1)
        (by fun_prop) (by fun_prop) h3,
      FlowSlide_ev (f := fun q' : ℝ × ℝ => a * (h - q'.2)) (g := fun q' => h * (W - q'.1))
        (by fun_prop) (by fun_prop) h4] with q' hb' e1 e3 e4
    rw [FlowSlide_aPsi, if_pos hb', FlowSlide_F, min_eq_right e1.le,
      min_eq_left (le_min e3.le e4.le)]
    ring
  · rw [FlowSlide_c0, FlowSlide_ind_in hT, FlowSlide_ind_out hB]; ring
  · rw [FlowSlide_c1, FlowSlide_ind_out hL, FlowSlide_ind_out hR]; ring

/-- Left: `a ψ = h u`. -/
theorem FlowSlide_br3 (ha : 0 < a) (hh : 0 < h) (σ : ℝ) {q : ℝ × ℝ} (hb : q ∈ FlowSlide_box W h)
    (h1 : h * q.1 < a * q.2) (h2 : h * q.1 < a * (h - q.2)) (h4 : h * q.1 < h * (W - q.1)) :
    FlowSlide_ex W h a σ q := by
  have hlt : q.1 < W / 2 := lt_of_mul_lt_mul_left (by linarith : h * q.1 < h * (W / 2)) hh.le
  have k1 : q.1 < a / h * q.2 := (FlowSlide_ltk hh).2 h1
  have k2 : q.1 < a / h * (h - q.2) := (FlowSlide_ltk hh).2 h2
  have hL : q ∈ FlowSlide_L W h (a / h) := ⟨hb.1.1, hlt, k1, k2⟩
  have hB : q ∉ FlowSlide_B W h (a / h) := fun hm => by obtain ⟨-, -, e, -⟩ := hm; linarith
  have hT : q ∉ FlowSlide_T W h (a / h) := fun hm => by obtain ⟨-, -, e, -⟩ := hm; linarith
  have hR : q ∉ FlowSlide_R W h (a / h) := fun hm => by obtain ⟨e, -, -, -⟩ := hm; linarith
  unfold FlowSlide_ex
  refine ⟨h, 0, 0, ?_, ?_, ?_⟩
  · filter_upwards [FlowSlide_box_ev hb,
      FlowSlide_ev (f := fun q' : ℝ × ℝ => h * q'.1) (g := fun q' => a * q'.2)
        (by fun_prop) (by fun_prop) h1,
      FlowSlide_ev (f := fun q' : ℝ × ℝ => h * q'.1) (g := fun q' => a * (h - q'.2))
        (by fun_prop) (by fun_prop) h2,
      FlowSlide_ev (f := fun q' : ℝ × ℝ => h * q'.1) (g := fun q' => h * (W - q'.1))
        (by fun_prop) (by fun_prop) h4] with q' hb' e1 e2 e4
    rw [FlowSlide_aPsi, if_pos hb', FlowSlide_F, min_eq_left e4.le,
      min_eq_right (le_min e1.le e2.le)]
    ring
  · rw [FlowSlide_c0, FlowSlide_ind_out hT, FlowSlide_ind_out hB]; ring
  · rw [FlowSlide_c1, FlowSlide_ind_in hL, FlowSlide_ind_out hR]; ring

/-- Right: `a ψ = h (W - u)`. -/
theorem FlowSlide_br4 (ha : 0 < a) (hh : 0 < h) (σ : ℝ) {q : ℝ × ℝ} (hb : q ∈ FlowSlide_box W h)
    (h1 : h * (W - q.1) < a * q.2) (h2 : h * (W - q.1) < a * (h - q.2))
    (h3 : h * (W - q.1) < h * q.1) : FlowSlide_ex W h a σ q := by
  have hgt : W / 2 < q.1 := lt_of_mul_lt_mul_left (by linarith : h * (W / 2) < h * q.1) hh.le
  have k1 : W - q.1 < a / h * q.2 := (FlowSlide_ltk hh).2 h1
  have k2 : W - q.1 < a / h * (h - q.2) := (FlowSlide_ltk hh).2 h2
  have hR : q ∈ FlowSlide_R W h (a / h) := ⟨hgt, hb.1.2, k1, k2⟩
  have hB : q ∉ FlowSlide_B W h (a / h) := fun hm => by obtain ⟨-, -, -, e⟩ := hm; linarith
  have hT : q ∉ FlowSlide_T W h (a / h) := fun hm => by obtain ⟨-, -, -, e⟩ := hm; linarith
  have hL : q ∉ FlowSlide_L W h (a / h) := fun hm => by obtain ⟨-, e, -, -⟩ := hm; linarith
  unfold FlowSlide_ex
  refine ⟨-h, 0, h * W, ?_, ?_, ?_⟩
  · filter_upwards [FlowSlide_box_ev hb,
      FlowSlide_ev (f := fun q' : ℝ × ℝ => h * (W - q'.1)) (g := fun q' => a * q'.2)
        (by fun_prop) (by fun_prop) h1,
      FlowSlide_ev (f := fun q' : ℝ × ℝ => h * (W - q'.1)) (g := fun q' => a * (h - q'.2))
        (by fun_prop) (by fun_prop) h2,
      FlowSlide_ev (f := fun q' : ℝ × ℝ => h * (W - q'.1)) (g := fun q' => h * q'.1)
        (by fun_prop) (by fun_prop) h3] with q' hb' e1 e2 e3
    rw [FlowSlide_aPsi, if_pos hb', FlowSlide_F, min_eq_right e3.le,
      min_eq_right (le_min e1.le e2.le)]
    ring
  · rw [FlowSlide_c0, FlowSlide_ind_out hT, FlowSlide_ind_out hB]; ring
  · rw [FlowSlide_c1, FlowSlide_ind_out hL, FlowSlide_ind_in hR]; ring

/-- Off `Z`, `a ψ` is affine near `q` and its slope gives the field. -/
theorem FlowSlide_local (ha : 0 < a) (hh : 0 < h) (σ : ℝ) {q : ℝ × ℝ}
    (hq : q ∉ FlowSlide_Z W h a) : FlowSlide_ex W h a σ q := by
  simp only [FlowSlide_Z, mem_union, mem_setOf_eq, not_or] at hq
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩, n9⟩, n10⟩ := hq
  by_cases hb : q ∈ FlowSlide_box W h
  · have n12 : a * q.2 ≠ a * (h - q.2) := fun e => n6 (by linarith)
    have n34 : h * q.1 ≠ h * (W - q.1) := fun e => n3 (by linarith)
    have n13 : a * q.2 ≠ h * q.1 := fun e => n7 (by linarith)
    have n14 : a * q.2 ≠ h * (W - q.1) := fun e => n9 (by linarith)
    have n23 : a * (h - q.2) ≠ h * q.1 := fun e => n8 (by linarith)
    have n24 : a * (h - q.2) ≠ h * (W - q.1) := fun e => n10 (by linarith)
    rcases lt_or_gt_of_ne n12 with c12 | c12 <;> rcases lt_or_gt_of_ne n34 with c34 | c34
    · rcases lt_or_gt_of_ne n13 with c | c
      · exact FlowSlide_br1 ha hh σ hb c12 c (by linarith)
      · exact FlowSlide_br3 ha hh σ hb c (by linarith) c34
    · rcases lt_or_gt_of_ne n14 with c | c
      · exact FlowSlide_br1 ha hh σ hb c12 (by linarith) c
      · exact FlowSlide_br4 ha hh σ hb c (by linarith) c34
    · rcases lt_or_gt_of_ne n23 with c | c
      · exact FlowSlide_br2 ha hh σ hb c12 c (by linarith)
      · exact FlowSlide_br3 ha hh σ hb (by linarith) c c34
    · rcases lt_or_gt_of_ne n24 with c | c
      · exact FlowSlide_br2 ha hh σ hb c12 (by linarith) c
      · exact FlowSlide_br4 ha hh σ hb (by linarith) c c34
  · have hout : q.1 < 0 ∨ W < q.1 ∨ q.2 < 0 ∨ h < q.2 := by
      by_contra hc
      push_neg at hc
      obtain ⟨c1, c2, c3, c4⟩ := hc
      exact hb ⟨⟨lt_of_le_of_ne c1 (fun e => n1 (by linarith)),
        lt_of_le_of_ne c2 (fun e => n2 (by linarith))⟩,
        lt_of_le_of_ne c3 (fun e => n4 (by linarith)), lt_of_le_of_ne c4 (fun e => n5 (by linarith))⟩
    have hk : 0 < a / h := div_pos ha hh
    have ho : IsOpen {q' : ℝ × ℝ | q'.1 < 0 ∨ W < q'.1 ∨ q'.2 < 0 ∨ h < q'.2} :=
      (isOpen_lt (f := fun q' : ℝ × ℝ => q'.1) (g := fun _ => (0 : ℝ)) continuous_fst
        continuous_const).union
        ((isOpen_lt (f := fun _ : ℝ × ℝ => W) (g := fun q' => q'.1) continuous_const
          continuous_fst).union
          ((isOpen_lt (f := fun q' : ℝ × ℝ => q'.2) (g := fun _ => (0 : ℝ)) continuous_snd
            continuous_const).union
            (isOpen_lt (f := fun _ : ℝ × ℝ => h) (g := fun q' => q'.2) continuous_const
              continuous_snd)))
    unfold FlowSlide_ex
    refine ⟨0, 0, 0, ?_, ?_, ?_⟩
    · filter_upwards [ho.mem_nhds hout] with q' hq'
      have hn : q' ∉ FlowSlide_box W h := by
        rintro ⟨⟨a1, a2⟩, b1, b2⟩
        rcases hq' with e | e | e | e <;> linarith
      rw [FlowSlide_aPsi, if_neg hn]; ring
    · rw [FlowSlide_c0_zero hk _ hb]; ring
    · rw [FlowSlide_c1_zero hk _ hb]; ring

theorem FlowSlide_Z_coord {q : ℝ × ℝ} (hq : q ∉ FlowSlide_Z W h a) : q.1 ≠ 0 ∧ q.2 ≠ 0 := by
  refine ⟨fun e => hq ?_, fun e => hq ?_⟩ <;> simp only [FlowSlide_Z, mem_union, mem_setOf_eq]
  · iterate 9 left
    linarith
  · iterate 6 left
    right
    linarith

/-! ### The null set -/

theorem FlowSlide_nullL {α β γ : ℝ} (hβ : β ≠ 0) :
    volume {q : ℝ × ℝ | α * q.1 + β * q.2 = γ} = 0 := by
  have hm : MeasurableSet {q : ℝ × ℝ | α * q.1 + β * q.2 = γ} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
  refine Filter.Eventually.of_forall fun u => ?_
  show volume (Prod.mk u ⁻¹' {q : ℝ × ℝ | α * q.1 + β * q.2 = γ}) = 0
  refine measure_mono_null (fun v hv => ?_) (Real.volume_singleton (a := (γ - α * u) / β))
  simp only [mem_preimage, mem_setOf_eq] at hv
  rw [mem_singleton_iff, eq_div_iff hβ]
  linarith

theorem FlowSlide_Z_null (ha : 0 < a) (hh : 0 < h) : volume (FlowSlide_Z W h a) = 0 := by
  unfold FlowSlide_Z
  repeat' apply measure_union_null
  all_goals first
    | exact FlowSlide_null1 one_ne_zero
    | exact FlowSlide_null1 (by positivity)
    | exact FlowSlide_nullL one_ne_zero
    | exact FlowSlide_nullL (by positivity)
    | exact FlowSlide_nullL (neg_ne_zero.2 ha.ne')

end

section
variable {x y W h a : ℝ} {cw : Bool}

theorem FlowSlide_cen_null {S : Set (ℝ × ℝ)} (hS : volume S = 0) :
    volume {p : Plane | cen x y 1 p + FlowSlide_h0 ∈ S} = 0 := by
  have hS0 : volume ((· + FlowSlide_h0) ⁻¹' S) = 0 := by
    rw [measure_preimage_add_right]; exact hS
  have e : {p : Plane | cen x y 1 p + FlowSlide_h0 ∈ S} =
      ⋃ n, ({p : Plane | cen x y 1 p + FlowSlide_h0 ∈ S} ∩ K x y 1 n) := by
    rw [← inter_iUnion, Superexponential.TurnFlowPlane.iUnion_K, inter_univ]
  rw [e]
  refine measure_iUnion_null fun n => measure_mono_null
    (t := E x y 1 n ⁻¹' ((· + FlowSlide_h0) ⁻¹' S)) ?_ ?_
  · rintro p ⟨hp, hK⟩
    have hE := Superexponential.TurnFlowPlane.centered_eq_E x y 1 hK
    simp only [mem_setOf_eq, cen] at hp
    rw [hE] at hp
    exact hp
  · rw [(Superexponential.TurnFlowPlane.E_preserves x y 1 n).measure_preimage_equiv]
    exact hS0

theorem FlowSlide_lc_eq (p : Plane) :
    FlowSlide_lc x y p = (p 0 - x - ⌊p 0 - x⌋, p 1 - y - ⌊p 1 - y⌋) := by
  unfold FlowSlide_lc
  rw [FlowSlide_loc_cen, Superexponential.TurnFlow.cen_eq]
  simp only [FlowSlide_h0, Superexponential.TurnFlow.wrapCentered, Prod.mk_add_mk]
  rw [show p 0 - (x + 1 / 2) + 1 / 2 = p 0 - x by ring,
    show p 1 - (y + 1 / 2) + 1 / 2 = p 1 - y by ring]
  congr 1 <;> ring

theorem FlowSlide_H_eq (ha : 0 < a) (p : Plane) :
    FlowSlide_H x y W h a cw p = FlowSlide_sg cw * FlowSlide_aPsi W h a (FlowSlide_lc x y p) := by
  rw [FlowSlide_H, mul_assoc, FlowSlide_psi_eq ha]

theorem FlowSlide_floor_ev {r : ℝ} (h0 : (⌊r⌋ : ℝ) < r) (c : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ⌊r + t * c⌋ = ⌊r⌋ := by
  have ho : IsOpen {t : ℝ | (⌊r⌋ : ℝ) < r + t * c ∧ r + t * c < ⌊r⌋ + 1} :=
    (isOpen_lt (f := fun _ : ℝ => (⌊r⌋ : ℝ)) (g := fun t => r + t * c) continuous_const
      (by fun_prop)).inter
      (isOpen_lt (f := fun t : ℝ => r + t * c) (g := fun _ => (⌊r⌋ : ℝ) + 1) (by fun_prop)
        continuous_const)
  filter_upwards [ho.mem_nhds ⟨by simpa using h0, by simpa using Int.lt_floor_add_one r⟩]
    with t ht
  obtain ⟨ht1, ht2⟩ := ht
  exact Int.floor_eq_iff.2 ⟨ht1.le, ht2⟩

/-- The line derivative of `H` where `a ψ` is affine near the local point. -/
theorem FlowSlide_ham_dir (ha : 0 < a) {p : Plane} (hq1 : (FlowSlide_lc x y p).1 ≠ 0)
    (hq2 : (FlowSlide_lc x y p).2 ≠ 0) {g0 g1 b : ℝ}
    (hev : ∀ᶠ q' in 𝓝 (FlowSlide_lc x y p),
      FlowSlide_aPsi W h a q' = b + g0 * q'.1 + g1 * q'.2) (e : Plane) :
    HasLineDerivAt ℝ (FlowSlide_H x y W h a cw) (FlowSlide_sg cw * (g0 * e 0 + g1 * e 1)) p e := by
  have hl := FlowSlide_lc_eq (x := x) (y := y) p
  rw [hl] at hq1 hq2 hev
  dsimp only at hq1 hq2
  have f1 : (⌊p 0 - x⌋ : ℝ) < p 0 - x :=
    lt_of_le_of_ne (Int.floor_le _) (fun e => hq1 (by linarith))
  have f2 : (⌊p 1 - y⌋ : ℝ) < p 1 - y :=
    lt_of_le_of_ne (Int.floor_le _) (fun e => hq2 (by linarith))
  have hc : Continuous fun t : ℝ =>
      (p 0 - x - ⌊p 0 - x⌋ + t * e 0, p 1 - y - ⌊p 1 - y⌋ + t * e 1) := by fun_prop
  have ev3 := (hc.tendsto' 0 _ (by simp)).eventually hev
  have hD := ((hasDerivAt_id (0 : ℝ)).const_mul (FlowSlide_sg cw * (g0 * e 0 + g1 * e 1))).const_add
    (FlowSlide_sg cw * (b + g0 * (p 0 - x - ⌊p 0 - x⌋) + g1 * (p 1 - y - ⌊p 1 - y⌋)))
  show HasDerivAt (fun t : ℝ => FlowSlide_H x y W h a cw (p + t • e)) _ 0
  refine (hD.congr_of_eventuallyEq ?_).congr_deriv (by simp)
  filter_upwards [FlowSlide_floor_ev f1 (e 0), FlowSlide_floor_ev f2 (e 1), ev3] with t h1 h2 h3
  have e0 : (p + t • e) 0 = p 0 + t * e 0 := by simp
  have e1' : (p + t • e) 1 = p 1 + t * e 1 := by simp
  have hlt : FlowSlide_lc x y (p + t • e) =
      (p 0 - x - ⌊p 0 - x⌋ + t * e 0, p 1 - y - ⌊p 1 - y⌋ + t * e 1) := by
    rw [FlowSlide_lc_eq, e0, e1', show p 0 + t * e 0 - x = p 0 - x + t * e 0 by ring,
      show p 1 + t * e 1 - y = p 1 - y + t * e 1 by ring, h1, h2]
    congr 1 <;> ring
  show FlowSlide_H x y W h a cw (p + t • e) = _
  rw [FlowSlide_H_eq ha, hlt, h3]
  dsimp only [id]
  ring

/-- At a point whose local point is off `Z`, the field is the Hamiltonian field of `H`. -/
theorem FlowSlide_ham_at (ha : 0 < a) (hh : 0 < h) {p : Plane}
    (hp : FlowSlide_lc x y p ∉ FlowSlide_Z W h a) :
    slideField x y W h a cw (project p) 0 = -lineDeriv ℝ (FlowSlide_H x y W h a cw) p e₁ ∧
      slideField x y W h a cw (project p) 1 = lineDeriv ℝ (FlowSlide_H x y W h a cw) p e₀ := by
  obtain ⟨n1, n2⟩ := FlowSlide_Z_coord hp
  obtain ⟨g0, g1, b, hev, hc0, hc1⟩ := FlowSlide_local ha hh (FlowSlide_sg cw) hp
  have d0 := (FlowSlide_ham_dir (cw := cw) ha n1 n2 hev e₀).lineDeriv
  have d1 := (FlowSlide_ham_dir (cw := cw) ha n1 n2 hev e₁).lineDeriv
  have v00 : e₀ 0 = 1 := by simp [e₀]
  have v01 : e₀ 1 = 0 := by simp [e₀]
  have v10 : e₁ 0 = 0 := by simp [e₁]
  have v11 : e₁ 1 = 1 := by simp [e₁]
  have u0 : slideField x y W h a cw (project p) 0 =
      FlowSlide_c0 W h (a / h) (FlowSlide_sg cw * a) (FlowSlide_lc x y p) := rfl
  have u1 : slideField x y W h a cw (project p) 1 =
      FlowSlide_c1 W h (a / h) (FlowSlide_sg cw * h) (FlowSlide_lc x y p) := rfl
  rw [u0, u1, hc0, hc1, d0, d1, v00, v01, v10, v11]
  constructor <;> ring

/-! ### The four facts -/

theorem FlowSlide_ham_measurable :
    Measurable fun p : Plane => slideField x y W h a cw (project p) :=
  (FlowSlide_measField x y W h a cw).comp Superexponential.measurable_project

theorem FlowSlide_ham_bound (ha : 0 < a) (hh : 0 < h) (p : Plane) :
    ‖slideField x y W h a cw (project p)‖ ≤ 2 * a + 2 * h :=
  FlowSlide_field_le ha hh _

theorem FlowSlide_ham_periodic : ∀ p k, slideField x y W h a cw
    (project (p + Superexponential.lattice k)) = slideField x y W h a cw (project p) :=
  fun p k => by rw [Superexponential.project_add_lattice]

/-- **The slide field is the Hamiltonian field of `H = σ a ψ` almost everywhere.** -/
theorem FlowSlide_ham_ae (ha : 0 < a) (hh : 0 < h) :
    ∀ᵐ p : Plane,
      slideField x y W h a cw (project p) 0 = -lineDeriv ℝ (FlowSlide_H x y W h a cw) p e₁ ∧
      slideField x y W h a cw (project p) 1 = lineDeriv ℝ (FlowSlide_H x y W h a cw) p e₀ := by
  have hnull : volume {p : Plane | FlowSlide_lc x y p ∈ FlowSlide_Z W h a} = 0 := by
    have e : {p : Plane | FlowSlide_lc x y p ∈ FlowSlide_Z W h a} =
        {p : Plane | cen x y 1 p + FlowSlide_h0 ∈ FlowSlide_Z W h a} := by
      ext p
      rw [mem_setOf_eq, mem_setOf_eq, FlowSlide_lc, FlowSlide_loc_cen]
    rw [e]
    exact FlowSlide_cen_null (FlowSlide_Z_null ha hh)
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) hnull
  by_contra hz
  apply hp
  exact FlowSlide_ham_at ha hh hz

end

/-- The four facts for a valid slide, in either orientation. -/
theorem FlowSlide_ham (x y W h a : ℝ) (cw : Bool) (hv : (Move.slide x y W h a cw).Valid) :
    Measurable (fun p : Plane => slideField x y W h a cw (project p)) ∧
      (∀ p, ‖slideField x y W h a cw (project p)‖ ≤ 2 * a + 2 * h) ∧
      (∀ p k, slideField x y W h a cw (project (p + Superexponential.lattice k)) =
        slideField x y W h a cw (project p)) ∧
      ∀ᵐ p : Plane,
        slideField x y W h a cw (project p) 0 = -lineDeriv ℝ (FlowSlide_H x y W h a cw) p e₁ ∧
        slideField x y W h a cw (project p) 1 = lineDeriv ℝ (FlowSlide_H x y W h a cw) p e₀ := by
  obtain ⟨-, -, ha, hah, -⟩ := hv
  have hh : 0 < h := ha.trans_le hah
  exact ⟨FlowSlide_ham_measurable, FlowSlide_ham_bound ha hh, FlowSlide_ham_periodic,
    FlowSlide_ham_ae ha hh⟩

end TwoThirds
