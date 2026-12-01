import Superexponential.TurnFlowDefs
import Superexponential.TurnFieldTorus

/-!
# The turn flow on the plane compresses measure at most nine times

The flow `turnFlow` of the turn field on the plane is, on each cell `c + n + [-1/2, 1/2)²` (`c` the
center of the square, `n ∈ ℤ²`), a translate of `centeredTurnFlow`, and it maps the cell into
itself. Hence the compression bound `CenteredTurnFlowRegular` on the centered cell gives the bound
`TurnFlowCompression` on the plane (`turnFlowCompression_of_centered`).
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential.TurnFlowPlane

open Superexponential

theorem abs_unitClamp_le (x : ℝ) : |unitClamp x| ≤ 1 := by
  unfold unitClamp
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem unitClamp_eq_neg_one {x : ℝ} (h : x ≤ -1) : unitClamp x = -1 := by
  unfold unitClamp
  rw [min_eq_right (by linarith)]
  exact max_eq_left h

/-- The trapezoid wave `edge` takes values in `[-1, 1]`. -/
theorem abs_edge_le (w : ℝ) : |edge w| ≤ 1 := by
  unfold edge
  have a := abs_unitClamp_le (2 - |w + 8|)
  have b := abs_unitClamp_le (2 - |w|)
  have c := abs_unitClamp_le (2 - |w - 8|)
  rw [abs_le] at *
  rcases le_total 0 w with hw | hw
  · have e1 : unitClamp (2 - |w + 8|) = -1 :=
      unitClamp_eq_neg_one (by rw [abs_of_nonneg (by linarith)]; linarith)
    rcases le_total w 4 with h4 | h4
    · have e3 : unitClamp (2 - |w - 8|) = -1 :=
        unitClamp_eq_neg_one (by rw [abs_of_nonpos (by linarith)]; linarith)
      rw [e1, e3]; constructor <;> linarith
    · have e2 : unitClamp (2 - |w|) = -1 :=
        unitClamp_eq_neg_one (by rw [abs_of_nonneg hw]; linarith)
      rw [e1, e2]; constructor <;> linarith
  · have e3 : unitClamp (2 - |w - 8|) = -1 :=
      unitClamp_eq_neg_one (by rw [abs_of_nonpos (by linarith)]; linarith)
    rcases le_total (-4) w with h4 | h4
    · have e1 : unitClamp (2 - |w + 8|) = -1 :=
        unitClamp_eq_neg_one (by rw [abs_of_nonneg (by linarith)]; linarith)
      rw [e1, e3]; constructor <;> linarith
    · have e2 : unitClamp (2 - |w|) = -1 :=
        unitClamp_eq_neg_one (by rw [abs_of_nonpos hw]; linarith)
      rw [e2, e3]; constructor <;> linarith

/-- The centered cell `[-1/2, 1/2)²`. -/
def cell : Set (ℝ × ℝ) := Ico (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ico (-(1 / 2) : ℝ) (1 / 2)

/-- The centered flow maps the centered cell into itself. -/
theorem centeredTurnFlow_mapsTo {ℓ : ℝ} (hℓ1 : ℓ ≤ 1) (ccw : Bool) (t : ℝ) {y : ℝ × ℝ}
    (hy : y ∈ cell) : centeredTurnFlow ℓ ccw t y ∈ cell := by
  unfold centeredTurnFlow
  by_cases h : supNorm y < ℓ / 2
  · rw [if_pos h]
    have hr : 0 ≤ supNorm y := le_max_of_le_left (abs_nonneg _)
    have key : ∀ e : ℝ, |e| ≤ 1 → -(1 / 2 : ℝ) ≤ supNorm y * e ∧ supNorm y * e < 1 / 2 := by
      intro e he
      rw [abs_le] at he
      constructor <;> nlinarith [he.1, he.2]
    exact ⟨⟨(key _ (abs_edge_le _)).1, (key _ (abs_edge_le _)).2⟩,
      ⟨(key _ (abs_edge_le _)).1, (key _ (abs_edge_le _)).2⟩⟩
  · rw [if_neg h]; exact hy

/-- The lower-left corner vector of the cell `n`: `c + n`. -/
def shift (a₁ a₂ ℓ : ℝ) (n : ℤ × ℤ) : ℝ × ℝ := (a₁ + ℓ / 2 + n.1, a₂ + ℓ / 2 + n.2)

/-- The measure-preserving coordinates of the plane centered at `c + n`. -/
def E (a₁ a₂ ℓ : ℝ) (n : ℤ × ℤ) : Plane ≃ᵐ ℝ × ℝ :=
  Smoothing.Shear.coords.trans (MeasurableEquiv.subRight (shift a₁ a₂ ℓ n))

theorem E_apply (a₁ a₂ ℓ : ℝ) (n : ℤ × ℤ) (x : Plane) :
    E a₁ a₂ ℓ n x = (x 0 - (a₁ + ℓ / 2 + n.1), x 1 - (a₂ + ℓ / 2 + n.2)) := rfl

theorem E_symm_apply (a₁ a₂ ℓ : ℝ) (n : ℤ × ℤ) (y : ℝ × ℝ) :
    (E a₁ a₂ ℓ n).symm y = pl (y + shift a₁ a₂ ℓ n) := by
  ext i
  fin_cases i <;> rfl

theorem E_preserves (a₁ a₂ ℓ : ℝ) (n : ℤ × ℤ) :
    MeasurePreserving (E a₁ a₂ ℓ n) volume volume :=
  (measurePreserving_sub_right volume (shift a₁ a₂ ℓ n)).comp Smoothing.Shear.coords_preserves

/-- The cell `c + n + [-1/2, 1/2)²`. -/
def K (a₁ a₂ ℓ : ℝ) (n : ℤ × ℤ) : Set Plane := E a₁ a₂ ℓ n ⁻¹' cell

theorem measurableSet_K (a₁ a₂ ℓ : ℝ) (n : ℤ × ℤ) : MeasurableSet (K a₁ a₂ ℓ n) :=
  (E a₁ a₂ ℓ n).measurable (measurableSet_Ico.prod measurableSet_Ico)

theorem mem_K {a₁ a₂ ℓ : ℝ} {n : ℤ × ℤ} {x : Plane} :
    x ∈ K a₁ a₂ ℓ n ↔ n.1 = ⌊x 0 - (a₁ + ℓ / 2) + 1 / 2⌋ ∧ n.2 = ⌊x 1 - (a₂ + ℓ / 2) + 1 / 2⌋ := by
  simp only [K, cell, mem_preimage, E_apply, mem_prod, mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨(Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩).symm,
      (Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩).symm⟩
  · rintro ⟨h1, h2⟩
    have a := Int.floor_le (x 0 - (a₁ + ℓ / 2) + 1 / 2)
    have b := Int.lt_floor_add_one (x 0 - (a₁ + ℓ / 2) + 1 / 2)
    have c := Int.floor_le (x 1 - (a₂ + ℓ / 2) + 1 / 2)
    have d := Int.lt_floor_add_one (x 1 - (a₂ + ℓ / 2) + 1 / 2)
    rw [← h1] at a b
    rw [← h2] at c d
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem iUnion_K (a₁ a₂ ℓ : ℝ) : (⋃ n, K a₁ a₂ ℓ n) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨(⌊x 0 - (a₁ + ℓ / 2) + 1 / 2⌋, ⌊x 1 - (a₂ + ℓ / 2) + 1 / 2⌋), mem_K.2 ⟨rfl, rfl⟩⟩

theorem disjoint_K (a₁ a₂ ℓ : ℝ) : Pairwise (Function.onFun Disjoint (K a₁ a₂ ℓ)) := by
  intro n m hnm
  rw [Function.onFun, Set.disjoint_left]
  intro x hn hm
  apply hnm
  have h1 := mem_K.1 hn
  have h2 := mem_K.1 hm
  exact Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)

/-- On the cell `K n` the centered coordinate is `E n`. -/
theorem centered_eq_E (a₁ a₂ ℓ : ℝ) {n : ℤ × ℤ} {x : Plane} (hx : x ∈ K a₁ a₂ ℓ n) :
    centered (turnCenter a₁ a₂ ℓ) (project x) = E a₁ a₂ ℓ n x := by
  have key : ∀ u c : ℝ, ∀ k : ℤ, u - (c + k) ∈ Ico (-(1 / 2) : ℝ) (1 / 2) →
      ((AddCircle.equivIco 1 (-(1 / 2 : ℝ)) ((u : UnitAddCircle) - (c : UnitAddCircle)) :
        Ico (-(1 / 2 : ℝ)) (-(1 / 2) + 1)) : ℝ) = u - (c + k) := by
    intro u c k h
    have e : (u : UnitAddCircle) - (c : UnitAddCircle) = ((u - (c + k) : ℝ) : UnitAddCircle) := by
      simp
    rw [e]
    exact AddCircle.equivIco_coe_of_mem (by rw [show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num]; exact h)
  have hx' := hx
  simp only [K, cell, mem_preimage, E_apply, mem_prod] at hx'
  simp only [centered, project, turnCenter, E_apply]
  exact Prod.ext (key _ _ _ hx'.1) (key _ _ _ hx'.2)

theorem turnFlow_eq_on_K (a₁ a₂ ℓ : ℝ) (ccw : Bool) (t : ℝ) {n : ℤ × ℤ} {x : Plane}
    (hx : x ∈ K a₁ a₂ ℓ n) :
    turnFlow a₁ a₂ ℓ ccw t x =
      (E a₁ a₂ ℓ n).symm (centeredTurnFlow ℓ ccw t (E a₁ a₂ ℓ n x)) := by
  unfold turnFlow
  simp only [centered_eq_E a₁ a₂ ℓ hx, E_symm_apply]
  set y := E a₁ a₂ ℓ n x with hy
  have hxy : x = pl (y + shift a₁ a₂ ℓ n) := by
    rw [hy, ← E_symm_apply]; simp
  set Y := centeredTurnFlow ℓ ccw t y
  have : (WithLp.toLp 2 ![Y.1 - y.1, Y.2 - y.2] : Plane) = pl (Y - y) := rfl
  rw [this]
  conv_lhs => rw [hxy]
  rw [← pl_add]
  congr 1
  abel

/-- The compression bound on each cell. -/
theorem measure_cell_le (H : CenteredTurnFlowRegular) {a₁ a₂ ℓ : ℝ} (ccw : Bool) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (n : ℤ × ℤ) {B : Set Plane}
    (hB : MeasurableSet B) :
    volume (turnFlow a₁ a₂ ℓ ccw t ⁻¹' B ∩ K a₁ a₂ ℓ n) ≤ 9 * volume (B ∩ K a₁ a₂ ℓ n) := by
  set e := E a₁ a₂ ℓ n with he
  set Y := centeredTurnFlow ℓ ccw t with hY
  set B' : Set (ℝ × ℝ) := e.symm ⁻¹' B with hB'
  have hB'm : MeasurableSet B' := e.symm.measurable hB
  have h1 : turnFlow a₁ a₂ ℓ ccw t ⁻¹' B ∩ K a₁ a₂ ℓ n = e ⁻¹' (Y ⁻¹' (B' ∩ cell) ∩ cell) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, K, he, hB']
    constructor
    · rintro ⟨h1, h2⟩
      have hx : x ∈ K a₁ a₂ ℓ n := h2
      rw [turnFlow_eq_on_K a₁ a₂ ℓ ccw t hx] at h1
      exact ⟨⟨h1, centeredTurnFlow_mapsTo hℓ1 ccw t h2⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩
      have hx : x ∈ K a₁ a₂ ℓ n := h2
      rw [turnFlow_eq_on_K a₁ a₂ ℓ ccw t hx]
      exact ⟨h1, h2⟩
  have h2 : B ∩ K a₁ a₂ ℓ n = e ⁻¹' (B' ∩ cell) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, K, hB', MeasurableEquiv.symm_apply_apply]
    rfl
  have h3 := H ℓ ccw hℓ hℓ1 t ht (B' ∩ cell) (hB'm.inter (measurableSet_Ico.prod measurableSet_Ico))
  rw [h1, h2, (E_preserves a₁ a₂ ℓ n).measure_preimage_equiv,
    (E_preserves a₁ a₂ ℓ n).measure_preimage_equiv]
  exact h3

/-- The turn flow on the plane compresses measure at most nine times, given the bound on the
centered cell. -/
theorem turnFlowCompression_of_centered (H : CenteredTurnFlowRegular) : TurnFlowCompression := by
  intro a₁ a₂ ℓ ccw hℓ hℓ1 t ht B hB
  have hcover : turnFlow a₁ a₂ ℓ ccw t ⁻¹' B = ⋃ n, (turnFlow a₁ a₂ ℓ ccw t ⁻¹' B ∩ K a₁ a₂ ℓ n) := by
    rw [← inter_iUnion, iUnion_K, inter_univ]
  have hcoverB : B = ⋃ n, (B ∩ K a₁ a₂ ℓ n) := by
    rw [← inter_iUnion, iUnion_K, inter_univ]
  calc volume (turnFlow a₁ a₂ ℓ ccw t ⁻¹' B)
      ≤ ∑' n, volume (turnFlow a₁ a₂ ℓ ccw t ⁻¹' B ∩ K a₁ a₂ ℓ n) := by
        exact (congrArg volume hcover).le.trans (measure_iUnion_le _)
    _ ≤ ∑' n, 9 * volume (B ∩ K a₁ a₂ ℓ n) :=
        ENNReal.tsum_le_tsum fun n => measure_cell_le H ccw hℓ hℓ1 ht n hB
    _ = 9 * ∑' n, volume (B ∩ K a₁ a₂ ℓ n) := ENNReal.tsum_mul_left
    _ = 9 * volume B := by
        congr 1
        conv_rhs => rw [hcoverB]
        exact (measure_iUnion
          ((disjoint_K a₁ a₂ ℓ).mono fun n m h => h.mono inter_subset_right inter_subset_right)
          fun n => hB.inter (measurableSet_K a₁ a₂ ℓ n)).symm

end Superexponential.TurnFlowPlane
