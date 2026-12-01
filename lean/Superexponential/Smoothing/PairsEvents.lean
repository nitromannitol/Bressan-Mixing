import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! Area preservation of the concrete ideal square operations. Rectangle
boundaries are fixed pointwise; their union has planar measure zero.

Adapted from `lean/Bressan/PairsEvents.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
namespace Superexponential.Smoothing.Pairs
open Set MeasureTheory

/-- Patch a measure-preserving transformation on one invariant measurable
region, using the identity on its complement. -/
theorem localize_preserving {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → X} (hf : MeasurePreserving f μ μ) {s : Set X} (hs : MeasurableSet s)
    (hi : f ⁻¹' s = s) [DecidablePred (· ∈ s)] :
    MeasurePreserving (s.piecewise f id) μ μ := by
  have hm : Measurable (s.piecewise f id) := hf.measurable.piecewise hs measurable_id
  refine ⟨hm, Measure.ext fun a ha => ?_⟩
  rw [Measure.map_apply hm ha]
  have eq : s.piecewise f id ⁻¹' a = (f ⁻¹' (a ∩ s)) ∪ (a \ s) := by
    ext x
    have hx : f x ∈ s ↔ x ∈ s := by change x ∈ f ⁻¹' s ↔ _; rw [hi]
    by_cases h : x ∈ s <;> simp [h,hx,Set.piecewise]
  have disj : Disjoint (f ⁻¹' (a ∩ s)) (a \ s) := by
    rw [preimage_inter,hi]
    exact disjoint_left.mpr fun _ h k => k.2 h.2
  rw [eq, measure_union disj (ha.diff hs), ← Measure.map_apply hf.measurable (ha.inter hs), hf.map_eq]
  exact measure_inter_add_sdiff a hs

def squareRegion (x y side : ℝ) : Set (ℝ × ℝ) :=
  Ioo x (x+side) ×ˢ Ioo y (y+side)

def affineQuarter (x y side : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (x+side+y-p.2, y-x+p.1)

theorem affineQuarter_preserving (x y side : ℝ) :
    MeasurePreserving (affineQuarter x y side) volume volume := by
  have negp : MeasurePreserving (fun y : ℝ => -y) volume volume := by
    refine ⟨measurable_neg, ?_⟩
    simpa using Real.map_volume_mul_left (a := -1) (by norm_num)
  have rev := (measurePreserving_add_left (volume : Measure ℝ) (x+side+y)).comp
    negp
  have mov := measurePreserving_add_left (volume : Measure ℝ) (y-x)
  have both := (rev.prod mov).comp (Measure.measurePreserving_swap :
    MeasurePreserving Prod.swap (volume.prod (volume : Measure ℝ)) (volume.prod volume))
  change MeasurePreserving (fun p : ℝ × ℝ => (x+side+y-p.2,y-x+p.1)) (volume.prod volume) (volume.prod volume)
  exact both

def squareTurn (x y side : ℝ) : (ℝ × ℝ) → (ℝ × ℝ) :=
  by classical exact (squareRegion x y side).piecewise (affineQuarter x y side) id

theorem squareTurn_preserving (x y side : ℝ) :
    MeasurePreserving (squareTurn x y side) volume volume := by
  classical
  unfold squareTurn
  apply localize_preserving (s := squareRegion x y side) (affineQuarter_preserving x y side) (measurableSet_Ioo.prod measurableSet_Ioo)
  ext p
  change ((_ < x+side+y-p.2 ∧ x+side+y-p.2 < _) ∧ (_ < y-x+p.1 ∧ y-x+p.1 < _)) ↔
    ((_ < p.1 ∧ p.1 < _) ∧ (_ < p.2 ∧ p.2 < _))
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

/-- Quarter turns in all rows of a given column of the fundamental box. -/
def columnTurns (x side : ℝ) : ℕ → (ℝ × ℝ) → (ℝ × ℝ)
  | 0 => id
  | n+1 => squareTurn x (n*side) side ∘ columnTurns x side n

theorem columnTurns_preserving (x side : ℝ) (n : ℕ) :
    MeasurePreserving (columnTurns x side n) volume volume := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih => exact (squareTurn_preserving _ _ _).comp ih

theorem columnTurns_footprint (x side : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    columnTurns x side n p = p ∨
      (p.1 ∈ Ico x (x+side) ∧ (columnTurns x side n p).1 ∈ Ico x (x+side)) := by
  classical
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    let q := columnTurns x side n p
    change squareTurn x (n*side) side q = p ∨ _
    by_cases inside : q ∈ squareRegion x (n*side) side
    · right
      have hx := inside.1
      have hy := inside.2
      constructor
      · rcases ih with eq | hs
        · change q = p at eq
          rw [← eq]; exact ⟨hx.1.le,hx.2⟩
        · exact hs.1
      · change (squareTurn x (n*side) side q).1 ∈ _
        simp [squareTurn, inside, affineQuarter]
        exact ⟨by linarith [hy.2],by linarith [hy.1]⟩
    · change squareTurn x (n*side) side q = p ∨
          p.1 ∈ _ ∧ (squareTurn x (n*side) side q).1 ∈ _
      simpa [squareTurn, inside, q] using ih


/-- Every vertical representative stays in (0,P] precisely when it started
there, provided all the turned rows fit inside that interval. -/
theorem columnTurns_vertical_box {P side : ℝ} (hs : 0 ≤ side) (x : ℝ) (n : ℕ)
    (fit : (n:ℝ)*side ≤ P) (p : ℝ × ℝ) :
    (columnTurns x side n p).2 ∈ Ioc 0 P ↔ p.2 ∈ Ioc 0 P := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    push_cast at fit
    have ih' := ih (by nlinarith : (n:ℝ)*side ≤ P)
    let q := columnTurns x side n p
    change (squareTurn x (n*side) side q).2 ∈ _ ↔ _
    change q.2 ∈ _ ↔ _ at ih'
    rw [← ih']
    by_cases h : q ∈ squareRegion x (n*side) side
    · have hx := h.1
      have hy := h.2
      have lower : 0 ≤ (n:ℝ)*side := by positivity
      simp only [squareTurn,Set.piecewise_eq_of_mem _ _ _ h,affineQuarter,mem_Ioc]
      exact iff_of_true ⟨by linarith [hx.1],by nlinarith [hx.2]⟩ ⟨by linarith [hy.1],by nlinarith [hy.2]⟩
    · simp [squareTurn, h]

end Superexponential.Smoothing.Pairs
