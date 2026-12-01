import Superexponential.Ambrosio.Statements

/-!
# The moves preserve area

`movesPreserveArea : MovesPreserveArea`. A shift is a skew product of the identity with translations
of the circle. A turn is the identity off the open square `S` and the quarter turn `R` on it; `R` is
a measure-preserving map of the whole torus (swap of the coordinates, a reflection and
translations) with `R ⁻¹' S = S`, so `volume (f ⁻¹' T) = volume (T \ S) + volume (R ⁻¹' T ∩ S) =
volume T`.
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Superexponential.Ambrosio.Moves

/-! ### The quarter turn -/

theorem quarterTurn_measurePreserving (ccw : Bool) (c : TwoTorus) :
    MeasurePreserving (quarterTurn ccw c) volume volume := by
  have swap : MeasurePreserving (Prod.swap : TwoTorus → TwoTorus) volume volume :=
    Measure.measurePreserving_swap
  have h1 := fun a : UnitAddCircle => Measure.measurePreserving_sub_left (volume : Measure UnitAddCircle) a
  have h2 := fun a : UnitAddCircle => measurePreserving_add_right (volume : Measure UnitAddCircle) a
  cases ccw
  · have e : quarterTurn false c = (fun p : TwoTorus => (p.1 + (c.1 - c.2), (c.2 + c.1) - p.2)) ∘
        Prod.swap := by
      funext z
      simp only [quarterTurn, Bool.false_eq_true, if_false, Function.comp_apply]
      ext <;> simp <;> abel
    rw [e]
    exact ((h2 _).prod (h1 _)).comp swap
  · have e : quarterTurn true c = (fun p : TwoTorus => ((c.1 + c.2) - p.1, p.2 + (c.2 - c.1))) ∘
        Prod.swap := by
      funext z
      simp only [quarterTurn, if_true, Function.comp_apply]
      ext <;> simp <;> abel
    rw [e]
    exact ((h1 _).prod (h2 _)).comp swap

/-! ### Distances on the circle -/

theorem coe_int_eq_zero (n : ℤ) : ((n : ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff 1).mpr ⟨n, by simp⟩

theorem norm_coe_le_abs (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le x 0

/-- A point of the circle is within `r` of `↑t` iff it is `↑u` for some `u` with `|u - t| < r`. -/
theorem dist_coe_lt_iff {x : UnitAddCircle} {t r : ℝ} :
    dist x (t : UnitAddCircle) < r ↔ ∃ u : ℝ, |u - t| < r ∧ x = (u : UnitAddCircle) := by
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨y - round (y - t), ?_, ?_⟩
    · rw [dist_eq_norm, show ((QuotientAddGroup.mk y : UnitAddCircle) - (t : UnitAddCircle)) =
        ((y - t : ℝ) : UnitAddCircle) from (AddCircle.coe_sub 1 y t).symm,
        UnitAddCircle.norm_eq] at h
      calc |y - round (y - t) - t| = |y - t - round (y - t)| := by ring_nf
        _ < r := h
    · rw [AddCircle.coe_sub, coe_int_eq_zero, sub_zero]
  · rintro ⟨u, hu, rfl⟩
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    exact (norm_coe_le_abs _).trans_lt hu

/-! ### The square is a ball, the quarter turn an isometry -/

/-- The center of the square `(a₁, a₁ + ℓ) × (a₂, a₂ + ℓ)` on the torus. -/
def center (a₁ a₂ ℓ : ℝ) : TwoTorus :=
  (((a₁ + ℓ / 2 : ℝ) : UnitAddCircle), ((a₂ + ℓ / 2 : ℝ) : UnitAddCircle))

/-- On the torus with the max metric, the image of the open square of side `ℓ` is the open ball
of radius `ℓ / 2` about its center. -/
theorem square_eq_ball {a₁ a₂ ℓ : ℝ} : square a₁ a₂ ℓ = Metric.ball (center a₁ a₂ ℓ) (ℓ / 2) := by
  ext z
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    refine ⟨dist_coe_lt_iff.2 ⟨u, ?_, rfl⟩, dist_coe_lt_iff.2 ⟨v, ?_, rfl⟩⟩
    · rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
    · rw [abs_lt]; constructor <;> linarith [hv.1, hv.2]
  · rintro ⟨h1, h2⟩
    obtain ⟨u, hu, e1⟩ := dist_coe_lt_iff.1 h1
    obtain ⟨v, hv, e2⟩ := dist_coe_lt_iff.1 h2
    rw [abs_lt] at hu hv
    exact ⟨(u, v), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      Prod.ext e1.symm e2.symm⟩

theorem quarterTurn_dist (ccw : Bool) (c z w : TwoTorus) :
    dist (quarterTurn ccw c z) (quarterTurn ccw c w) = dist z w := by
  rw [Prod.dist_eq, Prod.dist_eq]
  cases ccw
  · simp only [quarterTurn, Bool.false_eq_true, if_false, dist_eq_norm]
    rw [show c.1 + (z.2 - c.2) - (c.1 + (w.2 - c.2)) = z.2 - w.2 by abel,
      show c.2 - (z.1 - c.1) - (c.2 - (w.1 - c.1)) = -(z.1 - w.1) by abel, norm_neg, max_comm]
  · simp only [quarterTurn, if_true, dist_eq_norm]
    rw [show c.1 - (z.2 - c.2) - (c.1 - (w.2 - c.2)) = -(z.2 - w.2) by abel,
      show c.2 + (z.1 - c.1) - (c.2 + (w.1 - c.1)) = z.1 - w.1 by abel, norm_neg, max_comm]

theorem quarterTurn_center (ccw : Bool) (c : TwoTorus) : quarterTurn ccw c c = c := by
  cases ccw <;> simp [quarterTurn]

/-! ### The moves preserve area -/

theorem turn_measurePreserving (a₁ a₂ ℓ : ℝ) (ccw : Bool) :
    MeasurePreserving (Move.turn a₁ a₂ ℓ ccw).map volume volume := by
  classical
  set c := center a₁ a₂ ℓ with hc
  set S := square a₁ a₂ ℓ with hS
  have hSm : MeasurableSet S := by rw [hS, square_eq_ball]; exact Metric.isOpen_ball.measurableSet
  have hR := quarterTurn_measurePreserving ccw c
  have hRS : quarterTurn ccw c ⁻¹' S = S := by
    ext z
    rw [hS, square_eq_ball]
    change dist (quarterTurn ccw c z) c < ℓ / 2 ↔ dist z c < ℓ / 2
    have := quarterTurn_dist ccw c z c
    rw [quarterTurn_center] at this
    rw [this]
  have hf : (Move.turn a₁ a₂ ℓ ccw).map = fun z => if z ∈ S then quarterTurn ccw c z else z := by
    funext z
    simp only [Move.map, hS, hc, center]
  rw [hf]
  have hfm : Measurable (fun z : TwoTorus => if z ∈ S then quarterTurn ccw c z else z) :=
    Measurable.ite hSm hR.measurable (measurable_id : Measurable fun z : TwoTorus => z)
  refine ⟨hfm, Measure.ext fun T hT => ?_⟩
  rw [Measure.map_apply hfm hT]
  have h1 : (fun z => if z ∈ S then quarterTurn ccw c z else z) ⁻¹' T ∩ S =
      quarterTurn ccw c ⁻¹' (T ∩ S) := by
    ext z
    constructor
    · rintro ⟨h, hz⟩
      simp only [mem_preimage, hz, if_true] at h
      exact ⟨h, by rw [← hRS] at hz; exact hz⟩
    · rintro ⟨h, hz⟩
      have hz' : z ∈ S := by rw [← hRS]; exact hz
      exact ⟨by simpa [hz'] using h, hz'⟩
  have h2 : (fun z => if z ∈ S then quarterTurn ccw c z else z) ⁻¹' T \ S = T \ S := by
    ext z
    constructor
    · rintro ⟨h, hz⟩
      simp only [mem_preimage, hz, if_false] at h
      exact ⟨h, hz⟩
    · rintro ⟨h, hz⟩
      exact ⟨by simpa [hz] using h, hz⟩
  rw [← measure_inter_add_sdiff _ hSm, h1, h2, hR.measure_preimage (hT.inter hSm).nullMeasurableSet,
    measure_inter_add_sdiff _ hSm]

theorem shift_measurePreserving (α β s : ℝ) :
    MeasurePreserving (Move.shift α β s).map volume volume := by
  classical
  set C : Set UnitAddCircle := (fun t : ℝ => (t : UnitAddCircle)) '' Icc α β with hC
  have hCm : MeasurableSet C :=
    (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed.measurableSet
  let g : UnitAddCircle → UnitAddCircle → UnitAddCircle := fun x y => if x ∈ C then y + s else y
  have hf : (Move.shift α β s).map = fun p : TwoTorus => (id p.1, g p.1 p.2) := by
    funext z
    simp only [Move.map, g, id]
    by_cases h : z ∈ column α β
    · have : z.1 ∈ C := h
      simp [h, this]
    · have : z.1 ∉ C := h
      simp [h, this]
  rw [hf]
  have hgm : Measurable (Function.uncurry g) := by
    refine Measurable.ite (hCm.preimage measurable_fst) ?_ measurable_snd
    exact measurable_snd.add_const _
  have := (MeasurePreserving.id (volume : Measure UnitAddCircle)).skew_product
    (μc := (volume : Measure UnitAddCircle)) (μd := (volume : Measure UnitAddCircle)) hgm
    (Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ C
      · simp only [g, hx, if_true]
        exact (measurePreserving_add_right (volume : Measure UnitAddCircle) _).map_eq
      · simp only [g, hx, if_false]
        exact Measure.map_id)
  rwa [← Measure.volume_eq_prod] at this

end Superexponential.Ambrosio.Moves

namespace Superexponential.Ambrosio

open Moves in
/-- **The moves preserve area** (`MovesPreserveArea`). -/
theorem movesPreserveArea : MovesPreserveArea := by
  intro m _
  cases m with
  | shift α β s => exact shift_measurePreserving α β s
  | turn a₁ a₂ ℓ ccw => exact turn_measurePreserving a₁ a₂ ℓ ccw

end Superexponential.Ambrosio
