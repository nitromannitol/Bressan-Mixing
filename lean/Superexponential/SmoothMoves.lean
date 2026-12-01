import Superexponential.Torus
import Superexponential.Steps
import Superexponential.Smoothing.Base
import Superexponential.Smoothing.SpeedTiles
import Superexponential.Smoothing.TurnsConstructionMoves
import Superexponential.Smoothing.TurnsStep1
import Superexponential.Smoothing.FlowDivergence
import Superexponential.Smoothing.TorusArea

/-!
# Smooth realization of moves: the general setting and turns

A map `f` of the torus is *realized* up to `η` at cost `price` if there are a smooth incompressible
flow `X` and a measure-preserving equivalence `Φ` of the torus such that the time-one map of `X`
descends to `Φ` and `Φ` agrees with `f` off a set of area at most `η`. Realizations of maps can be
composed (`Realizes.comp`, by running the flows one after the other) and conjugated by a
translation of the torus (`Realizes.conj`). This file proves that the quarter turn of any square is
realized (`realizes_turn`), starting from the smooth realization of a clockwise quarter turn of a
square at the origin.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace Superexponential.SmoothMoves

open Superexponential.Smoothing

/-- The map `f` of the torus is realized up to area `η` at cost `price`. -/
def Realizes (f : TwoTorus → TwoTorus) (η price : ℝ) : Prop :=
  ∃ (X : IncompressibleFlow) (Φ : TwoTorus ≃ᵐ TwoTorus) (G : Set TwoTorus),
    MeasurePreserving Φ volume volume ∧ (∀ p, project (X.trajectory 1 p) = Φ (project p)) ∧
    volume.real G ≤ η ∧ (∀ z ∉ G, Φ z = f z) ∧ cost X ≤ price

theorem Realizes.mono {f : TwoTorus → TwoTorus} {η η' c c' : ℝ} (H : Realizes f η c)
    (hη : η ≤ η') (hc : c ≤ c') : Realizes f η' c' := by
  obtain ⟨X, Φ, G, h1, h2, h3, h4, h5⟩ := H
  exact ⟨X, Φ, G, h1, h2, h3.trans hη, h4, h5.trans hc⟩

theorem Realizes.congr {f g : TwoTorus → TwoTorus} {η c : ℝ} (H : Realizes f η c) (h : f = g) :
    Realizes g η c := h ▸ H

/-- Realizations compose: first `f`, then `g`. -/
theorem Realizes.comp {f g : TwoTorus → TwoTorus} {η₁ η₂ c₁ c₂ : ℝ} (H₁ : Realizes f η₁ c₁)
    (H₂ : Realizes g η₂ c₂) : Realizes (g ∘ f) (η₁ + η₂) (c₁ + c₂) := by
  obtain ⟨X, Φ, G, hΦ, hp, hG, hf, hc⟩ := H₁
  obtain ⟨Y, Ψ, K, hΨ, hq, hK, hg, hd⟩ := H₂
  refine ⟨Concatenation.append X Y, Φ.trans Ψ, G ∪ Φ ⁻¹' K, hΨ.comp hΦ, ?_, ?_, ?_, ?_⟩
  · intro p
    change project (Concatenation.motion X Y 1 p) = _
    rw [Concatenation.endpoint_motion, hq, hp]
    rfl
  · calc volume.real (G ∪ Φ ⁻¹' K) ≤ volume.real G + volume.real (Φ ⁻¹' K) :=
          measureReal_union_le _ _
      _ = volume.real G + volume.real K := by
          rw [Measure.real, Measure.real, Measure.real, hΦ.measure_preimage_equiv]
      _ ≤ η₁ + η₂ := add_le_add hG hK
  · intro z hz
    have h1 : z ∉ G := fun h => hz (Or.inl h)
    have h2 : Φ z ∉ K := fun h => hz (Or.inr h)
    change Ψ (Φ z) = g (f z)
    rw [hg _ h2, hf _ h1]
  · rw [Concatenation.cost_append]
    exact add_le_add hc hd

/-- The stationary flow realizes the identity. -/
theorem realizes_id (η : ℝ) (hη : 0 ≤ η) : Realizes id η 0 := by
  refine ⟨Concatenation.stationary, MeasurableEquiv.refl _, ∅, MeasurePreserving.id _,
    fun p => rfl, by simpa using hη, fun z _ => rfl, by simp [Concatenation.stationary_cost]⟩

/-! ### Translating flows and realizations -/

/-- Conjugation of a flow by a translation of the plane. -/
def translateFlow (X : IncompressibleFlow) (v : Plane) : IncompressibleFlow where
  velocity := fun t p => X.velocity t (p - v)
  trajectory := fun t p => X.trajectory t (p - v) + v
  smoothVelocity := X.smoothVelocity.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  smoothTrajectory := (X.smoothTrajectory.comp
    (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).add contDiff_const
  periodic := fun t p k => by rw [show p + lattice k - v = (p - v) + lattice k by abel, X.periodic]
  equivariant := fun t p k => by
    rw [show p + lattice k - v = (p - v) + lattice k by abel, X.equivariant]
    abel
  initial := by funext p; rw [X.initial]; exact sub_add_cancel _ _
  solves := fun t ht p => by simpa using (X.solves t ht (p - v)).add_const v
  jacobian := fun t ht p => by
    change (fderiv ℝ (fun z => X.trajectory t (z - v) + v) p).toLinearMap.det = 1
    have h := ((Concatenation.smooth_at_time X t).differentiable (by simp) (p - v)).hasFDerivAt
    have d := (h.comp p ((hasFDerivAt_id p).sub_const v)).add_const v
    have eq := d.fderiv
    simp only [ContinuousLinearMap.comp_id] at eq
    change fderiv ℝ (fun z : Plane => X.trajectory t (z - v) + v) p = _ at eq
    rw [eq]
    exact X.jacobian t ht (p - v)
  preservesArea := fun t ht =>
    (measurePreserving_add_right volume v).comp
      ((X.preservesArea t ht).comp (measurePreserving_sub_right volume v))

theorem project_add (p q : Plane) : project (p + q) = project p + project q :=
  Prod.ext (AddCircle.coe_add 1 _ _) (AddCircle.coe_add 1 _ _)

theorem project_sub (p q : Plane) : project (p - q) = project p - project q :=
  Prod.ext (AddCircle.coe_sub 1 _ _) (AddCircle.coe_sub 1 _ _)

theorem translateFlow_cost (X : IncompressibleFlow) (v : Plane) :
    cost (translateFlow X v) = cost X := by
  unfold cost
  apply intervalIntegral.integral_congr
  intro t _
  let f (p : Plane) := gradientSize (fderiv ℝ (X.velocity t) p)
  have per (p : Plane) (k : Fin 2 → ℤ) : f (p + lattice k) = f p := by
    have eq := fderiv_comp_add_right (𝕜 := ℝ) (f := X.velocity t) (x := p) (lattice k)
    rw [show (fun x => X.velocity t (x + lattice k)) = X.velocity t from
      funext fun x => X.periodic t x k] at eq
    exact congrArg gradientSize eq.symm
  let F (z : TwoTorus) := f (AffineRect.coord.symm (Repair.representative z))
  have Fm : Measurable F := (Speed.continuous_gradientSize X t).measurable.comp
    (AffineRect.coord.symm.continuous.measurable.comp Repair.representative_measurable)
  have lift (p : Plane) : f p = F (project p) := by
    have eq : Repair.project (AffineRect.coord.symm (Repair.representative (project p))) =
        Repair.project p := by
      change Repair.wrap (Repair.representative (project p)) = project p
      exact Repair.wrap_representative _
    obtain ⟨k, hk⟩ := Periodization.lattice_of_project_eq eq.symm
    conv_lhs => rw [hk]
    exact per _ _
  have deriv_eq (p : Plane) : gradientSize (fderiv ℝ ((translateFlow X v).velocity t) p) =
      f (p - v) := by
    change gradientSize (fderiv ℝ (fun q => X.velocity t (q - v)) p) = _
    rw [show (fun q => X.velocity t (q - v)) = (fun q => X.velocity t (q + -v)) from
      funext (fun q => by rw [sub_eq_add_neg]), fderiv_comp_add_right]
    rfl
  let T : TwoTorus → TwoTorus := fun z => z - project v
  have hT : MeasurePreserving T (volume : Measure TwoTorus) volume :=
    (measurePreserving_sub_right volume (project v).1).prod
      (measurePreserving_sub_right volume (project v).2)
  have pm : MeasurePreserving project (volume.restrict unitCell) volume :=
    TorusArea.project_preserving
  have pushed : MeasurePreserving (T ∘ project) (volume.restrict unitCell) volume := hT.comp pm
  simp_rw [deriv_eq]
  change (∫ p in unitCell, f (p - v)) = ∫ p in unitCell, f p
  simp_rw [lift, project_sub]
  change (∫ p, F ((T ∘ project) p) ∂volume.restrict unitCell) =
    ∫ p, F (project p) ∂volume.restrict unitCell
  have left := integral_map (μ := volume.restrict unitCell)
    pushed.measurable.aemeasurable Fm.aestronglyMeasurable
  have right := integral_map (μ := volume.restrict unitCell)
    pm.measurable.aemeasurable Fm.aestronglyMeasurable
  rw [pushed.map_eq] at left
  rw [pm.map_eq] at right
  exact left.symm.trans right

/-- Conjugating a realization by the translation by `project v`. -/
theorem Realizes.conj {f : TwoTorus → TwoTorus} {η c : ℝ} (H : Realizes f η c) (v : Plane) :
    Realizes (fun z => f (z - project v) + project v) η c := by
  obtain ⟨X, Φ, G, hΦ, hp, hG, hf, hc⟩ := H
  let T : TwoTorus ≃ᵐ TwoTorus := MeasurableEquiv.subRight (project v)
  let S : TwoTorus ≃ᵐ TwoTorus := MeasurableEquiv.addRight (project v)
  have hT : MeasurePreserving T (volume : Measure TwoTorus) volume :=
    (measurePreserving_sub_right volume (project v).1).prod
      (measurePreserving_sub_right volume (project v).2)
  have hS : MeasurePreserving S (volume : Measure TwoTorus) volume :=
    (measurePreserving_add_right volume (project v).1).prod
      (measurePreserving_add_right volume (project v).2)
  refine ⟨translateFlow X v, T.trans (Φ.trans S), T ⁻¹' G, hS.comp (hΦ.comp hT), ?_, ?_, ?_, ?_⟩
  · intro p
    change project (X.trajectory 1 (p - v) + v) = Φ (project p - project v) + project v
    rw [project_add, hp, project_sub]
  · rwa [Measure.real, hT.measure_preimage_equiv, ← Measure.real]
  · intro z hz
    change Φ (z - project v) + project v = f (z - project v) + project v
    rw [hf (z - project v) hz]
  · rwa [translateFlow_cost]


/-! ### Turns -/

theorem realize_inverse {m : Turns.Move} (hm : m.Valid) {η price : ℝ}
    {f : TwoTorus → TwoTorus} (I : Bands.SignedImplementation f price η) (eq : f = m.inv.map) :
    Realizes m.map η price := by
  have pres := Turns.Move.measurePreserving hm
  refine ⟨I.backward, I.forward.symm, m.map ⁻¹' I.exception, I.preserves.symm, I.projects, ?_,
    ?_, I.paid⟩
  · rw [Measure.real, pres.measure_preimage I.measurableException.nullMeasurableSet,
      ← Measure.real]
    exact I.area
  · intro z hz
    apply I.forward.injective
    rw [MeasurableEquiv.apply_symm_apply, I.agrees _ hz, eq, Turns.Move.inv_map hm]

theorem realizes_cw {s η : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hη : 0 < η) :
    Realizes (Turns.Move.turn 0 0 s s .cw).map η ((128 * Real.pi) * s ^ 2) := by
  have hz : (0 : ℝ) ≤ 0 := le_rfl
  obtain ⟨I, loc, _⟩ := Speed.quarter_turn_speed hz hz hs.1 (by simpa using hs.2)
    (by simpa using hs.2) hη
  have eq : (fun q => Repair.wrap (Smooth.quarterTurn 0 0 s (Repair.representative q))) =
      (Turns.Move.turn 0 0 s s .cw).inv.map := by
    funext q
    change _ = (Turns.Move.turn 0 0 s s .ccw).map q
    exact (Turns.turn_map_eq_tc .ccw hz (by simpa using hs.2) hz (by simpa using hs.2)
      (Smooth.quarterTurn 0 0 s) (Turns.quarterTurn_rotate_tc 0 0 s)
      (fun _ hz => Smooth.quarterTurn_of_not_mem hz) q).symm
  exact realize_inverse (m := Turns.Move.turn 0 0 s s .cw) ⟨hs, hs, Or.inr rfl⟩ I eq

theorem cw_three {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (q : TwoTorus) :
    let r := (Turns.Move.turn 0 0 s s .cw).map
    r (r (r q)) = (Turns.Move.turn 0 0 s s .ccw).map q := by
  let m := Turns.Move.turn 0 0 s s .cw
  have hm : m.Valid := ⟨hs, hs, Or.inr rfl⟩
  let Z := Turns.rect 0 0 s s
  have maps (z : TwoTorus) (hz : z ∈ Z) : m.map z ∈ Z := by
    by_contra hn
    have e := Turns.Move.inv_map hm z
    change (Turns.Move.turn 0 0 s s .ccw).map (m.map z) = z at e
    rw [Turns.Step1.turn_map_of_not_mem hn] at e
    apply hn
    rwa [e]
  change m.map (m.map (m.map q)) = _
  by_cases hq : q ∈ Z
  · rw [Turns.Step1.turn_map_of_mem (maps _ (maps _ hq)), Turns.Step1.turn_map_of_mem (maps _ hq),
      Turns.Step1.turn_map_of_mem hq, Turns.Step1.turn_map_of_mem hq]
    apply Prod.ext <;> simp only [Turns.TurnKind.rotate] <;> abel
  · rw [Turns.Step1.turn_map_of_not_mem hq, Turns.Step1.turn_map_of_not_mem hq,
      Turns.Step1.turn_map_of_not_mem hq, Turns.Step1.turn_map_of_not_mem hq]

theorem realizes_ccw {s η : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hη : 0 < η) :
    Realizes (Turns.Move.turn 0 0 s s .ccw).map η ((384 * Real.pi) * s ^ 2) := by
  have H := realizes_cw hs (show 0 < η / 3 by positivity)
  have H3 := (H.comp H).comp H
  refine (H3.mono (by linarith) (by linarith)).congr ?_
  funext q
  exact cw_three hs q

theorem translateRectangle (a b s t : ℝ) (u : TwoTorus) :
    u ∈ Turns.rect a b s t ↔ u - ((a : UnitAddCircle), (b : UnitAddCircle)) ∈ Turns.rect 0 0 s t := by
  constructor
  · rintro ⟨⟨x,y⟩, h, rfl⟩
    refine ⟨(x-a, y-b), ?_, by
      exact Prod.ext (AddCircle.coe_sub 1 _ _) (AddCircle.coe_sub 1 _ _)⟩
    constructor <;> constructor
    · linarith [h.1.1]
    · linarith [h.1.2]
    · linarith [h.2.1]
    · linarith [h.2.2]
  · rintro ⟨⟨x,y⟩, h, e⟩
    refine ⟨(x+a, y+b), ?_, ?_⟩
    · constructor <;> constructor
      · linarith [h.1.1]
      · linarith [h.1.2]
      · linarith [h.2.1]
      · linarith [h.2.2]
    · have k := congrArg (fun v : TwoTorus =>
        v + ((a : UnitAddCircle), (b : UnitAddCircle))) e
      rw [sub_add_cancel] at k
      exact (Prod.ext (AddCircle.coe_add 1 _ _) (AddCircle.coe_add 1 _ _)).trans k

theorem translated_turn (a b s t : ℝ) (k : Turns.TurnKind) (z : TwoTorus) :
    (Turns.Move.turn 0 0 s t k).map (z - ((a : UnitAddCircle), (b : UnitAddCircle))) +
      ((a : UnitAddCircle), (b : UnitAddCircle)) = (Turns.Move.turn a b s t k).map z := by
  have eq := translateRectangle a b s t z
  by_cases hz : z ∈ Turns.rect a b s t
  · rw [Turns.Step1.turn_map_of_mem (eq.mp hz), Turns.Step1.turn_map_of_mem hz]
    cases k <;> apply Prod.ext <;>
      simp only [Turns.TurnKind.rotate, zero_add, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, AddCircle.coe_add] <;> abel
  · rw [Turns.Step1.turn_map_of_not_mem (mt eq.mpr hz), Turns.Step1.turn_map_of_not_mem hz,
      sub_add_cancel]

/-- The map of a new turn is the map of the old turn of the same square. -/
theorem turn_map_eq (a₁ a₂ ℓ : ℝ) (ccw : Bool) :
    (Move.turn a₁ a₂ ℓ ccw).map =
      (Turns.Move.turn a₁ a₂ ℓ ℓ (if ccw then .ccw else .cw)).map := by
  funext z
  cases ccw <;> rfl

/-- Every turn of a square is realized, at cost at most `384 π ℓ²`. -/
theorem realizes_turn {a₁ a₂ ℓ η : ℝ} (ccw : Bool) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hη : 0 < η) :
    Realizes (Move.turn a₁ a₂ ℓ ccw).map η ((384 * Real.pi) * ℓ ^ 2) := by
  have hs : ℓ ∈ Ioc (0 : ℝ) 1 := ⟨hℓ, hℓ1⟩
  have base : Realizes (Turns.Move.turn 0 0 ℓ ℓ (if ccw then .ccw else .cw)).map η
      ((384 * Real.pi) * ℓ ^ 2) := by
    cases ccw
    · exact (realizes_cw hs hη).mono le_rfl (by nlinarith [Real.pi_pos, sq_nonneg ℓ])
    · exact realizes_ccw hs hη
  let v : Plane := AffineRect.coord.symm (a₁, a₂)
  have pv : project v = ((a₁ : UnitAddCircle), (a₂ : UnitAddCircle)) := rfl
  refine (base.conj v).congr ?_
  rw [turn_map_eq]
  funext z
  rw [pv]
  exact translated_turn a₁ a₂ ℓ ℓ _ z

end Superexponential.SmoothMoves
