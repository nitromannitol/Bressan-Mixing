import SuperexponentialChallenge.AppendixFields

-- A verbatim copy of `Superexponential/Ambrosio/Statements.lean`, without its import, for the
-- comparator challenge `SuperexponentialChallenge.lean`. It depends only on Mathlib.

/-!
# Ambrosio's theorems for the fields of Lemma A.1: the statements

The paper (Appendix A) proves Theorem 1.2 by mollifying in space the field `b` that runs the fields
of Lemma A.1 one after another, and by citing the existence, uniqueness and stability of regular
Lagrangian flows (Ambrosio 2004, Theorems 6.2, 6.4 and 6.6). This file states the special cases of
these theorems that the paper uses, for the explicit fields `shiftField` and `turnField` of
General B's proof of Lemma A.1 (`Superexponential.AppendixFields`), together with the facts about
mollification and smooth flows that the argument needs.

* Existence (Theorem 6.2) for these fields is General B's `ShiftFieldFlow` and `TurnFieldFlow`.
* Uniqueness (Theorem 6.4): `ShiftUniqueness`, `TurnUniqueness`. Every regular Lagrangian flow of
  the field of a move has the move as its time-one map, almost everywhere.
* Stability (Theorem 6.6) under mollification: `ShiftStability`, `TurnStability`. The time-one maps
  of the flows of the mollified fields `v * ρ_δ` converge in measure to the move as `δ → 0`.
  Combined with uniqueness, they converge to the time-one map of any regular Lagrangian flow of the
  field (`mollifiedFlowsConverge_rlf`), which is the form the paper uses.
* Mollification (`MollifySmooth`, `MollifyDivergenceFree`, `MollifyCost`): the mollified field of a
  bounded measurable periodic field is smooth and periodic, divergence-free if the field is, and
  its cost `∫_{[0,1)²} |D(v * ρ_δ)|` is at most `|Dv|(𝕋²)`.
* Smooth flows (`SmoothFlows`, `FlowsOfFields`): a smooth periodic field has a flow that is smooth
  in time and space together, and a smooth periodic divergence-free field is the velocity of an
  `IncompressibleFlow` with the same time-one map and the same cost.
* The moves (`MovesPreserveArea`, `MovesContinuousInMeasure`): the map of a valid move preserves
  area, and it is continuous except near a closed set of small area.

The mollifier is the normalized smooth radial bump `(bump δ).normed volume`, supported in the ball
of radius `δ`; `mollify δ u` is the convolution `u * ρ_δ`.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace Superexponential.Ambrosio

/-! ## Mollification and flows -/

/-- The smooth radial bump of outer radius `δ` (and inner radius `δ / 2`) at the origin, for
`δ > 0`; an arbitrary fixed bump otherwise. -/
def bump (δ : ℝ) : ContDiffBump (0 : Plane) :=
  if h : 0 < δ then ⟨δ / 2, δ, half_pos h, half_lt_self h⟩
  else ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The mollification `u * ρ_δ` of a field on the plane, with the mollifier
`ρ_δ = (bump δ).normed volume`: smooth, radial, nonnegative, of integral one, supported in the
ball of radius `δ`. -/
def mollify (δ : ℝ) (u : Plane → Plane) : Plane → Plane :=
  fun x => ∫ y, (bump δ).normed volume y • u (x - y)

/-- `φ` is a flow of the autonomous field `w` on `[0, 1]`: `φ 0` is the identity and every
trajectory solves `∂ₜ φ(t, x) = w(φ(t, x))` for `0 ≤ t ≤ 1`. -/
def IsFlow (w : Plane → Plane) (φ : ℝ → Plane → Plane) : Prop :=
  (∀ x, φ 0 x = x) ∧
    ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => φ s x) (w (φ t x)) (Icc 0 1) t

/-- The time-one maps of the flows of the mollified fields `u * ρ_δ` converge in measure on the unit
cell to the map `T` (with values in the torus) as `δ → 0`: for every `η > 0` and every small enough
`δ > 0`, the points of the unit cell that the time-one map of a flow of `u * ρ_δ` carries to
distance at least `η` from `T x` (on the torus) have area at most `η`. This is what the paper uses
("the time-one map `Φ_δ` of `b_δ` converges to `Ψ` in measure"); Ambrosio's Theorem 6.6 gives
more (`L¹_loc` convergence of whole trajectories, uniformly in time). -/
def MollifiedFlowsConverge (u : Plane → Plane) (T : Plane → TwoTorus) : Prop :=
  ∀ η > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ φ : ℝ → Plane → Plane,
    IsFlow (mollify δ u) φ →
      volume.real {x | x ∈ unitCell ∧ η ≤ dist (project (φ 1 x)) (T x)} ≤ η

/-! ## Uniqueness and stability for the fields of Lemma A.1 -/

/-- The field of the proof of Lemma A.1 for a move (General B's `shiftField` and `turnField`). -/
def moveField : Move → TwoTorus → Plane
  | .shift α β s => shiftField α β s
  | .turn a₁ a₂ ℓ ccw => turnField a₁ a₂ ℓ ccw

/-- Ambrosio's Theorem 6.4 for the field of a shift, together with Lemma A.1: every regular
Lagrangian flow of the field of a valid shift has the shift as its time-one map, almost
everywhere. -/
def ShiftUniqueness : Prop :=
  ∀ α β s : ℝ, α ≤ β → β ≤ α + 1 → ∀ X : ℝ → Plane → Plane,
    IsRegularLagrangianFlow (shiftField α β s ∘ project) X →
      ∀ᵐ x, project (X 1 x) = (Move.shift α β s).map (project x)

/-- Ambrosio's Theorem 6.4 for the field of a turn, together with Lemma A.1: every regular
Lagrangian flow of the field of a valid turn has the turn as its time-one map, almost
everywhere. -/
def TurnUniqueness : Prop :=
  ∀ (a₁ a₂ ℓ : ℝ) (ccw : Bool), 0 < ℓ → ℓ ≤ 1 → ∀ X : ℝ → Plane → Plane,
    IsRegularLagrangianFlow (turnField a₁ a₂ ℓ ccw ∘ project) X →
      ∀ᵐ x, project (X 1 x) = (Move.turn a₁ a₂ ℓ ccw).map (project x)

/-- Ambrosio's Theorem 6.6 for the field of a shift, under mollification, in the form the paper uses:
the time-one maps of the flows of the mollified fields converge in measure to the shift. -/
def ShiftStability : Prop :=
  ∀ α β s : ℝ, α ≤ β → β ≤ α + 1 →
    MollifiedFlowsConverge (shiftField α β s ∘ project)
      (fun x => (Move.shift α β s).map (project x))

/-- Ambrosio's Theorem 6.6 for the field of a turn, under mollification, in the form the paper uses:
the time-one maps of the flows of the mollified fields converge in measure to the turn. -/
def TurnStability : Prop :=
  ∀ (a₁ a₂ ℓ : ℝ) (ccw : Bool), 0 < ℓ → ℓ ≤ 1 →
    MollifiedFlowsConverge (turnField a₁ a₂ ℓ ccw ∘ project)
      (fun x => (Move.turn a₁ a₂ ℓ ccw).map (project x))

/-! ## Mollification, smooth flows and the moves -/

/-- The mollification of a bounded measurable field on the torus is smooth and periodic. -/
def MollifySmooth : Prop :=
  ∀ v : TwoTorus → Plane, Measurable v → (∃ B, ∀ z, ‖v z‖ ≤ B) → ∀ δ > (0 : ℝ),
    ContDiff ℝ ∞ (mollify δ (v ∘ project)) ∧
      ∀ p k, mollify δ (v ∘ project) (p + lattice k) = mollify δ (v ∘ project) p

/-- The mollification of a bounded measurable divergence-free field is divergence-free. -/
def MollifyDivergenceFree : Prop :=
  ∀ v : TwoTorus → Plane, Measurable v → (∃ B, ∀ z, ‖v z‖ ≤ B) → DivergenceFree v →
    ∀ δ > (0 : ℝ), ∀ p, divergence (mollify δ (v ∘ project)) p = 0

/-- Mollification does not increase the cost: `∫_{[0,1)²} |D(v * ρ_δ)| ≤ |Dv|(𝕋²)`, with the
Frobenius norm. -/
def MollifyCost : Prop :=
  ∀ v : TwoTorus → Plane, Measurable v → (∃ B, ∀ z, ‖v z‖ ≤ B) → ∀ δ > (0 : ℝ),
    ENNReal.ofReal (∫ p in unitCell, gradientSize (fderiv ℝ (mollify δ (v ∘ project)) p)) ≤
      totalVariation v

/-- Smooth dependence on initial data: a smooth `ℤ²`-periodic field on the plane has a flow, defined
for all times, that is smooth in time and space together. -/
def SmoothFlows : Prop :=
  ∀ w : Plane → Plane, ContDiff ℝ ∞ w → (∀ p k, w (p + lattice k) = w p) →
    ∃ φ : ℝ → Plane → Plane, ContDiff ℝ ∞ (Function.uncurry φ) ∧ (∀ x, φ 0 x = x) ∧
      ∀ t x, HasDerivAt (fun s => φ s x) (w (φ t x)) t

/-- A smooth `ℤ²`-periodic divergence-free field is the velocity, up to a smooth time profile, of an
incompressible flow whose time-one map is the time-one map of a flow of the field, and whose cost is
at most `∫_{[0,1)²} |Dw|`. -/
def FlowsOfFields : Prop :=
  ∀ w : Plane → Plane, ContDiff ℝ ∞ w → (∀ p k, w (p + lattice k) = w p) →
    (∀ p, divergence w p = 0) →
    ∃ X : IncompressibleFlow, cost X ≤ ∫ p in unitCell, gradientSize (fderiv ℝ w p) ∧
      ∃ φ : ℝ → Plane → Plane, IsFlow w φ ∧ X.trajectory 1 = φ 1

/-- The map of a valid move preserves area. -/
def MovesPreserveArea : Prop :=
  ∀ m : Move, m.Valid → MeasurePreserving m.map volume volume

/-- The map of a valid move is continuous in measure: for every `η > 0` there is `ρ > 0` such that
the points `z` near which (within `ρ`) the move fails to be `η`-continuous have area at most `η`. -/
def MovesContinuousInMeasure : Prop :=
  ∀ m : Move, m.Valid → ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ),
    volume {z : TwoTorus | ∃ w, dist z w < ρ ∧ η ≤ dist (m.map z) (m.map w)} ≤ ENNReal.ofReal η

/-! ## Uniqueness and stability together -/

theorem volume_unitCell_ne_top : volume unitCell ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := volume (Metric.closedBall (0 : Plane) 2)) ?_ (measure_mono ?_)
  · exact measure_closedBall_lt_top.ne
  · intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have h : ∀ i, p i ^ 2 ≤ 1 := fun i => by
      have := hp i; simp only [mem_Ico] at this; nlinarith [this.1, this.2]
    rw [Real.sqrt_le_left (by norm_num)]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
    nlinarith [h 0, h 1]

/-- If the mollified flows converge to `T` and `T = T'` almost everywhere, they converge to `T'`. -/
theorem MollifiedFlowsConverge.congr_ae {u : Plane → Plane} {T T' : Plane → TwoTorus}
    (h : MollifiedFlowsConverge u T) (hT : ∀ᵐ x, T x = T' x) : MollifiedFlowsConverge u T' := by
  intro η hη
  obtain ⟨δ₀, hδ₀, hδ⟩ := h η hη
  refine ⟨δ₀, hδ₀, fun δ hδ' φ hφ => le_trans ?_ (hδ δ hδ' φ hφ)⟩
  have hfin : volume {x | x ∈ unitCell ∧ η ≤ dist (project (φ 1 x)) (T x)} ≠ ⊤ :=
    ne_top_of_le_ne_top volume_unitCell_ne_top (measure_mono fun x hx => hx.1)
  refine ENNReal.toReal_mono hfin (measure_mono_ae ?_)
  filter_upwards [hT] with x hx hmem
  exact ⟨hmem.1, hx ▸ hmem.2⟩

/-- **Stability of regular Lagrangian flows for the fields of the moves** (the form in which the
paper uses Ambrosio's Theorems 6.4 and 6.6): for a valid shift, the time-one maps of the flows of
the mollified fields converge in measure to the time-one map of any regular Lagrangian flow of its
field. -/
theorem shift_mollifiedFlowsConverge_rlf (hS : ShiftStability) (hU : ShiftUniqueness)
    {α β s : ℝ} (h₁ : α ≤ β) (h₂ : β ≤ α + 1) {X : ℝ → Plane → Plane}
    (hX : IsRegularLagrangianFlow (shiftField α β s ∘ project) X) :
    MollifiedFlowsConverge (shiftField α β s ∘ project) (fun x => project (X 1 x)) :=
  (hS α β s h₁ h₂).congr_ae ((hU α β s h₁ h₂ X hX).mono fun _ hx => hx.symm)

/-- **Stability of regular Lagrangian flows for the fields of the moves**, for a valid turn. -/
theorem turn_mollifiedFlowsConverge_rlf (hS : TurnStability) (hU : TurnUniqueness)
    {a₁ a₂ ℓ : ℝ} {ccw : Bool} (h₁ : 0 < ℓ) (h₂ : ℓ ≤ 1) {X : ℝ → Plane → Plane}
    (hX : IsRegularLagrangianFlow (turnField a₁ a₂ ℓ ccw ∘ project) X) :
    MollifiedFlowsConverge (turnField a₁ a₂ ℓ ccw ∘ project) (fun x => project (X 1 x)) :=
  (hS a₁ a₂ ℓ ccw h₁ h₂).congr_ae ((hU a₁ a₂ ℓ ccw h₁ h₂ X hX).mono fun _ hx => hx.symm)

end Superexponential.Ambrosio
