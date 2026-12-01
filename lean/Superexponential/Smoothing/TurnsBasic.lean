import Superexponential.Smoothing.Base
import Superexponential.Smoothing.PairsEvents

/-! # Moves on the torus: inverses and measure preservation

Facts about turns, vertical shears and their compositions used in the proofs of the results of the
paper *Mixing by turns and shears*: every move has an inverse move of the same cost, and every move
preserves area.

Adapted from `lean/Bressan/TurnsBasic.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff
namespace Superexponential.Smoothing.Turns

/-- The inverse of a move: the same half turn, the opposite rotation, or the shear by `-g`. -/
def Move.inv : Move → Move
  | .turn a₁ a₂ s₁ s₂ .half => .turn a₁ a₂ s₁ s₂ .half
  | .turn a₁ a₂ s₁ s₂ .ccw => .turn a₁ a₂ s₁ s₂ .cw
  | .turn a₁ a₂ s₁ s₂ .cw => .turn a₁ a₂ s₁ s₂ .ccw
  | .shear g => .shear (fun x => -g x)

/-- The inverse of a composition: the inverses of its moves in the reverse order. -/
def inverse (ms : List Move) : List Move := (ms.map Move.inv).reverse

/-- The kind of the inverse rotation: the same half turn, or the opposite rotation by `π/2`. -/
private def TurnKind.invKind : TurnKind → TurnKind
  | .half => .half
  | .ccw => .cw
  | .cw => .ccw

/-- The inverse of a turn turns the same rectangle by the inverse rotation. -/
private theorem Move.inv_turn (a₁ a₂ s₁ s₂ : ℝ) (k : TurnKind) :
    (Move.turn a₁ a₂ s₁ s₂ k).inv = .turn a₁ a₂ s₁ s₂ k.invKind := by
  cases k <;> rfl

/-- The inverse rotation of a valid turn is a half turn or turns a square. -/
private theorem TurnKind.invKind_cond {s₁ s₂ : ℝ} {k : TurnKind} (hk : k = .half ∨ s₁ = s₂) :
    k.invKind = .half ∨ s₁ = s₂ := by
  cases k with
  | half => exact Or.inl rfl
  | ccw => exact Or.inr (hk.resolve_left fun e => by cases e)
  | cw => exact Or.inr (hk.resolve_left fun e => by cases e)

/-- The rotation of the inverse kind undoes a rotation. -/
private theorem TurnKind.invKind_rotate (k : TurnKind) (p z : TwoTorus) :
    k.invKind.rotate p (k.rotate p z) = z := by
  cases k <;> refine Prod.ext ?_ ?_ <;> simp only [TurnKind.invKind, TurnKind.rotate] <;> abel

/-- Negating a function does not change its variation. -/
private theorem eVariationOn_neg_fun (g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => -g x) s = eVariationOn g s := by
  simp only [eVariationOn, edist_neg_neg]

/-- The inverse of a valid move is valid. -/
theorem Move.inv_valid {m : Move} (h : m.Valid) : m.inv.Valid := by
  rcases m with ⟨a₁, a₂, s₁, s₂, k⟩ | g
  · obtain ⟨h₁, h₂, hk⟩ := h
    rw [Move.inv_turn]
    exact ⟨h₁, h₂, TurnKind.invKind_cond hk⟩
  · obtain ⟨hp, hb⟩ := h
    refine ⟨fun x => by simp only [hp x], ?_⟩
    change eVariationOn (fun x => -g x) (Icc 0 1) ≠ ⊤
    rw [eVariationOn_neg_fun]
    exact hb

/-- A move and its inverse have the same turn cost. -/
theorem Move.turnCost_inv (m : Move) : m.inv.turnCost = m.turnCost := by
  rcases m with ⟨a₁, a₂, s₁, s₂, k⟩ | g
  · cases k <;> rfl
  · rfl

/-- A move and its inverse have the same shear cost. -/
theorem Move.shearCost_inv (m : Move) : m.inv.shearCost = m.shearCost := by
  rcases m with ⟨a₁, a₂, s₁, s₂, k⟩ | g
  · cases k <;> rfl
  · change (eVariationOn (fun x => -g x) (Icc 0 1)).toReal = (eVariationOn g (Icc 0 1)).toReal
    rw [eVariationOn_neg_fun]

/-- A rotation of a turned rectangle about its center maps the rectangle into itself. -/
private theorem rotate_mem_rect {a₁ a₂ s₁ s₂ : ℝ} {k : TurnKind} (hk : k = .half ∨ s₁ = s₂)
    {z : TwoTorus} (hz : z ∈ rect a₁ a₂ s₁ s₂) :
    k.rotate (((a₁ + s₁ / 2 : ℝ) : UnitAddCircle), ((a₂ + s₂ / 2 : ℝ) : UnitAddCircle)) z ∈
      rect a₁ a₂ s₁ s₂ := by
  obtain ⟨⟨x, y⟩, ⟨⟨hx₁, hx₂⟩, hy₁, hy₂⟩, rfl⟩ := hz
  cases k with
  | half =>
    exact ⟨(a₁ + s₁ / 2 + (a₁ + s₁ / 2) - x, a₂ + s₂ / 2 + (a₂ + s₂ / 2) - y),
      ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩
  | ccw =>
    have e : s₁ = s₂ := hk.resolve_left fun e => by cases e
    exact ⟨(a₁ + s₁ / 2 - (y - (a₂ + s₂ / 2)), a₂ + s₂ / 2 + (x - (a₁ + s₁ / 2))),
      ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩
  | cw =>
    have e : s₁ = s₂ := hk.resolve_left fun e => by cases e
    exact ⟨(a₁ + s₁ / 2 + (y - (a₂ + s₂ / 2)), a₂ + s₂ / 2 - (x - (a₁ + s₁ / 2))),
      ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩

/-- Applying the inverse twice gives back the move. -/
private theorem Move.inv_inv_eq (m : Move) : m.inv.inv = m := by
  rcases m with ⟨a₁, a₂, s₁, s₂, k⟩ | g
  · cases k <;> rfl
  · simp only [Move.inv, neg_neg]

/-- The inverse move undoes a valid move. -/
theorem Move.inv_map {m : Move} (h : m.Valid) (z : TwoTorus) : m.inv.map (m.map z) = z := by
  rcases m with ⟨a₁, a₂, s₁, s₂, k⟩ | g
  · obtain ⟨-, -, hk⟩ := h
    rw [Move.inv_turn]
    by_cases hz : z ∈ rect a₁ a₂ s₁ s₂
    · have h' := rotate_mem_rect hk hz
      simp only [Move.map, hz, h', if_true, TurnKind.invKind_rotate]
    · simp [Move.map, hz]
  · simp [Move.inv, Move.map]

/-- A valid move undoes its inverse move. -/
theorem Move.map_inv {m : Move} (h : m.Valid) (z : TwoTorus) : m.map (m.inv.map z) = z := by
  have e := Move.inv_map (Move.inv_valid h) z
  rwa [Move.inv_inv_eq] at e

/-- The image of an open rectangle of the plane in the torus is open. -/
private theorem isOpen_rect_moves (a₁ a₂ s₁ s₂ : ℝ) : IsOpen (rect a₁ a₂ s₁ s₂) :=
  (QuotientAddGroup.isOpenMap_coe.prodMap QuotientAddGroup.isOpenMap_coe) _
    (isOpen_Ioo.prod isOpen_Ioo)

/-- A rotation of the torus preserves area. -/
private theorem rotate_measurePreserving (k : TurnKind) (p : TwoTorus) :
    MeasurePreserving (k.rotate p) volume volume := by
  cases k with
  | half =>
    exact (Measure.measurePreserving_sub_left volume (p.1 + p.1)).prod
      (Measure.measurePreserving_sub_left volume (p.2 + p.2))
  | ccw =>
    exact (((Measure.measurePreserving_sub_left volume p.1).comp
      (measurePreserving_sub_right volume p.2)).prod ((measurePreserving_add_left volume p.2).comp
      (measurePreserving_sub_right volume p.1))).comp Measure.measurePreserving_swap
  | cw =>
    exact (((measurePreserving_add_left volume p.1).comp
      (measurePreserving_sub_right volume p.2)).prod
      ((Measure.measurePreserving_sub_left volume p.2).comp
      (measurePreserving_sub_right volume p.1))).comp Measure.measurePreserving_swap

/-- The height of a vertical shear is a measurable function of the abscissa on the circle. -/
private theorem measurable_shear_height {g : ℝ → ℝ} (hg : BoundedVariationOn g (Icc 0 1)) :
    Measurable fun x : UnitAddCircle => g (AddCircle.equivIco 1 0 x : ℝ) := by
  have hm : Measurable fun x : UnitAddCircle => (AddCircle.equivIco 1 0 x : ℝ) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  have mono : ∀ f : ℝ → ℝ, MonotoneOn f (Icc 0 1) →
      Measurable fun x : UnitAddCircle => f (AddCircle.equivIco 1 0 x : ℝ) := by
    intro f hf
    have hF : Monotone fun t : ℝ => f (projIcc (0:ℝ) 1 zero_le_one t) :=
      fun a b hab => hf (projIcc _ _ _ a).2 (projIcc _ _ _ b).2 (monotone_projIcc _ hab)
    have e : (fun x : UnitAddCircle => f (AddCircle.equivIco 1 0 x : ℝ)) =
        (fun t : ℝ => f (projIcc (0:ℝ) 1 zero_le_one t)) ∘
          (fun x : UnitAddCircle => (AddCircle.equivIco 1 0 x : ℝ)) := by
      funext x
      have hx := (AddCircle.equivIco 1 0 x).2
      have hx' : (AddCircle.equivIco 1 0 x : ℝ) ∈ Icc (0:ℝ) 1 :=
        ⟨hx.1, by have := hx.2; norm_num at this; linarith⟩
      simp only [Function.comp, projIcc_of_mem _ hx']
    rw [e]
    exact hF.measurable.comp hm
  obtain ⟨p, q, hp, hq, rfl⟩ := hg.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  exact (mono p hp).sub (mono q hq)

/-- A valid move preserves area. -/
theorem Move.measurePreserving {m : Move} (h : m.Valid) : MeasurePreserving m.map volume volume := by
  rcases m with ⟨a₁, a₂, s₁, s₂, k⟩ | g
  · obtain ⟨-, -, hk⟩ := h
    classical
    have e : (Move.turn a₁ a₂ s₁ s₂ k).map = (rect a₁ a₂ s₁ s₂).piecewise
        (k.rotate (((a₁ + s₁ / 2 : ℝ) : UnitAddCircle), ((a₂ + s₂ / 2 : ℝ) : UnitAddCircle)))
        id := by
      funext z
      by_cases hz : z ∈ rect a₁ a₂ s₁ s₂ <;> simp [Move.map, Set.piecewise, hz]
    rw [e]
    refine Superexponential.Smoothing.Pairs.localize_preserving (rotate_measurePreserving k _)
      (isOpen_rect_moves a₁ a₂ s₁ s₂).measurableSet ?_
    ext z
    constructor
    · intro hz
      have h' := rotate_mem_rect (TurnKind.invKind_cond hk) hz
      rwa [TurnKind.invKind_rotate] at h'
    · intro hz
      exact rotate_mem_rect hk hz
  · obtain ⟨-, hb⟩ := h
    have hc : Measurable fun x : UnitAddCircle =>
        ((g (AddCircle.equivIco 1 0 x : ℝ) : ℝ) : UnitAddCircle) :=
      AddCircle.measurable_mk'.comp (measurable_shear_height hb)
    exact (MeasurePreserving.id volume).skew_product
      (g := fun (x y : UnitAddCircle) =>
        y + ((g (AddCircle.equivIco 1 0 x : ℝ) : ℝ) : UnitAddCircle))
      (measurable_snd.add (hc.comp measurable_fst))
      (Filter.Eventually.of_forall fun x => map_add_right_eq_self volume _)

theorem compose_nil (z : TwoTorus) : compose [] z = z := rfl

theorem compose_cons (m : Move) (ms : List Move) (z : TwoTorus) :
    compose (m :: ms) z = compose ms (m.map z) := rfl

theorem compose_append (l₁ l₂ : List Move) (z : TwoTorus) :
    compose (l₁ ++ l₂) z = compose l₂ (compose l₁ z) := by
  simp [compose, List.foldl_append]

theorem inverse_cons (m : Move) (ms : List Move) : inverse (m :: ms) = inverse ms ++ [m.inv] := by
  simp [inverse]

/-- The moves of the inverse of a composition of valid moves are valid. -/
theorem valid_inverse {ms : List Move} (h : ∀ m ∈ ms, m.Valid) : ∀ m ∈ inverse ms, m.Valid := by
  intro m hm
  simp only [inverse, List.mem_reverse, List.mem_map] at hm
  obtain ⟨m', hm', rfl⟩ := hm
  exact Move.inv_valid (h m' hm')

/-- The inverse composition undoes a composition of valid moves. -/
theorem compose_inverse_compose {ms : List Move} (h : ∀ m ∈ ms, m.Valid) (z : TwoTorus) :
    compose (inverse ms) (compose ms z) = z := by
  induction ms generalizing z with
  | nil => rfl
  | cons m ms ih =>
    rw [inverse_cons, compose_append]
    simp only [compose_cons, compose_nil]
    rw [ih (fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))]
    exact Move.inv_map (h m List.mem_cons_self) z

/-- A composition of valid moves undoes its inverse composition. -/
theorem compose_compose_inverse {ms : List Move} (h : ∀ m ∈ ms, m.Valid) (z : TwoTorus) :
    compose ms (compose (inverse ms) z) = z := by
  induction ms generalizing z with
  | nil => rfl
  | cons m ms ih =>
    rw [inverse_cons, compose_append]
    simp only [compose_cons, compose_nil]
    rw [Move.map_inv (h m List.mem_cons_self)]
    exact ih (fun m' hm' => h m' (List.mem_cons_of_mem _ hm')) z

/-- A composition of valid moves preserves area. -/
theorem measurePreserving_compose {ms : List Move} (h : ∀ m ∈ ms, m.Valid) :
    MeasurePreserving (compose ms) volume volume := by
  induction ms with
  | nil => exact MeasurePreserving.id volume
  | cons m ms ih =>
    have e : compose (m :: ms) = compose ms ∘ m.map := rfl
    rw [e]
    exact (ih (fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))).comp
      (Move.measurePreserving (h m List.mem_cons_self))

/-- The inverse composition has the same turn cost. -/
theorem turnCost_inverse (ms : List Move) : turnCost (inverse ms) = turnCost ms := by
  have e : Move.turnCost ∘ Move.inv = Move.turnCost := funext Move.turnCost_inv
  simp only [turnCost, inverse, List.map_reverse, List.sum_reverse, List.map_map, e]

/-- The inverse composition has the same shear cost. -/
theorem shearCost_inverse (ms : List Move) : shearCost (inverse ms) = shearCost ms := by
  have e : Move.shearCost ∘ Move.inv = Move.shearCost := funext Move.shearCost_inv
  simp only [shearCost, inverse, List.map_reverse, List.sum_reverse, List.map_map, e]

end Superexponential.Smoothing.Turns
