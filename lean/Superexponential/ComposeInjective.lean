import Superexponential.Steps

/-!
# The composition of moves is injective

Each move is injective on the torus. A shift moves the points of a column vertically, and the
column only depends on the first coordinate, so it is mapped into itself. A turn is an affine
bijection of the torus on its open square, which it maps into itself, and fixes every other point.
Hence the composition of any sequence of moves is injective (validity is not needed).
-/

noncomputable section

open Set

namespace Superexponential

theorem mem_column_iff {α β : ℝ} {z w : TwoTorus} (h : z.1 = w.1) :
    z ∈ column α β ↔ w ∈ column α β := by
  simp only [column, mem_setOf_eq, h]

theorem shift_map_injective (α β s : ℝ) : Function.Injective (Move.map (.shift α β s)) := by
  classical
  intro z w hzw
  simp only [Move.map] at hzw
  by_cases hz : z ∈ column α β <;> by_cases hw : w ∈ column α β
  · rw [if_pos hz, if_pos hw] at hzw
    have h1 := congrArg Prod.fst hzw
    have h2 : z.2 + (s : UnitAddCircle) = w.2 + (s : UnitAddCircle) := congrArg Prod.snd hzw
    exact Prod.ext h1 (add_right_cancel h2)
  · rw [if_pos hz, if_neg hw] at hzw
    have h1 := congrArg Prod.fst hzw
    exact absurd ((mem_column_iff h1).mp hz) hw
  · rw [if_neg hz, if_pos hw] at hzw
    have h1 := congrArg Prod.fst hzw.symm
    exact absurd ((mem_column_iff h1).mp hw) hz
  · rw [if_neg hz, if_neg hw] at hzw
    exact hzw

/-- A quarter turn about a point of the torus maps the open square about this point into
itself. -/
theorem quarterTurn_mem_square (a₁ a₂ ℓ : ℝ) (ccw : Bool) {z : TwoTorus}
    (hz : z ∈ square a₁ a₂ ℓ) :
    quarterTurn ccw (((a₁ + ℓ / 2 : ℝ) : UnitAddCircle), ((a₂ + ℓ / 2 : ℝ) : UnitAddCircle)) z ∈
      square a₁ a₂ ℓ := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hz
  cases ccw
  · refine ⟨(a₁ + (y - a₂), a₂ + ℓ / 2 + ℓ / 2 + a₁ - x), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩ <;>
      first | linarith [hx.1, hx.2, hy.1, hy.2] | skip
    simp only [quarterTurn, Bool.false_eq_true, if_false, Prod.mk.injEq]
    simp only [AddCircle.coe_add, AddCircle.coe_sub]
    constructor <;> abel
  · refine ⟨(a₁ + ℓ / 2 + ℓ / 2 + a₂ - y, a₂ + (x - a₁)), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩ <;>
      first | linarith [hx.1, hx.2, hy.1, hy.2] | skip
    simp only [quarterTurn, if_true, Prod.mk.injEq]
    simp only [AddCircle.coe_add, AddCircle.coe_sub]
    constructor <;> abel

theorem quarterTurn_injective (ccw : Bool) (c : TwoTorus) :
    Function.Injective (quarterTurn ccw c) := by
  intro z w h
  cases ccw
  · simp only [quarterTurn, Bool.false_eq_true, if_false, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact Prod.ext (by simpa using h2) (by simpa using h1)
  · simp only [quarterTurn, if_true, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact Prod.ext (by simpa using h2) (by simpa using h1)

theorem turn_map_injective (a₁ a₂ ℓ : ℝ) (ccw : Bool) :
    Function.Injective (Move.map (.turn a₁ a₂ ℓ ccw)) := by
  classical
  intro z w hzw
  simp only [Move.map] at hzw
  by_cases hz : z ∈ square a₁ a₂ ℓ <;> by_cases hw : w ∈ square a₁ a₂ ℓ
  · rw [if_pos hz, if_pos hw] at hzw
    exact quarterTurn_injective _ _ hzw
  · rw [if_pos hz, if_neg hw] at hzw
    exact absurd (hzw ▸ quarterTurn_mem_square a₁ a₂ ℓ ccw hz) hw
  · rw [if_neg hz, if_pos hw] at hzw
    exact absurd (hzw ▸ quarterTurn_mem_square a₁ a₂ ℓ ccw hw) hz
  · rw [if_neg hz, if_neg hw] at hzw
    exact hzw

theorem move_map_injective (m : Move) : Function.Injective m.map := by
  cases m with
  | shift α β s => exact shift_map_injective α β s
  | turn a₁ a₂ ℓ ccw => exact turn_map_injective a₁ a₂ ℓ ccw

/-- The composition of a sequence of valid moves is injective. -/
theorem composeInjective : ComposeInjective := by
  intro ms
  induction ms with
  | nil => exact fun _ z w h => h
  | cons m ms ih =>
    intro hms
    have : compose (m :: ms) = compose ms ∘ m.map := rfl
    rw [this]
    exact (ih fun m' hm' => hms m' (List.mem_cons_of_mem _ hm')).comp (move_map_injective m)

end Superexponential
