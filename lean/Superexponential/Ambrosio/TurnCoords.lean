import Superexponential.Ambrosio.TurnDefs
import Superexponential.TurnFieldTorus

/-!
# Centered coordinates on the torus for the turn

The lift `c̃` of the center of a square, the representative `rep p ∈ [-1/2, 1/2)²` of a point
modulo `ℤ²`, the torus distance to the center in centered coordinates (`dist_center`), the field of
the turn in centered coordinates (`turnField_project`) and the map of the turn in centered
coordinates (`turn_map_of_lt`, `turn_map_of_ge`). Shared by the proofs of the stability and the
uniqueness for the turn.
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential.Ambrosio.Turn

theorem sgn_cases (ccw : Bool) : sgn ccw = 1 ∨ sgn ccw = -1 := by cases ccw <;> simp [sgn]

theorem abs_sgn (ccw : Bool) : |sgn ccw| = 1 := by cases ccw <;> simp [sgn]

theorem abs_apply_le_norm (z : Plane) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  have := PiLp.norm_apply_le z i
  rwa [Real.norm_eq_abs] at this

theorem sup_nonneg (y : Plane) : 0 ≤ sup y := le_max_of_le_left (abs_nonneg _)

theorem abs_le_sup_zero (y : Plane) : |y 0| ≤ sup y := le_max_left _ _

theorem abs_le_sup_one (y : Plane) : |y 1| ≤ sup y := le_max_right _ _

theorem sup_sub_le (y z : Plane) : sup (y - z) ≤ sup y + ‖z‖ := by
  refine max_le ?_ ?_
  · simp only [PiLp.sub_apply]
    calc |y 0 - z 0| ≤ |y 0| + |z 0| := abs_sub _ _
      _ ≤ sup y + ‖z‖ := add_le_add (abs_le_sup_zero y) (abs_apply_le_norm z 0)
  · simp only [PiLp.sub_apply]
    calc |y 1 - z 1| ≤ |y 1| + |z 1| := abs_sub _ _
      _ ≤ sup y + ‖z‖ := add_le_add (abs_le_sup_one y) (abs_apply_le_norm z 1)

theorem sup_pos {y : Plane} (hy : y ≠ 0) : 0 < sup y := by
  refine lt_of_le_of_ne (sup_nonneg y) fun h => hy ?_
  have h0 : |y 0| ≤ 0 := h ▸ abs_le_sup_zero y
  have h1 : |y 1| ≤ 0 := h ▸ abs_le_sup_one y
  ext i; fin_cases i
  · exact abs_nonpos_iff.1 h0
  · exact abs_nonpos_iff.1 h1


theorem project_apply (p : Plane) : project p = ((p 0 : UnitAddCircle), (p 1 : UnitAddCircle)) := rfl

theorem dist_unitAddCircle (a b : ℝ) :
    dist (a : UnitAddCircle) (b : UnitAddCircle) = |(a - b) - round (a - b)| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]

theorem dist_project_eq (p q : Plane) :
    dist (project p) (project q) = max |(p 0 - q 0) - round (p 0 - q 0)| |(p 1 - q 1) - round (p 1 - q 1)| := by
  rw [project_apply, project_apply, Prod.dist_eq, dist_unitAddCircle, dist_unitAddCircle]

theorem dist_project_le_sup (p q : Plane) : dist (project p) (project q) ≤ sup (p - q) := by
  rw [dist_project_eq]
  refine max_le_max ?_ ?_ <;> simpa using round_le _ 0

/-- The nearest integer point of the plane. -/
def nearest (p : Plane) : Fin 2 → ℤ := fun i => round (p i)

/-- The representative of `p` modulo `ℤ²` in `[-1/2, 1/2)²`. -/
def rep (p : Plane) : Plane := p - lattice (nearest p)

theorem rep_apply (p : Plane) (i : Fin 2) : rep p i = p i - round (p i) := by
  simp [rep, nearest, lattice]

theorem rep_mem_Ico (p : Plane) (i : Fin 2) : rep p i ∈ Ico (-(1 / 2 : ℝ)) (1 / 2) := by
  rw [rep_apply, round_eq]
  have h1 := Int.floor_le (p i + 1 / 2)
  have h2 := Int.lt_floor_add_one (p i + 1 / 2)
  constructor <;> linarith

theorem sup_rep_le (p : Plane) : sup (rep p) ≤ 1 / 2 :=
  max_le (by have := rep_mem_Ico p 0; rw [abs_le]; constructor <;> linarith [this.1, this.2])
    (by have := rep_mem_Ico p 1; rw [abs_le]; constructor <;> linarith [this.1, this.2])

theorem abs_lt_of_sup_lt {p : Plane} (h : sup p < 1 / 2) (i : Fin 2) : |p i| < 1 / 2 := by
  fin_cases i
  · exact lt_of_le_of_lt (abs_le_sup_zero p) h
  · exact lt_of_le_of_lt (abs_le_sup_one p) h

theorem rep_eq_self {p : Plane} (h : sup p < 1 / 2) : rep p = p := by
  have hi : ∀ i, round (p i) = 0 := fun i => by
    rw [round_eq_zero_iff]
    have := abs_lt_of_sup_lt h i
    rw [abs_lt] at this
    exact ⟨this.1.le, this.2⟩
  ext i; rw [rep_apply, hi]; simp

theorem project_sub_lattice (q : Plane) (k : Fin 2 → ℤ) : project (q - lattice k) = project q := by
  simp [project, lattice]

theorem project_liftCenter (a₁ a₂ ℓ : ℝ) : project (liftCenter a₁ a₂ ℓ) = turnCenter a₁ a₂ ℓ := by
  simp [project, liftCenter, turnCenter]

theorem dist_center (a₁ a₂ ℓ : ℝ) (p : Plane) :
    dist (project (liftCenter a₁ a₂ ℓ + p)) (turnCenter a₁ a₂ ℓ) = sup (rep p) := by
  rw [← project_liftCenter, dist_project_eq]
  simp only [PiLp.add_apply, add_sub_cancel_left, sup, rep_apply]

theorem turnField_project (a₁ a₂ ℓ : ℝ) (ccw : Bool) (p : Plane) :
    turnField a₁ a₂ ℓ ccw (project (liftCenter a₁ a₂ ℓ + p)) = squareField (sgn ccw) ℓ (rep p) := by
  have e : project (liftCenter a₁ a₂ ℓ + p) =
      project (pl ((a₁ + ℓ / 2, a₂ + ℓ / 2) + (rep p 0, rep p 1))) := by
    rw [← project_sub_lattice (liftCenter a₁ a₂ ℓ + p) (nearest p)]
    congr 1
    ext i; fin_cases i <;> simp [pl, liftCenter, rep_apply, lattice, nearest] <;> ring
  rw [e, turnField_eq]
  have := centered_pl (a₁ + ℓ / 2, a₂ + ℓ / 2) (rep p 0, rep p 1) (rep_mem_Ico p 0) (rep_mem_Ico p 1)
  rw [turnCenter]
  erw [this]
  simp only [uField, squareField, sgn, vec]


/-! ## The map of the turn in centered coordinates -/

theorem coe_eq_coe_iff (a b : ℝ) : (a : UnitAddCircle) = (b : UnitAddCircle) ↔ ∃ n : ℤ, a - b = n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by simpa using hn.symm⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by simpa using hn.symm⟩

theorem project_eq_center_add_rep (a₁ a₂ ℓ : ℝ) (x : Plane) :
    project x = project (liftCenter a₁ a₂ ℓ + rep (x - liftCenter a₁ a₂ ℓ)) := by
  rw [← project_sub_lattice x (nearest (x - liftCenter a₁ a₂ ℓ))]
  congr 1
  simp only [rep]
  abel

theorem project_mem_square_iff (a₁ a₂ ℓ : ℝ) (hℓ1 : ℓ ≤ 1) (x : Plane) :
    project x ∈ square a₁ a₂ ℓ ↔ sup (rep (x - liftCenter a₁ a₂ ℓ)) < ℓ / 2 := by
  set y := rep (x - liftCenter a₁ a₂ ℓ) with hy
  have hx : project x = project (liftCenter a₁ a₂ ℓ + y) := project_eq_center_add_rep a₁ a₂ ℓ x
  have hy0 := rep_mem_Ico (x - liftCenter a₁ a₂ ℓ) 0
  have hy1 := rep_mem_Ico (x - liftCenter a₁ a₂ ℓ) 1
  rw [← hy] at hy0 hy1
  have hc0 : (liftCenter a₁ a₂ ℓ) 0 = a₁ + ℓ / 2 := by simp [liftCenter]
  have hc1 : (liftCenter a₁ a₂ ℓ) 1 = a₂ + ℓ / 2 := by simp [liftCenter]
  constructor
  · rintro ⟨⟨p0, p1⟩, ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩, hp⟩
    rw [hx, project_apply] at hp
    simp only [Prod.mk.injEq] at hp
    obtain ⟨hp0, hp1⟩ := hp
    obtain ⟨n0, hn0⟩ := (coe_eq_coe_iff _ _).1 hp0
    obtain ⟨n1, hn1⟩ := (coe_eq_coe_iff _ _).1 hp1
    simp only [PiLp.add_apply, hc0, hc1] at hn0 hn1
    have e0 : n0 = 0 := by
      have a1 : (n0 : ℝ) < 1 := by rw [← hn0]; linarith [hy0.1, hy0.2]
      have a2 : (-1 : ℝ) < n0 := by rw [← hn0]; linarith [hy0.1, hy0.2]
      have b1 : n0 < 1 := by exact_mod_cast a1
      have b2 : -1 < n0 := by exact_mod_cast a2
      omega
    have e1 : n1 = 0 := by
      have a1 : (n1 : ℝ) < 1 := by rw [← hn1]; linarith [hy1.1, hy1.2]
      have a2 : (-1 : ℝ) < n1 := by rw [← hn1]; linarith [hy1.1, hy1.2]
      have b1 : n1 < 1 := by exact_mod_cast a1
      have b2 : -1 < n1 := by exact_mod_cast a2
      omega
    subst e0 e1
    simp only [Int.cast_zero] at hn0 hn1
    refine max_lt ?_ ?_
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  · intro h
    have h0 : |y 0| < ℓ / 2 := lt_of_le_of_lt (abs_le_sup_zero y) h
    have h1 : |y 1| < ℓ / 2 := lt_of_le_of_lt (abs_le_sup_one y) h
    rw [abs_lt] at h0 h1
    refine ⟨(a₁ + ℓ / 2 + y 0, a₂ + ℓ / 2 + y 1), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · rw [hx, project_apply]
      simp [hc0, hc1]

theorem turn_map_of_ge (a₁ a₂ ℓ : ℝ) (ccw : Bool) (hℓ1 : ℓ ≤ 1) (x : Plane)
    (h : ℓ / 2 ≤ sup (rep (x - liftCenter a₁ a₂ ℓ))) :
    (Move.turn a₁ a₂ ℓ ccw).map (project x) = project x := by
  have : project x ∉ square a₁ a₂ ℓ := fun hm =>
    absurd ((project_mem_square_iff a₁ a₂ ℓ hℓ1 x).1 hm) (not_lt.2 h)
  simp [Move.map, this]

theorem turn_map_of_lt (a₁ a₂ ℓ : ℝ) (ccw : Bool) (hℓ1 : ℓ ≤ 1) (x : Plane)
    (h : sup (rep (x - liftCenter a₁ a₂ ℓ)) < ℓ / 2) :
    (Move.turn a₁ a₂ ℓ ccw).map (project x) =
      project (liftCenter a₁ a₂ ℓ + rot (sgn ccw) (rep (x - liftCenter a₁ a₂ ℓ))) := by
  have hm := (project_mem_square_iff a₁ a₂ ℓ hℓ1 x).2 h
  set y := rep (x - liftCenter a₁ a₂ ℓ) with hy
  have hx : project x = project (liftCenter a₁ a₂ ℓ + y) := project_eq_center_add_rep a₁ a₂ ℓ x
  have hc0 : (liftCenter a₁ a₂ ℓ) 0 = a₁ + ℓ / 2 := by simp [liftCenter]
  have hc1 : (liftCenter a₁ a₂ ℓ) 1 = a₂ + ℓ / 2 := by simp [liftCenter]
  simp only [Move.map, hm, if_true, quarterTurn]
  rw [hx]
  cases ccw <;> simp [project_apply, rot, vec, sgn, hc0, hc1] <;> abel

end Superexponential.Ambrosio.Turn
