import Bressan.PairsCylinder
import Bressan.Pairs

/-! Identify the finite row permutation used in the schedule with the physical
quarter-turn used in the pair recursion. The interiors suffice for the
particle estimates; boundaries of the finite grid have zero planar area. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory

theorem affineQuarter_mem {x y side : ℝ} {p : ℝ × ℝ} (hp : p ∈ squareRegion x y side) :
    affineQuarter x y side p ∈ squareRegion x y side := by
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hp
  change (_ < x+side+y-p.2 ∧ x+side+y-p.2 < _) ∧ (_ < y-x+p.1 ∧ y-x+p.1 < _)
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem columnTurns_above {side : ℝ} (hs : 0 < side) (x : ℝ) (n : ℕ)
    {p : ℝ × ℝ} (hy : (n:ℝ)*side ≤ p.2) : columnTurns x side n p = p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    push_cast at hy
    have eq := ih (by nlinarith : (n:ℝ)*side ≤ p.2)
    have h : p ∉ squareRegion x (n*side) side := fun k => by nlinarith [k.2.2]
    simp [columnTurns,eq,squareTurn,h]

theorem columnTurns_in_row {side : ℝ} (hs : 0 < side) (x : ℝ) {k n : ℕ} (hk : k < n)
    {p : ℝ × ℝ} (hp : p ∈ squareRegion x (k*side) side) :
    columnTurns x side n p = affineQuarter x (k*side) side p := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : k = n
    · subst k
      have past := columnTurns_above hs x n hp.2.1.le
      simp [columnTurns,past,squareTurn,hp]
    · have earlier := ih (by omega)
      have out : affineQuarter x (k*side) side p ∉ squareRegion x (n*side) side := by
        intro h
        have hk' : (k:ℝ)+1 ≤ n := by exact_mod_cast (show k+1 ≤ n by omega)
        nlinarith [h.2.1,(affineQuarter_mem hp).2.2,
          mul_le_mul_of_nonneg_right hk' hs.le]
      simp [columnTurns,earlier,squareTurn,out]

theorem columnTurns_eq_physicalTurn {side : ℝ} (hs : 0 < side) (x : ℝ)
    {k n : ℕ} (hk : k < n) {p : ℝ × ℝ}
    (hp : p ∈ squareRegion x (k*side) side) :
    columnTurns x side n p = physicalTurn x side p := by
  rw [columnTurns_in_row hs x hk hp]
  have fl : ⌊p.2/side⌋ = (k:ℤ) := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ hs).mpr (by exact_mod_cast hp.2.1.le), (div_lt_iff₀ hs).mpr (by push_cast; linarith [hp.2.2])⟩
  simp only [physicalTurn,fl,Int.cast_natCast,affineQuarter,Prod.mk.injEq]
  constructor <;> ring

theorem cylTurn_eq_proj_physicalTurn {P : ℝ} [Fact (0 < P)] {side : ℝ} (hs : 0 < side)
    (x : ℝ) {k n : ℕ} (hk : k < n) {p : ℝ × AddCircle P}
    (hp : liftCyl P p ∈ squareRegion x (k*side) side) :
    cylTurn P x side n p = projCyl P (physicalTurn x side (liftCyl P p)) :=
  congrArg (projCyl P) (columnTurns_eq_physicalTurn hs x hk hp)

/-- Adding any integer number of row heights to a lift shifts only its
vertical output by the same amount. This includes all changes of torus lift
when an integer number of rows fills the fundamental box. -/
theorem physicalTurn_periodic {side : ℝ} (hs : 0 < side) (x : ℝ)
    (k : ℤ) (p : ℝ × ℝ) :
    physicalTurn x side (p.1,p.2+(k:ℝ)*side) =
      ((physicalTurn x side p).1, (physicalTurn x side p).2 + (k:ℝ)*side) := by
  have h : (p.2 + (k:ℝ)*side)/side = p.2/side + k := by field_simp
  simp only [physicalTurn,h,Int.floor_add_intCast,Int.cast_add,Prod.mk.injEq]
  constructor <;> ring


theorem circle_lifts_differ {P y z : ℝ} (eq : (z : AddCircle P) = (y : AddCircle P)) :
    ∃ k : ℤ, z = y+k*P := by
  have zero : ((z-y : ℝ) : AddCircle P) = 0 := by
    rw [AddCircle.coe_sub,eq,sub_self]
  obtain ⟨k,h⟩ := (AddCircle.coe_eq_zero_iff P).mp zero
  rw [zsmul_eq_mul] at h
  exact ⟨k,by linarith⟩

theorem same_row_phase {P side y z : ℝ} (hs : 0 < side) (rows : ℕ)
    (fit : P = (rows:ℝ)*side) (eq : (z:AddCircle P) = (y:AddCircle P)) :
    Int.fract (z/side) = Int.fract (y/side) := by
  obtain ⟨k, k_eq⟩ := circle_lifts_differ eq
  have h : z/side = y/side + ((k*(rows:ℤ):ℤ):ℝ) := by
    rw [k_eq,fit]; push_cast; field_simp
  rw [h, Int.fract_add_intCast]

theorem proj_turn_lift_independent {P side : ℝ} [Fact (0 < P)] (hs : 0 < side)
    (rows : ℕ) (fit : P = (rows:ℝ)*side) (x a y z : ℝ)
    (eq : (z:AddCircle P) = (y:AddCircle P)) :
    projCyl P (physicalTurn x side (a,z)) = projCyl P (physicalTurn x side (a,y)) := by
  obtain ⟨k,keq⟩ := circle_lifts_differ eq
  have zrow : z = y + ((k*(rows:ℤ):ℤ):ℝ)*side := by rw [keq,fit]; push_cast; ring
  have per : ((((k*(rows:ℤ):ℤ):ℝ)*side : ℝ) : AddCircle P) = 0 := by
    apply (AddCircle.coe_eq_zero_iff P).mpr
    exact ⟨k, by rw [zsmul_eq_mul,fit]; push_cast; ring⟩
  rw [zrow,physicalTurn_periodic hs x (k*(rows:ℤ)) (a,y)]
  apply Prod.ext
  · rfl
  · change (((physicalTurn x side (a,y)).2 + ((k*(rows:ℤ):ℤ):ℝ)*side : ℝ) : AddCircle P) = _
    rw [AddCircle.coe_add,per,add_zero]
    rfl

/-- The finite cylinder rotation on an interior point, expressed using
any vertical lift. The only excluded horizontal rows are the null grid
lines y/side ∈ ℤ. -/
theorem cylTurn_from_lift {P side : ℝ} [hP : Fact (0 < P)] (hs : 0 < side)
    (rows : ℕ) (fit : P = (rows:ℝ)*side) (left a y : ℝ)
    (hx : a ∈ Ioo left (left+side)) (hrow : Int.fract (y/side) ≠ 0) :
    cylTurn P left side rows (a,(y:AddCircle P)) = projCyl P (physicalTurn left side (a,y)) := by
  let z : ℝ := (AddCircle.equivIoc P 0 (y:AddCircle P) : ℝ)
  have hz : (z:AddCircle P) = (y:AddCircle P) := AddCircle.coe_equivIoc
  have inrange : z ∈ Ioc 0 P := ⟨(AddCircle.equivIoc P 0 _).property.1,
    (AddCircle.equivIoc P 0 _).property.2.trans_eq (zero_add P)⟩
  have nz : Int.fract (z/side) ≠ 0 := by rw [same_row_phase hs rows fit hz]; exact hrow
  have nonneg : 0 ≤ ⌊z/side⌋ := Int.floor_nonneg.mpr (div_nonneg inrange.1.le hs.le)
  let k := ⌊z/side⌋.toNat
  have hcast : (k:ℤ) = ⌊z/side⌋ := Int.toNat_of_nonneg nonneg
  have kl : (k:ℝ) < z/side := by
    have fk := Int.floor_le (z/side)
    have ne : (⌊z/side⌋:ℝ) ≠ z/side := fun h => nz (by rw [Int.fract, ← sub_eq_zero.mpr h.symm])
    have heq : (k:ℝ) = (⌊z/side⌋:ℝ) := by exact_mod_cast hcast
    rw [heq]; exact lt_of_le_of_ne fk ne
  have ku : z/side < (k:ℝ)+1 := by
    have heq : (k:ℝ) = (⌊z/side⌋:ℝ) := by exact_mod_cast hcast
    rw [heq]; exact Int.lt_floor_add_one _
  have kr : k < rows := by
    have up : z/side ≤ (rows:ℝ) := (div_le_iff₀ hs).mpr (by simpa only [← fit] using inrange.2)
    exact_mod_cast kl.trans_le up
  have mem : liftCyl P (a,(y:AddCircle P)) ∈ squareRegion left (k*side) side := by
    refine ⟨hx, (lt_div_iff₀ hs).mp kl, ?_⟩
    change z < (k:ℝ)*side+side
    nlinarith [(div_lt_iff₀ hs).mp ku]
  exact (cylTurn_eq_proj_physicalTurn hs left kr mem).trans
    (proj_turn_lift_independent hs rows fit left a y z hz)

end Bressan.Pairs
