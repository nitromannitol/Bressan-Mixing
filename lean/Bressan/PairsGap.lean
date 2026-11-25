import Bressan.PairsOpening
import Bressan.ScheduleAncestors

/-! Circle-valued gap on one pair. The witnesses are arbitrary real lifts
of the two vertical coordinates. This formulation applies directly to the
actual cylinder diary, including crossings of the vertical period. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory Bressan.Schedule
variable (P : ℝ) [Fact (0 < P)]

def Gap (side w : ℝ) (p q : ℝ × AddCircle P) : Prop :=
  ∃ y z : ℝ, (y:AddCircle P) = p.2 ∧ (z:AddCircle P) = q.2 ∧ NearHalf (y/side) (z/side) w

def phaseOf (side : ℝ) (p : ℝ × AddCircle P) : ℝ := Int.fract ((liftCyl P p).2/side)

theorem phaseOf_lift {side : ℝ} (hs : 0 < side) (rows : ℕ) (fit : P=(rows:ℝ)*side)
    {p : ℝ × AddCircle P} {y : ℝ} (hy : (y:AddCircle P) = p.2) :
    phaseOf P side p = Int.fract (y/side) := by
  apply same_row_phase hs rows fit
  exact (AddCircle.coe_equivIoc (p := P) (a := 0)).trans hy.symm

theorem actual_source_confined {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) :
    Confined (Prod.fst ⁻¹' sourceColumn B i n) ((actualRotations P bp).turn i n) := by
  have hs : physicalColumnLeft B i n+physicalColumnWidth B i = (edge B i n : ℝ) := by
    dsimp [physicalColumnWidth, physicalColumnLeft]; push_cast; ring
  change Confined (Prod.fst ⁻¹' Ico (physicalColumnLeft B i n) (edge B i n:ℝ)) _
  rw [← hs]
  exact cylTurn_confined P _ _ _

theorem leaf_gap {B : ℤ} (bp : 0 < B) (x : ℝ) (y : AddCircle P) :
    Gap P (physicalColumnWidth B 0) (2/(B:ℝ)) (x,y) (x+1, y+((2*(B:ℝ):ℝ):AddCircle P)) := by
  let v : ℝ := (AddCircle.equivIoc P 0 y : ℝ)
  have hv : (v:AddCircle P)=y := AddCircle.coe_equivIoc
  refine ⟨v,v+2*(B:ℝ), hv, ?_, ?_⟩
  · exact (AddCircle.coe_add ..).trans (congrArg (·+((2*(B:ℝ):ℝ):AddCircle P)) hv)
  · have width : physicalColumnWidth B 0 = 4*(B:ℝ) := by simp [physicalColumnWidth,radius]
    rw [width]
    exact first_leaf_pulse (by exact_mod_cast bp) v

private theorem halves_avoid_seams {y : ℝ} (h : Low y ∨ High y) :
    Int.fract y ≠ 0 ∧ Int.fract y ≠ 1/2 := by
  rcases h with h|h
  · exact ⟨ne_of_gt h.1,ne_of_lt h.2⟩
  · exact ⟨by linarith [h.1],ne_of_gt h.1⟩

/-- The literal positive-and-negative-correction ticket advances a retained
pair to the next scale; the negative correction misses its rotated column. -/
theorem ownedStep_gap {B : ℤ} (hB : 64 ≤ B) (bp : 0 < B) (top i : ℕ) (n : ℤ)
    (scheduled : (i,n) ∈ Ticket.columns B top) (rows : ℕ)
    (fit : P=(rows:ℝ)*physicalColumnWidth B i) (p q : ℝ × AddCircle P)
    (hp : p.1 ∈ Ioo (physicalColumnLeft B i n) (physicalColumnLeft B i n+physicalColumnWidth B i))
    (hq : q.1 ∈ Ioo (physicalColumnLeft B i n) (physicalColumnLeft B i n+physicalColumnWidth B i))
    (hg : Gap P (physicalColumnWidth B i) (2/(B:ℝ)) p q)
    (hc : phaseOf P (physicalColumnWidth B i) p ∉ Collar (2/(B:ℝ))) :
    let f := Ticket.ownedStep bp (actualRotations P bp) ((2*(B:ℝ):ℝ):AddCircle P) (i,n)
    Gap P ((B:ℝ)*physicalColumnWidth B i) (2/(B:ℝ)) (f p) (f q) := by
  dsimp only
  let side := physicalColumnWidth B i
  let x := physicalColumnLeft B i n
  let rot := actualRotations P bp
  let d : AddCircle P := ((2*(B:ℝ):ℝ):AddCircle P)
  have b : 4 ≤ (B:ℝ) := by exact_mod_cast (show (4:ℤ) ≤ B by omega)
  have bs : 0 < (B:ℝ) := by exact_mod_cast bp
  have hs : 0 < side := by dsimp [side,physicalColumnWidth]; exact_mod_cast mul_pos (by norm_num : (0:ℤ)<4) (radius_pos bp _)
  rcases hg with ⟨y,z,yp,zq,gap⟩
  have clear : Int.fract (y/side) ∉ Collar (2/(B:ℝ)) := by
    rwa [← phaseOf_lift P hs rows fit yp]
  have opp := opposite_outside_collar gap clear
  have sy := halves_avoid_seams (opp.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
  have sz := halves_avoid_seams (opp.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
  let next := fun (v : ℝ × ℝ) => physicalKick B x side (physicalTurn x side v)
  have endpt (a : ℝ × AddCircle P) (v : ℝ) (av : (v:AddCircle P) = a.2)
      (ha : a.1 ∈ Ioo x (x+side)) (v₀ : Int.fract (v/side) ≠ 0) (v₁ : Int.fract (v/side) ≠ 1/2) :
      Ticket.ownedStep bp rot d (i,n) a = projCyl P (next (a.1,v)) := by
    have same : projCyl P (a.1,v) = a := Prod.ext rfl av
    have step := scheduled_opening_from_lift P bp top i n (Ticket.columns B top) scheduled
      (a.1,v) rows fit ha v₀ v₁
    rw [same] at step
    have hx : a.1 ∈ sourceColumn B i n := by
      change a.1 ∈ Ico x (edge B i n:ℝ)
      have up : x+side=(edge B i n:ℝ) := by dsimp [x,side,physicalColumnLeft,physicalColumnWidth]; push_cast; ring
      exact ⟨ha.1.le,up ▸ ha.2⟩
    rw [Ticket.own_opening bp (actualRotations P bp) (actual_source_confined P bp) _ scheduled [] hx] at step
    exact step
  have a₁ := endpt p y yp hp sy.1 sy.2
  have a₂ := endpt q z zq hq sz.1 sz.2
  refine ⟨(next (p.1,y)).2,(next (q.1,z)).2,?_,?_,?_⟩
  · exact (congrArg Prod.snd a₁).symm
  · exact (congrArg Prod.snd a₂).symm
  have normalized (a : ℝ × AddCircle P) (v : ℝ) (ha : a.1 ∈ Ioo x (x+side)) :
      (chart x side (a.1,v)).1 ∈ Icc 0 1 := by
    change 0 ≤ (a.1-x)/side ∧ (a.1-x)/side ≤ 1
    exact ⟨div_nonneg (by linarith [ha.1]) hs.le,(div_le_iff₀ hs).mpr (by linarith [ha.2])⟩
  have g := promote_separation (off := (x-x)/((B:ℝ)*side)) b (normalized p y hp) (normalized q z hq) gap clear
  rw [← chart_physical_event bs hs x x (p.1,y), ← chart_physical_event bs hs x x (q.1,z)] at g
  exact g

theorem gap_terminal_opposite (w : ℝ) (p q : ℝ × AddCircle P) (hg : Gap P P w p q)
    (hc : phaseOf P P p ∉ Collar w) :
    ¬ ((0 < phaseOf P P p ∧ phaseOf P P p < 1/2) ↔
       (0 < phaseOf P P q ∧ phaseOf P P q < 1/2)) := by
  rcases hg with ⟨y,z,hy,hz,hg⟩
  have eq : P = (1:ℝ)*P := (one_mul P).symm
  have h₁ := phaseOf_lift P (Fact.out : 0<P) 1 (by simpa using eq) hy
  have h₂ := phaseOf_lift P (Fact.out : 0<P) 1 (by simpa using eq) hz
  rw [h₁] at hc
  rw [h₁,h₂]
  exact opposite_colors (opposite_outside_collar hg hc)

end Bressan.Pairs
