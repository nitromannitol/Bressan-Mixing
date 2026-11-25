import Bressan.PairsWord
import Bressan.PairsIdentification

/-! Invertibility of the actual ideal guarded word and identification of
the color obtained by physically reversing its order. -/
noncomputable section
namespace Bressan.Pairs
open Set MeasureTheory Bressan.Schedule

private def affineBack (x y s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (x+p.2-y,y+x+s-p.1)

private theorem affineBack_mem {x y s : ℝ} {p : ℝ × ℝ} (h : p ∈ squareRegion x y s) :
    affineBack x y s p ∈ squareRegion x y s := by
  obtain ⟨⟨l,r⟩,b,t⟩ := h
  change (_ < x+p.2-y ∧ x+p.2-y < _) ∧ _ < y+x+s-p.1 ∧ y+x+s-p.1 < _
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem squareTurn_bijective (x y s : ℝ) : Function.Bijective (squareTurn x y s) := by
  classical
  let S := squareRegion x y s
  let g := S.piecewise (affineBack x y s) id
  have left : Function.LeftInverse g (squareTurn x y s) := by
    intro p
    by_cases h : p ∈ S
    · have h' := affineQuarter_mem h
      change S.piecewise (affineBack x y s) id (S.piecewise (affineQuarter x y s) id p) = p
      rw [Set.piecewise_eq_of_mem _ _ _ h, Set.piecewise_eq_of_mem _ _ _ h']
      apply Prod.ext <;> dsimp [affineBack,affineQuarter] <;> ring
    · simp [g,S,squareTurn,show p ∉ squareRegion x y s from h]
  have right : Function.RightInverse g (squareTurn x y s) := by
    intro p
    by_cases h : p ∈ S
    · have h' := affineBack_mem h
      change S.piecewise (affineQuarter x y s) id (S.piecewise (affineBack x y s) id p) = p
      rw [Set.piecewise_eq_of_mem _ _ _ h, Set.piecewise_eq_of_mem _ _ _ h']
      apply Prod.ext <;> dsimp [affineBack,affineQuarter] <;> ring
    · simp [g,S,squareTurn,show p ∉ squareRegion x y s from h]
  exact ⟨left.injective,right.surjective⟩

theorem columnTurns_bijective (x s : ℝ) (n : ℕ) : Function.Bijective (columnTurns x s n) := by
  induction n with
  | zero => exact Function.bijective_id
  | succ n ih => exact (squareTurn_bijective _ _ _).comp ih

variable (P : ℝ) [hP : Fact (0<P)]

theorem proj_lift_cyl (a : ℝ × AddCircle P) : projCyl P (liftCyl P a) = a := by
  rcases a with ⟨x,y⟩; simp [projCyl,liftCyl]

theorem lift_proj_cyl_of_in_range {a : ℝ × ℝ} (ha : a.2 ∈ Ioc 0 P) :
    liftCyl P (projCyl P a) = a := by
  apply Prod.ext
  · rfl
  exact AddCircle.equivIoc_coe_of_mem (p := P) (a := 0) (by simpa only [zero_add] using ha)

theorem cyl_lift_in_range (a : ℝ × AddCircle P) : (liftCyl P a).2 ∈ Ioc 0 P := by
  have h := (AddCircle.equivIoc P 0 a.2).property
  exact ⟨h.1,h.2.trans_eq (zero_add P)⟩

theorem cylTurn_bijective (x : ℝ) {s : ℝ} (hs : 0 < s) (n : ℕ) (fit : (n:ℝ)*s ≤ P) :
    Function.Bijective (cylTurn P x s n) := by
  let f := columnTurns x s n
  have dom (p) : (f p).2 ∈ Ioc 0 P ↔ p.2 ∈ Ioc 0 P := columnTurns_vertical_box hs.le x n fit p
  constructor
  · intro a b eq
    have ha := (dom _).mpr (cyl_lift_in_range P a)
    have hb := (dom _).mpr (cyl_lift_in_range P b)
    change projCyl P (f (liftCyl P a)) = projCyl P (f (liftCyl P b)) at eq
    have eq' := congrArg (liftCyl P) eq
    rw [lift_proj_cyl_of_in_range P ha,lift_proj_cyl_of_in_range P hb] at eq'
    have done := congrArg (projCyl P) ((columnTurns_bijective x s n).1 eq')
    simpa only [proj_lift_cyl] using done
  · intro a
    obtain ⟨q,hq⟩ := (columnTurns_bijective x s n).2 (liftCyl P a)
    have hq' : f q = liftCyl P a := hq
    have hi : q.2 ∈ Ioc 0 P := (dom q).mp (hq' ▸ cyl_lift_in_range P a)
    refine ⟨projCyl P q,?_⟩
    change projCyl P (f (liftCyl P (projCyl P q))) = a
    rw [lift_proj_cyl_of_in_range P hi,hq',proj_lift_cyl]

theorem actualRotation_bijective {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) :
    Function.Bijective ((actualRotations P bp).turn i n) := by
  have hs : 0 < physicalColumnWidth B i := by
    unfold physicalColumnWidth; exact_mod_cast mul_pos (by norm_num : (0:ℤ)<4) (radius_pos bp i)
  exact cylTurn_bijective P _ hs _ (rowCount_fit P hs)

omit hP in
theorem vertical_bijective (v : ℝ → AddCircle P) : Function.Bijective (Strips.vertical v) := by
  let back := Strips.vertical (fun x => -v x)
  have l : Function.LeftInverse back (Strips.vertical v) := by
    rintro ⟨x,y⟩; simp [back,Strips.vertical]
  have r : Function.RightInverse back (Strips.vertical v) := by
    rintro ⟨x,y⟩; simp [back,Strips.vertical]
  exact ⟨l.injective,r.surjective⟩

theorem ticket_bijective {B : ℤ} (bp : 0 < B) (d : AddCircle P) (top : ℕ)
    (A : Finset (ℕ × ℤ)) (t : Ticket) :
    Function.Bijective (Ticket.execute bp (actualRotations P bp) d top A [t]) := by
  cases t with
  | shear t => exact vertical_bijective P _
  | opening i n =>
    by_cases h : (i,n) ∈ A
    · have eq : Ticket.execute bp (actualRotations P bp) d top A [Ticket.opening i n] =
          Strips.vertical ((strips B bp i n).adjustment ((radius B i).toNat • d)) ∘
            (actualRotations P bp).turn i n := by
        funext p
        rw [Ticket.execute_open,if_pos h]; rfl
      rw [eq]
      exact (vertical_bijective P _).comp (actualRotation_bijective P bp i n)
    · have eq : Ticket.execute bp (actualRotations P bp) d top A [Ticket.opening i n] =
          (strips B bp i n).exchange ∘ (actualRotations P bp).turn i n := by
        funext p
        rw [Ticket.execute_open,if_neg h]; rfl
      rw [eq]
      exact (Function.Involutive.bijective (strips B bp i n).exchange_involution).comp (actualRotation_bijective P bp i n)
  | restore i n =>
    by_cases h : (i,n) ∈ A
    · have eq : Ticket.execute bp (actualRotations P bp) d top A [Ticket.restore i n] = id := by
        funext p; rw [Ticket.execute_restore,if_pos h]; rfl
      rw [eq]; exact Function.bijective_id
    · have eq : Ticket.execute bp (actualRotations P bp) d top A [Ticket.restore i n] = (strips B bp i n).exchange := by
        funext p; rw [Ticket.execute_restore,if_neg h]; rfl
      rw [eq]; exact Function.Involutive.bijective (strips B bp i n).exchange_involution

/-- Reversing the list uses each one-ticket inverse, starting at the end. -/
def reverseWord {B : ℤ} (bp : 0 < B) (d : AddCircle P) (top : ℕ)
    (A : Finset (ℕ × ℤ)) : List Ticket → (ℝ × AddCircle P) → (ℝ × AddCircle P)
  | [] => id
  | t::w => (Equiv.ofBijective _ (ticket_bijective P bp d top A t)).symm ∘ reverseWord bp d top A w

theorem inverse_word {B : ℤ} (bp : 0 < B) (d : AddCircle P) (top : ℕ)
    (A : Finset (ℕ × ℤ)) (w : List Ticket) :
    Function.LeftInverse (reverseWord P bp d top A w) (Ticket.execute bp (actualRotations P bp) d top A w) ∧
    Function.RightInverse (reverseWord P bp d top A w) (Ticket.execute bp (actualRotations P bp) d top A w) := by
  induction w with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons t w ih =>
    let F := Equiv.ofBijective _ (ticket_bijective P bp d top A t)
    have split (a) := Ticket.execute_append bp (actualRotations P bp) d top A [t] w a
    constructor
    · intro a
      change F.symm (reverseWord P bp d top A w (Ticket.execute bp (actualRotations P bp) d top A ([t]++w) a)) = a
      rw [split,ih.1]
      exact F.symm_apply_apply a
    · intro a
      change Ticket.execute bp (actualRotations P bp) d top A ([t]++w) (F.symm (reverseWord P bp d top A w a)) = a
      rw [split]
      change Ticket.execute bp (actualRotations P bp) d top A w (F (F.symm _)) = a
      rw [F.apply_symm_apply,ih.2]

end Bressan.Pairs
