import Bressan.ScheduleAncestors

noncomputable section
open scoped Classical
namespace Bressan.Schedule
open Bressan.StripExchange

theorem even_cut {a k : ℤ} (he : Even a) {x : ℝ} (lo : (2*k:ℤ) < x)
    (hi : x < (2*k+1:ℤ)) :
    ((a:ℝ) ≤ x ↔ (a:ℝ) ≤ x+1) := by
  obtain ⟨l,rfl⟩ := he
  push_cast at *
  by_cases hl : l ≤ k
  · have h : (l:ℝ) ≤ k := by exact_mod_cast hl
    constructor <;> intro <;> linarith
  · have h : (k:ℝ)+1 ≤ l := by exact_mod_cast (show k+1 ≤ l by omega)
    constructor <;> intro <;> linarith

theorem even_interval {a b k : ℤ} (ha : Even a) (hb : Even b) {x : ℝ}
    (lo : (2*k:ℤ) < x) (hi : x < (2*k+1:ℤ)) :
    (x ∈ Set.Ico (a:ℝ) (b:ℝ) ↔ x+1 ∈ Set.Ico (a:ℝ) (b:ℝ)) := by
  rw [Set.mem_Ico,Set.mem_Ico,even_cut ha lo hi]
  have h := (even_cut hb lo hi).not
  simpa only [not_le] using and_congr_right' h

theorem far_even (B : ℤ) (i : ℕ) (n : ℤ) : Even (farLeft B i n) := by
  obtain ⟨q,hq⟩ := Ticket.closes_even B i n
  exact ⟨q+4*B^i,by unfold farLeft guard; rw [hq]; ring⟩

theorem strips_even_domino {B : ℤ} (bp : 0 < B) (i : ℕ) (n k : ℤ) {x : ℝ}
    (lo : (2*k:ℤ) < x) (hi : x < (2*k+1:ℤ)) :
    (x ∈ (strips B bp i n).L ↔ x+1 ∈ (strips B bp i n).L) ∧
    (x ∈ (strips B bp i n).H ↔ x+1 ∈ (strips B bp i n).H) := by
  have hl : Even (edge B i n-2*radius B i) := ⟨2*radius B i*n-radius B i,by unfold edge; ring⟩
  have hr : Even (edge B i n) := ⟨2*radius B i*n,by unfold edge; ring⟩
  have hf := far_even B i n
  have hfr : Even (farLeft B i n + 2*radius B i) := by
    obtain ⟨q,hq⟩ := hf
    exact ⟨q+radius B i, by rw [hq]; ring⟩
  constructor
  · have h := even_interval hl hr lo hi
    simpa [Strips.L,strips] using h
  · have h := even_interval hf hfr lo hi
    simpa [Strips.H,strips] using h

namespace Ticket

variable {B : ℤ} (bp : 0 < B) {Y : Type} [AddCommGroup Y] (rot : Rotations B Y)
  (hcrot : ∀ i n, Confined (Prod.fst ⁻¹' sourceColumn B i n) (rot.turn i n))
  (d : Y)

def preShift (top : ℕ) (x : ℝ) : Ticket → Y
  | .shear t => Strips.pulse t (back B top) d x
  | .opening i n => (strips B bp i n).adjustment ((radius B i).toNat • d) x
  | .restore .. => 0

theorem shift_gap (top : ℕ) (k : ℤ) {x : ℝ} (lo : (2*k:ℤ) < x)
    (hi : x < (2*k+1:ℤ)) (backRight : x+1 < (back B top:ℝ)) (a : Ticket) :
    preShift bp d top (x+1) a = preShift bp d top x a +
      if a = shear (2*k+1) then d else 0 := by
  cases a with
  | restore i n => simp [preShift]
  | opening i n =>
    have ⟨l,h⟩ := strips_even_domino bp i n k lo hi
    simp [preShift,Strips.adjustment,← l,← h]
  | shear t =>
    have hx : x < (back B top:ℝ) := by linarith
    simp only [preShift,Strips.pulse,backRight,hx,and_true,Ticket.shear.injEq]
    rcases lt_trichotomy t (2*k+1) with h|rfl|h
    · have h' : (t:ℝ) ≤ (2*k:ℤ) := by exact_mod_cast (show t ≤ 2*k by omega)
      simp [h.ne,show (t:ℝ) < x by linarith,show (t:ℝ) < x+1 by linarith]
    · have h' : ((2*k+1:ℤ):ℝ) < x+1 := by push_cast at *; linarith
      rw [if_pos h',if_neg (not_lt_of_ge hi.le),if_pos rfl,zero_add]
    · have h' : ((2*k+2:ℤ):ℝ) ≤ t := by exact_mod_cast (show 2*k+2 ≤ t by omega)
      have le : x+1 ≤ (t:ℝ) := by push_cast at *; linarith
      simp [h.ne',not_lt_of_ge le,not_lt_of_ge (show x ≤ (t:ℝ) by linarith)]

theorem word_shift_gap (top : ℕ) (k : ℤ) {x : ℝ} (lo : (2*k:ℤ) < x)
    (hi : x < (2*k+1:ℤ)) (backRight : x+1 < (back B top:ℝ)) (w : List Ticket) :
    (w.map (preShift bp d top (x+1))).sum = (w.map (preShift bp d top x)).sum +
      w.count (.shear (2*k+1)) • d := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,shift_gap bp d top k lo hi backRight]
    by_cases h : a = shear (2*k+1)
    · subst a
      simp [add_nsmul]
      abel
    · simp [h,List.count_cons_of_ne h]
      abel

include hcrot in
theorem execute_leaf_prefix {top : ℕ} {n : ℤ} (x : ℝ) (y : Y)
    (hx : x ∈ sourceColumn B 0 n) (w : List Ticket)
    (pop : ∀ a ∈ w, a ∈ population B top)
    (before : ∀ a ∈ w, a.key B top < (opening 0 n).key B top) :
    execute bp rot d top (columns B top) w (x,y) = (x,y + (w.map (preShift bp d top x)).sum) := by
  induction w generalizing y with
  | nil => simp [execute,run]
  | cons a w ih =>
    have ha := pop a (by simp)
    have hl := before a (by simp)
    have pw (b) (hb : b ∈ w) := pop b (List.mem_cons_of_mem _ hb)
    have bw (b) (hb : b ∈ w) := before b (List.mem_cons_of_mem _ hb)
    cases a with
    | shear t =>
      rw [execute_shear]
      change execute _ _ _ _ _ w (x,y+_) = _
      rw [ih _ pw bw]
      simp [preShift,add_assoc]
    | restore j m =>
      rw [execute_restore,if_pos ((mem_restore ..).mp ha),ih _ pw bw]
      simp [preShift]
    | opening j m =>
      have miss : x ∉ sourceColumn B j m := fun h => Nat.not_lt_zero j
        (later_column bp hl h hx).1
      rw [execute_open,if_pos ((mem_opening ..).mp ha),(hcrot j m).2 (x,y) miss]
      change execute _ _ _ _ _ w (x,y+_) = _
      rw [ih _ pw bw]
      simp [preShift,add_assoc]

end Ticket
end Bressan.Schedule
