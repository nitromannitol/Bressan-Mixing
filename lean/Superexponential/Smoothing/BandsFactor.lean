import Superexponential.Smoothing.BandsSweep

/-! Adapted from `lean/Bressan/BandsFactor.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open scoped Classical
namespace Superexponential.Smoothing.Bands
open Superexponential.Smoothing.Schedule (Confined Strips)
open Superexponential.Smoothing.Schedule.Ticket (shear opening restore)

def fold {α X : Type} (f : α → X → X) (w : List α) (p : X) := w.foldl (fun q a => f a q) p
@[simp] theorem fold_cons {α X : Type} (f : α → X → X) (a : α) (w : List α) (p : X) :
    fold f (a::w) p = fold f w (f a p) := rfl
@[simp] theorem fold_nil {α X : Type} (f : α → X → X) (p : X) : fold f [] p = p := rfl
@[simp] theorem fold_append {α X : Type} (f : α → X → X) (a b : List α) (p : X) :
    fold f (a++b) p = fold f b (fold f a p) := by simp [fold]
theorem commute_fold {α X : Type} (f : α → X → X) (g : X → X) (w : List α)
    (h : ∀ a ∈ w, Function.Commute g (f a)) : Function.Commute g (fold f w) := by
  induction w with
  | nil => exact fun _ => rfl
  | cons a w ih =>
    intro p
    simp only [fold_cons]
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),h a (by simp)]

def mainMap (B : ℤ) : Ticket → Pt → Pt | .opening i n => F B i n | _ => id
def drift (B : ℤ) (top : ℕ) : Ticket → Pt → Pt
  | .shear t => pulse B top t
  | .opening i n => if park B top i n then shift (H B i n) (-kick B i) else id
  | .restore .. => id

theorem both_split {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) (p : Pt) :
    both B bp i n p = shift (H B i n) (-kick B i) (shift (L B i n) (kick B i) p) := by
  by_cases h : p.1 ∈ L B i n
  · have hl : p.1 ∈ (strips B bp i n).L := by simpa using h
    have hh : p.1 ∉ H B i n := by simpa using (strips B bp i n).exclusive hl
    simp [both,Strips.vertical,Strips.adjustment,shift,h,hh]
  · by_cases hh : p.1 ∈ H B i n <;> simp [both,Strips.vertical,Strips.adjustment,shift,h,hh]

theorem render_factored {B : ℤ} (bp : 0 < B) {top : ℕ} {a : Ticket}
    (ha : a ∈ population B top) (p : Pt) :
    exec B bp top (parked B top) [a] p = drift B top a (mainMap B a p) := by
  cases a with
  | shear t => rfl
  | restore i n => simp [exec,render,(mem_restore ..).mp ha,Superexponential.Smoothing.StripExchange.run,drift,mainMap]
  | opening i n =>
    by_cases h : park B top i n
    · have hm := (mem_park ..).mpr ⟨(mem_open ..).mp ha,h⟩
      simpa only [exec,render,h,if_true,hm,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        Superexponential.Smoothing.StripExchange.run,List.foldl_cons,List.foldl_nil,Superexponential.Smoothing.StripExchange.Event.map,
        drift,mainMap,F] using both_split bp i n (quarter B i n p)
    · simp [exec,render,h,Superexponential.Smoothing.StripExchange.run,Superexponential.Smoothing.StripExchange.Event.map,drift,mainMap]

theorem drift_future (B : ℤ) (top : ℕ) (bp : 0 < B) (a : Ticket) :
    Confined (Prod.fst ⁻¹' Set.Ioi (time B a:ℝ)) (drift B top a) := by
  constructor
  · intro p hx
    cases a with
    | shear t => exact hx
    | restore i n => exact hx
    | opening i n => by_cases h : park B top i n <;> simpa [drift,h,shift] using hx
  · intro p hx
    have hp : p.1 ≤ (time B a:ℝ) := le_of_not_gt hx
    cases a with
    | shear t =>
      change p.1 ≤ (t:ℝ) at hp
      simp [drift,pulse,Strips.vertical,Strips.pulse,not_lt_of_ge hp]
    | restore i n => rfl
    | opening i n =>
      have lo : u B i n < edge B i n+width B i := by unfold u width; have:=rpos bp i; omega
      have hh : p.1 ∉ H B i n := by
        intro h
        have h' : ((edge B i n+width B i:ℤ):ℝ) ≤ p.1 := h.1
        have h'' : (u B i n:ℝ) < ((edge B i n+width B i:ℤ):ℝ) := by exact_mod_cast lo
        change p.1 ≤ (u B i n:ℝ) at hp
        linarith
      by_cases h : park B top i n <;> simp [drift,h,shift,hh]

theorem commute_main_drift {B : ℤ} (bp : 0 < B) (top : ℕ) (a b : Ticket)
    (ordered : time B a ≤ time B b) : Function.Commute (mainMap B a) (drift B top b) := by
  cases a with
  | shear t => exact fun _ => rfl
  | restore i n => exact fun _ => rfl
  | opening i n =>
    apply Superexponential.Smoothing.Schedule.commute_disjoint (F_confined bp i n) (drift_future B top bp b)
    apply Set.disjoint_left.mpr
    intro p hp hb
    have hx : p.1 < (edge B i n:ℝ) := hp.2
    have hy : (time B b:ℝ) < p.1 := hb
    have hh : edge B i n ≤ time B b := by
      change u B i n ≤ time B b at ordered
      unfold u at ordered; have:=rpos bp i; omega
    exact (not_lt_of_ge (by exact_mod_cast hh : (edge B i n:ℝ) ≤ (time B b:ℝ))) (hy.trans hx)

theorem factorDrifts {B : ℤ} (bp : 0 < B) {top : ℕ} (w : List Ticket)
    (pop : ∀ a ∈ w, a ∈ population B top)
    (sorted : w.Pairwise (fun a b => time B a ≤ time B b)) (p : Pt) :
    exec B bp top (parked B top) w p = fold (mainMap B) w (fold (drift B top) w p) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    have head := pop a (by simp)
    have ⟨hd,tl⟩ := List.pairwise_cons.mp sorted
    have comm := commute_fold (drift B top) (mainMap B a) w (fun b hb => commute_main_drift bp top a b (hd b hb))
    change exec B bp top (parked B top) ([a]++w) p = _
    rw [exec_append,render_factored bp head,ih (fun b hb => pop b (List.mem_cons_of_mem _ hb)) tl]
    simp only [fold_cons]
    rw [← commute_main_drift bp top a a le_rfl p,← comm]

theorem drift_form {B : ℤ} (mult : 4 ∣ B) (top : ℕ) (a : Ticket) (x : ℝ) :
    ∃ m : ℤ, ∀ y : ℝ, drift B top a (x,y) = (x,y+(8*m:ℤ)) := by
  obtain ⟨q,hq⟩ := mult
  cases a with
  | shear t =>
    by_cases h : (t:ℝ) < x ∧ x < (P B top:ℝ)
    · exact ⟨q,fun y => by simp [drift,pulse,Strips.vertical,Strips.pulse,h]; rw [hq]; push_cast; ring⟩
    · exact ⟨0,fun y => by simp [drift,pulse,Strips.vertical,Strips.pulse,h]⟩
  | restore i n => exact ⟨0,fun y => by simp [drift]⟩
  | opening i n =>
    by_cases hp : park B top i n
    · by_cases h : x ∈ H B i n
      · refine ⟨-2*q*r B i,fun y => ?_⟩
        have he : -kick B i = 8*(-2*q*r B i) := by unfold kick fine; rw [hq]; ring
        simp only [drift,if_pos hp,shift,if_pos h]
        rw [he]
      · exact ⟨0,fun y => by simp [drift,hp,shift,h]⟩
    · exact ⟨0,fun y => by simp [drift,hp]⟩

theorem all_drift_form {B : ℤ} (mult : 4 ∣ B) (top : ℕ) (w : List Ticket) (x : ℝ) :
    ∃ m : ℤ, ∀ y : ℝ, fold (drift B top) w (x,y) = (x,y+(8*m:ℤ)) := by
  induction w with
  | nil => exact ⟨0,fun y => by simp⟩
  | cons a w ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := drift_form mult top a x
    exact ⟨n+m,fun y => by rw [fold_cons,hn,hm]; push_cast; congr 1; ring⟩

end Superexponential.Smoothing.Bands
