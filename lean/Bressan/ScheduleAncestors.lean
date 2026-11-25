import Bressan.ScheduleLineage

noncomputable section
open scoped Classical
namespace Bressan.Schedule.Ticket
open Bressan.StripExchange

variable {B : ℤ} (bp : 0 < B) {Y : Type} [AddCommGroup Y] (rot : Rotations B Y)
  (hcrot : ∀ i n, Confined (Prod.fst ⁻¹' sourceColumn B i n) (rot.turn i n))
  (d : Y)

def owner? (B : ℤ) (anchor : ℝ) : Ticket → Option (ℕ × ℤ)
  | .opening i n => if anchor ∈ sourceColumn B i n then some (i,n) else none
  | _ => none

/-- The action on a point in its own rotating column. The negative
parking correction falls outside that column. -/
def ownedStep (c : ℕ × ℤ) (p : ℝ × Y) : ℝ × Y :=
  let q := rot.turn c.1 c.2 p
  (q.1,q.2 + if q.1 ∈ (strips B bp c.1 c.2).L then (radius B c.1).toNat • d else 0)

include hcrot in
theorem ownedStep_source {i : ℕ} {n : ℤ} {p : ℝ × Y} (hp : p.1 ∈ sourceColumn B i n) :
    (ownedStep bp rot d (i,n) p).1 ∈ sourceColumn B i n := (hcrot i n).1 hp

theorem execute_shear (top : ℕ) (A : Finset (ℕ × ℤ)) (t : ℤ) (w : List Ticket)
    (p : ℝ × Y) :
    execute bp rot d top A (.shear t :: w) p =
      execute bp rot d top A w (Strips.vertical (Strips.pulse t (back B top) d) p) := rfl

include hcrot in
theorem own_opening {top i : ℕ} {n : ℤ} (hc : (i,n) ∈ columns B top)
    (w : List Ticket) {p : ℝ × Y} (hp : p.1 ∈ sourceColumn B i n) :
    execute bp rot d top (columns B top) (.opening i n :: w) p =
      execute bp rot d top (columns B top) w (ownedStep bp rot d (i,n) p) := by
  rw [execute_open,if_pos hc]
  have hr : (rot.turn i n p).1 ∈ sourceColumn B i n := (hcrot i n).1 hp
  have hpark := source_outside_park bp hr
  congr 1
  simp only [ownedStep,Strips.vertical,Strips.adjustment,if_neg hpark]

include hcrot in
theorem missed_opening {top i j : ℕ} {n m : ℤ}
    (ha : opening i n ∈ population B top) (hb : opening j m ∈ population B top)
    (later : (opening i n).key B top < (opening j m).key B top)
    {anchor : ℝ} (home : anchor ∈ sourceColumn B i n) (miss : anchor ∉ sourceColumn B j m)
    (w : List Ticket) {p : ℝ × Y} (hp : p.1 ∈ sourceColumn B i n) :
    execute bp rot d top (columns B top) (.opening j m :: w) p =
      execute bp rot d top (columns B top) w p := by
  have hx : p.1 ∉ sourceColumn B j m := fun h => miss ((later_column bp later hp h).2 home)
  have hl : p.1 ∉ (strips B bp j m).L := fun h => hx (left_subset_source bp _ _ h)
  have past := past_source bp ha hb later.le hp
  have hg : 0 ≤ guard B j := by unfold guard; positivity
  have hf : opens B j m < farLeft B j m := by
    have hr := radius_pos bp j
    unfold farLeft closes
    omega
  have hh : p.1 ∉ (strips B bp j m).H := by
    intro h
    have h' : (farLeft B j m : ℝ) ≤ p.1 := h.1
    change p.1 < (opens B j m:ℝ) at past
    exact (not_lt_of_ge h') (past.trans (by exact_mod_cast hf))
  rw [execute_open,if_pos ((mem_opening ..).mp hb),(hcrot j m).2 p hx]
  simp [Strips.vertical,Strips.adjustment,hl,hh]

include hcrot in
/-- Once a particle has undergone its first rotation, every chronological
prefix of the remaining simplified schedule acts on it by its ancestral
rotations and positive kicks alone. -/
theorem execute_ancestry {top i : ℕ} {n : ℤ} {anchor : ℝ} (w : List Ticket)
    (ha : opening i n ∈ population B top)
    (pop : ∀ a ∈ w, a ∈ population B top)
    (ord : w.Pairwise (fun a b => key B top a < key B top b))
    (later : ∀ a ∈ w, (opening i n).key B top < a.key B top)
    (home : anchor ∈ sourceColumn B i n) (p : ℝ × Y) (hp : p.1 ∈ sourceColumn B i n) :
    execute bp rot d top (columns B top) w p =
      (w.filterMap (owner? B anchor)).foldl (fun q c => ownedStep bp rot d c q) p := by
  induction w generalizing i n p with
  | nil => rfl
  | cons a w ih =>
    have ha' := pop a (by simp)
    have hl := later a (by simp)
    have pw (b) (hb : b ∈ w) := pop b (List.mem_cons_of_mem _ hb)
    have lw (b) (hb : b ∈ w) := later b (List.mem_cons_of_mem _ hb)
    have hwo := (List.pairwise_cons.mp ord).2
    have hnext := (List.pairwise_cons.mp ord).1
    cases a with
    | shear t =>
      have past : p.1 < (t:ℝ) := past_source bp ha ha' hl.le hp
      rw [execute_shear]
      simp only [Strips.vertical,Strips.pulse,not_lt_of_ge past.le,false_and,if_false,add_zero,
        Prod.mk.eta,List.filterMap_cons,owner?]
      exact ih ha pw hwo lw home p hp
    | restore j m =>
      rw [execute_restore,if_pos ((mem_restore ..).mp ha')]
      exact ih ha pw hwo lw home p hp
    | opening j m =>
      by_cases hm : anchor ∈ sourceColumn B j m
      · have sub := (later_column bp hl home hm).2
        rw [own_opening bp rot hcrot d ((mem_opening ..).mp ha') _ (sub hp)]
        simp only [List.filterMap_cons,owner?,if_pos hm,List.foldl_cons]
        exact ih ha' pw hwo hnext hm _ (ownedStep_source bp rot hcrot d (sub hp))
      · rw [missed_opening bp rot hcrot d ha ha' hl home hm _ hp]
        simp only [List.filterMap_cons,owner?,if_neg hm]
        exact ih ha pw hwo lw home p hp

end Bressan.Schedule.Ticket
