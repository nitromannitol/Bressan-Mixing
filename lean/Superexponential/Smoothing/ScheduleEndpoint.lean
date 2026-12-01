import Superexponential.Smoothing.ScheduleSections

/-! Adapted from `lean/Bressan/ScheduleEndpoint.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open scoped Classical
namespace Superexponential.Smoothing.Schedule
open Superexponential.Smoothing.StripExchange

theorem Confined.mono {X : Type*} {A B : Set X} {f : X → X} (hf : Confined A f)
    (h : A ⊆ B) : Confined B f := by
  constructor
  · intro x hx
    by_cases ha : x ∈ A
    · exact h (hf.1 ha)
    · simpa [hf.2 x ha] using hx
  · exact fun x hx => hf.2 x (fun h' => hx (h h'))

/-- The schedule manipulates the strips in the same way for every family of
column maps satisfying this support property. In particular it is enough
that each quarter-turn permutes its source column and fixes its exterior. -/
structure Rotations (B : ℤ) (Y : Type) where
  turn : ℕ → ℤ → ℝ × Y → ℝ × Y
  confined : ∀ i n, Confined (Prod.fst ⁻¹' footprint B i n) (turn i n)

def sourceColumn (B : ℤ) (i : ℕ) (n : ℤ) : Set ℝ :=
  Set.Ico ((edge B i n - 4*radius B i : ℤ) : ℝ) (edge B i n : ℝ)

theorem source_subset_footprint {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) :
    sourceColumn B i n ⊆ footprint B i n := by
  have hr := radius_pos bp i
  have hd := delay_nonneg bp i
  have hg : 0 ≤ guard B i := by unfold guard; positivity
  have he : edge B i n ≤ farLeft B i n + 2*radius B i := by unfold farLeft closes opens; omega
  exact Set.Ico_subset_Ico_right (by exact_mod_cast he)

def Rotations.ofColumn {B : ℤ} (bp : 0 < B) {Y : Type}
    (f : ℕ → ℤ → ℝ × Y → ℝ × Y)
    (hf : ∀ i n, Confined (Prod.fst ⁻¹' sourceColumn B i n) (f i n)) : Rotations B Y :=
  ⟨f,fun i n => (hf i n).mono (Set.preimage_mono (source_subset_footprint bp i n))⟩

namespace Ticket
variable {B : ℤ} (bp : 0 < B) {Y : Type} [AddCommGroup Y] (rot : Rotations B Y) (d : Y)

def render (simplified : Finset (ℕ × ℤ)) (a : Ticket) : List (Stroke B Y) :=
  match a with
  | .shear t => [.shear t]
  | .opening i n =>
    let s := strips B bp i n
    let inside := Set.preimage_mono (f := Prod.fst (β := Y)) (active_sub_footprint bp i n)
    let turn := Stroke.localMap i n (opens B i n) (rot.turn i n) (rot.confined i n)
    let exchange := Stroke.localMap i n (opens B i n) s.exchange (s.exchange_confined.mono inside)
    let adjust := Stroke.localMap i n (opens B i n)
      (Strips.vertical (s.adjustment ((radius B i).toNat • d)))
      ((s.adjustment_confined _).mono inside)
    [turn, if (i,n) ∈ simplified then adjust else exchange]
  | .restore i n =>
    let s := strips B bp i n
    let inside := Set.preimage_mono (f := Prod.fst (β := Y)) (active_sub_footprint bp i n)
    if (i,n) ∈ simplified then [] else
      [.localMap i n (closes B i n) s.exchange (s.exchange_confined.mono inside)]

omit [AddCommGroup Y] in
theorem pulseTimes_append (xs ys : List (Stroke B Y)) :
    Stroke.pulseTimes (xs ++ ys) = Stroke.pulseTimes xs ++ Stroke.pulseTimes ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [Stroke.pulseTimes,ih]

theorem render_pulseTimes (A : Finset (ℕ × ℤ)) (w : List Ticket) :
    Stroke.pulseTimes (w.flatMap (render bp rot d A)) = w.filterMap pulseProjection := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.flatMap_cons,pulseTimes_append,ih]
    cases a with
    | shear t => rfl
    | opening i n => by_cases h : (i,n) ∈ A <;> simp [render,h,Stroke.pulseTimes,pulseProjection]
    | restore i n => by_cases h : (i,n) ∈ A <;> simp [render,h,Stroke.pulseTimes,pulseProjection]

theorem render_elsewhere {j : ℕ} {m : ℤ} (A : Finset (ℕ × ℤ)) (a : Ticket)
    (ho : a ≠ opening j m) (hr : a ≠ restore j m) :
    render bp rot d (insert (j,m) A) a = render bp rot d A a := by
  cases a with
  | shear t => rfl
  | opening i n =>
    have h : (i,n) ≠ (j,m) := by rintro ⟨⟩; exact ho rfl
    simp [render,h]
  | restore i n =>
    have h : (i,n) ≠ (j,m) := by rintro ⟨⟩; exact hr rfl
    simp [render,h]

theorem renders_middle {top j : ℕ} {m : ℤ} (ev : 2 ∣ B)
    (hc : (j,m) ∈ columns B top)
    (s : Section Ticket (key B top) (diary B top) (.opening j m) (.restore j m))
    (A : Finset (ℕ × ℤ)) :
    ∀ z ∈ s.mid.flatMap (render bp rot d A), z.inWait j m := by
  intro z hz
  obtain ⟨a,ha,hz⟩ := List.mem_flatMap.mp hz
  have hpop : a ∈ population B top := (mem_diary ..).mp (by rw [s.split]; simp [ha])
  obtain ⟨lo,hi⟩ := s.mid_bounds a ha
  obtain ⟨ho,hr⟩ := s.outside a (by simp [ha])
  cases a with
  | shear t =>
    simp only [render,List.mem_singleton] at hz
    subst z
    exact between_shear bp hc hpop lo hi
  | opening i n =>
    obtain ⟨hlt,hl,hh⟩ := between_spatial bp ev (Or.inl rfl) hc hpop ho hr lo hi
    by_cases h : (i,n) ∈ A <;> simp [render,h] at hz <;>
      rcases hz with rfl|rfl <;> exact ⟨hlt,hl,hh,Or.inl rfl⟩
  | restore i n =>
    obtain ⟨hlt,hl,hh⟩ := between_spatial bp ev (Or.inr rfl) hc hpop ho hr lo hi
    by_cases h : (i,n) ∈ A
    · simp [render,h] at hz
    · simp only [render,h,if_false,List.mem_singleton] at hz
      subst z
      exact ⟨hlt,hl,hh,Or.inr rfl⟩

def execute (top : ℕ) (A : Finset (ℕ × ℤ)) (w : List Ticket) (p : ℝ × Y) : ℝ × Y :=
  run ((w.flatMap (render bp rot d A)).map (Stroke.event top d)) p

theorem execute_append (top : ℕ) (A : Finset (ℕ × ℤ)) (w w' : List Ticket) (p : ℝ × Y) :
    execute bp rot d top A (w ++ w') p =
      execute bp rot d top A w' (execute bp rot d top A w p) := by
  simp [execute,List.map_append,run]

theorem execute_insert {j : ℕ} {m : ℤ} (top : ℕ) (A : Finset (ℕ × ℤ)) (w : List Ticket)
    (hx : ∀ a ∈ w, a ≠ opening j m ∧ a ≠ restore j m) (p : ℝ × Y) :
    execute bp rot d top (insert (j,m) A) w p = execute bp rot d top A w p := by
  have h : w.flatMap (render bp rot d (insert (j,m) A)) = w.flatMap (render bp rot d A) :=
    List.flatMap_congr (fun a ha => render_elsewhere bp rot d A a (hx a ha).1 (hx a ha).2)
  simp only [execute,h]

theorem execute_open (top : ℕ) (A : Finset (ℕ × ℤ)) (j : ℕ) (m : ℤ) (w : List Ticket)
    (p : ℝ × Y) :
    execute bp rot d top A (.opening j m :: w) p =
      execute bp rot d top A w (if (j,m) ∈ A then
        Strips.vertical ((strips B bp j m).adjustment ((radius B j).toNat • d)) (rot.turn j m p)
        else (strips B bp j m).exchange (rot.turn j m p)) := by
  by_cases h : (j,m) ∈ A <;> simp [execute,render,h,run,Stroke.event,Event.map]

theorem execute_restore (top : ℕ) (A : Finset (ℕ × ℤ)) (j : ℕ) (m : ℤ) (w : List Ticket)
    (p : ℝ × Y) :
    execute bp rot d top A (.restore j m :: w) p =
      execute bp rot d top A w (if (j,m) ∈ A then p else (strips B bp j m).exchange p) := by
  by_cases h : (j,m) ∈ A <;> simp [execute,render,h,run,Stroke.event,Event.map]

theorem eliminate_one {top j : ℕ} {m : ℤ} (hB : 64 ≤ B) (ev : 2 ∣ B)
    (hc : (j,m) ∈ columns B top) (A : Finset (ℕ × ℤ)) (fresh : (j,m) ∉ A) (p : ℝ × Y) :
    execute bp rot d top A (diary B top) p =
      execute bp rot d top (insert (j,m) A) (diary B top) p := by
  obtain ⟨s⟩ := scheduled_section bp hc
  have ⟨htop,_,active⟩ := (mem_columns bp top j m).mp hc
  let middle := s.mid.flatMap (render bp rot d A)
  have shearList := complete_middle_pulses bp hc s
  have he (x : ℝ × Y) := Stroke.eliminate_wait hB ev htop m active d middle
    (renders_middle bp rot d ev hc s A)
    (by simpa only [middle,render_pulseTimes] using shearList) x
  have hpre := execute_insert bp rot d top A s.pre (fun a ha => s.outside a (by simp [ha]))
  have hmid := execute_insert bp rot d top A s.mid (fun a ha => s.outside a (by simp [ha]))
  have hpost := execute_insert bp rot d top A s.post (fun a ha => s.outside a (by simp [ha]))
  rw [s.split]
  simp only [execute_append,execute_open,execute_restore,Finset.mem_insert_self,
    if_true,fresh,if_false,hpre,hmid,hpost]
  apply congrArg (execute bp rot d top A s.post)
  exact he _

/-- Endpoint equality for the actual finite, chronologically sorted schedule.
All columns are eliminated, each opening carries a single accumulated
correction, and every original odd pulse remains in place. -/
theorem full_endpoint {top : ℕ} (hB : 64 ≤ B) (ev : 2 ∣ B) (p : ℝ × Y) :
    execute bp rot d top ∅ (diary B top) p =
      execute bp rot d top (columns B top) (diary B top) p := by
  suffices h : ∀ A ⊆ columns B top, execute bp rot d top ∅ (diary B top) p =
      execute bp rot d top A (diary B top) p from h _ (by rfl)
  intro A
  induction A using Finset.induction_on with
  | empty => exact fun _ => rfl
  | insert c A fresh ih =>
    intro sub
    rcases c with ⟨j,m⟩
    have h := (Finset.insert_subset_iff.mp sub)
    exact (ih h.2).trans (eliminate_one bp rot d hB ev h.1 A fresh p)

end Ticket

theorem radius_refinement (B : ℤ) {i top : ℕ} (hi : i ≤ top) :
    radius B top = radius B i * B^(top-i) := by
  unfold radius
  rw [← pow_add]
  congr 1
  omega

theorem active_grid (B : ℤ) {i top : ℕ} (hi : i ≤ top) :
    stop B top = edge B i ((B-4)*B^(top-i)) := by
  unfold stop period edge
  rw [radius_refinement B hi]
  ring

theorem period_grid (B : ℤ) {i top : ℕ} (hi : i ≤ top) :
    period B top = edge B i (B*B^(top-i)) := by
  unfold period edge
  rw [radius_refinement B hi]
  ring

theorem scheduled_column_indices {B : ℤ} (bp : 0 < B) (i top : ℕ) (hi : i ≤ top) (n : ℤ) :
    (i,n) ∈ Ticket.columns B top ↔ 1 ≤ n ∧ n ≤ (B-4)*B^(top-i) := by
  rw [Ticket.mem_columns bp,active_grid B hi]
  unfold edge
  have hr := radius_pos bp i
  simp [hi,mul_le_mul_iff_right₀ (by omega : 0 < 4*radius B i)]

theorem numerical_correction {B : ℤ} (bp : 0 < B) (i : ℕ) :
    (radius B i).toNat • (2*(B:ℝ)) = 2*(B:ℝ)*(radius B i:ℝ) := by
  rw [nsmul_eq_mul]
  have hh : (0:ℤ) ≤ radius B i := (radius_pos bp i).le
  have hh' : ((radius B i).toNat : ℝ) = (radius B i : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hh)
  rw [hh']
  ring

end Superexponential.Smoothing.Schedule
