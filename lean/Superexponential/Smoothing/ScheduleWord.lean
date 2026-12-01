import Superexponential.Smoothing.Schedule
import Superexponential.Smoothing.ScheduleMaps

/-! Adapted from `lean/Bressan/ScheduleWord.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
namespace Superexponential.Smoothing.Schedule
open Superexponential.Smoothing.StripExchange
open scoped Classical

/-- Bounding interval of every rotation, opening exchange and restoring exchange. -/
def footprint (B : ℤ) (i : ℕ) (n : ℤ) : Set ℝ :=
  Set.Ico ((edge B i n - 4 * radius B i : ℤ) : ℝ)
    ((farLeft B i n + 2 * radius B i : ℤ) : ℝ)

def strips (B : ℤ) (bp : 0 < B) (i : ℕ) (n : ℤ) : Strips where
  left := ((edge B i n - 2 * radius B i : ℤ) : ℝ)
  far := (farLeft B i n : ℝ)
  width := ((2 * radius B i : ℤ) : ℝ)
  width_pos := by exact_mod_cast (show 0 < 2*radius B i by have := radius_pos bp i; omega)
  apart := by
    exact_mod_cast (show edge B i n - 2*radius B i + 2*radius B i ≤ farLeft B i n by
      have := delay_nonneg bp i
      have := radius_pos bp i
      have hg : 0 ≤ guard B i := by unfold guard; positivity
      unfold farLeft closes opens
      omega)

theorem active_sub_footprint {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) :
    (strips B bp i n).active ⊆ footprint B i n := by
  have hr := radius_pos bp i
  have hd := delay_nonneg bp i
  have hg : 0 ≤ guard B i := by unfold guard; positivity
  have he : edge B i n ≤ farLeft B i n := by unfold farLeft closes opens; omega
  intro x hx
  rcases hx with hx|hx
  · obtain ⟨a,b⟩ := hx
    change ((edge B i n - 2*radius B i : ℤ) : ℝ) ≤ x at a
    change x < ((edge B i n - 2*radius B i : ℤ) : ℝ) + ((2*radius B i : ℤ) : ℝ) at b
    change _ ≤ x ∧ x < _
    push_cast at *
    constructor <;> linarith [show (0:ℝ) < radius B i by exact_mod_cast hr,
      show (edge B i n:ℝ) ≤ farLeft B i n by exact_mod_cast he]
  · obtain ⟨a,b⟩ := hx
    change (farLeft B i n : ℝ) ≤ x at a
    change x < (farLeft B i n : ℝ) + ((2*radius B i : ℤ) : ℝ) at b
    change _ ≤ x ∧ x < _
    push_cast at *
    constructor <;> linarith [show (0:ℝ) < radius B i by exact_mod_cast hr,
      show (edge B i n:ℝ) ≤ farLeft B i n by exact_mod_cast he]

theorem disjoint_fine_footprint {B : ℤ} (hB : 64 ≤ B) (ev : 2 ∣ B)
    {i j : ℕ} (h : i < j) (n m : ℤ) {t : ℤ}
    (lo : opens B j m < t) (hi : t ≤ closes B j m)
    (ht : t = opens B i n ∨ t = closes B i n) :
    Disjoint (strips B (by omega) j m).active (footprint B i n) := by
  obtain ⟨a,b⟩ := fine_support_bounds hB ev h n m lo hi ht
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨yl,yr⟩ := hy
  change ((edge B i n - 4*radius B i : ℤ) : ℝ) ≤ x at yl
  change x < ((farLeft B i n + 2*radius B i : ℤ) : ℝ) at yr
  rcases hx with hx|hx
  · have hh := hx.2
    change x < ((edge B j m - 2*radius B j : ℤ) : ℝ) + ((2*radius B j : ℤ) : ℝ) at hh
    have a' : (edge B j m : ℝ) ≤ ((edge B i n - 4*radius B i : ℤ) : ℝ) := by exact_mod_cast a
    push_cast at *
    linarith
  · have hh := hx.1
    change (farLeft B j m : ℝ) ≤ x at hh
    have b' : ((farLeft B i n + 2*radius B i : ℤ) : ℝ) < farLeft B j m := by exact_mod_cast b
    linarith

theorem scheduled_local_shear {B : ℤ} (hB : 64 ≤ B) {j top : ℕ} (htop : j ≤ top)
    (m t : ℤ) (active : edge B j m ≤ stop B top)
    (lo : opens B j m < t) (hi : t < closes B j m) {Y : Type} [AddCommGroup Y] (d : Y) :
    LocalIdentity (strips B (by omega) j m).exchange
      (Strips.vertical ((strips B (by omega) j m).adjustment d))
      (.shear (Strips.vertical (Strips.pulse t (back B top) d))) := by
  apply (strips B (by omega) j m).local_shear
  · change ((edge B j m - 2*radius B j : ℤ) : ℝ) + ((2*radius B j : ℤ) : ℝ) ≤ t
    have hd := delay_nonneg (by omega : 0 < B) j
    unfold opens at lo
    exact_mod_cast (show edge B j m - 2*radius B j + 2*radius B j ≤ t by omega)
  · change (t:ℝ) < (farLeft B j m : ℝ)
    have hg : 0 ≤ guard B j := by unfold guard; positivity
    exact_mod_cast (show t < farLeft B j m by unfold farLeft; omega)
  · change (farLeft B j m : ℝ) + ((2*radius B j : ℤ) : ℝ) ≤ (back B top : ℝ)
    exact_mod_cast (far_inside hB htop m active).le

def shearCount {X : Type} : List (Event X) → ℕ
  | [] => 0
  | .shear _ :: tail => shearCount tail + 1
  | .other _ :: tail => shearCount tail

theorem corrected_at_opening {X : Type} (C : X → X) (word : List (Event X))
    (hc : ∀ e ∈ word, Function.Commute C e.map) (x : X) :
    corrected C word x = run word (C^[shearCount word] x) := by
  induction word generalizing x with
  | nil => rfl
  | cons e tail ih =>
    have he := hc e (by simp)
    have ht : ∀ a ∈ tail, Function.Commute C a.map := fun a ha => hc a (by simp [ha])
    cases e with
    | shear f =>
      change corrected C tail (f (C x)) = run tail (f (C^[shearCount tail + 1] x))
      rw [ih ht, Function.iterate_succ_apply]
      exact congrArg (run tail) ((he.iterate_left _ ) (C x))
    | other f =>
      change corrected C tail (f x) = run tail (f (C^[shearCount tail] x))
      rw [ih ht]
      exact congrArg (run tail) ((he.iterate_left _) x)

theorem iter_adjustment {Y : Type} [AddCommGroup Y] (s : Strips) (d : Y) (k : ℕ) (p : ℝ × Y) :
    (Strips.vertical (s.adjustment d))^[k] p = Strips.vertical (s.adjustment (k • d)) p := by
  rcases p with ⟨x,y⟩
  induction k with
  | zero =>
    by_cases hl : x ∈ s.L <;> by_cases hh : x ∈ s.H <;>
      simp [Strips.vertical,Strips.adjustment,hl,hh]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hl : x ∈ s.L <;> by_cases hh : x ∈ s.H <;>
      (simp [Strips.vertical,Strips.adjustment,hl,hh,add_assoc,succ_nsmul]; try abel)


/-- A pulse, or an operation confined to the scheduled footprint at a specified cursor.
The transverse coordinate can be any additive commutative group, including a circle. -/
inductive Stroke (B : ℤ) (Y : Type) where
  | shear (t : ℤ)
  | localMap (i : ℕ) (n t : ℤ) (f : ℝ × Y → ℝ × Y)
      (confined : Confined (Prod.fst ⁻¹' footprint B i n) f)

namespace Stroke

variable {B : ℤ} {Y : Type} [AddCommGroup Y]

def event (top : ℕ) (d : Y) : Stroke B Y → Event (ℝ × Y)
  | .shear t => .shear (Strips.vertical (Strips.pulse t (back B top) d))
  | .localMap _ _ _ f _ => .other f

def inWait (j : ℕ) (m : ℤ) : Stroke B Y → Prop
  | .shear t => opens B j m < t ∧ t < closes B j m
  | .localMap i n t _ _ => i < j ∧ opens B j m < t ∧ t ≤ closes B j m ∧
      (t = opens B i n ∨ t = closes B i n)

def pulseTimes : List (Stroke B Y) → List ℤ
  | [] => []
  | .shear t :: tail => t :: pulseTimes tail
  | .localMap .. :: tail => pulseTimes tail

theorem shearCount_events (top : ℕ) (d : Y) (w : List (Stroke B Y)) :
    shearCount (w.map (event top d)) = (pulseTimes w).length := by
  induction w with
  | nil => rfl
  | cons e w ih => cases e <;> simp [event,shearCount,pulseTimes,ih]

theorem valid_in_wait (hB : 64 ≤ B) (ev : 2 ∣ B) {j top : ℕ} (htop : j ≤ top)
    (m : ℤ) (active : edge B j m ≤ stop B top) (d : Y) (a : Stroke B Y)
    (ha : a.inWait j m) :
    let s := strips B (by omega) j m
    let C := Strips.vertical (s.adjustment d)
    LocalIdentity s.exchange C (a.event top d) ∧ Function.Commute C (a.event top d).map := by
  dsimp only
  cases a with
  | shear t =>
    exact ⟨scheduled_local_shear hB htop m t active ha.1 ha.2 d,
      fun p => Strips.vertical_commute _ _ p⟩
  | localMap i n t f hf =>
    rcases ha with ⟨hlt,lo,hi,ht⟩
    let s := strips B (by omega) j m
    have dis : Disjoint (Prod.fst ⁻¹' s.active : Set (ℝ × Y)) (Prod.fst ⁻¹' footprint B i n) :=
      Disjoint.preimage Prod.fst (disjoint_fine_footprint hB ev hlt n m lo hi ht)
    have comm := commute_disjoint (s.exchange_confined (Y := Y)) hf dis
    exact ⟨fun p => (comm (s.exchange p)).trans (congrArg f (s.exchange_involution p)),
      commute_disjoint (s.adjustment_confined d) hf dis⟩

/-- An opening and its restoration can be removed from an arbitrary interleaved
wait. The only data about the middle word are its event coordinates and the
multiplicity of its odd pulses. -/
theorem eliminate_wait (hB : 64 ≤ B) (ev : 2 ∣ B) {j top : ℕ} (htop : j ≤ top)
    (m : ℤ) (active : edge B j m ≤ stop B top) (d : Y) (w : List (Stroke B Y))
    (within : ∀ a ∈ w, a.inWait j m)
    (pulses : (pulseTimes w).Perm (waitingPulses B j m)) (p : ℝ × Y) :
    let s := strips B (by omega) j m
    let word := w.map (event top d)
    s.exchange (run word (s.exchange p)) =
      run word (Strips.vertical (s.adjustment ((radius B j).toNat • d)) p) := by
  dsimp only
  let s := strips B (by omega) j m
  let C := Strips.vertical (s.adjustment d)
  let word := w.map (event top d)
  have hc (a) (ha : a ∈ word) :
      LocalIdentity s.exchange C a ∧ Function.Commute C a.map := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact valid_in_wait hB ev htop m active d b (within b hb)
  rw [exchange_run s.exchange C s.exchange_involution _ (fun a ha => (hc a ha).1),
      corrected_at_opening C _ (fun a ha => (hc a ha).2)]
  have hn : shearCount word = (radius B j).toNat := by
    rw [show word = w.map (event top d) from rfl,shearCount_events,
        pulses.length_eq,length_waitingPulses]
  rw [show shearCount (w.map (event top d)) = (radius B j).toNat from hn]
  exact congrArg (run word) (iter_adjustment s d _ p)

end Stroke
end Superexponential.Smoothing.Schedule
