import Bressan.ScheduleAncestors

noncomputable section
open scoped Classical
namespace Bressan.Schedule

def homeIndex (B : ℤ) (i : ℕ) (x : ℝ) : ℤ := ⌊x/(4*(radius B i:ℝ))⌋+1

theorem home_contains {B : ℤ} (bp : 0 < B) (i : ℕ) (x : ℝ) :
    x ∈ sourceColumn B i (homeIndex B i x) := by
  have h : 0 < 4*(radius B i:ℝ) := by exact_mod_cast (show 0 < 4*radius B i by have := radius_pos bp i; omega)
  have lo := (le_div_iff₀ h).mp (Int.floor_le (x/(4*(radius B i:ℝ))))
  have hi := (div_lt_iff₀ h).mp (Int.lt_floor_add_one (x/(4*(radius B i:ℝ))))
  change ((_ : ℤ) : ℝ) ≤ x ∧ x < ((_ : ℤ) : ℝ)
  unfold edge homeIndex
  push_cast
  constructor <;> linarith

theorem home_unique {B : ℤ} (bp : 0 < B) {i : ℕ} {n : ℤ} {x : ℝ}
    (hx : x ∈ sourceColumn B i n) : homeIndex B i x = n := by
  have h₁ := (column_nested bp (le_refl i) (home_contains bp i x) hx).2
  have h₂ := (column_nested bp (le_refl i) hx (home_contains bp i x)).2
  exact mul_left_cancel₀ (by have := radius_pos bp i; omega : 4*radius B i ≠ 0) (le_antisymm h₁ h₂)

theorem home_scheduled {B : ℤ} (bp : 0 < B) {i top : ℕ} (it : i ≤ top) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x < (stop B top:ℝ)) :
    (i,homeIndex B i x) ∈ Ticket.columns B top := by
  rw [scheduled_column_indices bp i top it]
  have l := (home_contains bp i x).1
  have r := (home_contains bp i x).2
  change ((_ : ℤ) : ℝ) ≤ x at l
  change x < ((_ : ℤ) : ℝ) at r
  rw [active_grid B it] at hx
  have h₁ : (0:ℤ) < edge B i (homeIndex B i x) := by exact_mod_cast (lt_of_le_of_lt hx0 r)
  have h₂ : edge B i (homeIndex B i x)-4*radius B i < edge B i ((B-4)*B^(top-i)) := by
    exact_mod_cast (lt_of_le_of_lt l hx)
  have hri : 0 < 4*radius B i := by have := radius_pos bp i; omega
  have he : edge B i (homeIndex B i x)-4*radius B i = 4*radius B i*(homeIndex B i x-1) := by unfold edge; ring
  rw [he] at h₂
  have hlow := (mul_pos_iff_of_pos_left hri).mp h₁
  have hhigh := (mul_lt_mul_iff_right₀ hri).mp h₂
  omega

namespace Ticket

theorem owner_some {B : ℤ} {x : ℝ} {a : Ticket} {i : ℕ} {n : ℤ} :
    owner? B x a = some (i,n) ↔ a = opening i n ∧ x ∈ sourceColumn B i n := by
  cases a with
  | shear t => simp [owner?]
  | restore j m => simp [owner?]
  | opening j m => by_cases h : x ∈ sourceColumn B j m <;> simp [owner?,h] <;> grind

theorem owner_mem {B : ℤ} {x : ℝ} {w : List Ticket} {i : ℕ} {n : ℤ} :
    (i,n) ∈ w.filterMap (owner? B x) ↔ opening i n ∈ w ∧ x ∈ sourceColumn B i n := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨rfl,hx⟩ := owner_some.mp h
    exact ⟨ha,hx⟩
  · rintro ⟨ha,hx⟩
    exact ⟨_,ha,owner_some.mpr ⟨rfl,hx⟩⟩

theorem owner_sorted {B : ℤ} (bp : 0 < B) {x : ℝ} {top : ℕ} {w : List Ticket}
    (h : w.Pairwise (fun a b => key B top a < key B top b)) :
    (w.filterMap (owner? B x)).Pairwise (fun a b => a.1 < b.1) := by
  apply h.filterMap
  rintro a b hab ⟨i,n⟩ ha ⟨j,m⟩ hb
  obtain ⟨rfl,hi⟩ := owner_some.mp ha
  obtain ⟨rfl,hj⟩ := owner_some.mp hb
  exact (later_column bp hab hi hj).1

/-- Exactly one opening from each scale acts on a label in the active strip,
and the openings occur in increasing scale order. -/
theorem owner_list {B : ℤ} (bp : 0 < B) (ev : 2 ∣ B) (top : ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x < (stop B top:ℝ)) :
    (diary B top).filterMap (owner? B x) =
      (List.range (top+1)).map (fun i => (i,homeIndex B i x)) := by
  let f := fun i => (i,homeIndex B i x)
  let w := (diary B top).filterMap (owner? B x)
  have sort := owner_sorted (x:=x) bp (diary_strict bp ev top)
  have h1 : (w.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr sort
  have h2 : w.map Prod.fst = List.range (top+1) := by
    apply h1.eq_of_mem_iff List.pairwise_lt_range
    intro i
    rw [List.mem_range,List.mem_map]
    constructor
    · rintro ⟨⟨j,n⟩,ha,rfl⟩
      have hh := (mem_columns bp top j n).mp ((mem_opening ..).mp ((mem_diary ..).mp (owner_mem.mp ha).1))
      omega
    · intro hi
      have hmem := home_scheduled bp (show i ≤ top by omega) hx0 hx
      exact ⟨_,owner_mem.mpr ⟨(mem_diary ..).mpr ((mem_opening ..).mpr hmem),home_contains bp i x⟩,rfl⟩
  have h3 : w = (w.map Prod.fst).map f := by
    rw [List.map_map]
    conv_lhs => rw [← List.map_id w]
    apply List.map_congr_left
    rintro ⟨i,n⟩ h
    have hh := home_unique bp (owner_mem.mp h).2
    change (i,n) = (i,homeIndex B i x)
    rw [hh]
  exact h3.trans (congrArg (List.map f) h2)

end Ticket
end Bressan.Schedule
