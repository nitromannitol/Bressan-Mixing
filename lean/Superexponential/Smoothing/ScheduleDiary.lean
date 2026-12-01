import Superexponential.Smoothing.ScheduleWord

/-! Adapted from `lean/Bressan/ScheduleDiary.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open scoped Classical
namespace Superexponential.Smoothing.Schedule

inductive Ticket where
  | shear (t : ℤ)
  | opening (i : ℕ) (n : ℤ)
  | restore (i : ℕ) (n : ℤ)
  deriving DecidableEq

namespace Ticket

def time (B : ℤ) : Ticket → ℤ
  | .shear t => t
  | .opening i n => opens B i n
  | .restore i n => closes B i n

def rank (top : ℕ) : Ticket → ℤ
  | .shear _ => top + 2
  | .opening _ _ => top + 1
  | .restore i _ => i

def key (B : ℤ) (top : ℕ) (a : Ticket) := time B a * ((top:ℤ)+3) + rank top a

def lastTime (B : ℤ) (top : ℕ) := closes B top 0 + stop B top

def columns (B : ℤ) (top : ℕ) : Finset (ℕ × ℤ) :=
  ((Finset.range (top+1)).product (Finset.Icc (1:ℤ) (stop B top))).filter
    (fun c => edge B c.1 c.2 ≤ stop B top)

def population (B : ℤ) (top : ℕ) : Finset Ticket :=
  ((Finset.Icc 1 (lastTime B top)).filter Odd).image shear ∪
  (columns B top).image (fun c => opening c.1 c.2) ∪
  (columns B top).image (fun c => restore c.1 c.2)

def diary (B : ℤ) (top : ℕ) : List Ticket :=
  (population B top).toList.mergeSort (fun a b => decide (key B top a ≤ key B top b))

@[simp] theorem mem_diary (B : ℤ) (top : ℕ) (a : Ticket) :
    a ∈ diary B top ↔ a ∈ population B top := by simp [diary]

theorem diary_nodup (B : ℤ) (top : ℕ) : (diary B top).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem diary_sorted (B : ℤ) (top : ℕ) :
    (diary B top).Pairwise (fun a b => key B top a ≤ key B top b) := by
  have h := List.pairwise_mergeSort
    (le := fun (a b : Ticket) => decide (key B top a ≤ key B top b))
    (by simp; exact fun a b c => @le_trans ℤ _ _ _ _)
    (by simp; exact fun a b => le_total _ _) (population B top).toList
  simpa [diary] using h

@[simp] theorem mem_shear (B : ℤ) (top : ℕ) (t : ℤ) :
    shear t ∈ population B top ↔ (1 ≤ t ∧ t ≤ lastTime B top) ∧ Odd t := by
  simp [population]

@[simp] theorem mem_opening (B : ℤ) (top : ℕ) (i : ℕ) (n : ℤ) :
    opening i n ∈ population B top ↔ (i,n) ∈ columns B top := by
  simp [population]

@[simp] theorem mem_restore (B : ℤ) (top : ℕ) (i : ℕ) (n : ℤ) :
    restore i n ∈ population B top ↔ (i,n) ∈ columns B top := by
  simp [population]

theorem mem_columns {B : ℤ} (hB : 0 < B) (top i : ℕ) (n : ℤ) :
    (i,n) ∈ columns B top ↔ i ≤ top ∧ 1 ≤ n ∧ edge B i n ≤ stop B top := by
  simp [columns]
  have hr := radius_pos hB i
  constructor
  · omega
  · rintro ⟨ht,hn,hs⟩
    have hne : n ≤ edge B i n := by unfold edge; nlinarith [mul_nonneg (by omega : 0 ≤ 4 * radius B i-1) (by omega : 0 ≤ n)]
    omega

theorem rank_bounds {B : ℤ} (hB : 0 < B) {top : ℕ} {a : Ticket}
    (ha : a ∈ population B top) : 0 ≤ a.rank top ∧ a.rank top < (top:ℤ)+3 := by
  cases a with
  | shear t => simp [rank]; omega
  | opening i n => simp [rank]; omega
  | restore i n =>
    have h := (mem_columns hB top i n).mp ((mem_restore _ _ _ _).mp ha)
    simp [rank]; omega

theorem key_order {B : ℤ} (hB : 0 < B) {top : ℕ} {a b : Ticket}
    (ha : a ∈ population B top) (hb : b ∈ population B top) :
    a.key B top ≤ b.key B top ↔
      a.time B < b.time B ∨ (a.time B = b.time B ∧ a.rank top ≤ b.rank top) := by
  have ⟨ha0,ha1⟩ := rank_bounds hB ha
  have ⟨hb0,hb1⟩ := rank_bounds hB hb
  unfold key
  have width : 0 ≤ (top:ℤ)+3 := by positivity
  constructor
  · intro h
    rcases lt_trichotomy (a.time B) (b.time B) with h'|h'|h'
    · exact Or.inl h'
    · right; exact ⟨h',by rw [h'] at h; omega⟩
    · nlinarith [mul_nonneg (by omega : 0 ≤ a.time B - b.time B - 1) width]
  · rintro (h|⟨h,rr⟩)
    · nlinarith [mul_nonneg (by omega : 0 ≤ b.time B - a.time B - 1) width]
    · rw [h]; omega

theorem closes_even (B : ℤ) (i : ℕ) (n : ℤ) : Even (closes B i n) := by
  obtain ⟨q,hq⟩ := opens_even B i n
  exact ⟨q+radius B i,by unfold closes; rw [hq]; ring⟩

theorem distinct_open_times {B : ℤ} (hB : 0 < B) (ev : 2 ∣ B)
    {i j : ℕ} {n m : ℤ} (h : opens B i n = opens B j m) : i = j ∧ n = m := by
  have hr := radius_pos hB
  have hi : i = j := by
    rcases lt_trichotomy i j with hi|hi|hi
    · have hh := no_coarse_in_wait hB ev hi n m (Or.inl rfl)
      unfold closes at hh
      have := hr i
      omega
    · exact hi
    · have hh := no_coarse_in_wait hB ev hi m n (Or.inl rfl)
      unfold closes at hh
      have := hr j
      omega
  subst j
  refine ⟨rfl,?_⟩
  unfold opens edge at h
  exact mul_left_cancel₀ (by have := hr i; omega : 4*radius B i ≠ 0) (add_right_cancel h)

theorem between_shear {B : ℤ} (hB : 0 < B) {top j : ℕ} {m t : ℤ}
    (hc : (j,m) ∈ columns B top) (hp : shear t ∈ population B top)
    (lo : (opening j m).key B top ≤ (shear t).key B top)
    (hi : (shear t).key B top ≤ (restore j m).key B top) :
    opens B j m < t ∧ t < closes B j m := by
  have h₁ := (key_order hB ((mem_opening ..).mpr hc) hp).mp lo
  have h₂ := (key_order hB hp ((mem_restore ..).mpr hc)).mp hi
  obtain ⟨_,q,hq⟩ := (mem_shear ..).mp hp
  obtain ⟨a,ha⟩ := opens_even B j m
  obtain ⟨b,hb⟩ := closes_even B j m
  simp only [time] at h₁ h₂
  omega

/-- A non-pulse strictly between the two designated tickets is at a finer
scale, even when several restorations share a cursor. -/
theorem between_spatial {B : ℤ} (hB : 0 < B) (ev : 2 ∣ B) {top i j : ℕ} {m n : ℤ}
    {a : Ticket} (which : a = opening i n ∨ a = restore i n)
    (hc : (j,m) ∈ columns B top) (hp : a ∈ population B top)
    (neO : a ≠ opening j m) (neR : a ≠ restore j m)
    (lo : (opening j m).key B top ≤ a.key B top)
    (hi : a.key B top ≤ (restore j m).key B top) :
    i < j ∧ opens B j m < a.time B ∧ a.time B ≤ closes B j m := by
  have h₁ := (key_order hB ((mem_opening ..).mpr hc) hp).mp lo
  have h₂ := (key_order hB hp ((mem_restore ..).mpr hc)).mp hi
  have hj := ((mem_columns hB top j m).mp hc).1
  change opens B j m < a.time B ∨ opens B j m = a.time B ∧ (top:ℤ)+1 ≤ a.rank top at h₁
  change a.time B < closes B j m ∨ a.time B = closes B j m ∧ a.rank top ≤ (j:ℤ) at h₂
  have hr := radius_pos hB
  have hlo : opens B j m < a.time B := by
    rcases h₁ with hh|⟨hh,rankle⟩
    · exact hh
    · rcases which with rfl|rfl
      · obtain ⟨rfl,rfl⟩ := distinct_open_times hB ev hh
        exact (neO rfl).elim
      · have hh' := ((mem_columns hB top i n).mp ((mem_restore ..).mp hp)).1
        simp only [rank] at rankle
        omega
  have hhi : a.time B ≤ closes B j m := by omega
  refine ⟨?_,hlo,hhi⟩
  by_contra! hnot
  rcases lt_or_eq_of_le hnot with hco|rfl
  · have step : a.time B = opens B i n ∨ a.time B = closes B i n := by
      rcases which with rfl|rfl <;> simp [time]
    have h := no_coarse_in_wait hB ev hco m n step
    have hh : a.time B = closes B j m := by omega
    rcases which with rfl|rfl <;> simp only [rank] at h₂ <;> omega
  · rcases lt_trichotomy m n with hl|rfl|hl
    · have hh := waits_same_scale hB j hl
      rcases which with rfl|rfl <;> simp only [time] at hhi <;> unfold closes at * <;> have := hr j <;> omega
    · rcases which with h|h <;> contradiction
    · have hh := waits_same_scale hB j hl
      rcases which with rfl|rfl <;> simp only [time] at hlo <;> unfold closes at * <;> have := hr j <;> omega

end Ticket
end Superexponential.Smoothing.Schedule
