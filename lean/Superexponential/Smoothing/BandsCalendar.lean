import Superexponential.Smoothing.ScheduleSections

/-! The sweep of row-dependent quarter-turns.  Coordinates are in units
of h/8, so the shear midpoints are odd integers.  Scale zero is the finest.

Adapted from `lean/Bressan/BandsCalendar.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
open scoped Classical
namespace Superexponential.Smoothing.Bands
abbrev Ticket := Superexponential.Smoothing.Schedule.Ticket
open Superexponential.Smoothing.Schedule.Ticket (shear opening restore)
def r (B : ℤ) (i : ℕ) := B^i
def width (B : ℤ) (i : ℕ) := 8*r B i
def P (B : ℤ) (top : ℕ) := width B (top+1)
def edge (B : ℤ) (i : ℕ) (n : ℤ) := width B i*n
def u (B : ℤ) (i : ℕ) (n : ℤ) := edge B i n + 2*r B i
def v (B : ℤ) (i : ℕ) (n : ℤ) := edge B i n + 6*r B i
def park (B : ℤ) (top i : ℕ) (n : ℤ) := edge B i n ≤ P B top - 2*width B i
def cols (B : ℤ) (top : ℕ) : Finset (ℕ × ℤ) :=
  ((Finset.range (top+1)).product (Finset.Icc (1:ℤ) (P B top))).filter
    (fun c => edge B c.1 c.2 ≤ P B top)
def parked (B : ℤ) (top : ℕ) := (cols B top).filter (fun c => park B top c.1 c.2)
def pulseSet (B : ℤ) (top : ℕ) := (Finset.Icc (1:ℤ) (P B top)).filter Odd
def population (B : ℤ) (top : ℕ) : Finset Ticket :=
  (pulseSet B top).image shear ∪ (cols B top).image (fun c => opening c.1 c.2) ∪
    (parked B top).image (fun c => restore c.1 c.2)
def time (B : ℤ) : Ticket → ℤ
  | .shear t => t | .opening i n => u B i n | .restore i n => v B i n
def diary (B : ℤ) (top : ℕ) :=
  (population B top).toList.mergeSort (fun a b => decide (time B a ≤ time B b))

theorem rpos {B : ℤ} (bp : 0 < B) (i : ℕ) : 0 < r B i := pow_pos bp _
theorem wpos {B : ℤ} (bp : 0 < B) (i : ℕ) : 0 < width B i := by
  have := rpos bp i; unfold width; omega
theorem rscale (B : ℤ) {i j : ℕ} (h : i ≤ j) : r B j = r B i * B^(j-i) := by
  unfold r; rw [←pow_add]; congr 1; omega
theorem times_even (B : ℤ) (i : ℕ) (n : ℤ) : Even (u B i n) ∧ Even (v B i n) := by
  exact ⟨⟨4*r B i*n+r B i,by unfold u edge width; ring⟩,
    ⟨4*r B i*n+3*r B i,by unfold v edge width; ring⟩⟩

@[simp] theorem mem_diary (B : ℤ) (top : ℕ) (a : Ticket) :
    a ∈ diary B top ↔ a ∈ population B top := by simp [diary]
@[simp] theorem mem_shear (B : ℤ) (top : ℕ) (t : ℤ) :
    shear t ∈ population B top ↔ (1 ≤ t ∧ t ≤ P B top) ∧ Odd t := by simp [population,pulseSet]
@[simp] theorem mem_open (B : ℤ) (top i : ℕ) (n : ℤ) :
    opening i n ∈ population B top ↔ (i,n) ∈ cols B top := by simp [population]
@[simp] theorem mem_restore (B : ℤ) (top i : ℕ) (n : ℤ) :
    restore i n ∈ population B top ↔ (i,n) ∈ parked B top := by simp [population]
@[simp] theorem mem_park (B : ℤ) (top i : ℕ) (n : ℤ) :
    (i,n) ∈ parked B top ↔ (i,n) ∈ cols B top ∧ park B top i n := by simp [parked]
theorem mem_cols {B : ℤ} (bp : 0 < B) (top i : ℕ) (n : ℤ) :
    (i,n) ∈ cols B top ↔ i ≤ top ∧ 1 ≤ n ∧ edge B i n ≤ P B top := by
  simp [cols]
  have hr := wpos bp i
  constructor
  · omega
  · rintro ⟨_,hn,he⟩
    have h : n ≤ edge B i n := by unfold edge; nlinarith [mul_nonneg (by omega : 0 ≤ width B i-1) (by omega : 0 ≤ n)]
    omega
theorem nodup (B : ℤ) (top : ℕ) : (diary B top).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
theorem sorted (B : ℤ) (top : ℕ) : (diary B top).Pairwise (fun a b => time B a ≤ time B b) := by
  have h := List.pairwise_mergeSort (le := fun (a b : Ticket) => decide (time B a ≤ time B b))
    (by simp; exact fun a b c => @le_trans ℤ _ _ _ _) (by simp; exact fun a b => le_total _ _) (population B top).toList
  simpa [diary] using h

theorem coarse_multiple {B : ℤ} (mult : 4 ∣ B) {i j : ℕ} (h : i < j) (n : ℤ) {t : ℤ}
    (ht : t = u B j n ∨ t = v B j n) : ∃ k : ℤ, t = width B i*k := by
  obtain ⟨l,hl⟩ := mult
  have he : r B j = r B i * (4*l*B^(j-(i+1))) := by
    rw [rscale B (show i+1 ≤ j by omega)]
    unfold r
    rw [pow_succ,←hl]
    ring
  rcases ht with rfl|rfl
  · exact ⟨(4*n+1)*l*B^(j-(i+1)),by unfold u edge width; rw [he]; ring⟩
  · exact ⟨(4*n+3)*l*B^(j-(i+1)),by unfold v edge width; rw [he]; ring⟩

/-- Coarser tickets cannot even share an endpoint of a finer wait. -/
theorem coarse_outside {B : ℤ} (bp : 0 < B) (mult : 4 ∣ B) {i j : ℕ} (h : i < j)
    (n m : ℤ) {t : ℤ} (ht : t = u B j m ∨ t = v B j m) :
    t < u B i n ∨ v B i n < t := by
  obtain ⟨k,rfl⟩ := coarse_multiple mult h m ht
  have hr := rpos bp i
  unfold u v edge width
  by_cases hk : k ≤ n
  · left; nlinarith [mul_nonneg (by omega : 0 ≤ n-k) hr.le]
  · right; nlinarith [mul_nonneg (by omega : 0 ≤ k-n-1) hr.le]

theorem same_before {B : ℤ} (bp : 0 < B) (i : ℕ) {n m : ℤ} (h : n < m) :
    v B i n < u B i m := by
  have hr := rpos bp i
  unfold v u edge width
  nlinarith [mul_nonneg (by omega : 0 ≤ m-n-1) hr.le]

theorem between_scale {B : ℤ} (bp : 0 < B) (mult : 4 ∣ B) {i j : ℕ} {n m t : ℤ}
    (lo : u B j m < t) (hi : t < v B j m) (ht : t = u B i n ∨ t = v B i n) : i < j := by
  by_contra! h
  rcases lt_or_eq_of_le h with h|rfl
  · have := coarse_outside bp mult h m n ht; omega
  · rcases lt_trichotomy n m with h|rfl|h
    · have := same_before bp j h
      rcases ht with rfl|rfl <;> unfold u v at * <;> have := rpos bp j <;> omega
    · rcases ht with rfl|rfl <;> omega
    · have := same_before bp j h
      rcases ht with rfl|rfl <;> unfold u v at * <;> have := rpos bp j <;> omega

theorem gap_bounds {B : ℤ} (hB : 8 ≤ B) (mult : 4 ∣ B) {i j : ℕ} {n m t : ℤ}
    (lo : u B j m < t) (hi : t < v B j m) (ht : t = u B i n ∨ t = v B i n) :
    edge B j m ≤ edge B i n-width B i ∧
    edge B i n+12*r B i ≤ edge B j m+width B j := by
  have h := between_scale (by omega : 0 < B) mult lo hi ht
  have hr := rpos (by omega : 0 < B) i
  have step : 8*r B i ≤ r B j := by
    have ha := pow_le_pow_right₀ (by omega : (1:ℤ) ≤ B) (show i+1 ≤ j by omega)
    have h' : r B i*B ≤ r B j := by simpa [r,pow_succ] using ha
    nlinarith [mul_nonneg hr.le (by omega : 0 ≤ B-8)]
  rcases ht with rfl|rfl <;> unfold u v width at * <;> omega

def midpoints (B : ℤ) (i : ℕ) (n : ℤ) :=
  (List.range (2*r B i).toNat).map (fun (k:ℕ) => u B i n+2*(k:ℤ)+1)

theorem mem_midpoints {B : ℤ} (bp : 0 < B) (i : ℕ) (n t : ℤ) :
    t ∈ midpoints B i n ↔ u B i n < t ∧ t < v B i n ∧ Odd t := by
  have hr := rpos bp i
  have ⟨q,hq⟩ := (times_even B i n).1
  have hv : v B i n = u B i n+4*r B i := by unfold u v; ring
  simp only [midpoints,List.mem_map,List.mem_range,hv]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨by omega,by omega,q+(k:ℤ),by omega⟩
  · rintro ⟨ha,hb,q',hq'⟩
    exact ⟨(q'-q).toNat,by omega,by omega⟩

end Superexponential.Smoothing.Bands
