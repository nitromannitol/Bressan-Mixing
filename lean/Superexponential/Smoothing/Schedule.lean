import Mathlib.Tactic
import Superexponential.Smoothing.Exchange

/-! Exact cursor and strip arithmetic. Scale index `i = 0` is the paper's scale 1.

Adapted from `lean/Bressan/Schedule.lean`,
in the formalization of the earlier papers in this repository.
-/
namespace Superexponential.Smoothing.Schedule

def radius (B : ℤ) (i : ℕ) : ℤ := B^(i+1)

def delay (B : ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => delay B i + 2 * radius B i

@[simp] theorem radius_succ (B : ℤ) (i : ℕ) : radius B (i+1) = radius B i * B := by
  simp [radius, pow_succ]

theorem radius_pos {B : ℤ} (hB : 0 < B) (i : ℕ) : 0 < radius B i := by
  exact pow_pos hB _

theorem delay_nonneg {B : ℤ} (hB : 0 < B) (i : ℕ) : 0 ≤ delay B i := by
  induction i with
  | zero => rfl
  | succ i ih => exact add_nonneg ih (by have := radius_pos hB i; omega)

theorem radius_mono {B : ℤ} (hB : 1 ≤ B) {i j : ℕ} (hij : i ≤ j) :
    radius B i ≤ radius B j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    rw [radius_succ]
    have := radius_pos (by omega : 0 < B) j
    nlinarith [mul_nonneg (by omega : 0 ≤ radius B j) (by omega : 0 ≤ B-1)]

theorem delay_mono {B : ℤ} (hB : 0 < B) {i j : ℕ} (hij : i ≤ j) :
    delay B i ≤ delay B j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    change _ ≤ delay B j + 2 * radius B j
    have := radius_pos hB j
    omega

theorem large_radius_multiple {B : ℤ} (evenB : 2 ∣ B) {i j : ℕ} (h : i < j) :
    ∃ q : ℤ, radius B j = 2 * radius B i * q := by
  obtain ⟨k,hk⟩ := evenB
  induction j, h using Nat.le_induction with
  | base => exact ⟨k, by rw [radius_succ]; rw [hk]; ring⟩
  | succ j _ ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨q*B, by rw [radius_succ,hq]; ring⟩

theorem delay_residue {B : ℤ} (evenB : 2 ∣ B) {i j : ℕ} (h : i < j) :
    ∃ q : ℤ, delay B j = delay B i + 2 * radius B i + 4 * radius B i * q := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨0,by simp [delay]⟩
  | succ j hj ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨k,hk⟩ := large_radius_multiple evenB hj
    exact ⟨q+k,by change delay B j + 2 * radius B j = _; rw [hq,hk]; ring⟩

def edge (B : ℤ) (i : ℕ) (n : ℤ) := 4 * radius B i * n
def opens (B : ℤ) (i : ℕ) (n : ℤ) := edge B i n + delay B i
def closes (B : ℤ) (i : ℕ) (n : ℤ) := opens B i n + 2 * radius B i
def guard (B : ℤ) (i : ℕ) := 8 * B^i
def farLeft (B : ℤ) (i : ℕ) (n : ℤ) := closes B i n + guard B i

/-- The cursor of either coarse operation, relative to the fine opening,
is an odd half-column multiple. -/
theorem coarse_cursor {B : ℤ} (evenB : 2 ∣ B) {i j : ℕ} (h : i < j)
    (n m : ℤ) {t : ℤ} (ht : t = opens B j m ∨ t = closes B j m) :
    ∃ q : ℤ, t = closes B i n + (4 * radius B i) * q := by
  obtain ⟨k,hk⟩ := large_radius_multiple evenB h
  obtain ⟨d,hd⟩ := delay_residue evenB h
  rcases ht with rfl|rfl
  · exact ⟨2*k*m+d-n,by unfold closes opens edge; rw [hk,hd]; ring⟩
  · exact ⟨2*k*m+d+k-n,by unfold closes opens edge; rw [hk,hd]; ring⟩

theorem no_coarse_in_wait {B : ℤ} (hB : 0 < B) (evenB : 2 ∣ B) {i j : ℕ}
    (h : i < j) (n m : ℤ) {t : ℤ} (ht : t = opens B j m ∨ t = closes B j m) :
    t < opens B i n ∨ closes B i n ≤ t := by
  obtain ⟨q,hq⟩ := coarse_cursor evenB h n m ht
  have hr := radius_pos hB i
  by_cases hq' : 0 ≤ q
  · right
    rw [hq]
    exact le_add_of_nonneg_right (mul_nonneg (by omega) hq')
  · left
    rw [hq,closes]
    nlinarith [mul_nonneg (by omega : 0 ≤ 4*radius B i) (by omega : 0 ≤ -q-1)]

theorem waits_same_scale {B : ℤ} (hB : 0 < B) (i : ℕ) {n m : ℤ} (hnm : n < m) :
    closes B i n < opens B i m := by
  have hr := radius_pos hB i
  unfold closes opens edge
  nlinarith [mul_nonneg (by omega : 0 ≤ 4*radius B i) (by omega : 0 ≤ m-n-1)]

theorem guard_identity (B : ℤ) (i : ℕ) : B * guard B i = 8 * radius B i := by
  unfold guard radius
  rw [pow_succ]
  ring

/-- A coarse edge belongs to the fine column grid. -/
theorem edge_refines {B : ℤ} (evenB : 2 ∣ B) {i j : ℕ} (h : i < j) (n : ℤ) :
    ∃ k : ℤ, edge B j n = edge B i k := by
  obtain ⟨k,hk⟩ := large_radius_multiple evenB h
  exact ⟨2*k*n, by unfold edge; rw [hk]; ring⟩

/-- All finer support during the coarse wait lies beyond its source and
strictly before its parked strip. The same bounds cover a fine restoration
at the right endpoint of the coarse wait. -/
theorem fine_support_bounds {B : ℤ} (hB : 64 ≤ B) (evenB : 2 ∣ B)
    {i j : ℕ} (h : i < j) (n m : ℤ) {t : ℤ}
    (ha : opens B j m < t) (hb : t ≤ closes B j m)
    (ht : t = opens B i n ∨ t = closes B i n) :
    edge B j m ≤ edge B i n - 4 * radius B i ∧
    farLeft B i n + 2 * radius B i < farLeft B j m := by
  have bp : 0 < B := by omega
  have hr := radius_pos bp i
  have hd := delay_mono bp (show i+1 ≤ j by omega)
  change delay B i + 2 * radius B i ≤ delay B j at hd
  have tlo : opens B i n ≤ t := by rcases ht with rfl|rfl <;> simp [closes, hr.le]
  have thi : t ≤ closes B i n := by rcases ht with rfl|rfl <;> simp [closes, hr.le]
  have he : edge B j m < edge B i n := by dsimp [closes,opens] at thi ha; omega
  obtain ⟨k,hk⟩ := edge_refines evenB h m
  have hklt : k < n := by
    rw [hk] at he
    exact (mul_lt_mul_iff_right₀ (by omega : 0 < 4 * radius B i)).mp he
  constructor
  · rw [hk]
    unfold edge
    nlinarith [mul_nonneg (by omega : 0 ≤ 4*radius B i) (by omega : 0 ≤ n-k-1)]
  · have gi : guard B i ≤ radius B i := by
      unfold guard radius
      rw [pow_succ]
      have hp := pow_pos bp i
      nlinarith [mul_nonneg hp.le (by omega : 0 ≤ B-8)]
    have gj : 8 * radius B i ≤ guard B j := by
      unfold radius guard
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by omega : (1:ℤ) ≤ B) (show i+1 ≤ j by omega)) (by decide)
    unfold farLeft closes at *
    omega


theorem delay_lt_radius {B : ℤ} (hB : 64 ≤ B) (i : ℕ) : delay B i < radius B i := by
  have hp := radius_pos (by omega : 0 < B)
  induction i with
  | zero => simpa only [delay] using hp 0
  | succ i ih =>
    change delay B i + 2*radius B i < radius B (i+1)
    rw [radius_succ]
    nlinarith [mul_nonneg (hp i).le (by omega : 0 ≤ B-3)]

def period (B : ℤ) (top : ℕ) := 4 * B * radius B top
def stop (B : ℤ) (top : ℕ) := period B top - 16*radius B top
def back (B : ℤ) (top : ℕ) := period B top - 4*radius B top

theorem far_inside {B : ℤ} (hB : 64 ≤ B) {i top : ℕ} (htop : i ≤ top)
    (n : ℤ) (active : edge B i n ≤ stop B top) :
    farLeft B i n + 2 * radius B i < back B top := by
  have hi := radius_mono (by omega : 1 ≤ B) htop
  have hd := delay_lt_radius hB i
  have hr := radius_pos (by omega : 0 < B) i
  have hg : guard B i ≤ radius B i := by
    unfold guard radius
    rw [pow_succ]
    have hh := pow_pos (by omega : 0 < B) i
    nlinarith [mul_nonneg hh.le (by omega : 0 ≤ B-8)]
  unfold farLeft closes opens back
  unfold stop at active
  omega

theorem delay_even (B : ℤ) (i : ℕ) : Even (delay B i) := by
  induction i with
  | zero => exact ⟨0,rfl⟩
  | succ i ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨q+radius B i,by change delay B i + 2*radius B i = _; rw [hq]; ring⟩

theorem opens_even (B : ℤ) (i : ℕ) (n : ℤ) : Even (opens B i n) := by
  obtain ⟨q,hq⟩ := delay_even B i
  exact ⟨2*radius B i*n+q,by unfold opens edge; rw [hq]; ring⟩

def waitingPulses (B : ℤ) (i : ℕ) (n : ℤ) : List ℤ :=
  (List.range (radius B i).toNat).map fun (k : ℕ) => opens B i n + 2*(k:ℤ)+1

@[simp] theorem length_waitingPulses (B : ℤ) (i : ℕ) (n : ℤ) :
    (waitingPulses B i n).length = (radius B i).toNat := by simp [waitingPulses]

theorem mem_waitingPulses {B : ℤ} (hB : 0 < B) (i : ℕ) (n t : ℤ) :
    t ∈ waitingPulses B i n ↔
      opens B i n < t ∧ t < closes B i n ∧ Odd t := by
  obtain ⟨q,hq⟩ := opens_even B i n
  have hr := radius_pos hB i
  simp only [waitingPulses,List.mem_map,closes]
  constructor
  · rintro ⟨k,hk,rfl⟩
    have hkn := List.mem_range.mp hk
    have hk0 : (0:ℤ) ≤ k := Int.natCast_nonneg k
    refine ⟨by omega,by omega,q+(k:ℤ),?_⟩
    omega
  · rintro ⟨ha,hb,q',hq'⟩
    refine ⟨(q'-q).toNat,List.mem_range.mpr (by omega),by omega⟩

end Superexponential.Smoothing.Schedule
