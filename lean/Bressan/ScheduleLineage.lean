import Bressan.ScheduleCounts

noncomputable section
open scoped Classical
namespace Bressan.Schedule

/-- At any two scales, intersecting source columns are nested. These are
half-open columns, so the conclusion holds even at a vertical grid edge. -/
theorem column_nested {B : ℤ} (bp : 0 < B) {i j : ℕ} (hij : i ≤ j)
    {n m : ℤ} {x : ℝ} (hf : x ∈ sourceColumn B i n) (hc : x ∈ sourceColumn B j m) :
    edge B j m - 4*radius B j ≤ edge B i n - 4*radius B i ∧
    edge B i n ≤ edge B j m := by
  have ⟨fa,fb⟩ := hf
  have ⟨ca,cb⟩ := hc
  change ((edge B i n - 4*radius B i : ℤ) : ℝ) ≤ x at fa
  change x < (edge B i n : ℝ) at fb
  change ((edge B j m - 4*radius B j : ℤ) : ℝ) ≤ x at ca
  change x < (edge B j m : ℝ) at cb
  have lte : edge B j m - 4*radius B j < edge B i n := by exact_mod_cast ca.trans_lt fb
  have ltf : edge B i n - 4*radius B i < edge B j m := by exact_mod_cast fa.trans_lt cb
  have hp : 0 < 4*radius B i := by have := radius_pos bp i; omega
  let q := B^(j-i)
  have hr : radius B j = radius B i*q := radius_refinement _ hij
  have e₁ : edge B j m = 4*radius B i*(q*m) := by unfold edge; rw [hr]; ring
  have e₂ : edge B j m - 4*radius B j = 4*radius B i*(q*m-q) := by rw [e₁,hr]; ring
  have f₂ : edge B i n - 4*radius B i = 4*radius B i*(n-1) := by unfold edge; ring
  rw [e₂] at lte
  rw [f₂,e₁] at ltf
  have hn₁ : q*m-q < n := (mul_lt_mul_iff_right₀ hp).mp lte
  have hn₂ : n-1 < q*m := (mul_lt_mul_iff_right₀ hp).mp ltf
  rw [e₂,f₂,e₁]
  exact ⟨mul_le_mul_of_nonneg_left (by omega) hp.le,mul_le_mul_of_nonneg_left (by omega) hp.le⟩

theorem column_subset {B : ℤ} (bp : 0 < B) {i j : ℕ} (hij : i ≤ j)
    {n m : ℤ} {x : ℝ} (hf : x ∈ sourceColumn B i n) (hc : x ∈ sourceColumn B j m) :
    sourceColumn B i n ⊆ sourceColumn B j m := by
  obtain ⟨hl,hr⟩ := column_nested bp hij hf hc
  exact Set.Ico_subset_Ico (by exact_mod_cast hl) (by exact_mod_cast hr)

theorem column_opens_le {B : ℤ} (bp : 0 < B) {i j : ℕ} (hij : i ≤ j)
    {n m : ℤ} {x : ℝ} (hf : x ∈ sourceColumn B i n) (hc : x ∈ sourceColumn B j m) :
    opens B i n ≤ opens B j m :=
  add_le_add (column_nested bp hij hf hc).2 (delay_mono bp hij)

theorem source_left_of_far {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) :
    edge B i n < farLeft B i n := by
  have hd := delay_nonneg bp i
  have hr := radius_pos bp i
  have hg : 0 ≤ guard B i := by unfold guard; positivity
  unfold farLeft closes opens
  omega

theorem source_outside_park {B : ℤ} (bp : 0 < B) {i : ℕ} {n : ℤ} {x : ℝ}
    (hx : x ∈ sourceColumn B i n) : x ∉ (strips B bp i n).H := by
  intro h
  have ha := h.1
  have hb := hx.2
  change (farLeft B i n : ℝ) ≤ x at ha
  change x < (edge B i n : ℝ) at hb
  have hc : (edge B i n : ℝ) < (farLeft B i n:ℝ) := by exact_mod_cast source_left_of_far bp i n
  linarith

theorem left_subset_source {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) :
    (strips B bp i n).L ⊆ sourceColumn B i n := by
  intro x hx
  have ⟨lo,hi⟩ := hx
  change ((edge B i n - 2*radius B i : ℤ):ℝ) ≤ x at lo
  change x < ((edge B i n - 2*radius B i : ℤ):ℝ) + ((2*radius B i : ℤ):ℝ) at hi
  change ((edge B i n - 4*radius B i : ℤ):ℝ) ≤ x ∧ x < (edge B i n:ℝ)
  have hp : (0:ℝ) < radius B i := by exact_mod_cast radius_pos bp i
  push_cast at *
  exact ⟨by linarith,by linarith⟩

namespace Ticket

theorem key_injective_on {B : ℤ} (bp : 0 < B) (ev : 2 ∣ B) {top : ℕ}
    {a b : Ticket} (ha : a ∈ population B top) (hb : b ∈ population B top)
    (eq : a.key B top = b.key B top) : a = b := by
  have h₁ := (key_order bp ha hb).mp eq.le
  have h₂ := (key_order bp hb ha).mp eq.ge
  have ht : a.time B = b.time B := by omega
  have hr : a.rank top = b.rank top := by omega
  cases a <;> cases b <;> simp only [time,rank] at ht hr
  case shear.shear => congr 1
  case shear.opening => omega
  case opening.shear => omega
  case shear.restore i n =>
    have := ((mem_columns bp top i n).mp ((mem_restore ..).mp hb)).1
    omega
  case restore.shear i n t =>
    have := ((mem_columns bp top i n).mp ((mem_restore ..).mp ha)).1
    omega
  case opening.opening =>
    obtain ⟨h,h'⟩ := distinct_open_times bp ev ht
    congr 1
  case opening.restore i n i' n' =>
    have := ((mem_columns bp top i' n').mp ((mem_restore ..).mp hb)).1
    omega
  case restore.opening i n i' n' =>
    have := ((mem_columns bp top i n).mp ((mem_restore ..).mp ha)).1
    omega
  case restore.restore i n i' n' =>
    have he : i = i' := by exact_mod_cast hr
    subst i'
    unfold closes at ht
    obtain ⟨_,h⟩ := distinct_open_times bp ev (add_right_cancel ht)
    congr 1

theorem diary_strict {B : ℤ} (bp : 0 < B) (ev : 2 ∣ B) (top : ℕ) :
    (diary B top).Pairwise (fun a b => key B top a < key B top b) := by
  have h := (diary_nodup B top).and (diary_sorted B top)
  exact h.imp_of_mem (fun {a b} ha hb ⟨hne,hle⟩ =>
    lt_of_le_of_ne hle (fun eq => hne (key_injective_on bp ev ((mem_diary ..).mp ha)
      ((mem_diary ..).mp hb) eq)))

theorem time_mono {B : ℤ} (bp : 0 < B) {top : ℕ} {a b : Ticket}
    (ha : a ∈ population B top) (hb : b ∈ population B top)
    (hk : a.key B top ≤ b.key B top) : a.time B ≤ b.time B := by
  have h := (key_order bp ha hb).mp hk
  omega

/-- An opening later than a completed column either contains the entire
completed column or misses it; in the former case its scale is larger. -/
theorem later_column {B : ℤ} (bp : 0 < B) {top i j : ℕ} {n m : ℤ}
    (later : (opening i n).key B top < (opening j m).key B top)
    {x : ℝ} (hxi : x ∈ sourceColumn B i n) (hxj : x ∈ sourceColumn B j m) :
    i < j ∧ sourceColumn B i n ⊆ sourceColumn B j m := by
  have tlt : opens B i n < opens B j m := by
    unfold key rank time at later
    exact (mul_lt_mul_iff_left₀ (by positivity : 0 < (top:ℤ)+3)).mp (lt_of_add_lt_add_right later)
  have hij : i < j := by
    by_contra! h
    exact (not_le_of_gt tlt) (column_opens_le bp h hxj hxi)
  exact ⟨hij,column_subset bp hij.le hxi hxj⟩

/-- An already rotated point lies to the left of every subsequent pulse and
of every subsequently opened parking region. -/
theorem past_source {B : ℤ} (bp : 0 < B) {top i : ℕ} {n : ℤ} {a : Ticket}
    (ho : opening i n ∈ population B top) (ha : a ∈ population B top)
    (later : (opening i n).key B top ≤ a.key B top) {x : ℝ}
    (hx : x ∈ sourceColumn B i n) : x < (a.time B : ℝ) := by
  have h := time_mono bp ho ha later
  change opens B i n ≤ time B a at h
  have he : edge B i n ≤ a.time B := by
    have hd := delay_nonneg bp i
    unfold opens at h
    omega
  exact lt_of_lt_of_le hx.2 (by exact_mod_cast he)

end Ticket
end Bressan.Schedule
