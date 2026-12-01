import Superexponential.Smoothing.BandsCalendar

/-! Adapted from `lean/Bressan/BandsTiming.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
namespace Superexponential.Smoothing.Bands
open Superexponential.Smoothing.Schedule.Ticket (shear opening restore Section)

def Spatial (i : ℕ) (n : ℤ) (a : Ticket) := a = opening i n ∨ a = restore i n

theorem spatial_time {B : ℤ} {i : ℕ} {n : ℤ} {a : Ticket} (ha : Spatial i n a) :
    time B a = u B i n ∨ time B a = v B i n := by rcases ha with rfl|rfl <;> simp [time]
theorem wait_pos {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) : u B i n < v B i n := by
  have := rpos bp i; unfold u v; omega

theorem spatial_unique {B : ℤ} (bp : 0 < B) (mult : 4 ∣ B) {i j : ℕ} {n m : ℤ}
    {a b : Ticket} (ha : Spatial i n a) (hb : Spatial j m b)
    (eq : time B a = time B b) : a = b := by
  have sa := spatial_time (B:=B) ha
  have sb := spatial_time (B:=B) hb
  have wa := wait_pos bp i n
  have wb := wait_pos bp j m
  have h : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · have := coarse_outside bp mult h n m sb; omega
    · exact h
    · have := coarse_outside bp mult h m n sa; omega
  subst j
  have hn : n = m := by
    rcases lt_trichotomy n m with h|h|h
    · have := same_before (B:=B) bp i h; omega
    · exact h
    · have := same_before (B:=B) bp i h; omega
  subst m
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all [time]

theorem all_times_unique {B : ℤ} (bp : 0 < B) (mult : 4 ∣ B) {top : ℕ} {a b : Ticket}
    (ha : a ∈ population B top) (hb : b ∈ population B top) (eq : time B a = time B b) : a = b := by
  have noMixed {t : ℤ} {i : ℕ} {n : ℤ} {c : Ticket} (h : Spatial i n c)
      (hs : shear t ∈ population B top) (he : t = time B c) : False := by
    have ⟨z,hz⟩ := ((mem_shear ..).mp hs).2
    have ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := times_even B i n
    have hh := spatial_time (B:=B) h
    omega
  cases a <;> cases b
  case shear.shear => congr 1
  case shear.opening => exact (noMixed (Or.inl rfl) ha eq).elim
  case shear.restore => exact (noMixed (Or.inr rfl) ha eq).elim
  case opening.shear => exact (noMixed (Or.inl rfl) hb eq.symm).elim
  case restore.shear => exact (noMixed (Or.inr rfl) hb eq.symm).elim
  case opening.opening => exact spatial_unique bp mult (Or.inl rfl) (Or.inl rfl) eq
  case opening.restore => exact spatial_unique bp mult (Or.inl rfl) (Or.inr rfl) eq
  case restore.opening => exact spatial_unique bp mult (Or.inr rfl) (Or.inl rfl) eq
  case restore.restore => exact spatial_unique bp mult (Or.inr rfl) (Or.inr rfl) eq

theorem strict {B : ℤ} (bp : 0 < B) (mult : 4 ∣ B) (top : ℕ) :
    (diary B top).Pairwise (fun a b => time B a < time B b) :=
  ((nodup B top).and (sorted B top)).imp_of_mem fun {_ _} ha hb ⟨hne,hle⟩ =>
    lt_of_le_of_ne hle (fun eq => hne (all_times_unique bp mult ((mem_diary ..).mp ha) ((mem_diary ..).mp hb) eq))

theorem bracket {B : ℤ} (bp : 0 < B) {top i : ℕ} {n : ℤ} (h : (i,n) ∈ parked B top) :
    Nonempty (Section Ticket (time B) (diary B top) (opening i n) (restore i n)) :=
  Superexponential.Smoothing.Schedule.Ticket.section_exists _ (nodup ..) (sorted ..)
    ((mem_diary ..).mpr ((mem_open ..).mpr ((mem_park ..).mp h).1))
    ((mem_diary ..).mpr ((mem_restore ..).mpr h)) (wait_pos bp i n)

theorem bracket_inside {B : ℤ} (bp : 0 < B) (mult : 4 ∣ B) {top i : ℕ} {n : ℤ}
    (ph : (i,n) ∈ parked B top)
    (s : Section Ticket (time B) (diary B top) (opening i n) (restore i n))
    {a : Ticket} (ha : a ∈ s.mid) : u B i n < time B a ∧ time B a < v B i n := by
  have ap : a ∈ population B top := (mem_diary ..).mp (by rw [s.split]; simp [ha])
  have ⟨h₁,h₂⟩ := s.mid_bounds a ha
  have ⟨n₁,n₂⟩ := s.outside a (by simp [ha])
  have ho := (mem_open ..).mpr ((mem_park ..).mp ph).1
  have hr := (mem_restore ..).mpr ph
  exact ⟨lt_of_le_of_ne h₁ (fun eq => n₁ (all_times_unique bp mult ap ho eq.symm)),
    lt_of_le_of_ne h₂ (fun eq => n₂ (all_times_unique bp mult ap hr eq))⟩

theorem bracket_pulses {B : ℤ} (bp : 0 < B) (mult : 4 ∣ B) {top i : ℕ} {n : ℤ}
    (ph : (i,n) ∈ parked B top)
    (s : Section Ticket (time B) (diary B top) (opening i n) (restore i n)) :
    (s.mid.filterMap Superexponential.Smoothing.Schedule.Ticket.pulseProjection).Perm (midpoints B i n) := by
  have nd := nodup B top
  rw [s.split] at nd
  have ndmid := (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2).1
  have pn := ndmid.filterMap (f:=Superexponential.Smoothing.Schedule.Ticket.pulseProjection) (by
    intro a b x ha hb; cases a <;> cases b <;> simp_all [Superexponential.Smoothing.Schedule.Ticket.pulseProjection])
  have rn : (midpoints B i n).Nodup := List.nodup_range.map (by
    intro a b eq; change u B i n+2*(a:ℤ)+1 = u B i n+2*(b:ℤ)+1 at eq; omega)
  rw [List.perm_ext_iff_of_nodup pn rn]
  intro t
  rw [Superexponential.Smoothing.Schedule.Ticket.pulse_mem,mem_midpoints bp]
  constructor
  · intro hm
    have hp : shear t ∈ population B top := (mem_diary ..).mp (by rw [s.split]; simp [hm])
    exact ⟨(bracket_inside bp mult ph s hm).1,(bracket_inside bp mult ph s hm).2,((mem_shear ..).mp hp).2⟩
  · rintro ⟨lo,hi,odd⟩
    have ⟨hc,hp⟩ := (mem_park ..).mp ph
    have ⟨_,hn,_⟩ := (mem_cols bp top i n).mp hc
    have hr := rpos bp i
    have hw := wpos bp i
    have he : 0 ≤ edge B i n := mul_nonneg hw.le (by omega)
    have inP : 1 ≤ t ∧ t ≤ P B top := by unfold park width at hp; dsimp only [u,v] at lo hi; omega
    have hmem := (mem_diary ..).mpr ((mem_shear ..).mpr ⟨inP,odd⟩)
    rw [s.split] at hmem
    simp only [List.mem_append,List.mem_cons] at hmem
    rcases hmem with hp|hp|hm|hp|hp
    · have : t ≤ u B i n := s.pre_le _ hp; omega
    · cases hp
    · exact hm
    · cases hp
    · have : v B i n ≤ t := s.post_ge _ hp; omega

end Superexponential.Smoothing.Bands
