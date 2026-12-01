import Superexponential.Smoothing.ScheduleDiary

/-! Adapted from `lean/Bressan/ScheduleSections.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open scoped Classical
namespace Superexponential.Smoothing.Schedule.Ticket

/-- A pair of marked positions in a chronological list. The abstract list
lemma also records which actions may lie on either side of the pair. -/
structure Section (α : Type) (key : α → ℤ) (w : List α) (l r : α) where
  pre : List α
  mid : List α
  post : List α
  split : w = pre ++ l :: (mid ++ r :: post)
  outside : ∀ a ∈ pre ++ mid ++ post, a ≠ l ∧ a ≠ r
  pre_le : ∀ a ∈ pre, key a ≤ key l
  mid_bounds : ∀ a ∈ mid, key l ≤ key a ∧ key a ≤ key r
  post_ge : ∀ a ∈ post, key r ≤ key a

theorem section_exists {α : Type} (key : α → ℤ) {w : List α} (nd : w.Nodup)
    (ord : w.Pairwise (fun a b => key a ≤ key b))
    {l r : α} (hl : l ∈ w) (hr : r ∈ w) (lt : key l < key r) :
    Nonempty (Section α key w l r) := by
  obtain ⟨pre,tail,rfl⟩ := List.append_of_mem hl
  have prele : ∀ a ∈ pre, key a ≤ key l :=
    fun a ha => (List.pairwise_append.mp ord).2.2 a ha l (by simp)
  have hrt : r ∈ tail := by
    simp only [List.mem_append,List.mem_cons] at hr
    rcases hr with hp|eq|ht
    · have := prele r hp; omega
    · subst r; omega
    · exact ht
  obtain ⟨mid,post,rfl⟩ := List.append_of_mem hrt
  have ord₁ := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1)
  have ord₂ := List.pairwise_append.mp ord₁.2
  have hn := nd
  simp only [List.nodup_append,List.nodup_cons,List.mem_append,List.mem_cons,
    not_or] at hn
  refine ⟨⟨pre,mid,post,rfl,?_,prele,?_,?_⟩⟩
  · intro a ha
    simp only [List.mem_append] at ha
    constructor <;> rintro rfl <;> grind [List.disjoint_left]
  · intro a ha
    exact ⟨ord₁.1 a (by simp [ha]),ord₂.2.2 a ha r (by simp)⟩
  · exact (List.pairwise_cons.mp ord₂.2.1).1

theorem scheduled_section {B : ℤ} (bp : 0 < B) {top j : ℕ} {m : ℤ}
    (hc : (j,m) ∈ columns B top) :
    Nonempty (Section Ticket (key B top) (diary B top) (.opening j m) (.restore j m)) := by
  have ho := (mem_opening ..).mpr hc
  have hr := (mem_restore ..).mpr hc
  refine section_exists _ (diary_nodup ..) (diary_sorted ..) ((mem_diary ..).mpr ho)
    ((mem_diary ..).mpr hr) (lt_of_not_ge ?_)
  intro contra
  have := (key_order bp hr ho).mp contra
  have := radius_pos bp j
  simp only [time,closes] at *
  omega

def pulseProjection : Ticket → Option ℤ
  | shear t => some t
  | _ => none

@[simp] theorem pulse_mem {t : ℤ} {w : List Ticket} :
    t ∈ w.filterMap pulseProjection ↔ shear t ∈ w := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨a,ha,h⟩
    cases a <;> simp_all [pulseProjection]
  · exact fun h => ⟨_,h,rfl⟩

theorem complete_middle_pulses {B : ℤ} (bp : 0 < B) {top j : ℕ} {m : ℤ}
    (hc : (j,m) ∈ columns B top)
    (s : Section Ticket (key B top) (diary B top) (.opening j m) (.restore j m)) :
    (s.mid.filterMap pulseProjection).Perm (waitingPulses B j m) := by
  have nd := diary_nodup B top
  rw [s.split] at nd
  have ndmid : s.mid.Nodup :=
    (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2).1
  have hpnd : (s.mid.filterMap pulseProjection).Nodup :=
    ndmid.filterMap (by intro a b x ha hb; cases a <;> cases b <;> simp_all [pulseProjection])
  have hrnd : (waitingPulses B j m).Nodup := (List.nodup_range).map (by
    intro a b hab
    change opens B j m + 2*(a:ℤ)+1 = opens B j m + 2*(b:ℤ)+1 at hab
    omega)
  rw [List.perm_ext_iff_of_nodup hpnd hrnd]
  intro t
  rw [pulse_mem,mem_waitingPulses bp]
  have ⟨htop,hpos,hstop⟩ := (mem_columns bp top j m).mp hc
  have ho := (mem_opening ..).mpr hc
  have hr := (mem_restore ..).mpr hc
  constructor
  · intro ht
    have hp : shear t ∈ population B top := (mem_diary ..).mp (by rw [s.split]; simp [ht])
    obtain ⟨lo,hi⟩ := s.mid_bounds _ ht
    exact ⟨(between_shear bp hc hp lo hi).1,(between_shear bp hc hp lo hi).2,
      ((mem_shear ..).mp hp).2⟩
  · rintro ⟨lo,hi,odd⟩
    have start₁ : 0 ≤ opens B j m := by
      have hrj := radius_pos bp j
      have hd := delay_nonneg bp j
      unfold opens edge
      positivity
    have end₁ : closes B j m ≤ lastTime B top := by
      have hdel := delay_mono bp htop
      have hrad := radius_mono (by omega : 1 ≤ B) htop
      unfold lastTime closes opens
      simp only [edge,mul_zero,zero_add]
      unfold edge at hstop
      omega
    have hp := (mem_shear B top t).mpr ⟨⟨by omega,by omega⟩,odd⟩
    have hfull := (mem_diary ..).mpr hp
    rw [s.split] at hfull
    simp only [List.mem_append,List.mem_cons] at hfull
    rcases hfull with ha|ha|ha|ha|ha
    · have hh := (key_order bp hp ho).mp (s.pre_le _ ha)
      simp only [time] at hh
      omega
    · cases ha
    · exact ha
    · cases ha
    · have hh := (key_order bp hr hp).mp (s.post_ge _ ha)
      simp only [time] at hh
      omega

end Superexponential.Smoothing.Schedule.Ticket
