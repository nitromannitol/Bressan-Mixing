import Mathlib.Tactic
import Superexponential.Smoothing.Exchange

/-! Adapted from `lean/Bressan/ScheduleMaps.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open scoped Classical
namespace Superexponential.Smoothing.Schedule

/-- Two equal horizontal intervals, in the coordinates of the paper. -/
structure Strips where
  left : ℝ
  far : ℝ
  width : ℝ
  width_pos : 0 < width
  apart : left + width ≤ far

namespace Strips

variable (s : Strips)

def L := Set.Ico s.left (s.left+s.width)
def H := Set.Ico s.far (s.far+s.width)
def active := s.L ∪ s.H

def swap (x : ℝ) := if x ∈ s.L then x + (s.far-s.left) else
  if x ∈ s.H then x - (s.far-s.left) else x

theorem exclusive {x : ℝ} (hx : x ∈ s.L) : x ∉ s.H := by
  intro h
  obtain ⟨_,hb⟩ := hx
  obtain ⟨ha,_⟩ := h
  linarith [s.apart]

theorem left_swap {x : ℝ} (hx : x ∈ s.L) :
    s.swap x = x+(s.far-s.left) ∧ s.swap x ∈ s.H := by
  have ⟨ha,hb⟩ := hx
  simp only [swap, if_pos hx, true_and]
  exact ⟨by linarith,by linarith⟩

theorem far_swap {x : ℝ} (hx : x ∈ s.H) :
    s.swap x = x-(s.far-s.left) ∧ s.swap x ∈ s.L := by
  have hn : x ∉ s.L := fun h => s.exclusive h hx
  have ⟨ha,hb⟩ := hx
  simp only [swap, if_neg hn, if_pos hx, true_and]
  exact ⟨by linarith,by linarith⟩

theorem swap_involution (x : ℝ) : s.swap (s.swap x) = x := by
  by_cases hl : x ∈ s.L
  · obtain ⟨h1,h2⟩ := s.left_swap hl
    rw [(s.far_swap h2).1,h1]; ring
  by_cases hh : x ∈ s.H
  · obtain ⟨h1,h2⟩ := s.far_swap hh
    rw [(s.left_swap h2).1,h1]; ring
  simp [swap, hl, hh]

variable {Y : Type*} [AddCommGroup Y]

def exchange (p : ℝ × Y) : ℝ × Y := (s.swap p.1, p.2)

def adjustment (d : Y) (x : ℝ) := if x ∈ s.L then d else if x ∈ s.H then -d else 0

def vertical (f : ℝ → Y) (p : ℝ × Y) : ℝ × Y := (p.1,p.2+f p.1)

def pulse (t back : ℝ) (d : Y) (x : ℝ) := if t < x ∧ x < back then d else 0

omit [AddCommGroup Y] in
theorem exchange_involution (p : ℝ × Y) : s.exchange (s.exchange p) = p := by
  simp [exchange,s.swap_involution]

theorem local_shear (t back : ℝ) (d : Y) (hl : s.left+s.width ≤ t)
    (hf : t < s.far) (hb : s.far+s.width ≤ back) (p : ℝ × Y) :
    s.exchange (vertical (pulse t back d) (s.exchange p)) =
      vertical (pulse t back d) (vertical (s.adjustment d) p) := by
  rcases p with ⟨x,y⟩
  simp only [exchange,vertical,s.swap_involution,Prod.mk.injEq,true_and]
  have inactive {z : ℝ} (hz : z ∈ s.L) : ¬ (t < z ∧ z < back) := by
    obtain ⟨_,hz'⟩ := hz
    intro ht
    linarith [ht.1]
  have on {z : ℝ} (hz : z ∈ s.H) : t < z ∧ z < back := by
    obtain ⟨ha,hz'⟩ := hz
    exact ⟨by linarith,by linarith⟩
  by_cases h : x ∈ s.L
  · simp [pulse,adjustment,h,inactive h,on (s.left_swap h).2]
  by_cases hh : x ∈ s.H
  · simp [pulse,adjustment,h,hh,on hh,inactive (s.far_swap hh).2]
  simp [adjustment,swap,h,hh]

theorem vertical_commute (f g : ℝ → Y) (p : ℝ × Y) :
    vertical f (vertical g p) = vertical g (vertical f p) := by
  simp [vertical, add_right_comm]

end Strips

/-- The map may rearrange its indicated region, and fixes the exterior. -/
def Confined {X : Type*} (A : Set X) (f : X → X) :=
  Set.MapsTo f A A ∧ ∀ x ∉ A, f x = x

theorem commute_disjoint {X : Type*} {A B : Set X} {f g : X → X}
    (hf : Confined A f) (hg : Confined B g) (hab : Disjoint A B) :
    Function.Commute f g := by
  intro x
  by_cases ha : x ∈ A
  · rw [hg.2 x (fun h => Set.disjoint_left.mp hab ha h),
        hg.2 (f x) (fun h => Set.disjoint_left.mp hab (hf.1 ha) h)]
  by_cases hb : x ∈ B
  · rw [hf.2 x ha,hf.2 (g x) (fun h => Set.disjoint_left.mp hab h (hg.1 hb))]
  simp [hf.2 x ha,hg.2 x hb]

theorem Strips.exchange_confined {Y : Type*} [AddCommGroup Y] (s : Strips) :
    Confined (Prod.fst ⁻¹' s.active) (s.exchange (Y := Y)) := by
  constructor
  · rintro ⟨x,y⟩ (h|h)
    · exact Or.inr (s.left_swap h).2
    · exact Or.inl (s.far_swap h).2
  · rintro ⟨x,y⟩ h
    have hl : x ∉ s.L := fun a => h (Or.inl a)
    have hh : x ∉ s.H := fun a => h (Or.inr a)
    simp [Strips.exchange,Strips.swap,hl,hh]

theorem Strips.adjustment_confined {Y : Type*} [AddCommGroup Y] (s : Strips) (d : Y) :
    Confined (Prod.fst ⁻¹' s.active) (Strips.vertical (s.adjustment d)) := by
  constructor
  · intro p h
    exact h
  · rintro ⟨x,y⟩ h
    have hl : x ∉ s.L := fun a => h (Or.inl a)
    have hh : x ∉ s.H := fun a => h (Or.inr a)
    simp [Strips.vertical,Strips.adjustment,hl,hh]

end Superexponential.Smoothing.Schedule
