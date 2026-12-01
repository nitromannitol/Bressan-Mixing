import Superexponential.Smoothing.BandsColor
import Superexponential.Smoothing.BandsTiming
import Superexponential.Smoothing.ScheduleEndpoint

/-! Adapted from `lean/Bressan/BandsOperations.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open scoped Classical
namespace Superexponential.Smoothing.Bands
open Superexponential.Smoothing.StripExchange
open Superexponential.Smoothing.Schedule (Strips Confined)
open Superexponential.Smoothing.Schedule.Ticket (shear opening restore Section pulseProjection)

def strips (B : ℤ) (bp : 0 < B) (i : ℕ) (n : ℤ) : Strips where
  left := ((edge B i n-fine B i:ℤ):ℝ)
  far := ((edge B i n+width B i:ℤ):ℝ)
  width := (fine B i:ℝ)
  width_pos := by unfold fine; exact_mod_cast (show 0<4*r B i by have:=rpos bp i; omega)
  apart := by exact_mod_cast (show edge B i n-fine B i+fine B i ≤ edge B i n+width B i by have:=wpos bp i; omega)

@[simp] theorem strips_L {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) : (strips B bp i n).L = L B i n := by
  unfold Strips.L strips L; congr 1; push_cast; ring
@[simp] theorem strips_H {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) : (strips B bp i n).H = H B i n := by
  unfold Strips.H strips H width fine; congr 1; push_cast; ring

def footprint (B : ℤ) (i : ℕ) (n : ℤ) : Set ℝ :=
  Set.Ico (left B i n:ℝ) ((edge B i n+12*r B i:ℤ):ℝ)
theorem source_foot {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) : source B i n ⊆ footprint B i n := by
  apply Set.Ico_subset_Ico_right
  exact_mod_cast (show edge B i n ≤ edge B i n+12*r B i by have := rpos bp i; omega)
theorem strips_foot {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) : (strips B bp i n).active ⊆ footprint B i n := by
  unfold Strips.active
  rw [strips_L,strips_H]
  apply Set.union_subset ((left_sub bp i n).trans (source_foot bp i n))
  apply Set.Ico_subset_Ico_left
  exact_mod_cast (show left B i n ≤ edge B i n+width B i by unfold left; have:=wpos bp i; omega)

theorem disjoint_middle {B : ℤ} (hB : 8 ≤ B) (mult : 4 ∣ B) {i j : ℕ} {n m t : ℤ}
    (lo : u B j m < t) (hi : t < v B j m) (ht : t = u B i n ∨ t = v B i n) :
    Disjoint (strips B (by omega) j m).active (footprint B i n) := by
  obtain ⟨a,b⟩ := gap_bounds hB mult lo hi ht
  unfold Strips.active
  rw [strips_L,strips_H]
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases hx with hx|hx
  · have h₁ : x < (edge B j m:ℝ) := hx.2
    have h₂ : ((edge B i n-width B i:ℤ):ℝ) ≤ x := hy.1
    exact (not_lt_of_ge ((by exact_mod_cast a : (edge B j m:ℝ) ≤ ((edge B i n-width B i:ℤ):ℝ)).trans h₂)) h₁
  · have h₁ : ((edge B j m+width B j:ℤ):ℝ) ≤ x := hx.1
    have h₂ : x < ((edge B i n+12*r B i:ℤ):ℝ) := hy.2
    exact (not_lt_of_ge ((by exact_mod_cast b : ((edge B i n+12*r B i:ℤ):ℝ) ≤ ((edge B j m+width B j:ℤ):ℝ)).trans h₁)) h₂

def pulse (B : ℤ) (top : ℕ) (t : ℤ) : Pt → Pt :=
  Strips.vertical (Strips.pulse t (P B top) ((2*B:ℤ):ℝ))
def both (B : ℤ) (bp : 0 < B) (i : ℕ) (n : ℤ) : Pt → Pt :=
  Strips.vertical ((strips B bp i n).adjustment (kick B i:ℝ))
def exchange (B : ℤ) (bp : 0 < B) (i : ℕ) (n : ℤ) : Pt → Pt :=
  (strips B bp i n).exchange

def render (B : ℤ) (bp : 0 < B) (top : ℕ) (A : Finset (ℕ × ℤ)) : Ticket → List (Event Pt)
  | .shear t => [.shear (pulse B top t)]
  | .opening i n => if park B top i n then
      [.other (quarter B i n),.other (if (i,n) ∈ A then both B bp i n else exchange B bp i n)]
    else [.other (F B i n)]
  | .restore i n => if (i,n) ∈ A then [] else [.other (exchange B bp i n)]

def exec (B : ℤ) (bp : 0 < B) (top : ℕ) (A : Finset (ℕ × ℤ)) (w : List Ticket) (p : Pt) :=
  run (w.flatMap (render B bp top A)) p

theorem run_append {X : Type} (a b : List (Event X)) (p : X) :
    run (a++b) p = run b (run a p) := by simp [run]
theorem exec_append {B : ℤ} (bp : 0 < B) (top : ℕ) (A : Finset (ℕ × ℤ)) (w w' : List Ticket) (p : Pt) :
    exec B bp top A (w++w') p = exec B bp top A w' (exec B bp top A w p) := by simp [exec,run_append]
theorem spatial_render {B : ℤ} (bp : 0 < B) (top : ℕ) (A : Finset (ℕ × ℤ)) {a : Ticket}
    {i : ℕ} {n : ℤ} (ha : Spatial i n a) {e : Event Pt} (he : e ∈ render B bp top A a) :
    ∃ f, e = Event.other f ∧ Confined (Prod.fst ⁻¹' footprint B i n) f := by
  have ssub := Set.preimage_mono (f:=Prod.fst (β:=ℝ)) (strips_foot bp i n)
  have csub := Set.preimage_mono (f:=Prod.fst (β:=ℝ)) (source_foot bp i n)
  have hex := ((strips B bp i n).exchange_confined (Y:=ℝ)).mono ssub
  have hboth := ((strips B bp i n).adjustment_confined (kick B i:ℝ)).mono ssub
  rcases ha with rfl|rfl
  · by_cases parkH : park B top i n
    · by_cases h : (i,n) ∈ A
      · simp [render,parkH,h] at he
        rcases he with rfl|rfl
        · exact ⟨_,rfl,(quarter_column bp i n).mono csub⟩
        · exact ⟨_,rfl,hboth⟩
      · simp [render,parkH,h] at he
        rcases he with rfl|rfl
        · exact ⟨_,rfl,(quarter_column bp i n).mono csub⟩
        · exact ⟨_,rfl,hex⟩
    · simp [render,parkH] at he; exact ⟨_,he,(F_confined bp i n).mono csub⟩
  · by_cases h : (i,n) ∈ A
    · simp [render,h] at he
    · simp [render,h] at he; exact ⟨_,he,hex⟩

theorem render_count {B : ℤ} (bp : 0 < B) (top : ℕ) (A : Finset (ℕ × ℤ)) (w : List Ticket) :
    Superexponential.Smoothing.Schedule.shearCount (w.flatMap (render B bp top A)) = (w.filterMap pulseProjection).length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | shear t => simp [render,Superexponential.Smoothing.Schedule.shearCount,pulseProjection,ih]
    | opening i n => by_cases h : park B top i n <;> simp [render,h,Superexponential.Smoothing.Schedule.shearCount,pulseProjection,ih]
    | restore i n => by_cases h : (i,n) ∈ A <;> simp [render,h,Superexponential.Smoothing.Schedule.shearCount,pulseProjection,ih]

end Superexponential.Smoothing.Bands
