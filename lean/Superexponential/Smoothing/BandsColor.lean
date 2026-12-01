import Superexponential.Smoothing.BandsCalendar
import Superexponential.Smoothing.ScheduleMaps

/-! Adapted from `lean/Bressan/BandsColor.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open scoped Classical
namespace Superexponential.Smoothing.Bands
open Superexponential.Smoothing.Schedule (Strips Confined)

abbrev Pt := ℝ × ℝ
def stripe (half : ℝ) (y : ℝ) := Even ⌊y/half⌋
def fine (B : ℤ) (i : ℕ) := 4*r B i
def kick (B : ℤ) (i : ℕ) := B*fine B i
def left (B : ℤ) (i : ℕ) (n : ℤ) := edge B i n - width B i
def source (B : ℤ) (i : ℕ) (n : ℤ) : Set ℝ := Set.Ico (left B i n:ℝ) (edge B i n:ℝ)
def offGrid (x : ℝ) := ∀ k : ℤ, x ≠ k
def good (p : Pt) := offGrid p.1 ∧ offGrid p.2
def row (w : ℤ) (y : ℝ) := ⌊y/(w:ℝ)⌋
def rowBase (w : ℤ) (y : ℝ) := row w y*w

theorem next_half (B : ℤ) (i : ℕ) : fine B (i+1) = kick B i := by
  unfold kick fine r; rw [pow_succ]; ring

theorem off_add {x : ℝ} (h : offGrid x) (a : ℤ) : offGrid (x+a) := by
  intro k eq; exact h (k-a) (by push_cast; linarith)
theorem off_sub {x : ℝ} (h : offGrid x) (a : ℤ) : offGrid ((a:ℝ)-x) := by
  intro k eq; exact h (a-k) (by push_cast; linarith)

theorem stripe_flip {c y : ℝ} (hc : 0 < c) : stripe c (y+c) ↔ ¬ stripe c y := by
  unfold stripe
  rw [add_div,div_self hc.ne',Int.floor_add_one]
  rw [Int.even_iff,Int.even_iff]; omega

theorem band_periodic {c y : ℝ} (hc : 0 < c) (m : ℤ) : stripe c (y+2*c*m) ↔ stripe c y := by
  have h : (y+2*c*m)/c = y/c+((2*m:ℤ):ℝ) := by push_cast; field_simp
  unfold stripe
  rw [h,Int.floor_add_intCast,Int.even_iff,Int.even_iff]
  omega

theorem row_range {w : ℤ} (hw : 0 < w) (y : ℝ) :
    (rowBase w y : ℝ) ≤ y ∧ y < (rowBase w y:ℝ)+w := by
  have h : (0:ℝ) < w := by exact_mod_cast hw
  have a := (le_div_iff₀ h).mp (Int.floor_le (y/(w:ℝ)))
  have b := (div_lt_iff₀ h).mp (Int.lt_floor_add_one (y/(w:ℝ)))
  unfold rowBase row; push_cast; exact ⟨a, by linarith⟩

theorem block_floor {w K : ℤ} (hw : 0 < w) (hK : 0 < K) (j : ℤ) (y : ℝ)
    (lo : ((j*w:ℤ):ℝ) ≤ y) (hi : y < ((j*w:ℤ):ℝ)+(w:ℝ)) :
    ⌊y/((K*w:ℤ):ℝ)⌋ = j/K := by
  have rem := Int.emod_nonneg j hK.ne'
  have rem' := Int.emod_lt_of_pos j hK
  have div := Int.mul_ediv_add_emod j K
  have l : (j/K)*K ≤ j := by rw [mul_comm]; omega
  have h : j+1 ≤ (j/K+1)*K := by rw [add_mul,one_mul,mul_comm (j/K) K]; omega
  have ll := mul_le_mul_of_nonneg_right l hw.le
  have hh := mul_le_mul_of_nonneg_right h hw.le
  have pos : (0:ℝ) < ((K*w:ℤ):ℝ) := by exact_mod_cast mul_pos hK hw
  apply Int.floor_eq_iff.mpr
  constructor
  · apply (le_div_iff₀ pos).mpr
    have q : (((j/K)*K*w:ℤ):ℝ) ≤ ((j*w:ℤ):ℝ) := by exact_mod_cast ll
    push_cast at *; linarith
  · apply (div_lt_iff₀ pos).mpr
    have q : (((j+1)*w:ℤ):ℝ) ≤ (((j/K+1)*K*w:ℤ):ℝ) := by exact_mod_cast hh
    push_cast at *; linarith

theorem fine_lower_half {B : ℤ} (bp : 0 < B) (i : ℕ) (y : ℝ) :
    stripe (fine B i:ℝ) y ↔ y < (rowBase (width B i) y:ℝ)+(fine B i:ℝ) := by
  let j := row (width B i) y
  have hw := wpos bp i
  have hc : (0:ℝ) < fine B i := by unfold fine; exact_mod_cast (show 0<4*r B i by have:=rpos bp i; omega)
  have he : width B i=2*fine B i := by unfold width fine; ring
  have ⟨l,h⟩ := row_range hw y
  change ((j*width B i:ℤ):ℝ) ≤ y at l
  change y < ((j*width B i:ℤ):ℝ)+(width B i:ℝ) at h
  change Even ⌊y/(fine B i:ℝ)⌋ ↔ y < ((j*width B i:ℤ):ℝ)+(fine B i:ℝ)
  rw [he] at *
  push_cast at *
  by_cases low : y < (j:ℝ)*(2*(fine B i:ℝ))+(fine B i:ℝ)
  · have eq : ⌊y/(fine B i:ℝ)⌋ = 2*j := by
      apply Int.floor_eq_iff.mpr
      constructor
      · apply (le_div_iff₀ hc).mpr; push_cast; linarith
      · apply (div_lt_iff₀ hc).mpr; push_cast; linarith
    simp [eq,low]
  · have eq : ⌊y/(fine B i:ℝ)⌋ = 2*j+1 := by
      apply Int.floor_eq_iff.mpr
      constructor
      · apply (le_div_iff₀ hc).mpr; push_cast; linarith
      · apply (div_lt_iff₀ hc).mpr; push_cast; linarith
    simp [eq,low]

def quarter (B : ℤ) (i : ℕ) (n : ℤ) (p : Pt) : Pt :=
  if p.1 ∈ source B i n ∧ good p then
    let e := edge B i n
    let l := left B i n
    let b := rowBase (width B i) p.2
    if stripe (kick B i:ℝ) p.2 then (p.2+((l-b:ℤ):ℝ),((b+e:ℤ):ℝ)-p.1)
      else (((e+b:ℤ):ℝ)-p.2,p.1+((b-l:ℤ):ℝ))
  else p

def L (B : ℤ) (i : ℕ) (n : ℤ) : Set ℝ := Set.Ico ((edge B i n-fine B i:ℤ):ℝ) (edge B i n:ℝ)
def H (B : ℤ) (i : ℕ) (n : ℤ) : Set ℝ := Set.Ico ((edge B i n+width B i:ℤ):ℝ) ((edge B i n+12*r B i:ℤ):ℝ)
def shift (A : Set ℝ) (d : ℤ) (p : Pt) : Pt := (p.1, p.2 + if p.1 ∈ A then (d:ℝ) else 0)
def F (B : ℤ) (i : ℕ) (n : ℤ) (p : Pt) := shift (L B i n) (kick B i) (quarter B i n p)

theorem quarter_good {B : ℤ} (i : ℕ) (n : ℤ) {p : Pt} (hg : good p) : good (quarter B i n p) := by
  unfold quarter
  split
  · split
    · exact ⟨off_add hg.2 _,off_sub hg.1 _⟩
    · exact ⟨off_sub hg.2 _,off_add hg.1 _⟩
  · exact hg

theorem shift_good (A : Set ℝ) (d : ℤ) {p : Pt} (hp : good p) : good (shift A d p) := by
  refine ⟨hp.1,?_⟩
  by_cases h : p.1 ∈ A
  · simpa [shift,h] using off_add hp.2 d
  · simpa [shift,h] using hp.2

theorem F_good (B : ℤ) (i : ℕ) (n : ℤ) {p : Pt} (hp : good p) : good (F B i n p) :=
  shift_good _ _ (quarter_good i n hp)

theorem left_sub {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) : L B i n ⊆ source B i n := by
  apply Set.Ico_subset_Ico_left
  exact_mod_cast (show left B i n ≤ edge B i n-fine B i by unfold left width fine; have:=rpos bp i; omega)

theorem bounds {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) {p : Pt} (hx : p.1 ∈ source B i n) (hg : good p) :
    let b := rowBase (width B i) p.2
    ((left B i n:ℝ) < p.1 ∧ p.1 < (edge B i n:ℝ)) ∧
    ((b:ℝ) < p.2 ∧ p.2 < (b:ℝ)+(width B i:ℝ)) := by
  have ⟨l,h⟩ := row_range (wpos bp i) p.2
  exact ⟨⟨lt_of_le_of_ne hx.1 (hg.1 _).symm,hx.2⟩,lt_of_le_of_ne l (hg.2 _).symm,h⟩

theorem quarter_column {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) :
    Confined (Prod.fst ⁻¹' source B i n) (quarter B i n) := by
  constructor
  · intro p hx
    change p.1 ∈ source B i n at hx
    by_cases hg : good p
    · have ⟨_,bl,bh⟩ := bounds bp i n hx hg
      have e : (left B i n:ℝ)+(width B i:ℝ) = (edge B i n:ℝ) := by unfold left; push_cast; ring
      simp only [quarter,if_pos (And.intro hx hg)]
      split <;> change (_ ≤ _ ∧ _ < _) <;> push_cast <;> constructor <;> linarith
    · simpa [quarter,hg] using hx
  · intro p hx
    change p.1 ∉ source B i n at hx
    simp [quarter,hx]

theorem F_confined {B : ℤ} (bp : 0 < B) (i : ℕ) (n : ℤ) :
    Confined (Prod.fst ⁻¹' source B i n) (F B i n) := by
  constructor
  · exact (quarter_column bp i n).1
  · intro p hx
    have hn : p.1 ∉ L B i n := fun h => hx (left_sub bp i n h)
    simp [F,(quarter_column bp i n).2 p hx,shift,hn]

end Superexponential.Smoothing.Bands
