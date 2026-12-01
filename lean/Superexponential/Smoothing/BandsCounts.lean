import Superexponential.Smoothing.BandsTiming

/-! Adapted from `lean/Bressan/BandsCounts.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
namespace Superexponential.Smoothing.Bands

def N (B : ℤ) (top i : ℕ) := B^(top+1-i)

theorem period_grid (B : ℤ) {i top : ℕ} (h : i ≤ top) :
    P B top = width B i*N B top i := by
  unfold P width N
  rw [rscale B (show i ≤ top+1 by omega)]
  ring

theorem column_indices {B : ℤ} (bp : 0 < B) {top i : ℕ} (h : i ≤ top) (n : ℤ) :
    (i,n) ∈ cols B top ↔ 1 ≤ n ∧ n ≤ N B top i := by
  rw [mem_cols bp,period_grid B h]
  simp [h,edge,mul_le_mul_iff_right₀ (wpos bp i)]

theorem parked_indices {B : ℤ} (bp : 0 < B) {top i : ℕ} (h : i ≤ top) (n : ℤ) :
    (i,n) ∈ parked B top ↔ 1 ≤ n ∧ n ≤ N B top i-2 := by
  rw [mem_park,column_indices bp h]
  unfold park edge
  rw [period_grid B h]
  have e : width B i*N B top i-2*width B i = width B i*(N B top i-2) := by ring
  rw [e,mul_le_mul_iff_right₀ (wpos bp i)]
  omega

theorem N_large {B : ℤ} (hB : 8 ≤ B) {top i : ℕ} (h : i ≤ top) : 8 ≤ N B top i := by
  have hh := pow_le_pow_right₀ (by omega : 1 ≤ B) (show 1 ≤ top+1-i by omega)
  simp only [pow_one] at hh
  exact hB.trans hh

def openingsAt (B : ℤ) (top i : ℕ) := (Finset.Icc (1:ℤ) (P B top)).filter (fun n => (i,n) ∈ cols B top)
def restoresAt (B : ℤ) (top i : ℕ) := (openingsAt B top i).filter (fun n => (i,n) ∈ parked B top)

theorem opening_indices {B : ℤ} (bp : 0 < B) {top i : ℕ} (h : i ≤ top) :
    openingsAt B top i = Finset.Icc 1 (N B top i) := by
  ext n
  simp only [openingsAt,Finset.mem_filter,Finset.mem_Icc,column_indices bp h]
  have hr := wpos bp i
  have hn : 0 ≤ N B top i := (pow_pos bp _).le
  rw [period_grid B h]
  have hN : N B top i ≤ width B i*N B top i := by
    nlinarith [mul_nonneg (by omega : 0 ≤ width B i-1) hn]
  omega

theorem restore_indices {B : ℤ} (bp : 0 < B) {top i : ℕ} (h : i ≤ top) :
    restoresAt B top i = Finset.Icc 1 (N B top i-2) := by
  ext n
  simp only [restoresAt,opening_indices bp h,Finset.mem_filter,Finset.mem_Icc,parked_indices bp h]
  omega

theorem event_counts {B : ℤ} (hB : 8 ≤ B) {top i : ℕ} (h : i ≤ top) :
    ((openingsAt B top i).card:ℤ) = N B top i ∧
    ((restoresAt B top i).card:ℤ) = N B top i-2 ∧
    (((openingsAt B top i) \ (restoresAt B top i)).card:ℤ) = 2 := by
  have bp : 0 < B := by omega
  have hn := N_large hB h
  have h₁ : ((openingsAt B top i).card:ℤ) = N B top i := by
    rw [opening_indices bp h,Int.card_Icc_of_le (a:=1) (b:=N B top i) (by omega)]; omega
  have h₂ : ((restoresAt B top i).card:ℤ) = N B top i-2 := by
    rw [restore_indices bp h,Int.card_Icc_of_le (a:=1) (b:=N B top i-2) (by omega)]; omega
  refine ⟨h₁,h₂,?_⟩
  have sub : restoresAt B top i ⊆ openingsAt B top i := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset sub]
  omega

theorem pulse_count (B : ℤ) (top : ℕ) :
    (pulseSet B top).card = (4*r B (top+1)).toNat := by
  let h := 4*r B (top+1)
  have hp : P B top = 2*h := by unfold P width h; ring
  have he : pulseSet B top = (Finset.Icc (0:ℤ) (h-1)).image (fun k : ℤ => 2*k+1) := by
    ext t
    simp only [pulseSet,Finset.mem_filter,Finset.mem_Icc,Finset.mem_image,hp,Odd]
    constructor
    · rintro ⟨⟨ha,hb⟩,k,hk⟩
      exact ⟨k,⟨by omega,by omega⟩,by omega⟩
    · rintro ⟨k,⟨ha,hb⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,k,rfl⟩
  rw [he,Finset.card_image_of_injective _ (by intro a b hh; change 2*a+1=2*b+1 at hh; omega),Int.card_Icc]
  simp [h]

end Superexponential.Smoothing.Bands
