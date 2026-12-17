import TwoThirds.Sec4_TrimData
import TwoThirds.Sec4_ReservePattern

/-!
# The stripe colors on the two ordinary halves of each input cell

The checkerboard changes color at the cell center. Away from the middle finished
column, its two horizontal halves agree with opposite orientations of the same
stripes. This is the input to the trimming operation on that cell.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

def Sec4_CellPattern (k J t : ℕ) (D : Segment) (j : ℕ) (flip : Bool) (X : Set TwoTorus) : Prop :=
  let x := Sec4_cellLeft k t D j
  let B := Par.rho k t / 2 - D.b j
  let x' := x + Par.rho k t / 2 + D.b j
  let P := Sec4_orient (Sec4_reserveFlip flip j) (stripes (Par.H k t))
  AgreeOn X P (column x (x + B)) ∧
    AgreeOn X Pᶜ (column x' (x + Par.rho k t)) ∧
    AgreeOn X (Par.F k J) (column (x + B) x')

private theorem Sec4_cell_ordinary {k t : ℕ} {D : Segment} {j : ℕ} (hj : j < D.n)
    (hx : 0 ≤ D.left) (hr : D.right k t ≤ 1)
    (hb : ∀ i < D.n, 0 ≤ D.b i ∧ D.b i ≤ Par.rho k t / 16)
    {z : TwoTorus}
    (hl : Sec4_cellLeft k t D j < rep z.1)
    (hu : rep z.1 < Sec4_cellLeft k t D j + Par.rho k t)
    (hz : rep z.1 < Sec4_cellLeft k t D j + Par.rho k t / 2 - D.b j ∨
      Sec4_cellLeft k t D j + Par.rho k t / 2 + D.b j < rep z.1) :
    z ∈ ordinaryPart k t D := by
  have hρ := Sec4_rho_pos k t
  have hj1 : (j : ℝ) + 1 ≤ D.n := by exact_mod_cast hj
  have hz0 : 0 < rep z.1 := by
    unfold Sec4_cellLeft at hl
    linarith [mul_nonneg (Nat.cast_nonneg j) hρ.le]
  have hlu : rep z.1 ≤ D.right k t := by
    unfold Sec4_cellLeft at hu
    unfold Segment.right
    linarith [mul_le_mul_of_nonneg_right hj1 hρ.le]
  refine ⟨⟨rep z.1, ⟨by
    unfold Sec4_cellLeft at hl
    linarith [mul_nonneg (Nat.cast_nonneg j) hρ.le], hlu⟩, coe_rep _⟩, ?_⟩
  intro h
  obtain ⟨i, hi, hc⟩ := mem_iUnion₂.mp h
  have hi1 : (i : ℝ) + 1 ≤ D.n := by exact_mod_cast hi
  have hleft : 0 ≤ D.left + i * Par.rho k t + Par.rho k t / 2 - D.b i := by
    linarith [(hb i hi).2, mul_nonneg (Nat.cast_nonneg i) hρ.le]
  have hright : D.left + i * Par.rho k t + Par.rho k t / 2 + D.b i ≤ 1 := by
    unfold Segment.right at hr
    linarith [(hb i hi).2, mul_le_mul_of_nonneg_right hi1 hρ.le]
  apply Edge_not_mem_column hleft hright _ hc
  rcases lt_trichotomy i j with hij | hij | hji
  · right
    have hi' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    unfold Sec4_cellLeft at hl
    linarith [(hb i hi).2, mul_le_mul_of_nonneg_right hi' hρ.le]
  · subst i
    unfold Sec4_cellLeft at hz
    exact hz.elim (fun h => Or.inl ⟨hz0, h⟩) Or.inr
  · left
    have hi' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
    refine ⟨hz0, ?_⟩
    unfold Sec4_cellLeft at hu
    linarith [(hb i hi).2, mul_le_mul_of_nonneg_right hi' hρ.le]

theorem Sec4_cellPattern_of_checker {k J t : ℕ} {D : Segment} {j : ℕ} {flip : Bool}
    {X : Set TwoTorus} (hj : j < D.n) (hx : 0 ≤ D.left) (hr : D.right k t ≤ 1)
    (hb : ∀ i < D.n, 0 ≤ D.b i ∧ D.b i ≤ Par.rho k t / 16)
    (hmid : AgreeOn X (Par.F k J) (finishedColumn k t D j))
    (hord : AgreeOn X (Sec4_orient flip (checker (Par.H k t) (Par.rho k t) D.left))
      (ordinaryPart k t D)) :
    Sec4_CellPattern k J t D j flip X := by
  let x := Sec4_cellLeft k t D j
  let B := Par.rho k t / 2 - D.b j
  let x' := x + Par.rho k t / 2 + D.b j
  have hρ := Sec4_rho_pos k t
  have hb₀ := (hb j hj).1
  have hb₁ := (hb j hj).2
  have ⟨hx₀, hx₁⟩ := Sec4_cellLeft_bounds hx hr hj
  have hB : 0 < B := by dsimp [B]; linarith
  have hx'₀ : 0 ≤ x' := by dsimp [x']; linarith
  have hL₁ : x + B ≤ 1 := by dsimp [B]; linarith
  unfold Sec4_CellPattern
  refine ⟨?_, ?_, ?_⟩
  · apply Sec4_agree_closed_column hx₀ hL₁
    refine Edge_agree_trans (Edge_agree_mono hord ?_) (grp_agree_of_eq fun z hz => ?_)
    · intro z hz
      apply Sec4_cell_ordinary hj hx hr hb hz.1
      · dsimp [B, x] at *
        linarith [hz.2]
      · left
        dsimp [x, B] at hz
        linarith [hz.2]
    · have hlow : (j : ℝ) < (rep z.1 - D.left) / Par.rho k t := by
        rw [lt_div_iff₀ hρ]
        have h := hz.1
        unfold Sec4_cellLeft at h
        linarith
      have hhigh : (rep z.1 - D.left) / Par.rho k t < j + 1 / 2 := by
        rw [div_lt_iff₀ hρ]
        have h := hz.2
        change rep z.1 < D.left + j * Par.rho k t + (Par.rho k t / 2 - D.b j) at h
        linarith
      simpa using Sec4_checker_reserve (H := Par.H k t) (r := Par.rho k t) (α := D.left)
        (j := j) (i := j) (z := z) flip (Or.inl rfl) (by linarith) (by linarith)
  · apply Sec4_agree_closed_column hx'₀ hx₁
    refine Edge_agree_trans (Edge_agree_mono hord ?_) (grp_agree_of_eq fun z hz => ?_)
    · intro z hz
      have hlow : x < rep z.1 := by have h := hz.1; dsimp [x'] at *; linarith
      exact Sec4_cell_ordinary hj hx hr hb hlow hz.2 (Or.inr hz.1)
    · have hlow : (j : ℝ) + 1 / 2 < (rep z.1 - D.left) / Par.rho k t := by
        rw [lt_div_iff₀ hρ]
        have h := hz.1
        change D.left + j * Par.rho k t + Par.rho k t / 2 + D.b j < rep z.1 at h
        linarith
      have hhigh : (rep z.1 - D.left) / Par.rho k t < j + 1 := by
        rw [div_lt_iff₀ hρ]
        have h := hz.2
        unfold Sec4_cellLeft at h
        linarith
      simpa [Sec4_orient_not] using Sec4_checker_reserve (H := Par.H k t) (r := Par.rho k t)
        (α := D.left) (j := j) (i := j + 1) (z := z) flip (Or.inr rfl)
        (by push_cast; linarith) (by push_cast; linarith)
  · convert hmid using 2
    unfold finishedColumn Sec4_cellLeft
    congr 1; ring

/-- All cells of an agreeing input have the same global checkerboard orientation. -/
theorem Sec4_cellPatterns_of_agrees {k J t : ℕ} {S : Input} {X : Set TwoTorus}
    (hS : IsInput k t S) (hX : Agrees k J t S X) :
    ∃ flip : Bool, ∀ D ∈ S, ∀ j < D.n, Sec4_CellPattern k J t D j flip X := by
  have step (flip : Bool) (h : ∀ D ∈ S,
      AgreeOn X (Sec4_orient flip (checker (Par.H k t) (Par.rho k t) D.left))
        (ordinaryPart k t D)) : ∀ D ∈ S, ∀ j < D.n, Sec4_CellPattern k J t D j flip X := by
    intro D hD j hj
    obtain ⟨_, hx, hr, hb⟩ := hS.2.1 D hD
    exact Sec4_cellPattern_of_checker hj hx hr (fun i hi => (hb i hi).2) (hX.1 D hD j hj) (h D hD)
  rcases hX.2.2 with h | h
  · exact ⟨false, step false (by simpa [Sec4_orient] using h)⟩
  · exact ⟨true, step true (by simpa [Sec4_orient] using h)⟩

end TwoThirds
