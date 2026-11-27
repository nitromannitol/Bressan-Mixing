import Bressan.TwoDirectionsStretchDefs

/-! # Sampling a BV profile on a periodic grid -/

noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace Bressan.TwoDirections.Stretch

private def cyclicDiff (v : ℕ → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => v 0 - v n
  | i+1 => v (i+1) - v i

private theorem sum_cyclicDiff (v : ℕ → ℝ) (n k : ℕ) :
    ∑ i ∈ Finset.range (k+1), cyclicDiff v n i = v k - v n := by
  rw [Finset.sum_range_succ']
  simp only [cyclicDiff, Finset.sum_range_sub]
  ring

private theorem sum_abs_cyclicDiff (v : ℕ → ℝ) (n : ℕ) (h : v (n+1) = v 0) :
    ∑ i ∈ Finset.range (n+1), |cyclicDiff v n i| =
      ∑ i ∈ Finset.range (n+1), |v (i+1) - v i| := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ (fun i => |v (i+1)-v i|) n, h]
  rfl

theorem exists_grid_profile {g : ℝ → ℝ} (hg : (Turns.Move.shear g).Valid) (n : ℕ) :
    ∃ f : StepProfile, f.variation ≤ (Turns.Move.shear g).shearCost ∧
      ∀ x : ℝ, f.value x = g (⌊(n+1:ℝ) * x⌋ / (n+1:ℝ)) := by
  let N : ℝ := n+1
  have hN : 0 < N := by dsimp [N]; positivity
  let x (i : ℕ) : ℝ := i / N
  let v (i : ℕ) := g (x i)
  have hx : StrictMono x := by intro i j h; exact div_lt_div_of_pos_right (by exact_mod_cast h) hN
  have hindex (i : ℕ) : ⌊x i * N⌋₊ = i := by
    simp [x, hN.ne']
  let f : StepProfile := {
    base := v n
    cuts := (Finset.range (n+1)).image x
    jump := fun p => cyclicDiff v n ⌊p*N⌋₊
    cuts_mem := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      refine ⟨div_nonneg (by positivity) hN.le, (div_lt_one hN).2 ?_⟩
      dsimp only [N]
      exact_mod_cast Finset.mem_range.1 hi
    sum_jump := by
      rw [Finset.sum_image hx.injective.injOn]
      simpa only [hindex, sub_self] using sum_cyclicDiff v n n }
  have hper : Function.Periodic g 1 := hg.1
  have hv : v (n+1) = v 0 := by
    simpa [v, x, N, hN.ne', show (n:ℝ)+1 ≠ 0 by positivity] using hper 0
  refine ⟨f, ?_, ?_⟩
  · unfold StepProfile.variation
    dsimp only [f]
    rw [Finset.sum_image hx.injective.injOn]
    simp only [hindex, sum_abs_cyclicDiff v n hv]
    have he := eVariationOn.sum_le_of_monotoneOn_Iic (f := g) (s := Icc 0 1)
        (n := n+1) (u := x) (hx.monotone.monotoneOn _) (by
          intro i hi
          refine ⟨div_nonneg (by positivity) hN.le, (div_le_one hN).2 ?_⟩
          dsimp only [N]
          exact_mod_cast hi)
    have hlt : eVariationOn g (Icc 0 1) ≠ ⊤ := hg.2
    have h := ENNReal.toReal_mono hlt he
    rw [ENNReal.toReal_sum (fun _ _ => edist_ne_top _ _)] at h
    simp only [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)] at h
    exact h
  · intro y
    let k := ⌊Int.fract y * N⌋₊
    have hf : 0 ≤ Int.fract y := Int.fract_nonneg _
    have hk : k ≤ n := by
      have h : Int.fract y * N < (n+1:ℕ) := by
        rw [Nat.cast_add_one]; exact (mul_lt_mul_of_pos_right (Int.fract_lt_one _) hN).trans_eq (one_mul _)
      exact Nat.le_of_lt_succ ((Nat.floor_lt (mul_nonneg hf hN.le)).2 h)
    have hcut (i : ℕ) : x i ≤ Int.fract y ↔ i ≤ k := by
      rw [Nat.le_floor_iff (mul_nonneg hf hN.le), ← div_le_iff₀ hN]
    have hfilt : (Finset.range (n+1)).filter (fun i => i ≤ k) = Finset.range (k+1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have heq : f.value y = v k := by
      unfold StepProfile.value
      dsimp only [f]
      rw [Finset.sum_image hx.injective.injOn]
      simp only [hcut, hindex, ← Finset.sum_filter, hfilt, sum_cyclicDiff]
      ring
    rw [heq]
    have hy : Int.fract y * N + ((n+1:ℕ) * ⌊y⌋ : ℤ) = (n+1:ℝ)*y := by
      push_cast; dsimp [N]; rw [Int.fract]; ring
    have hind : (k:ℤ) = ⌊Int.fract y * N⌋ := by
      exact Int.natCast_floor_eq_floor (mul_nonneg hf hN.le)
    have hquo : (⌊(n+1:ℝ)*y⌋ : ℝ) / (n+1:ℝ) = x k + ⌊y⌋ := by
      rw [← hy, Int.floor_add_intCast, ← hind]
      push_cast; dsimp [x,N]; field_simp
    rw [hquo]
    exact (show g (x k + ⌊y⌋) = g (x k) by simpa using (hper.int_mul ⌊y⌋) (x k)).symm

end Bressan.TwoDirections.Stretch
