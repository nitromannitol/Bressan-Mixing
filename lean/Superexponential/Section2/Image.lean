import Superexponential.Section2.Inside

/-!
# Section 2: property (a)_w up to a null set

Property (a)_w holds point by point on the generic points (`Inside.refine_stripes`). Since
`refine(D)` is a bijection of the torus that maps the generic points to generic points and fixes
or shifts vertically the points outside `D` (property (b)_w), and the other points form a null
set, the image of `A_w ∩ D` is `A_{h_min} ∩ D` up to a null set.
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace Superexponential

variable {n J m : ℕ} {a : ℝ}

/-- **(a)_w**: the image of `A_w ∩ D` under `refine(D)` is `A_{h_min} ∩ D`, up to a null set. -/
theorem Image.refine_image_stripes (hn : Even n) (hn2 : 2 ≤ n)
    (ha : ∃ j : ℕ, a = j * hmin n J) (haw : a + width n J m ≤ 1) :
    volume ((compose (refine n J m a) '' (stripes (width n J m) ∩ column a (a + width n J m))) ∆
      (stripes (hmin n J) ∩ column a (a + width n J m))) = 0 := by
  set R := compose (refine n J m a) with hR
  set w := width n J m with hw
  set h := hmin n J with hh
  have hN : h * ((n ^ J : ℕ) : ℝ) = 1 := hmin_mul_pow (by omega)
  have ha0 : 0 ≤ a := by
    obtain ⟨j, rfl⟩ := ha
    exact mul_nonneg (Nat.cast_nonneg j) (hmin_pos (by omega)).le
  have hw0 : 0 < w := width_pos (by omega)
  have hga : OnGrid h a := by simpa [subLeft_one] using onGrid_subLeft ha m 1
  have hgaw : OnGrid h (a + w) := hga.add (onGrid_width n J m)
  -- A generic point is `pt x y` with `0 < x < 1` and `x`, `y` off the grid.
  have hpt : ∀ z ∈ generic h, ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ ¬ OnGrid h x ∧ z = pt x y := by
    intro z hz
    obtain ⟨x, y, hx₀, hx₁, -, -, rfl⟩ := exists_eq_pt z
    have hg := ((pt_mem_generic_iff hN x y).1 hz).1
    exact ⟨x, y, lt_of_le_of_ne hx₀ fun e => hg (e ▸ onGrid_zero h), hx₁, hg, rfl⟩
  -- The generic points of `D` lie in the open column.
  have hGD : ∀ z ∈ generic h, z ∈ column a (a + w) → z ∈ openColumn a (a + w) := by
    intro z hz hzD
    obtain ⟨x, y, hx₀, hx₁, hg, rfl⟩ := hpt z hz
    rw [pt_mem_column_iff ha0 haw hx₀ hx₁] at hzD
    rw [pt_mem_openColumn_iff ha0 haw hx₀.le hx₁]
    exact ⟨lt_of_le_of_ne hzD.1 fun e => hg (e ▸ hga),
      lt_of_le_of_ne hzD.2 fun e => hg (e ▸ hgaw)⟩
  -- `refine(D)` maps the generic points outside `D` outside `D`, by (b)_w.
  have hout : ∀ z ∈ generic h, z ∉ column a (a + w) → R z ∉ column a (a + w) := by
    intro z hz hzD
    obtain ⟨x, y, hx₀, hx₁, -, rfl⟩ := hpt z hz
    rw [pt_mem_column_iff ha0 haw hx₀ hx₁] at hzD
    rcases lt_or_ge x a with hxa | hxa
    · rw [hR, Outside.refine_fixes_left hn hn2 ha0 haw (pt x y)
        ((pt_mem_openColumn_iff le_rfl (by linarith) hx₀.le hx₁ y).2 ⟨hx₀, hxa⟩),
        pt_mem_column_iff ha0 haw hx₀ hx₁]
      exact fun hx => hzD hx
    · have hxw : a + w < x := by
        by_contra hle
        exact hzD ⟨hxa, not_lt.1 hle⟩
      rw [hR, Outside.refine_shifts_right hn hn2 ha0 haw (pt x y)
        ((pt_mem_openColumn_iff (by linarith) le_rfl hx₀.le hx₁ y).2 ⟨hxw, hx₁⟩),
        pt_snd_sub, pt_mem_column_iff ha0 haw hx₀ hx₁]
      exact fun hx => hzD hx
  apply measure_mono_null _ (volume_compl_generic h)
  intro p hp hpG
  rcases mem_symmDiff.1 hp with ⟨⟨z, ⟨hzS, hzD⟩, rfl⟩, hnot⟩ | ⟨⟨hpS, hpD⟩, hnot⟩
  · have hzG : z ∈ generic h := (refine_mem_generic_iff hn2 ha haw z).1 hpG
    obtain ⟨⟨-, hRD⟩, hiff⟩ := Inside.refine_stripes hn hn2 ha haw z ⟨hzG, hGD z hzG hzD⟩
    exact hnot ⟨hiff.2 hzS, openColumn_subset_column _ _ hRD⟩
  · obtain ⟨z, rfl⟩ := compose_surjective (refine n J m a) p
    have hzG : z ∈ generic h := (refine_mem_generic_iff hn2 ha haw z).1 hpG
    have hzD : z ∈ column a (a + w) := by
      by_contra hzD
      exact hout z hzG hzD hpD
    obtain ⟨-, hiff⟩ := Inside.refine_stripes hn hn2 ha haw z ⟨hzG, hGD z hzG hzD⟩
    exact hnot ⟨z, ⟨hiff.1 hpS, hzD⟩, rfl⟩

end Superexponential
