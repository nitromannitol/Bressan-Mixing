import Bressan.DoubleLog.Grid

/-! # Unfolding a lattice sum over the unit cell

`lintegral_cell_tsum_shift`: for every measurable `g ≥ 0` on the plane,
`∫_{[0,1)²} Σ_{k ∈ ℤ²} g(z + k) dz = ∫_{ℝ²} g`. This is the computation of
`lintegral_eq_tsum_cell` (`Grid.lean`) without a periodicity hypothesis. It is used in Step 2 of
Section 6 of the paper, where the deformation bound is a sum over the periodic copies of the local
pieces.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Bressan.DoubleLog

/-- `∫_{[0,1)²} Σ_k g(z + k) dz = ∫_{ℝ²} g` for measurable `g ≥ 0`. -/
theorem lintegral_cell_tsum_shift {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in unitCell, ∑' k : Fin 2 → ℤ, g (z + lattice k) = ∫⁻ z, g z := by
  have hU : (univ : Set Plane) = ⋃ k : Fin 2 → ℤ, cellIndex ⁻¹' {k} := by
    ext y; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin 2 → ℤ => cellIndex ⁻¹' {k}) := by
    intro k l hkl
    refine Set.disjoint_left.2 fun y hk hl => hkl ?_
    exact (hk : cellIndex y = k).symm.trans hl
  have hk : ∀ k : Fin 2 → ℤ, ∫⁻ x in cellIndex ⁻¹' {k}, g x =
      ∫⁻ z in unitCell, g (z + lattice k) := by
    intro k
    have hmp : MeasurePreserving (fun y : Plane => y + lattice k) volume volume :=
      measurePreserving_add_right volume (lattice k)
    have hemb : MeasurableEmbedding (fun y : Plane => y + lattice k) :=
      (MeasurableEquiv.addRight (lattice k)).measurableEmbedding
    have hpre : (fun y : Plane => y + lattice k) ⁻¹' (cellIndex ⁻¹' {k}) = unitCell := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, cellIndex_add]
      rw [← cellIndex_eq_zero_iff]
      simp
    rw [← hmp.setLIntegral_comp_preimage_emb hemb g, hpre]
  calc ∫⁻ z in unitCell, ∑' k : Fin 2 → ℤ, g (z + lattice k)
      = ∑' k : Fin 2 → ℤ, ∫⁻ z in unitCell, g (z + lattice k) :=
        lintegral_tsum fun k => (hg.comp (measurable_add_const _)).aemeasurable
    _ = ∑' k : Fin 2 → ℤ, ∫⁻ x in cellIndex ⁻¹' {k}, g x := tsum_congr fun k => (hk k).symm
    _ = ∫⁻ x in ⋃ k : Fin 2 → ℤ, cellIndex ⁻¹' {k}, g x :=
        (lintegral_iUnion (fun k => measurableSet_cellIndex k) hdisj g).symm
    _ = ∫⁻ x, g x := by rw [← hU, setLIntegral_univ]

end Bressan.DoubleLog
