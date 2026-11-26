import Bressan.TurnsConstructionCost

/-! # Proposition 2 of the paper *Mixing by turns and shears*

The construction of Theorem 1 of the paper on Conjecture 1 is a composition of turns and vertical
shears, up to a set of measure zero: the shears `S_t` cost `2B` in total, the quarter turns of the
squares cost `1` at each width, the half turns that perform the exchanges of strips cost less than
`14` at each width, and the translations of the last two columns cost less than `3` in total. Its
inverse carries the lower half `A_1` onto the stripes `A_h`, `h = B^{-J}`, up to a set of measure
zero. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff
namespace Bressan.Turns

/-- The circle `y = 0` of the torus has measure zero. -/
theorem volume_bottom_circle_tc :
    volume ((univ : Set UnitAddCircle) ×ˢ ({0} : Set UnitAddCircle)) = 0 := by
  have h0 : volume ({0} : Set UnitAddCircle) = 0 := by
    rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
    simp
  rw [Measure.volume_eq_prod, Measure.prod_prod, h0, mul_zero]

/-- The lower half `A_1` agrees with the open half band `{0 < y < 1/2}` up to a set of measure
zero. -/
theorem stripes_one_ae_eq_tc : stripes 1 =ᵐ[volume] Repair.quotientHalfBand := by
  rw [← measure_symmDiff_eq_zero_iff]
  apply measure_mono_null _ volume_bottom_circle_tc
  intro z hz
  refine ⟨mem_univ _, ?_⟩
  let y : ℝ := AddCircle.equivIco 1 0 z.2
  have hy : y ∈ Ico (0:ℝ) (0 + 1) := (AddCircle.equivIco 1 0 z.2).2
  have e1 : z ∈ stripes 1 ↔ y < 1/2 := by
    change Int.fract (y / 1) < 1/2 ↔ _
    rw [div_one, Int.fract_eq_self.mpr ⟨hy.1, by simpa using hy.2⟩]
  have e2 : z ∈ Repair.quotientHalfBand ↔ 0 < y ∧ y < 1/2 := Iff.rfl
  have key : y = 0 := by
    rcases mem_symmDiff.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [e1] at h1
      rw [e2] at h2
      by_contra hne
      exact h2 ⟨lt_of_le_of_ne hy.1 (Ne.symm hne), h1⟩
    · exact absurd ((e1.mpr) ((e2.mp h1).2)) h2
  change z.2 = 0
  calc z.2 = ((y : ℝ) : UnitAddCircle) := AddCircle.coe_equivIco.symm
    _ = 0 := by rw [key]; rfl

/-- The stripes of the paper on Conjecture 1 are the stripes `A_h`. -/
theorem quotientStripes_eq_stripes_tc {h : ℝ} (hh : 0 < h) :
    Chord.quotientStripes h = stripes h := by
  ext z
  change Bands.stripe (h/2) (AddCircle.equivIco 1 0 z.2 : ℝ) ↔
    Int.fract ((AddCircle.equivIco 1 0 z.2 : ℝ) / h) < 1/2
  rw [Bands.stripe_fract (by linarith), show 2 * (h/2) = h by ring]

/-- Proposition 2 of the paper *Mixing by turns and shears*. -/
theorem construction_cost : ConstructionCost := by
  intro B J hB hB4 hJ
  have hBz : 8 ≤ (B:ℤ) := by exact_mod_cast hB
  have mult : 4 ∣ (B:ℤ) := by exact_mod_cast hB4
  set fwd := constructionMoves (B:ℤ) (J - 1) with hfwd
  have hv : ∀ m ∈ fwd, m.Valid := constructionMoves_valid hBz (J - 1)
  refine ⟨inverse fwd, valid_inverse hv, ?_, ?_⟩
  · rw [turnCost_inverse, shearCost_inverse, cost_eq_sum_tc]
    have h := constructionMoves_price hBz (J - 1)
    have hJ' : ((J - 1 : ℕ) : ℝ) + 1 = J := by
      rw [Nat.cast_sub hJ]; ring
    rw [hJ', Int.cast_natCast] at h
    linarith
  · have img : compose (inverse fwd) '' stripes 1 = compose fwd ⁻¹' stripes 1 :=
      congrFun (image_eq_preimage_of_inverse (compose_compose_inverse hv)
        (compose_inverse_compose hv)) _
    have a1 : compose fwd ⁻¹' stripes 1 =ᵐ[volume] compose fwd ⁻¹' Repair.quotientHalfBand :=
      (measurePreserving_compose hv).quasiMeasurePreserving.preimage_ae_eq stripes_one_ae_eq_tc
    have proj := Bands.tileDiary_projection hB mult (J - 1)
    rw [← compose_constructionMoves hBz (J - 1)] at proj
    have a2 : compose fwd ⁻¹' Repair.quotientHalfBand =ᵐ[volume]
        Bands.quotientSweep B (by omega) (J - 1) ⁻¹' Repair.quotientHalfBand := by
      filter_upwards [proj] with x hx
      exact congrArg Repair.quotientHalfBand hx
    have a3 := Bands.quotientSweep_color hB mult J hJ
    have pos : (0:ℝ) < 1 / ((B ^ J : ℕ) : ℝ) := by
      have : 0 < B ^ J := pow_pos (by omega) _
      positivity
    rw [img, measure_symmDiff_eq_zero_iff, ← quotientStripes_eq_stripes_tc pos]
    exact a1.trans (a2.trans a3)

end Bressan.Turns
