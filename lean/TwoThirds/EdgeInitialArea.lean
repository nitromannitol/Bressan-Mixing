import TwoThirds.EdgeStep1
import TwoThirds.EdgeBandColors
import TwoThirds.EdgeStep2Tiles

/-! # The initial area of the same-color pairs, after Step 1 -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-- The parts prepared at one core in Step 1. -/
def Edge_preparedRegion (k t : ℕ) (κ : ℝ) : Set TwoTorus :=
  column (κ + Par.w k t - edgeB k t 1) (κ + Par.w k t) ∪
    ⋃ i ∈ Finset.range (k - 2),
      Edge_openBand (κ - Par.w k t - 2 * edgeP k t (i + 1) + edgeP k t 1)
        (edgeP k t (i + 1)) (edgeP k t (i + 1)) (edgeD k t (i + 1))
        (2 ^ (t + k + (k - i - 1) + 1))

theorem Edge_preparedRegion_periodic (k t : ℕ) (κ : ℝ) (z : TwoTorus) :
    up (Par.H k t / 2) z ∈ Edge_preparedRegion k t κ ↔ z ∈ Edge_preparedRegion k t κ := by
  apply or_congr Iff.rfl
  have hband (i : ℕ) (hi : i ∈ Finset.range (k - 2)) :
      ∀ x S, up (Par.H k t / 2) z ∈ Edge_openBand x S S (edgeD k t (i + 1))
          (2 ^ (t + k + (k - i - 1) + 1)) ↔
        z ∈ Edge_openBand x S S (edgeD k t (i + 1)) (2 ^ (t + k + (k - i - 1) + 1)) := by
    intro x S
    have hij := Finset.mem_range.1 hi
    obtain ⟨r, hr⟩ := Edge_D_dvd k t (i + 1) (by omega)
    exact Edge_openBand_periodic (Edge_round_scales k t i hij).1 hr z
  simp only [mem_iUnion₂]
  exact exists_congr fun i => exists_congr fun hi => hband i hi _ _

theorem Edge_preparedRegion_volume (k t : ℕ) (hk : 3 ≤ k) (κ : ℝ) :
    volume (Edge_preparedRegion k t κ) ≤ ENNReal.ofReal (Par.w k t) := by
  have hB := (Edge_round_scales k t 0 (by omega)).2.2.2.2
  have hsupply : volume (column (κ + Par.w k t - edgeB k t 1) (κ + Par.w k t)) ≤
      ENNReal.ofReal (edgeB k t 1) := by
    have hdiff : κ + Par.w k t - (κ + Par.w k t - edgeB k t 1) = edgeB k t 1 := by ring
    have hv := Edge_column_volume (α := κ + Par.w k t - edgeB k t 1) (β := κ + Par.w k t)
      (by rw [hdiff]; exact hB.2)
    rwa [hdiff] at hv
  have hround (i : ℕ) (hi : i ∈ Finset.range (k - 2)) :
      volume (Edge_openBand (κ - Par.w k t - 2 * edgeP k t (i + 1) + edgeP k t 1)
        (edgeP k t (i + 1)) (edgeP k t (i + 1)) (edgeD k t (i + 1))
        (2 ^ (t + k + (k - i - 1) + 1))) ≤ ENNReal.ofReal (edgeB k t (i + 1)) := by
    obtain ⟨hN, hP, hp, hs, -, -⟩ := Edge_round_scales k t i (Finset.mem_range.1 hi)
    have area := Edge_band_volume
      (x0 := κ - Par.w k t - 2 * edgeP k t (i + 1) + edgeP k t 1)
      (D := edgeD k t (i + 1)) (nr := 2 ^ (t + k + (k - i - 1) + 1))
      (by linarith : edgeP k t (i + 1) ≤ 1)
    rw [Edge_ofReal_nat _ hp.le, ← sq, hP] at area
    have hc : ((2 ^ (t + k + (k - i - 1) + 1) : ℕ) : ℝ) *
        (edgeB k t (i + 1) * edgeD k t (i + 1)) = edgeB k t (i + 1) := by
      linear_combination edgeB k t (i + 1) * hN
    rwa [hc] at area
  have hdelta : edgeB k t 1 = 4 * edgeDelta k t := by simp only [edgeB]; ring
  refine (measure_union_le _ _).trans (add_le_add hsupply ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum hround)) |>.trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Edge_B_nonneg k t (i + 1)),
    ← ENNReal.ofReal_add (Edge_B_nonneg k t 1)
      (Finset.sum_nonneg (fun i _ => Edge_B_nonneg k t (i + 1))), hdelta, Edge_fill k t (by omega)]

/-- The two reserve preparations account for at most the area of the two
cores. All other material in the ordinary columns is still complementary. -/
theorem Edge_initial_sameColor_le {k t : ℕ} {κ κ' : ℝ} {N N' X0 Y : Set TwoTorus} (hk : 3 ≤ k)
    (hn : ∀ z, up (Par.H k t / 2) z ∈ N ↔ z ∈ N)
    (hn' : ∀ z, up (Par.H k t / 2) z ∈ N' ↔ z ∈ N')
    (hX : ∀ z, up (Par.H k t / 2) z ∈ X0 ↔ z ∉ X0)
    (hY : AgreeOn Y X0 (N \ (Edge_preparedRegion k t κ ∪ Edge_preparedRegion k t κ')))
    (hY' : AgreeOn Y X0ᶜ (N' \ (Edge_preparedRegion k t κ ∪ Edge_preparedRegion k t κ'))) :
    volume (Edge_sameColor (Par.H k t / 2) Y ∩ (N ∪ N')) ≤ ENNReal.ofReal (2 * Par.w k t) := by
  let P := Edge_preparedRegion k t κ ∪ Edge_preparedRegion k t κ'
  have hP (z : TwoTorus) : up (Par.H k t / 2) z ∈ P ↔ z ∈ P :=
    or_congr (Edge_preparedRegion_periodic k t κ z) (Edge_preparedRegion_periodic k t κ' z)
  have heq : (N ∪ N') \ P = (N \ P) ∪ (N' \ P) := by ext z; simp only [mem_sdiff, mem_union]; tauto
  have left := Edge_sameColor_antiperiodic (fun z => and_congr (hn z) (not_congr (hP z))) hY hX
  have right := Edge_sameColor_antiperiodic (fun z => and_congr (hn' z) (not_congr (hP z))) hY'
    (fun z => by rw [mem_compl_iff, hX]; tauto)
  have hoff : volume (Edge_sameColor (Par.H k t / 2) Y ∩ ((N ∪ N') \ P)) = 0 := by
    rw [heq]
    have h := Edge_agree_union left right
    have hs : symmDiff (Edge_sameColor (Par.H k t / 2) Y) ∅ = Edge_sameColor (Par.H k t / 2) Y := by
      ext z
      simp [mem_symmDiff]
    rw [AgreeOn, hs] at h
    exact h
  have hsub : Edge_sameColor (Par.H k t / 2) Y ∩ (N ∪ N') ⊆
      P ∪ (Edge_sameColor (Par.H k t / 2) Y ∩ ((N ∪ N') \ P)) := by
    rintro z ⟨hc, hz⟩
    by_cases hp : z ∈ P
    · exact Or.inl hp
    · exact Or.inr ⟨hc, hz, hp⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hoff, add_zero]
  have hw := (Edge_w_pos k t).le
  rw [two_mul, ENNReal.ofReal_add hw hw]
  exact (measure_union_le _ _).trans (add_le_add (Edge_preparedRegion_volume k t hk κ)
    (Edge_preparedRegion_volume k t hk κ'))

end TwoThirds
