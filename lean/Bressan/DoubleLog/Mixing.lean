import Bressan.DoubleLog.Basic
import Bressan.SpeedRescale

/-! # The mixing lemma (Lemma 4 of the paper)

This file proves Lemma 4 of the paper (`\label{lem:mixing}`, Section 3) as `mixing_lemma`
(`MixingLemma` of `Basic.lean`). The torus is represented by `ℤ²`-periodic sets of the plane, and
the area on the torus of a periodic set is its area in `unitCell`.

The proof follows the paper:
* `volume_ball_diff_ge` (step 1): every `δ`-disk has area at least `πδ²/16` outside the mixed
  set (Fubini on the set of pairs `(y, w)` with `|y - x| < δ - ε`, `|w - y| < ε`, `w ∉ P`);
* `volume_perSet_inter_cell_le` and `volume_perSet_inter_cell_eq`: the area on the torus of the
  periodization of a set, by the tiling of the plane by the cells `unitCell + k`;
* `volume_le_of_packing` (step 3): a maximal family of points of `Y` with disjoint `δ`-disks on
  the torus (`exists_max_packing`), and the covering by `2δ`-disks;
* `volume_diff_good_ge` (steps 2 and 3): for a disk in the band, the good set misses at least
  `πρ²/65` of the disk;
* `mixing_lemma` (step 4): integrate over the centres `c` in a box of area `1/4`.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Bressan.DoubleLog

open Bressan

/-! ## The integer lattice -/

lemma lattice_zero : lattice 0 = 0 := by ext i; simp [lattice]

lemma lattice_add (k l : Fin 2 → ℤ) : lattice (k + l) = lattice k + lattice l := by
  ext i; simp [lattice]

lemma lattice_neg (k : Fin 2 → ℤ) : lattice (-k) = -lattice k := by
  ext i; simp [lattice]

lemma lattice_sub (k l : Fin 2 → ℤ) : lattice (k - l) = lattice k - lattice l := by
  ext i; simp [lattice]

lemma one_le_norm_lattice {k : Fin 2 → ℤ} (hk : k ≠ 0) : 1 ≤ ‖lattice k‖ := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := Function.ne_iff.1 hk
  calc (1 : ℝ) ≤ |(k i : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi
    _ = ‖lattice k i‖ := by simp [lattice]
    _ ≤ ‖lattice k‖ := PiLp.norm_apply_le _ _

/-! ## Periodization and the area in the unit cell -/

/-- The index of the lattice cell containing a point. -/
def cellIndex (p : Plane) : Fin 2 → ℤ := fun i => ⌊p i⌋

lemma measurable_cellIndex : Measurable cellIndex :=
  measurable_pi_lambda _ fun i =>
    Int.measurable_floor.comp ((measurable_pi_apply i).comp (PiLp.continuous_ofLp 2 _).measurable)

lemma cellIndex_add (p : Plane) (k : Fin 2 → ℤ) : cellIndex (p + lattice k) = cellIndex p + k := by
  ext i; simp [cellIndex, lattice]

lemma cellIndex_eq_zero_iff (p : Plane) : cellIndex p = 0 ↔ p ∈ unitCell := by
  simp only [cellIndex, unitCell, funext_iff, Pi.zero_apply, Int.floor_eq_zero_iff, mem_setOf_eq]

/-- The translate `A - k` of a set. -/
def shift (k : Fin 2 → ℤ) (A : Set Plane) : Set Plane := (fun y => y + lattice k) ⁻¹' A

/-- The `ℤ²`-periodization of a set. -/
def perSet (A : Set Plane) : Set Plane := ⋃ k, shift k A

/-- A set is periodic if it is invariant under the integer translations. -/
def IsPer (A : Set Plane) : Prop := ∀ p k, p + lattice k ∈ A ↔ p ∈ A

/-- A set which meets each of its integer translates in at most one point per orbit: it injects
into the torus. -/
def NoTranslates (A : Set Plane) : Prop := ∀ y ∈ A, ∀ k, k ≠ 0 → y + lattice k ∉ A

lemma mem_perSet {A : Set Plane} {y : Plane} : y ∈ perSet A ↔ ∃ k, y + lattice k ∈ A := by
  simp [perSet, shift]

lemma subset_perSet (A : Set Plane) : A ⊆ perSet A := fun y hy =>
  mem_perSet.2 ⟨0, by simpa [lattice_zero] using hy⟩

lemma isPer_perSet (A : Set Plane) : IsPer (perSet A) := by
  intro p l
  simp only [mem_perSet]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨l + k, by rwa [lattice_add, ← add_assoc]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k - l, by rwa [lattice_sub, add_assoc, add_sub_cancel]⟩

lemma perSet_subset {A T : Set Plane} (hT : IsPer T) (h : A ⊆ T) : perSet A ⊆ T := by
  intro y hy
  obtain ⟨k, hk⟩ := mem_perSet.1 hy
  exact (hT y k).1 (h hk)

lemma IsPer.inter {A B : Set Plane} (hA : IsPer A) (hB : IsPer B) : IsPer (A ∩ B) := fun p k => by
  simp [hA p k, hB p k]

lemma IsPer.compl {A : Set Plane} (hA : IsPer A) : IsPer Aᶜ := fun p k => by
  simp [hA p k]

lemma IsPer.diff {A B : Set Plane} (hA : IsPer A) (hB : IsPer B) : IsPer (A \ B) :=
  hA.inter hB.compl

lemma measurable_shift (k : Fin 2 → ℤ) {A : Set Plane} (hA : MeasurableSet A) :
    MeasurableSet (shift k A) :=
  (measurable_add_const _) hA

lemma measurableSet_perSet {A : Set Plane} (hA : MeasurableSet A) : MeasurableSet (perSet A) :=
  MeasurableSet.iUnion fun k => measurable_shift k hA

lemma measurableSet_cellIndex (k : Fin 2 → ℤ) : MeasurableSet (cellIndex ⁻¹' {k}) :=
  measurable_cellIndex (measurableSet_singleton k)

lemma volume_shift_inter_cell (k : Fin 2 → ℤ) (A : Set Plane) :
    volume (shift k A ∩ unitCell) = volume (A ∩ cellIndex ⁻¹' {k}) := by
  rw [← measure_preimage_add_right volume (lattice k) (A ∩ cellIndex ⁻¹' {k})]
  congr 1
  ext y
  simp only [shift, mem_inter_iff, mem_preimage, mem_singleton_iff, cellIndex_add]
  rw [← cellIndex_eq_zero_iff]
  simp

lemma volume_eq_tsum_cell {A : Set Plane} (hA : MeasurableSet A) :
    volume A = ∑' k : Fin 2 → ℤ, volume (A ∩ cellIndex ⁻¹' {k}) := by
  have hU : A = ⋃ k : Fin 2 → ℤ, A ∩ cellIndex ⁻¹' {k} := by
    ext y; simp
  conv_lhs => rw [hU]
  refine measure_iUnion ?_ fun k => hA.inter (measurableSet_cellIndex k)
  intro k l hkl
  refine Set.disjoint_left.2 fun y hk hl => hkl ?_
  exact (hk.2 : cellIndex y = k).symm.trans hl.2

lemma volume_perSet_inter_cell_le {A : Set Plane} (hA : MeasurableSet A) :
    volume (perSet A ∩ unitCell) ≤ volume A := by
  rw [volume_eq_tsum_cell hA]
  calc volume (perSet A ∩ unitCell) = volume (⋃ k, shift k A ∩ unitCell) := by
        simp only [perSet, iUnion_inter]
    _ ≤ ∑' k, volume (shift k A ∩ unitCell) := measure_iUnion_le _
    _ = _ := by simp only [volume_shift_inter_cell]

lemma volume_perSet_inter_cell_eq {A : Set Plane} (hA : MeasurableSet A) (hno : NoTranslates A) :
    volume (perSet A ∩ unitCell) = volume A := by
  rw [volume_eq_tsum_cell hA]
  calc volume (perSet A ∩ unitCell) = volume (⋃ k, shift k A ∩ unitCell) := by
        simp only [perSet, iUnion_inter]
    _ = ∑' k, volume (shift k A ∩ unitCell) := by
        refine measure_iUnion ?_ fun k => (measurable_shift k hA).inter ?_
        · intro k l hkl
          refine Set.disjoint_left.2 fun y hk hl => ?_
          have h1 : y + lattice k ∈ A := hk.1
          have h2 : y + lattice l ∈ A := hl.1
          refine hno _ h1 (l - k) (sub_ne_zero.2 (Ne.symm hkl)) ?_
          rwa [lattice_sub, add_assoc, add_sub_cancel]
        · exact TorusArea.unitCell_measurable
    _ = _ := by simp only [volume_shift_inter_cell]

/-! ## Areas of disks and of boxes -/

lemma volume_ball_plane (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (x := x) (r := r)).ne]
  exact congrArg _ (Chord.plane_ball_area x hr)

lemma volume_coords_box (I J : Set ℝ) :
    volume (Shear.coords ⁻¹' (I ×ˢ J)) = volume I * volume J := by
  rw [Shear.coords_preserves.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod]

lemma unitCell_eq_box : unitCell = Shear.coords ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) :=
  TorusArea.unitCell_eq

lemma volume_unitCell : volume unitCell = 1 := by
  rw [unitCell_eq_box, volume_coords_box]; simp

/-! ## Packings of the torus by disks -/

lemma sum_volume_le_of_separated {δ : ℝ} (hδ : δ ≤ 1 / 8) {S : Finset Plane}
    {A : Plane → Set Plane}
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ l, 2 * δ ≤ dist x (y + lattice l))
    (hA : ∀ x ∈ S, MeasurableSet (A x)) (hAb : ∀ x ∈ S, A x ⊆ Metric.ball x δ)
    {T : Set Plane} (hTper : IsPer T) (hAT : ∀ x ∈ S, A x ⊆ T) :
    ∑ x ∈ S, volume (A x) ≤ volume (T ∩ unitCell) := by
  have hno : ∀ x ∈ S, NoTranslates (A x) := by
    intro x hx y hy k hk hyk
    have h1 := hAb x hx hy
    have h2 := hAb x hx hyk
    have : ‖lattice k‖ < 2 * δ := by
      calc ‖lattice k‖ = dist (y + lattice k) y := by simp [dist_eq_norm]
        _ ≤ dist (y + lattice k) x + dist x y := dist_triangle _ _ _
        _ < δ + δ := add_lt_add (by rwa [Metric.mem_ball] at h2) (by
            rw [dist_comm]; rwa [Metric.mem_ball] at h1)
        _ = 2 * δ := by ring
    have := one_le_norm_lattice hk
    linarith
  have hdisj : (S : Set Plane).PairwiseDisjoint fun x => perSet (A x) ∩ unitCell := by
    intro x hx x' hx' hne
    refine Set.disjoint_left.2 fun y h1 h2 => ?_
    obtain ⟨k, hk⟩ := mem_perSet.1 h1.1
    obtain ⟨k', hk'⟩ := mem_perSet.1 h2.1
    have a1 := Metric.mem_ball.1 (hAb x hx hk)
    have a2 := Metric.mem_ball.1 (hAb x' hx' hk')
    have := hsep x hx x' hx' hne (k - k')
    rw [lattice_sub] at this
    have e : dist (y + lattice k) (x' + (lattice k - lattice k')) = dist (y + lattice k') x' := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    have : 2 * δ ≤ dist x (y + lattice k) + dist (y + lattice k) (x' + (lattice k - lattice k')) :=
      this.trans (dist_triangle _ _ _)
    rw [e, dist_comm x] at this
    linarith
  calc ∑ x ∈ S, volume (A x) = ∑ x ∈ S, volume (perSet (A x) ∩ unitCell) :=
        Finset.sum_congr rfl fun x hx => (volume_perSet_inter_cell_eq (hA x hx) (hno x hx)).symm
    _ = volume (⋃ x ∈ S, perSet (A x) ∩ unitCell) :=
        (measure_biUnion_finset hdisj fun x hx =>
          (measurableSet_perSet (hA x hx)).inter TorusArea.unitCell_measurable).symm
    _ ≤ volume (T ∩ unitCell) := by
        refine measure_mono (iUnion₂_subset fun x hx => ?_)
        exact inter_subset_inter_left _ (perSet_subset hTper (hAT x hx))

/-- A finite family of points of `Y` whose `δ`-disks are pairwise disjoint on the torus. -/
def IsPacking (δ : ℝ) (Y : Set Plane) (S : Finset Plane) : Prop :=
  (↑S : Set Plane) ⊆ Y ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ l, 2 * δ ≤ dist x (y + lattice l)

lemma IsPacking.card_mul_le {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) {Y : Set Plane}
    {S : Finset Plane} (h : IsPacking δ Y S) : (S.card : ℝ) * (Real.pi * δ ^ 2) ≤ 1 := by
  have := sum_volume_le_of_separated hδ8 (A := fun x => Metric.ball x δ) h.2
    (fun x _ => Metric.isOpen_ball.measurableSet) (fun x _ => subset_rfl) (T := univ)
    (fun _ _ => by simp) (fun x _ => subset_univ _)
  simp only [volume_ball_plane _ hδ.le, Finset.sum_const, nsmul_eq_mul, univ_inter,
    volume_unitCell] at this
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at this
  exact (ENNReal.ofReal_le_one).1 this

lemma exists_max_packing {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (Y : Set Plane) :
    ∃ S, IsPacking δ Y S ∧ ∀ S', IsPacking δ Y S' → S'.card ≤ S.card := by
  set Pk : Set ℕ := {n | ∃ S, IsPacking δ Y S ∧ S.card = n} with hPk
  have hne : Pk.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, by simp⟩
  have hbdd : BddAbove Pk := by
    refine ⟨⌈1 / (Real.pi * δ ^ 2)⌉₊, ?_⟩
    rintro n ⟨S, hS, rfl⟩
    have h1 := hS.card_mul_le hδ hδ8
    have hc : 0 < Real.pi * δ ^ 2 := by positivity
    exact_mod_cast ((le_div_iff₀ hc).2 h1).trans (Nat.le_ceil _)
  obtain ⟨S, hS, hcard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨S, hS, fun S' hS' => hcard ▸ le_csSup hbdd ⟨S', hS', rfl⟩⟩

lemma exists_near_of_max {δ : ℝ} (hδ : 0 < δ) {Y : Set Plane} {S : Finset Plane}
    (hS : IsPacking δ Y S) (hmax : ∀ S', IsPacking δ Y S' → S'.card ≤ S.card) {y : Plane}
    (hy : y ∈ Y) : ∃ x ∈ S, ∃ l, dist y (x + lattice l) < 2 * δ := by
  by_contra hcon
  push Not at hcon
  have hyS : y ∉ S := fun h => by
    have := hcon y h 0
    rw [lattice_zero, add_zero, dist_self] at this
    linarith
  have hpack : IsPacking δ Y (insert y S) := by
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with rfl | h
      · exact hy
      · exact hS.1 h
    · intro a ha b hb hab l
      rcases Finset.mem_insert.1 ha with rfl | ha'
      · rcases Finset.mem_insert.1 hb with rfl | hb'
        · exact absurd rfl hab
        · exact hcon b hb' l
      · rcases Finset.mem_insert.1 hb with rfl | hb'
        · have h := hcon a ha' (-l)
          rw [lattice_neg] at h
          calc 2 * δ ≤ dist b (a + -lattice l) := h
            _ = dist a (b + lattice l) := by
              rw [dist_comm a (b + lattice l), dist_eq_norm, dist_eq_norm]; congr 1; abel
        · exact hS.2 a ha' b hb' hab l
  have := hmax _ hpack
  rw [Finset.card_insert_of_notMem hyS] at this
  omega

/-- The packing bound of step 3 of the proof of Lemma 4: if `Y` injects into the torus and every
`δ`-disk about a point of `Y` lies in the periodic set `Ω`, and every `δ`-disk has area at least
`πδ²/16` outside the periodic set `P`, then the area of `Y` is at most `64` times the area of
`Ω \ P` on the torus. -/
lemma volume_le_of_packing {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) {P Ω Y : Set Plane}
    (hP : MeasurableSet P) (hPper : IsPer P) (hΩper : IsPer Ω) (hY : MeasurableSet Y)
    (hYno : NoTranslates Y) (hYΩ : ∀ y ∈ Y, Metric.ball y δ ⊆ Ω)
    (hfar : ∀ x, ENNReal.ofReal (Real.pi * δ ^ 2 / 16) ≤ volume (Metric.ball x δ \ P)) :
    volume Y ≤ 64 * volume ((Ω \ P) ∩ unitCell) := by
  obtain ⟨S, hS, hmax⟩ := exists_max_packing hδ hδ8 Y
  set k : ℝ≥0∞ := (S.card : ℝ≥0∞) with hk
  -- the disks minus `P` fill at most `Ω \ P`
  have h1 : k * ENNReal.ofReal (Real.pi * δ ^ 2 / 16) ≤ volume ((Ω \ P) ∩ unitCell) := by
    calc k * ENNReal.ofReal (Real.pi * δ ^ 2 / 16)
        = ∑ x ∈ S, ENNReal.ofReal (Real.pi * δ ^ 2 / 16) := by simp [hk]
      _ ≤ ∑ x ∈ S, volume (Metric.ball x δ \ P) := Finset.sum_le_sum fun x _ => hfar x
      _ ≤ volume ((Ω \ P) ∩ unitCell) :=
          sum_volume_le_of_separated hδ8 hS.2 (A := fun x => Metric.ball x δ \ P)
            (fun x _ => Metric.isOpen_ball.measurableSet.diff hP)
            (fun x _ => Set.sdiff_subset) (hΩper.diff hPper)
            (fun x hx => Set.sdiff_subset_sdiff_left (hYΩ x (hS.1 hx)))
  -- the `2δ`-disks cover `Y` on the torus
  have h2 : volume Y ≤ k * (64 * ENNReal.ofReal (Real.pi * δ ^ 2 / 16)) := by
    have hcov : Y ⊆ perSet (⋃ x ∈ S, Metric.ball x (2 * δ)) := by
      intro y hy
      obtain ⟨x, hx, l, hl⟩ := exists_near_of_max hδ hS hmax hy
      refine mem_perSet.2 ⟨-l, ?_⟩
      simp only [mem_iUnion, Metric.mem_ball]
      refine ⟨x, hx, ?_⟩
      rw [lattice_neg, dist_eq_norm]
      rw [dist_eq_norm] at hl
      calc ‖y + -lattice l - x‖ = ‖y - (x + lattice l)‖ := by congr 1; abel
        _ < 2 * δ := hl
    have hm : MeasurableSet (⋃ x ∈ S, Metric.ball x (2 * δ)) :=
      Finset.measurableSet_biUnion _ fun x _ => Metric.isOpen_ball.measurableSet
    calc volume Y = volume (perSet Y ∩ unitCell) := (volume_perSet_inter_cell_eq hY hYno).symm
      _ ≤ volume (perSet (⋃ x ∈ S, Metric.ball x (2 * δ)) ∩ unitCell) :=
          measure_mono (inter_subset_inter_left _ (perSet_subset (isPer_perSet _) hcov))
      _ ≤ volume (⋃ x ∈ S, Metric.ball x (2 * δ)) := volume_perSet_inter_cell_le hm
      _ ≤ ∑ x ∈ S, volume (Metric.ball x (2 * δ)) := measure_biUnion_finset_le _ _
      _ = k * (64 * ENNReal.ofReal (Real.pi * δ ^ 2 / 16)) := by
          simp only [volume_ball_plane _ (by positivity : (0 : ℝ) ≤ 2 * δ), Finset.sum_const,
            nsmul_eq_mul, hk]
          congr 1
          rw [show (64 : ℝ≥0∞) = ENNReal.ofReal 64 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  calc volume Y ≤ k * (64 * ENNReal.ofReal (Real.pi * δ ^ 2 / 16)) := h2
    _ = 64 * (k * ENNReal.ofReal (Real.pi * δ ^ 2 / 16)) := by ring
    _ ≤ 64 * volume ((Ω \ P) ∩ unitCell) := by gcongr

/-! ## Step 1: every disk has a definite area outside the mixed set -/

/-- Step 1 of the proof of Lemma 4: if every `ε`-disk has area at least `πε²/4` outside the
measurable set `P`, and `2ε ≤ δ`, then every `δ`-disk has area at least `πδ²/16` outside `P`. -/
lemma volume_ball_diff_ge {ε δ : ℝ} (hε : 0 < ε) (hεδ : 2 * ε ≤ δ) {P : Set Plane}
    (hP : MeasurableSet P)
    (hmix : ∀ p : Plane, ENNReal.ofReal (Real.pi * ε ^ 2 / 4) ≤ volume (Metric.ball p ε \ P))
    (x : Plane) : ENNReal.ofReal (Real.pi * δ ^ 2 / 16) ≤ volume (Metric.ball x δ \ P) := by
  set B' := Metric.ball x (δ - ε) with hB'
  set Sset : Set (Plane × Plane) :=
    {q | q.1 ∈ B' ∧ dist q.2 q.1 < ε ∧ q.2 ∉ P} with hS
  have hSm : MeasurableSet Sset := by
    refine (measurable_fst Metric.isOpen_ball.measurableSet).inter ?_
    refine (measurableSet_lt (f := fun q : Plane × Plane => dist q.2 q.1) (g := fun _ => ε)
      ?_ measurable_const).inter (measurable_snd hP.compl)
    exact (continuous_snd.dist continuous_fst).measurable
  have hδε : 0 < δ - ε := by linarith
  -- first computation: integrate over `w` first
  have lower : ENNReal.ofReal (Real.pi * ε ^ 2 / 4) * volume B' ≤ (volume.prod volume) Sset := by
    rw [Measure.prod_apply hSm]
    calc ENNReal.ofReal (Real.pi * ε ^ 2 / 4) * volume B'
        = ∫⁻ y, B'.indicator (fun _ => ENNReal.ofReal (Real.pi * ε ^ 2 / 4)) y :=
          (lintegral_indicator_const Metric.isOpen_ball.measurableSet _).symm
      _ ≤ _ := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ B'
          · rw [Set.indicator_of_mem hy]
            refine (hmix y).trans (measure_mono ?_)
            intro w hw
            exact ⟨hy, Metric.mem_ball.1 hw.1, hw.2⟩
          · rw [Set.indicator_of_notMem hy]
            exact bot_le
  -- second computation: integrate over `y` first
  have upper : (volume.prod volume) Sset ≤
      ENNReal.ofReal (Real.pi * ε ^ 2) * volume (Metric.ball x δ \ P) := by
    rw [Measure.prod_apply_symm hSm]
    calc _ ≤ ∫⁻ w, (Metric.ball x δ \ P).indicator
            (fun _ => ENNReal.ofReal (Real.pi * ε ^ 2)) w := by
          refine lintegral_mono fun w => ?_
          by_cases hw : w ∈ Metric.ball x δ \ P
          · rw [Set.indicator_of_mem hw, ← volume_ball_plane w hε.le]
            refine measure_mono ?_
            intro y hy
            exact Metric.mem_ball.2 (by rw [dist_comm]; exact hy.2.1)
          · rw [Set.indicator_of_notMem hw]
            have : (fun y => (y, w)) ⁻¹' Sset = ∅ := by
              refine Set.eq_empty_of_forall_notMem fun y hy => hw ⟨?_, hy.2.2⟩
              rw [Metric.mem_ball]
              calc dist w x ≤ dist w y + dist y x := dist_triangle _ _ _
                _ < ε + (δ - ε) := add_lt_add hy.2.1 (Metric.mem_ball.1 hy.1)
                _ = δ := by ring
            rw [this]; simp
      _ = _ := lintegral_indicator_const (Metric.isOpen_ball.measurableSet.diff hP) _
  have hE : ENNReal.ofReal (Real.pi * ε ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have key : ENNReal.ofReal (Real.pi * ε ^ 2) * ENNReal.ofReal (Real.pi * δ ^ 2 / 16) ≤
      ENNReal.ofReal (Real.pi * ε ^ 2) * volume (Metric.ball x δ \ P) := by
    refine le_trans ?_ (lower.trans upper)
    rw [hB', volume_ball_plane _ hδε.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : δ ^ 2 / 4 ≤ (δ - ε) ^ 2 := by nlinarith
    have hpi := Real.pi_pos
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ Real.pi * ε ^ 2 * Real.pi / 4)]
  exact (ENNReal.mul_le_mul_iff_right hE ENNReal.ofReal_ne_top).1 key

/-! ## Area-preserving maps and the band -/

lemma measurableSet_halfBand : MeasurableSet halfBand := by
  unfold halfBand
  exact (measurable_fract.comp ((measurable_pi_apply 1).comp
    (PiLp.continuous_ofLp 2 _).measurable)) measurableSet_Ioo

lemma isPer_halfBand : IsPer halfBand := by
  intro p k
  simp [halfBand, lattice]

lemma ball_subset_halfBand {c : Plane} {ρ : ℝ} (hc1 : ρ ≤ c 1) (hc2 : c 1 ≤ 1 / 2 - ρ) :
    Metric.ball c ρ ⊆ halfBand := by
  intro p hp
  have h := (PiLp.dist_apply_le p c 1).trans_lt (Metric.mem_ball.1 hp)
  rw [Real.dist_eq, abs_lt] at h
  have h1 : 0 < p 1 := by linarith [h.1]
  have h2 : p 1 < 1 / 2 := by linarith [h.2]
  show Int.fract (p 1) ∈ Ioo 0 (1 / 2 : ℝ)
  rw [Int.fract_eq_self.2 ⟨h1.le, by linarith⟩]
  exact ⟨h1, h2⟩

namespace AreaMap

variable (X : AreaMap)

lemma injective : Function.Injective X.toFun := X.bijective.1

lemma measurableEmbedding : MeasurableEmbedding X.toFun :=
  X.continuous.measurableEmbedding X.injective

lemma volume_image (S : Set Plane) : volume (X.toFun '' S) = volume S := by
  rw [← X.preserving.measure_preimage_emb X.measurableEmbedding (X.toFun '' S),
    X.injective.preimage_image]

lemma measurableSet_image {S : Set Plane} (hS : MeasurableSet S) :
    MeasurableSet (X.toFun '' S) :=
  X.measurableEmbedding.measurableSet_image' hS

lemma isPer_image {A : Set Plane} (hA : IsPer A) : IsPer (X.toFun '' A) := by
  have key : ∀ (p : Plane) (k : Fin 2 → ℤ), p ∈ X.toFun '' A → p + lattice k ∈ X.toFun '' A := by
    rintro p k ⟨u, hu, rfl⟩
    exact ⟨u + lattice k, (hA u k).2 hu, X.equivariant u k⟩
  intro p k
  refine ⟨fun h => ?_, key p k⟩
  have := key _ (-k) h
  rwa [lattice_neg, add_neg_cancel_right] at this

end AreaMap

lemma periodicBall_eq_perSet (c : Plane) (ρ : ℝ) :
    periodicBall c ρ = perSet (Metric.ball c ρ) := by
  ext y
  simp only [periodicBall, mem_iUnion, Metric.mem_ball, mem_perSet]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [lattice_neg, dist_eq_norm] at *
    calc ‖y + -lattice k - c‖ = ‖y - (c + lattice k)‖ := by congr 1; abel
      _ < ρ := hk
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [lattice_neg, dist_eq_norm] at *
    calc ‖y - (c + -lattice k)‖ = ‖y + lattice k - c‖ := by congr 1; abel
      _ < ρ := hk

lemma isPer_periodicBall (c : Plane) (ρ : ℝ) : IsPer (periodicBall c ρ) := by
  rw [periodicBall_eq_perSet]; exact isPer_perSet _

/-! ## Steps 2 and 3: the good set in a disk -/

/-- Steps 2 and 3 of the proof of Lemma 4: for a disk `B_ρ(c)` inside the band, the set of points
`u` of the disk whose image `X u` has distance more than `δ` from the complement of `Φ(B_ρ(c))`
misses at least `πρ²/65` of the disk. -/
lemma volume_diff_good_ge {ε δ ρ : ℝ} (hε : 0 < ε) (hεδ : 2 * ε ≤ δ) (hδρ : δ < ρ)
    (hρ : ρ ≤ 1 / 8) (X Φ : AreaMap)
    (hmix : ∀ p : Plane, ENNReal.ofReal (Real.pi * ε ^ 2 / 4) ≤
      volume (Metric.ball p ε \ (X.toFun '' halfBand)))
    {c : Plane} (hc : Metric.ball c ρ ⊆ halfBand) :
    ENNReal.ofReal (Real.pi * ρ ^ 2 / 65) ≤
      volume (Metric.ball c ρ \ {u | δ < gap X.toFun Φ.toFun ρ u c}) := by
  have hδ : 0 < δ := by linarith
  have hδ8 : δ ≤ 1 / 8 := by linarith
  set P : Set Plane := X.toFun '' halfBand with hPdef
  have hPm : MeasurableSet P := X.measurableSet_image measurableSet_halfBand
  have hPper : IsPer P := X.isPer_image isPer_halfBand
  set Ω : Set Plane := Φ.toFun '' periodicBall c ρ with hΩdef
  have hΩper : IsPer Ω := Φ.isPer_image (isPer_periodicBall c ρ)
  set G : Set Plane := Metric.ball c ρ ∩ {u | δ < gap X.toFun Φ.toFun ρ u c} with hGdef
  have hgap : Continuous fun u => gap X.toFun Φ.toFun ρ u c :=
    (Metric.continuous_infDist_pt _).comp X.continuous
  have hGm : MeasurableSet G :=
    Metric.isOpen_ball.measurableSet.inter (isOpen_lt continuous_const hgap).measurableSet
  set Y : Set Plane := X.toFun '' G with hYdef
  have hYm : MeasurableSet Y := X.measurableSet_image hGm
  have hYno : NoTranslates Y := by
    rintro _ ⟨u, hu, rfl⟩ k hk ⟨u', hu', he⟩
    have he' : X.toFun u' = X.toFun (u + lattice k) := by rw [he, X.equivariant]
    have := X.injective he'
    have h1 := Metric.mem_ball.1 hu.1
    have h2 := Metric.mem_ball.1 hu'.1
    have : ‖lattice k‖ < 2 * ρ := by
      calc ‖lattice k‖ = dist u' u := by rw [this, dist_eq_norm]; simp
        _ ≤ dist u' c + dist c u := dist_triangle _ _ _
        _ < ρ + ρ := add_lt_add h2 (by rwa [dist_comm])
        _ = 2 * ρ := by ring
    have := one_le_norm_lattice hk
    linarith
  have hYΩ : ∀ y ∈ Y, Metric.ball y δ ⊆ Ω := by
    rintro _ ⟨u, hu, rfl⟩ z hz
    by_contra hzΩ
    have := Metric.infDist_le_dist_of_mem (x := X.toFun u) (show z ∈ Ωᶜ from hzΩ)
    have h2 : δ < gap X.toFun Φ.toFun ρ u c := hu.2
    have h3 := Metric.mem_ball.1 hz
    rw [dist_comm] at h3
    unfold gap at h2
    linarith
  have hYP : Y ⊆ P := Set.image_mono (fun u hu => hc hu.1)
  have hYΩ' : Y ⊆ Ω := fun y hy => hYΩ y hy (Metric.mem_ball_self hδ)
  have hfar := volume_ball_diff_ge hε hεδ hPm hmix
  have hpack := volume_le_of_packing hδ hδ8 hPm hPper hΩper hYm hYno hYΩ hfar
  have hvolY : volume Y = volume G := X.volume_image G
  -- the area of `Ω` on the torus
  have hΩle : volume (Ω ∩ unitCell) ≤ ENNReal.ofReal (Real.pi * ρ ^ 2) := by
    have hsub : Ω ⊆ perSet (Φ.toFun '' Metric.ball c ρ) := by
      rintro _ ⟨a, ha, rfl⟩
      rw [periodicBall_eq_perSet, mem_perSet] at ha
      obtain ⟨k, hk⟩ := ha
      exact mem_perSet.2 ⟨k, ⟨a + lattice k, hk, Φ.equivariant a k⟩⟩
    calc volume (Ω ∩ unitCell) ≤ volume (perSet (Φ.toFun '' Metric.ball c ρ) ∩ unitCell) :=
          measure_mono (inter_subset_inter_left _ hsub)
      _ ≤ volume (Φ.toFun '' Metric.ball c ρ) :=
          volume_perSet_inter_cell_le (Φ.measurableSet_image Metric.isOpen_ball.measurableSet)
      _ = volume (Metric.ball c ρ) := Φ.volume_image _
      _ = _ := volume_ball_plane c (by linarith)
  have hsplit : volume ((Ω \ P) ∩ unitCell) + volume ((Ω ∩ P) ∩ unitCell) =
      volume (Ω ∩ unitCell) := by
    have := measure_sdiff_add_inter (μ := volume) (Ω ∩ unitCell) hPm
    convert this using 3
    · ext x; simp only [mem_inter_iff, mem_sdiff]; tauto
    · ext x; simp only [mem_inter_iff]; tauto
  have hYle : volume Y ≤ volume ((Ω ∩ P) ∩ unitCell) := by
    calc volume Y = volume (perSet Y ∩ unitCell) := (volume_perSet_inter_cell_eq hYm hYno).symm
      _ ≤ _ := measure_mono (inter_subset_inter_left _
          (perSet_subset (hΩper.inter hPper) (subset_inter hYΩ' hYP)))
  have hGsub : G ⊆ Metric.ball c ρ := inter_subset_left
  have hdiff : volume (Metric.ball c ρ \ {u | δ < gap X.toFun Φ.toFun ρ u c}) + volume G =
      ENNReal.ofReal (Real.pi * ρ ^ 2) := by
    have e1 : Metric.ball c ρ \ {u | δ < gap X.toFun Φ.toFun ρ u c} = Metric.ball c ρ \ G := by
      ext x; simp only [hGdef, mem_sdiff, mem_inter_iff, mem_setOf_eq]; tauto
    rw [e1, ← volume_ball_plane c (by linarith : (0 : ℝ) ≤ ρ),
      ← measure_sdiff_add_inter (μ := volume) (Metric.ball c ρ) hGm, inter_eq_right.2 hGsub]
  -- the arithmetic
  set R : ℝ≥0∞ := ENNReal.ofReal (Real.pi * ρ ^ 2) with hR
  set a := volume (Metric.ball c ρ \ {u | δ < gap X.toFun Φ.toFun ρ u c}) with ha
  set g := volume G with hg
  set m := volume ((Ω \ P) ∩ unitCell) with hm
  have h1 : g ≤ 64 * m := hvolY ▸ hpack
  have h2 : m + g ≤ R := by
    calc m + g ≤ m + volume ((Ω ∩ P) ∩ unitCell) := by gcongr; exact hvolY ▸ hYle
      _ = volume (Ω ∩ unitCell) := hsplit
      _ ≤ R := hΩle
  have h65g : 65 * g ≤ 64 * R := by
    calc 65 * g = g + 64 * g := by ring
      _ ≤ 64 * m + 64 * g := by gcongr
      _ = 64 * (m + g) := by ring
      _ ≤ 64 * R := by gcongr
  have hgfin : 65 * g ≠ ⊤ := by
    refine ENNReal.mul_ne_top (by simp) ?_
    exact ((measure_mono hGsub).trans_lt (measure_ball_lt_top)).ne
  have h3 : R ≤ 65 * a := by
    have : R + 65 * g ≤ 65 * a + 65 * g := by
      calc R + 65 * g ≤ R + 64 * R := by gcongr
        _ = 65 * R := by ring
        _ = 65 * (a + g) := by rw [hdiff]
        _ = 65 * a + 65 * g := by ring
    exact (ENNReal.add_le_add_iff_right hgfin).1 this
  have : (65 : ℝ≥0∞) * ENNReal.ofReal (Real.pi * ρ ^ 2 / 65) ≤ 65 * a := by
    rw [show (65 : ℝ≥0∞) = ENNReal.ofReal 65 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    rw [show (65 : ℝ) * (Real.pi * ρ ^ 2 / 65) = Real.pi * ρ ^ 2 by ring]
    simpa [hR] using h3
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by simp)).1 this

/-! ## Lemma 4 -/

/-- **Lemma 4 of the paper** (the mixing lemma): mixing at scale `ε ≤ δ/2` forces the energy of
moving disks to be at least `log (ρ/δ) / 260`. -/
theorem mixing_lemma : MixingLemma := by
  intro ε δ ρ hε hεδ hδρ hρ X Φ hmix
  have hδ : 0 < δ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hmix' : ∀ p : Plane, ENNReal.ofReal (Real.pi * ε ^ 2 / 4) ≤
      volume (Metric.ball p ε \ (X.toFun '' halfBand)) := by
    intro p
    obtain ⟨_, h⟩ := hmix p
    refine ENNReal.ofReal_le_of_le_toReal ?_
    change 1 / 4 * volume.real (Metric.ball p ε) ≤ volume.real _ at h
    rw [Chord.plane_ball_area p hε.le] at h
    have h' : Real.pi * ε ^ 2 / 4 = 1 / 4 * (Real.pi * ε ^ 2) := by ring
    rw [h']
    exact h
  set L : ℝ := Real.log (ρ / δ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  set C : Set Plane := Shear.coords ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Icc (1 / 8 : ℝ) (3 / 8)) with hC
  have hCm : MeasurableSet C :=
    Shear.coords.measurable (measurableSet_Ico.prod measurableSet_Icc)
  have hCcell : C ⊆ unitCell := by
    rw [unitCell_eq_box]
    exact preimage_mono (prod_mono subset_rfl (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  have hCvol : volume C = ENNReal.ofReal (1 / 4) := by
    rw [hC, volume_coords_box, Real.volume_Ico, Real.volume_Icc]
    norm_num
  -- the inner integral for `c ∈ C`
  have hinner : ∀ c ∈ C, ENNReal.ofReal (Real.pi * ρ ^ 2 / 65) * ENNReal.ofReal L ≤
      ∫⁻ u in Metric.ball c ρ,
        ENNReal.ofReal (Real.log (ρ / max δ (gap X.toFun Φ.toFun ρ u c))) := by
    intro c hc
    have hc1 : (1 / 8 : ℝ) ≤ c 1 ∧ c 1 ≤ 3 / 8 := hc.2
    have hband := ball_subset_halfBand (c := c) (ρ := ρ) (by linarith [hc1.1]) (by linarith [hc1.2])
    have hgap : Continuous fun u => gap X.toFun Φ.toFun ρ u c :=
      (Metric.continuous_infDist_pt _).comp X.continuous
    have hTm : MeasurableSet {u | δ < gap X.toFun Φ.toFun ρ u c} :=
      (isOpen_lt continuous_const hgap).measurableSet
    have hD := volume_diff_good_ge hε hεδ hδρ hρ X Φ hmix' hband
    calc ENNReal.ofReal (Real.pi * ρ ^ 2 / 65) * ENNReal.ofReal L
        ≤ volume (Metric.ball c ρ \ {u | δ < gap X.toFun Φ.toFun ρ u c}) * ENNReal.ofReal L := by
          gcongr
      _ = ∫⁻ u in Metric.ball c ρ \ {u | δ < gap X.toFun Φ.toFun ρ u c}, ENNReal.ofReal L := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ u in Metric.ball c ρ \ {u | δ < gap X.toFun Φ.toFun ρ u c},
            ENNReal.ofReal (Real.log (ρ / max δ (gap X.toFun Φ.toFun ρ u c))) := by
          refine setLIntegral_mono' (Metric.isOpen_ball.measurableSet.diff hTm) fun u hu => ?_
          have : gap X.toFun Φ.toFun ρ u c ≤ δ := not_lt.1 hu.2
          rw [max_eq_left this]
      _ ≤ _ := lintegral_mono_set Set.sdiff_subset
  unfold energy
  calc ENNReal.ofReal (L / 260)
      = ENNReal.ofReal (1 / (Real.pi * ρ ^ 2)) *
          (ENNReal.ofReal (Real.pi * ρ ^ 2 / 65) * ENNReal.ofReal L * volume C) := by
        rw [hCvol, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring
    _ ≤ ENNReal.ofReal (1 / (Real.pi * ρ ^ 2)) *
          ∫⁻ c in unitCell, ∫⁻ u in Metric.ball c ρ,
            ENNReal.ofReal (Real.log (ρ / max δ (gap X.toFun Φ.toFun ρ u c))) := by
        gcongr
        calc ENNReal.ofReal (Real.pi * ρ ^ 2 / 65) * ENNReal.ofReal L * volume C
            = ∫⁻ c in C, ENNReal.ofReal (Real.pi * ρ ^ 2 / 65) * ENNReal.ofReal L := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ c in C, ∫⁻ u in Metric.ball c ρ,
                ENNReal.ofReal (Real.log (ρ / max δ (gap X.toFun Φ.toFun ρ u c))) :=
              setLIntegral_mono' hCm hinner
          _ ≤ _ := lintegral_mono_set hCcell

end Bressan.DoubleLog
