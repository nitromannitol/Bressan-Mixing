import TwoThirds.Edge15
import TwoThirds.EdgeHalvingColors
import TwoThirds.EdgeGridActions

/-! # The exchanges that start and end a core round -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- One repeated open band of rectangles. Opening the vertical edges makes
the two regions literal translates, without affecting any agreement claim. -/
def Edge_openBand (x w h D : ℝ) (nr : ℕ) : Set TwoTorus :=
  ⋃ (j : ℕ) (_ : j < nr), rect x (j * D) w h

def Edge_band_action (x w D S X : ℝ) (nr : ℕ) : EdgeAction :=
  .swap (Edge_openBand x w S D nr) (Edge_openBand (x + X) w S D nr) (pt X 0)

theorem Edge_openBand_periodic {x w h D s : ℝ} {nr r : ℕ}
    (hN : (nr : ℝ) * D = 1) (hs : s = (r : ℝ) * D) (z : TwoTorus) :
    up s z ∈ Edge_openBand x w h D nr ↔ z ∈ Edge_openBand x w h D nr := by
  have hnr : 0 < nr := by
    by_contra h
    have he : nr = 0 := by omega
    simp [he] at hN
  apply Edge_up_invariant_of_order hnr
  · intro v
    have he : (nr : ℝ) * s = (r : ℝ) := by rw [hs, mul_left_comm, hN, mul_one]
    have hp : pt 0 (r : ℝ) = pt 0 0 :=
      pt_eq_iff.2 ⟨⟨0, by simp⟩, ⟨(r : ℤ), by push_cast; ring⟩⟩
    rw [he, Edge_up_pt, hp]
    simp [pt]
  · intro v hv
    obtain ⟨j, hj, hRect⟩ := mem_iUnion₂.1 hv
    have hloc := Edge_translate_mem_rect 0 s hRect
    rw [← Edge_up_pt, add_zero, hs, ← add_mul, ← Nat.cast_add] at hloc
    have hmod : rect x ((j + r : ℕ) * D) w h = rect x (((j + r) % nr : ℕ) * D) w h := by
      have hdiv : ((j + r : ℕ) : ℝ) * D =
          (((j + r) % nr : ℕ) : ℝ) * D + ((((j + r) / nr : ℕ) : ℝ)) := by
        have hcast : ((j + r : ℕ) : ℝ) =
            ((((j + r) / nr : ℕ) : ℝ)) * nr + (((j + r) % nr : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod' (j + r) nr).symm
        rw [hcast]
        linear_combination (((j + r) / nr : ℕ) : ℝ) * hN
      rw [hdiv, Edge_rect_add_nat]
    rw [hmod, ← hs] at hloc
    exact mem_iUnion₂.2 ⟨(j + r) % nr, Nat.mod_lt _ hnr, hloc⟩

theorem Edge_band_colorSafe {k t nr r : ℕ} {x w D S X s : ℝ}
    (hD : 0 < D) (hS : S ≤ D) (hN : (nr : ℝ) * D = 1) (hs : s = (r : ℝ) * D)
    (hw : 0 ≤ w) (hX : w ≤ X) (hx : 0 ≤ x) (hx₁ : x + X + w ≤ 1) :
    (Edge_band_action x w D S X nr).ColorSafe k t s univ := by
  have hheight : ∀ j : ℕ, j < nr → (j : ℝ) * D + S ≤ 1 := by
    intro j hj
    have hjr : (j : ℝ) + 1 ≤ nr := by exact_mod_cast (Nat.succ_le_of_lt hj)
    have hmul := mul_le_mul_of_nonneg_right hjr hD.le
    linarith
  refine ⟨(isOpen_iUnion fun (j : ℕ) => isOpen_iUnion fun (_ : j < nr) => isOpen_rect x (j * D) w S).measurableSet,
    (isOpen_iUnion fun (j : ℕ) => isOpen_iUnion fun (_ : j < nr) => isOpen_rect (x + X) (j * D) w S).measurableSet,
    ?_, ?_, ?_, Edge_openBand_periodic hN hs, Edge_openBand_periodic hN hs, fun _ => Iff.rfl⟩
  · apply Set.disjoint_left.2
    intro z hz hw'
    obtain ⟨j, hj, h1⟩ := mem_iUnion₂.1 hz
    obtain ⟨j', hj', h2⟩ := mem_iUnion₂.1 hw'
    have h1x := ((Edge_mem_rect_box hx (by linarith) (by positivity) (hheight j hj) z).1 h1).1.2
    have h2x := ((Edge_mem_rect_box (by linarith) hx₁ (by positivity) (hheight j' hj') z).1 h2).1.1
    linarith
  · intro z hz
    obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 hz
    have hv := Edge_translate_mem_rect X 0 h
    rw [add_zero] at hv
    exact mem_iUnion₂.2 ⟨j, hj, hv⟩
  · intro z hz
    obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 hz
    have hv := Edge_translate_mem_rect (-X) 0 h
    rw [add_zero, add_neg_cancel_right] at hv
    refine mem_iUnion₂.2 ⟨j, hj, ?_⟩
    have hpt : pt (-X) 0 = -pt X 0 := by simp [pt, AddCircle.coe_neg]
    simpa only [hpt, ← sub_eq_add_neg] using hv

/-- The open strip and the original column intersected with the large band
agree off the two vertical boundary lines of the strip. -/
theorem Edge_openBand_inter {x l w S D : ℝ} {nr : ℕ}
    (hx : 0 ≤ x) (hxS : x + S ≤ 1) (hD : 0 ≤ D) (hS : S ≤ D)
    (hn : (nr : ℝ) * D ≤ 1) (hl : x ≤ l) (hr : l + w ≤ x + S) {z : TwoTorus}
    (h₁ : z.1 ≠ (l : UnitAddCircle)) (h₂ : z.1 ≠ ((l + w : ℝ) : UnitAddCircle)) :
    z ∈ column l (l + w) ∩ Edge_band x S D nr ↔ z ∈ Edge_openBand l w S D nr := by
  constructor
  · rintro ⟨hcol, hband⟩
    obtain ⟨j, hj, hrect⟩ := mem_iUnion₂.1 hband
    have hx' : 0 ≤ l := hx.trans hl
    have hr' : l + w ≤ 1 := hr.trans hxS
    have hjr : (j : ℝ) + 1 ≤ nr := by exact_mod_cast (Nat.succ_le_of_lt hj)
    have hmul := mul_le_mul_of_nonneg_right hjr hD
    have hy : (j : ℝ) * D + S ≤ 1 := by linarith
    have hcolBounds := Edge_col_rep hx' hr' hcol h₁ h₂
    have hrectBounds := ((Edge_mem_rect_box hx hxS (mul_nonneg (Nat.cast_nonneg _) hD) hy z).1 hrect).2
    exact mem_iUnion₂.2 ⟨j, hj,
      (Edge_mem_rect_box hx' hr' (mul_nonneg (Nat.cast_nonneg _) hD) hy z).2 ⟨hcolBounds, hrectBounds⟩⟩
  · intro h
    obtain ⟨j, hj, hrect⟩ := mem_iUnion₂.1 h
    refine ⟨?_, mem_iUnion₂.2 ⟨j, hj, Edge_rect_sub hl hr le_rfl le_rfl hrect⟩⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_of_mem_rect hrect
    exact ⟨a, ⟨ha.1.le, ha.2.le⟩, rfl⟩

/-- Replacing the closed strip convention by open strips changes the
exchange only on the finitely many lines at their edges. -/
theorem Edge_band_action_image {k J t nr : ℕ} {x w D S X : ℝ} {Y : Set TwoTorus}
    (hx : 0 ≤ x) (hxS : x + S ≤ 1) (hD : 0 ≤ D) (hS : S ≤ D)
    (hn : (nr : ℝ) * D ≤ 1) (hw : 0 ≤ w) (hX : 0 ≤ X) (hSX : X + w ≤ S) :
    AgreeOn
      {z | exchange (column x (x + w) ∩ Edge_band x S D nr)
        (column (x + X) (x + X + w) ∩ Edge_band x S D nr) (pt X 0) z ∈ Y}
      ((Edge_band_action x w D S X nr).image k J t Y) univ := by
  let lines : Finset ℝ := {x, x + w, x + X, x + X + w}
  refine Edge_agree_of_ae ?_
  filter_upwards [Edge_ae_ne2 lines ∅] with z hz _
  have first := Edge_openBand_inter hx hxS hD hS hn le_rfl
    (by linarith : x + w ≤ x + S) (hz.1 x (by simp [lines]))
    (hz.1 (x + w) (by simp [lines]))
  have second := Edge_openBand_inter hx hxS hD hS hn (le_add_of_nonneg_right hX)
    (by linarith : x + X + w ≤ x + S) (hz.1 (x + X) (by simp [lines]))
    (hz.1 (x + X + w) (by simp [lines]))
  change exchange (column x (x + w) ∩ Edge_band x S D nr)
      (column (x + X) (x + X + w) ∩ Edge_band x S D nr) (pt X 0) z ∈ Y ↔
    exchange (Edge_openBand x w S D nr) (Edge_openBand (x + X) w S D nr) (pt X 0) z ∈ Y
  by_cases ha : z ∈ column x (x + w) ∩ Edge_band x S D nr
  · rw [Edge_ex_pos ha, Edge_ex_pos (first.1 ha)]
  · have ha' : z ∉ Edge_openBand x w S D nr := fun h => ha (first.2 h)
    by_cases hb : z ∈ column (x + X) (x + X + w) ∩ Edge_band x S D nr
    · rw [Edge_ex_mid ha hb, Edge_ex_mid ha' (second.1 hb)]
    · rw [Edge_ex_out ha hb, Edge_ex_out ha' (fun h => hb (second.2 h))]


/-- The band exchange carries fine tiles by a horizontal translation within
its support window. -/
theorem Edge_band_gridSafe {k t nr N : ℕ} {x w D S X : ℝ} {E : Set TwoTorus}
    (hN : (N : ℝ) * (Par.e k t / 2) = 1) (hX0 : 0 ≤ X)
    (hx : Edge_onGrid (Par.e k t / 2) x) (hX : Edge_onGrid (Par.e k t / 2) X)
    (hw : Edge_onGrid (Par.e k t / 2) w) (hD : Edge_onGrid (Par.e k t / 2) D)
    (hS : Edge_onGrid (Par.e k t / 2) S) (hE : column x (x + X + w) ⊆ E) :
    (Edge_band_action x w D S X nr).GridSafe k t E := by
  have he : 0 < Par.e k t := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]
    positivity
  have whole (l : ℝ) (hl : Edge_onGrid (Par.e k t / 2) l) :
      Edge_wholeTiles (Par.e k t) (Edge_openBand l w S D nr) := by
    apply Edge_wholeTiles_iUnion
    intro j
    apply Edge_wholeTiles_iUnion
    intro _
    exact Edge_whole_rect_of_grid he hN hl (Edge_onGrid_nat_mul j hD) hw hS
  refine ⟨whole x hx, whole (x + X) (Edge_onGrid_add hx hX), ?_, ?_⟩
  · apply Edge_exchange_mapsTo_of_sub
    · intro z hz
      obtain ⟨j, -, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨u, v, hu, -, rfl⟩ := exists_of_mem_rect hz
      exact hE ⟨u, ⟨hu.1.le, by linarith [hu.2]⟩, rfl⟩
    · intro z hz
      obtain ⟨j, -, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨u, v, hu, -, rfl⟩ := exists_of_mem_rect hz
      exact hE ⟨u, ⟨by linarith [hu.1], hu.2.le⟩, rfl⟩
    · intro z hz
      obtain ⟨j, hj, hr⟩ := mem_iUnion₂.1 hz
      have hez := Edge_translate_mem_rect X 0 hr
      rw [add_zero] at hez
      exact mem_iUnion₂.2 ⟨j, hj, hez⟩
    · intro z hz
      obtain ⟨j, hj, hr⟩ := mem_iUnion₂.1 hz
      have hez := Edge_translate_mem_rect (-X) 0 hr
      rw [add_zero, add_neg_cancel_right] at hez
      refine mem_iUnion₂.2 ⟨j, hj, ?_⟩
      have hpt : pt (-X) 0 = -pt X 0 := by simp [pt]
      simpa only [hpt, ← sub_eq_add_neg] using hez
  · obtain ⟨a, ha⟩ := hX
    exact ⟨a, 0, by rw [ha]; simp⟩


end TwoThirds
