import TwoThirds.HalfFlowODE
import Superexponential.TurnFlowRegular
import Superexponential.TurnFlowPlane

/-!
# The flow of the half turn field compresses Lebesgue measure at most ten times

`IsRegularLagrangianFlow` asks for finite constants `C_h` with `(X t)_* (λ|A_h) ≤ C_h λ`, not for
the constant `1`; we prove the constant `10` (`halfFlowCompression`, the bound `HalfFlowCompression`
of `HalfFlowODE` with `16`). The route reuses the quarter turn of `Superexponential`:

* in the scaled coordinates `s = (y₁/w, y₂/h)`, inside the square `supNorm s < 1/2`, the half turn
  motion at time `t ≤ 1/2` is the quarter turn flow `centeredTurnFlow 1 true (2t)`
  (`HalfFlowReg_U_first`), and at time `t ≥ 1/2` it is the quarter turn `rot` of
  `centeredTurnFlow 1 true (2t - 1)` (`HalfFlowReg_U_second`); this uses the periodicity
  `squarePath (θ - 8) = squarePath θ` on `[5, 11]`;
* so the unit map compresses at most `9 + 1` times (`centeredTurnFlowRegular`, `preserves_rot`);
* the scaling `diag(w, h)` conjugates it to `halfCenteredFlow` (`HalfFlowReg_centered_le`);
* on each cell of the plane the flow is a translate of `halfCenteredFlow`, as in
  `Superexponential.TurnFlowPlane` (with center `(x₀ + w/2, y₀ + h/2)` and `ℓ = 0`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus Plane project centered squarePath supNorm squareAngle edge
  centeredTurnFlow centeredTurnFlowRegular pl pl_add)
open Superexponential.TurnFlow
open Superexponential.TurnFlowRegular (rot preserves_rot smul_rot unitClamp_of_le unitClamp_of_mem
  squarePath_m1 squarePath_0 squarePath_1 squarePath_3 squarePath_4 edge_Ico₆)

/-! ### `squarePath` is `8`-periodic on `[5, 11]` -/

theorem HalfFlowReg_edge {w : ℝ} (h₁ : 9 ≤ w) (h₂ : w ≤ 11) : edge w = 10 - w := by
  unfold edge
  rw [abs_of_nonneg (by linarith : 0 ≤ w + 8), abs_of_nonneg (by linarith : 0 ≤ w),
    abs_of_nonneg (by linarith : 0 ≤ w - 8), unitClamp_of_le (by linarith),
    unitClamp_of_le (by linarith), unitClamp_of_mem (by linarith) (by linarith)]
  ring

theorem HalfFlowReg_squarePath_5 {w : ℝ} (h₁ : 9 ≤ w) (h₂ : w ≤ 11) :
    squarePath w = (10 - w, 1) := by
  unfold squarePath
  rw [HalfFlowReg_edge h₁ h₂, edge_Ico₆ (by linarith) (by linarith)]

theorem HalfFlowReg_squarePath_sub_eight {θ : ℝ} (h₁ : 5 ≤ θ) (h₂ : θ ≤ 11) :
    squarePath (θ - 8) = squarePath θ := by
  rcases le_total θ 7 with a | a
  · rw [squarePath_m1 (by linarith) (by linarith), squarePath_3 h₁ a,
      show θ - 8 + 2 = θ - 6 by ring]
  rcases le_total θ 9 with b | b
  · rw [squarePath_0 (by linarith) (by linarith), squarePath_4 a b]
  · rw [squarePath_1 (by linarith) (by linarith), HalfFlowReg_squarePath_5 b h₂,
      show 2 - (θ - 8) = 10 - θ by ring]

/-! ### The half turn motion and the quarter turn flow -/

/-- For `t ≤ 1/2` the half turn motion is the quarter turn flow at time `2t`. -/
theorem HalfFlowReg_U_first {s : ℝ × ℝ} (hs : supNorm s < 1 / 2) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : HalfFlow_U s t = centeredTurnFlow 1 true (2 * t) s := by
  rw [centeredTurnFlow_of_lt hs]
  unfold HalfFlow_U
  simp only [angleShift, if_true]
  by_cases h0 : s = 0
  · subst h0; simp [supNorm]
  · obtain ⟨⟨b1, b2⟩, _⟩ := squareAngle_spec h0
    congr 1
    unfold HalfFlow_angle
    split_ifs with h5
    · rw [← HalfFlowReg_squarePath_sub_eight (θ := squareAngle s + 2 * (2 * t))
        (by linarith [ht.1]) (by linarith [ht.2])]
      congr 1; ring
    · congr 1; ring

/-- For `t ≥ 1/2` the half turn motion is the quarter turn of the quarter turn flow at time
`2t - 1`. -/
theorem HalfFlowReg_U_second {s : ℝ × ℝ} (hs : supNorm s < 1 / 2) {t : ℝ}
    (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    HalfFlow_U s t = rot (centeredTurnFlow 1 true (2 * t - 1) s) := by
  rw [centeredTurnFlow_of_lt hs]
  unfold HalfFlow_U
  simp only [angleShift, if_true]
  by_cases h0 : s = 0
  · subst h0; simp [supNorm, rot]; rfl
  · obtain ⟨⟨a1, a2⟩, _⟩ := HalfFlow_angle_spec h0
    obtain ⟨⟨b1, b2⟩, _⟩ := squareAngle_spec h0
    rw [← smul_rot]
    congr 1
    rw [show HalfFlow_angle s + 4 * t = (HalfFlow_angle s + 4 * t - 2) + 2 by ring,
      Superexponential.TurnFlowRegular.squarePath_add_two (by linarith [ht.1])
        (by linarith [ht.2])]
    congr 1
    unfold HalfFlow_angle
    split_ifs with h5
    · rw [← HalfFlowReg_squarePath_sub_eight (θ := squareAngle s + 2 * (2 * t - 1))
        (by linarith [ht.1]) (by linarith [ht.2])]
      congr 1; ring
    · congr 1; ring

/-- The half turn in the scaled coordinates. -/
def HalfFlowReg_unit (t : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  if supNorm s < 1 / 2 then HalfFlow_U s t else s

theorem HalfFlowReg_measurable_rot : Measurable rot :=
  (measurable_snd.neg).prodMk measurable_fst

/-- The half turn in the scaled coordinates compresses measure at most ten times. -/
theorem HalfFlowReg_unit_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {B : Set (ℝ × ℝ)}
    (hB : MeasurableSet B) : volume (HalfFlowReg_unit t ⁻¹' B) ≤ 10 * volume B := by
  have hcell : ∀ s : ℝ × ℝ, supNorm s < 1 / 2 →
      s ∈ (Ico (-(1/2) : ℝ) (1/2) ×ˢ Ico (-(1/2) : ℝ) (1/2)) := by
    intro s hs
    have a1 := abs_lt.mp (lt_of_le_of_lt (abs_fst_le_supNorm s) hs)
    have a2 := abs_lt.mp (lt_of_le_of_lt (abs_snd_le_supNorm s) hs)
    exact ⟨⟨a1.1.le, a1.2⟩, ⟨a2.1.le, a2.2⟩⟩
  obtain ⟨τ, B', hτ, hB', hvol, hsub⟩ : ∃ τ : ℝ, ∃ B' : Set (ℝ × ℝ), τ ∈ Icc (0 : ℝ) 1 ∧
      MeasurableSet B' ∧ volume B' ≤ volume B ∧
      ∀ s, supNorm s < 1 / 2 → HalfFlow_U s t ∈ B → centeredTurnFlow 1 true τ s ∈ B' := by
    rcases le_total t (1 / 2) with h | h
    · refine ⟨2 * t, B, ⟨by linarith [ht.1], by linarith⟩, hB, le_rfl, fun s hs hU => ?_⟩
      rwa [← HalfFlowReg_U_first hs ⟨ht.1, h⟩]
    · refine ⟨2 * t - 1, rot ⁻¹' B, ⟨by linarith, by linarith [ht.2]⟩,
        HalfFlowReg_measurable_rot hB, preserves_rot B, fun s hs hU => ?_⟩
      rw [HalfFlowReg_U_second hs ⟨h, ht.2⟩] at hU
      exact hU
  have hcover : HalfFlowReg_unit t ⁻¹' B ⊆ (centeredTurnFlow 1 true τ ⁻¹' B' ∩
      (Ico (-(1/2) : ℝ) (1/2) ×ˢ Ico (-(1/2) : ℝ) (1/2))) ∪ B := by
    intro s hs
    simp only [mem_preimage, HalfFlowReg_unit] at hs
    by_cases h : supNorm s < 1 / 2
    · rw [if_pos h] at hs; exact Or.inl ⟨hsub s h hs, hcell s h⟩
    · rw [if_neg h] at hs; exact Or.inr hs
  calc volume (HalfFlowReg_unit t ⁻¹' B)
      ≤ volume (centeredTurnFlow 1 true τ ⁻¹' B' ∩
          (Ico (-(1/2) : ℝ) (1/2) ×ˢ Ico (-(1/2) : ℝ) (1/2))) + volume B :=
        (measure_mono hcover).trans (measure_union_le _ _)
    _ ≤ 9 * volume B' + volume B :=
        add_le_add (centeredTurnFlowRegular 1 true one_pos le_rfl τ hτ B' hB') le_rfl
    _ ≤ 9 * volume B + volume B := add_le_add (mul_le_mul_left' hvol 9) le_rfl
    _ = 10 * volume B := by ring

/-! ### Scaling -/

theorem HalfFlowReg_centered_eq {w h t : ℝ} (hw : 0 < w) (hh : 0 < h) (y : ℝ × ℝ) :
    halfCenteredFlow w h t y = lin2 w 0 0 h (HalfFlowReg_unit t (HalfFlow_un w h y)) := by
  rw [lin2_apply]
  unfold HalfFlowReg_unit
  by_cases hlt : supNorm (HalfFlow_un w h y) < 1 / 2
  · rw [HalfFlow_of_lt hlt, if_pos hlt]; simp
  · rw [HalfFlow_of_not_lt hlt, if_neg hlt]
    have := hw.ne'
    have := hh.ne'
    unfold HalfFlow_un
    refine Prod.ext ?_ ?_ <;> dsimp only <;> field_simp <;> ring

/-- The centered flow compresses measure at most ten times. -/
theorem HalfFlowReg_centered_le {w h t : ℝ} (hw : 0 < w) (hh : 0 < h) (ht : t ∈ Icc (0 : ℝ) 1)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    volume (halfCenteredFlow w h t ⁻¹' B) ≤ 10 * volume B := by
  have hun : (HalfFlow_un w h : ℝ × ℝ → ℝ × ℝ) = lin2 (1 / w) 0 0 (1 / h) := by
    funext y
    rw [lin2_apply]
    unfold HalfFlow_un
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  have e : halfCenteredFlow w h t ⁻¹' B =
      lin2 (1 / w) 0 0 (1 / h) ⁻¹' (HalfFlowReg_unit t ⁻¹' (lin2 w 0 0 h ⁻¹' B)) := by
    ext y
    simp only [mem_preimage]
    rw [HalfFlowReg_centered_eq hw hh, hun]
  have d1 : LinearMap.det (lin2 (1 / w) 0 0 (1 / h)) ≠ 0 := by
    rw [lin2_det, mul_zero, sub_zero]; positivity
  have d2 : LinearMap.det (lin2 w 0 0 h) ≠ 0 := by
    rw [lin2_det, mul_zero, sub_zero]; positivity
  have hB2 : MeasurableSet (lin2 w 0 0 h ⁻¹' B) :=
    (LinearMap.continuous_of_finiteDimensional (lin2 w 0 0 h)).measurable hB
  have h1 := HalfFlowReg_unit_le ht hB2
  rw [Measure.addHaar_preimage_linearMap volume d2, lin2_det] at h1
  rw [e, Measure.addHaar_preimage_linearMap volume d1, lin2_det]
  have r1 : |(1 / w * (1 / h) - 0 * 0)⁻¹| = w * h := by
    rw [mul_zero, sub_zero, abs_of_pos (by positivity)]; field_simp
  have r2 : |(w * h - 0 * 0)⁻¹| = (w * h)⁻¹ := by
    rw [mul_zero, sub_zero, abs_of_pos (by positivity)]
  rw [r2] at h1
  rw [r1]
  have k : ENNReal.ofReal (w * h) * ENNReal.ofReal (w * h)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  calc ENNReal.ofReal (w * h) * volume (HalfFlowReg_unit t ⁻¹' (lin2 w 0 0 h ⁻¹' B))
      ≤ ENNReal.ofReal (w * h) * (10 * (ENNReal.ofReal (w * h)⁻¹ * volume B)) :=
        mul_le_mul_left' h1 _
    _ = 10 * ((ENNReal.ofReal (w * h) * ENNReal.ofReal (w * h)⁻¹) * volume B) := by ring
    _ = 10 * volume B := by rw [k, one_mul]

/-! ### From the centered cell to the plane -/

theorem HalfFlowReg_center (x₀ y₀ w h : ℝ) :
    halfCenter x₀ y₀ w h = Superexponential.turnCenter (x₀ + w / 2) (y₀ + h / 2) 0 := by
  simp [halfCenter, Superexponential.turnCenter]

theorem HalfFlowReg_eq_on_K {x₀ y₀ w h t : ℝ} {n : ℤ × ℤ} {x : Plane}
    (hx : x ∈ Superexponential.TurnFlowPlane.K (x₀ + w / 2) (y₀ + h / 2) 0 n) :
    halfFlow x₀ y₀ w h t x =
      (Superexponential.TurnFlowPlane.E (x₀ + w / 2) (y₀ + h / 2) 0 n).symm
        (halfCenteredFlow w h t (Superexponential.TurnFlowPlane.E (x₀ + w / 2) (y₀ + h / 2) 0 n x)) := by
  have hc : HalfFlow_cen x₀ y₀ w h x =
      Superexponential.TurnFlowPlane.E (x₀ + w / 2) (y₀ + h / 2) 0 n x := by
    unfold HalfFlow_cen
    rw [HalfFlowReg_center]
    exact Superexponential.TurnFlowPlane.centered_eq_E _ _ _ hx
  unfold halfFlow
  rw [hc, Superexponential.TurnFlowPlane.E_symm_apply]
  set y := Superexponential.TurnFlowPlane.E (x₀ + w / 2) (y₀ + h / 2) 0 n x with hy
  have hxy : x = pl (y + Superexponential.TurnFlowPlane.shift (x₀ + w / 2) (y₀ + h / 2) 0 n) := by
    rw [hy, ← Superexponential.TurnFlowPlane.E_symm_apply]; simp
  set Y := halfCenteredFlow w h t y
  have : toPlane (Y - y) = pl (Y - y) := rfl
  rw [this]
  conv_lhs => rw [hxy]
  rw [← pl_add]
  congr 1
  abel

theorem HalfFlowReg_cell_le {x₀ y₀ w h t : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h)
    (hh1 : h ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) (n : ℤ × ℤ) {B : Set Plane} (hB : MeasurableSet B) :
    volume (halfFlow x₀ y₀ w h t ⁻¹' B ∩
        Superexponential.TurnFlowPlane.K (x₀ + w / 2) (y₀ + h / 2) 0 n) ≤
      10 * volume (B ∩ Superexponential.TurnFlowPlane.K (x₀ + w / 2) (y₀ + h / 2) 0 n) := by
  set e := Superexponential.TurnFlowPlane.E (x₀ + w / 2) (y₀ + h / 2) 0 n with he
  set Y := halfCenteredFlow w h t with hY
  set B' : Set (ℝ × ℝ) := e.symm ⁻¹' B with hB'
  have hB'm : MeasurableSet B' := e.symm.measurable hB
  have h1 : halfFlow x₀ y₀ w h t ⁻¹' B ∩
      Superexponential.TurnFlowPlane.K (x₀ + w / 2) (y₀ + h / 2) 0 n =
      e ⁻¹' (Y ⁻¹' (B' ∩ Superexponential.TurnFlowPlane.cell) ∩
        Superexponential.TurnFlowPlane.cell) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, Superexponential.TurnFlowPlane.K, he, hB']
    constructor
    · rintro ⟨h1, h2⟩
      have hx : x ∈ Superexponential.TurnFlowPlane.K (x₀ + w / 2) (y₀ + h / 2) 0 n := h2
      rw [HalfFlowReg_eq_on_K hx] at h1
      exact ⟨⟨h1, HalfFlow_mem_cell hw hw1 hh hh1 ht h2⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩
      have hx : x ∈ Superexponential.TurnFlowPlane.K (x₀ + w / 2) (y₀ + h / 2) 0 n := h2
      rw [HalfFlowReg_eq_on_K hx]
      exact ⟨h1, h2⟩
  have h2 : B ∩ Superexponential.TurnFlowPlane.K (x₀ + w / 2) (y₀ + h / 2) 0 n =
      e ⁻¹' (B' ∩ Superexponential.TurnFlowPlane.cell) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, Superexponential.TurnFlowPlane.K, hB',
      MeasurableEquiv.symm_apply_apply]
    rfl
  have h3 : volume (Y ⁻¹' (B' ∩ Superexponential.TurnFlowPlane.cell) ∩
      Superexponential.TurnFlowPlane.cell) ≤
      10 * volume (B' ∩ Superexponential.TurnFlowPlane.cell) :=
    (measure_mono inter_subset_left).trans (HalfFlowReg_centered_le hw hh ht
      (hB'm.inter (measurableSet_Ico.prod measurableSet_Ico)))
  rw [h1, h2, (Superexponential.TurnFlowPlane.E_preserves _ _ _ n).measure_preimage_equiv,
    (Superexponential.TurnFlowPlane.E_preserves _ _ _ n).measure_preimage_equiv]
  exact h3

/-- The flow of the half turn field compresses Lebesgue measure at most ten times. -/
theorem halfFlow_compression_ten {x₀ y₀ w h t : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h)
    (hh1 : h ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) {B : Set Plane} (hB : MeasurableSet B) :
    volume (halfFlow x₀ y₀ w h t ⁻¹' B) ≤ 10 * volume B := by
  set K := Superexponential.TurnFlowPlane.K (x₀ + w / 2) (y₀ + h / 2) 0 with hK
  have hcover : halfFlow x₀ y₀ w h t ⁻¹' B = ⋃ n, (halfFlow x₀ y₀ w h t ⁻¹' B ∩ K n) := by
    rw [← inter_iUnion, hK, Superexponential.TurnFlowPlane.iUnion_K, inter_univ]
  have hcoverB : B = ⋃ n, (B ∩ K n) := by
    rw [← inter_iUnion, hK, Superexponential.TurnFlowPlane.iUnion_K, inter_univ]
  calc volume (halfFlow x₀ y₀ w h t ⁻¹' B)
      ≤ ∑' n, volume (halfFlow x₀ y₀ w h t ⁻¹' B ∩ K n) :=
        (congrArg volume hcover).le.trans (measure_iUnion_le _)
    _ ≤ ∑' n, 10 * volume (B ∩ K n) :=
        ENNReal.tsum_le_tsum fun n => HalfFlowReg_cell_le hw hw1 hh hh1 ht n hB
    _ = 10 * ∑' n, volume (B ∩ K n) := ENNReal.tsum_mul_left
    _ = 10 * volume B := by
        congr 1
        conv_rhs => rw [hcoverB]
        exact (measure_iUnion
          ((Superexponential.TurnFlowPlane.disjoint_K _ _ _).mono
            fun n m h => h.mono inter_subset_right inter_subset_right)
          fun n => hB.inter (Superexponential.TurnFlowPlane.measurableSet_K _ _ _ n)).symm

/-- The compression bound `HalfFlowCompression` (with `16`). -/
theorem halfFlowCompression : HalfFlowCompression := by
  intro x₀ y₀ w h hw hw1 hh hh1 t ht B hB
  exact (halfFlow_compression_ten hw hw1 hh hh1 ht hB).trans
    (mul_le_mul_right' (by norm_num) _)

end TwoThirds
