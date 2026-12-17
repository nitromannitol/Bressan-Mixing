import Superexponential.TurnField
import TwoThirds.SlideJacobian

/-!
# The field of a half turn (tex 443), static part

For the half turn `Move.half x₀ y₀ w h` of `rect x₀ y₀ w h`, with center `c = (x₀ + w/2, y₀ + h/2)`
and `y` the representative of `z - c` in `[-1/2, 1/2)²`, the paper takes
`v = 2 ℓ₁ ℓ₂ (-∂₂G, ∂₁G)`, `G(y) = min(max(|y₁|/ℓ₁, |y₂|/ℓ₂), 1/2)²`, `ℓ₁ = w`, `ℓ₂ = h`, that is
* `(0, 4 h y₁ / w)` where `|y₂|/h < |y₁|/w < 1/2` (`hLR`),
* `(-4 w y₂ / h, 0)` where `|y₁|/w ≤ |y₂|/h < 1/2` (`hTB`),
* `0` outside the rectangle (`hField`, `halfField`).
At `y₁ > 0` on `hLR` the field points up: it turns counterclockwise, at speed `4 h ρ` on the
vertical sides of the level rectangle `ρ = max(|y₁|/w, |y₂|/h)`, whose perimeter `4ρ(w + h)` it
covers in time `2`; so the time-one map is `y ↦ -y`, the half turn.

`halfField_measurable`, `halfField_bounded` (by `2 max(w, h)`), `halfField_divFree`.

The divergence is reduced to the square case `Superexponential.TurnSlices.divFree_core` by the
change of variables `y = (w s₁, h s₂)` (`HalfField_half_scale`, with `Measure.map_linearMap_addHaar_eq_smul_addHaar`):
in the variable `s` the field is twice the square field of half-side `1/2`, tested against
`Φ(w s₁, h s₂)` (`HalfField_c1fun_scale`). The passage from the torus to centered coordinates
(`HalfField_half_pairing`) is that of `Superexponential.integral_pairing`.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus Plane project lattice unitCell DivergenceFree pl pl_add centered
  centered_pl measurable_centered measurable_project measurable_toLp_pair periodic_bound
  project_add_lattice integral_unitCell_pl continuous_pl c1fun_of_contDiff
  fderiv_periodic_of_periodic contDiff_one_of_infty fderiv_apply_eq)
open Superexponential.TurnSlices (TB LR C1Fun cell_translate divFree_core)
open Superexponential.Smoothing.FlowDivergence (e₀ e₁)

/-! ### The field -/

/-- The right and left triangles `|y₂|/h < |y₁|/w < 1/2`. -/
def hLR (w h : ℝ) : Set (ℝ × ℝ) := {y | |y.2| / h < |y.1| / w ∧ |y.1| / w < 1 / 2}

/-- The top and bottom triangles `|y₁|/w ≤ |y₂|/h < 1/2`. -/
def hTB (w h : ℝ) : Set (ℝ × ℝ) := {y | |y.1| / w ≤ |y.2| / h ∧ |y.2| / h < 1 / 2}

/-- The field of the half turn in the centered coordinates `y`. -/
def hField (w h : ℝ) (y : ℝ × ℝ) : Plane :=
  if max (|y.1| / w) (|y.2| / h) < 1 / 2 then
    if |y.2| / h < |y.1| / w then WithLp.toLp 2 ![0, 4 * h * (y.1 / w)]
    else WithLp.toLp 2 ![-(4 * w * (y.2 / h)), 0]
  else 0

/-- The center of `rect x₀ y₀ w h`. -/
def halfCenter (x₀ y₀ w h : ℝ) : TwoTorus :=
  (((x₀ + w / 2 : ℝ) : UnitAddCircle), ((y₀ + h / 2 : ℝ) : UnitAddCircle))

/-- The field `2wh(-∂₂G, ∂₁G)` of the half turn `Move.half x₀ y₀ w h` (tex 443). -/
def halfField (x₀ y₀ w h : ℝ) (z : TwoTorus) : Plane :=
  hField w h (centered (halfCenter x₀ y₀ w h) z)

theorem HalfField_measurableSet_hLR (w h : ℝ) : MeasurableSet (hLR w h) :=
  show MeasurableSet ({y : ℝ × ℝ | |y.2| / h < |y.1| / w} ∩ {y : ℝ × ℝ | |y.1| / w < 1 / 2}) from
    (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop))

theorem HalfField_measurableSet_hTB (w h : ℝ) : MeasurableSet (hTB w h) :=
  show MeasurableSet ({y : ℝ × ℝ | |y.1| / w ≤ |y.2| / h} ∩ {y : ℝ × ℝ | |y.2| / h < 1 / 2}) from
    (measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop))

theorem HalfField_hField_measurable (w h : ℝ) : Measurable (hField w h) := by
  unfold hField
  refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) ?_ ?_) measurable_const
  · exact measurable_toLp_pair measurable_const (by fun_prop)
  · exact measurable_toLp_pair (by fun_prop) measurable_const

theorem halfField_measurable (x₀ y₀ w h : ℝ) : Measurable (halfField x₀ y₀ w h) :=
  (HalfField_hField_measurable w h).comp (measurable_centered _)

theorem HalfField_norm_pair0 (c : ℝ) : ‖(WithLp.toLp 2 ![0, c] : Plane)‖ = |c| := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]

theorem HalfField_norm_pair1 (c : ℝ) : ‖(WithLp.toLp 2 ![c, 0] : Plane)‖ = |c| := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]

theorem HalfField_hField_norm {w h : ℝ} (hw : 0 < w) (hh : 0 < h) (y : ℝ × ℝ) :
    ‖hField w h y‖ ≤ 2 * max w h := by
  have mw := le_max_left w h
  have mh := le_max_right w h
  unfold hField
  split_ifs with h1 h2
  · rw [HalfField_norm_pair0, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * h), abs_div,
      abs_of_pos hw]
    have q : |y.1| / w < 1 / 2 := lt_of_le_of_lt (le_max_left _ _) h1
    have := mul_le_mul_of_nonneg_left q.le (by positivity : (0 : ℝ) ≤ 4 * h)
    linarith
  · rw [HalfField_norm_pair1, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * w), abs_div,
      abs_of_pos hh]
    have q : |y.2| / h < 1 / 2 := lt_of_le_of_lt (le_max_right _ _) h1
    have := mul_le_mul_of_nonneg_left q.le (by positivity : (0 : ℝ) ≤ 4 * w)
    linarith
  · rw [norm_zero]; linarith

/-- The field of the half turn is bounded by `2 max(w, h)`. -/
theorem halfField_bounded (x₀ y₀ w h : ℝ) (hw : 0 < w) (hh : 0 < h) (z : TwoTorus) :
    ‖halfField x₀ y₀ w h z‖ ≤ 2 * max w h :=
  HalfField_hField_norm hw hh _

theorem HalfField_hField_zero (w h : ℝ) (y : ℝ × ℝ) :
    (hField w h y) 0 = (hTB w h).indicator (fun y => -(4 * w * (y.2 / h))) y := by
  unfold hField
  by_cases h1 : max (|y.1| / w) (|y.2| / h) < 1 / 2
  · by_cases h2 : |y.2| / h < |y.1| / w
    · have : y ∉ hTB w h := fun hm => absurd hm.1 (not_le.2 h2)
      rw [if_pos h1, if_pos h2, indicator_of_notMem this]; rfl
    · have : y ∈ hTB w h := ⟨not_lt.1 h2, (max_lt_iff.1 h1).2⟩
      rw [if_pos h1, if_neg h2, indicator_of_mem this]; rfl
  · have : y ∉ hTB w h := fun hm => h1 (max_lt_iff.2 ⟨lt_of_le_of_lt hm.1 hm.2, hm.2⟩)
    rw [if_neg h1, indicator_of_notMem this]; rfl

theorem HalfField_hField_one (w h : ℝ) (y : ℝ × ℝ) :
    (hField w h y) 1 = (hLR w h).indicator (fun y => 4 * h * (y.1 / w)) y := by
  unfold hField
  by_cases h1 : max (|y.1| / w) (|y.2| / h) < 1 / 2
  · by_cases h2 : |y.2| / h < |y.1| / w
    · have : y ∈ hLR w h := ⟨h2, (max_lt_iff.1 h1).1⟩
      rw [if_pos h1, if_pos h2, indicator_of_mem this]; rfl
    · have : y ∉ hLR w h := fun hm => h2 hm.1
      rw [if_pos h1, if_neg h2, indicator_of_notMem this]; rfl
  · have : y ∉ hLR w h := fun hm => h1 (max_lt_iff.2 ⟨hm.2, lt_trans hm.1 hm.2⟩)
    rw [if_neg h1, indicator_of_notMem this]; rfl

/-! ### From the torus to centered coordinates -/

theorem HalfField_hLR_subset_J {w h : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1) :
    hLR w h ⊆ Ico (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ico (-(1 / 2 : ℝ)) (1 / 2) := by
  rintro y ⟨h1, h2⟩
  have a1 : |y.1| < w / 2 := by rw [div_lt_iff₀ hw] at h2; linarith
  have a2 : |y.2| < h / 2 := by
    have := lt_trans h1 h2; rw [div_lt_iff₀ hh] at this; linarith
  rw [abs_lt] at a1 a2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem HalfField_hTB_subset_J {w h : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1) :
    hTB w h ⊆ Ico (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ico (-(1 / 2 : ℝ)) (1 / 2) := by
  rintro y ⟨h1, h2⟩
  have a2 : |y.2| < h / 2 := by rw [div_lt_iff₀ hh] at h2; linarith
  have a1 : |y.1| < w / 2 := by
    have := lt_of_le_of_lt h1 h2; rw [div_lt_iff₀ hw] at this; linarith
  rw [abs_lt] at a1 a2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The pairing of the field with a periodic `(Θ₀, Θ₁)` over the unit cell, in centered
coordinates. -/
theorem HalfField_half_pairing (x₀ y₀ w h : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
    {Θ0 Θ1 : Plane → ℝ} (c0 : Continuous Θ0) (c1 : Continuous Θ1)
    (p0 : ∀ p k, Θ0 (p + lattice k) = Θ0 p) (p1 : ∀ p k, Θ1 (p + lattice k) = Θ1 p) :
    ∫ p in unitCell, ((halfField x₀ y₀ w h (project p)) 0 * Θ0 p +
        (halfField x₀ y₀ w h (project p)) 1 * Θ1 p) =
      ∫ s, ((hTB w h).indicator
            (fun s => -(4 * w * (s.2 / h)) * Θ0 (pl (x₀ + w / 2, y₀ + h / 2) + pl s)) s +
          (hLR w h).indicator
            (fun s => 4 * h * (s.1 / w) * Θ1 (pl (x₀ + w / 2, y₀ + h / 2) + pl s)) s) := by
  set F : Plane → ℝ := fun p => (halfField x₀ y₀ w h (project p)) 0 * Θ0 p +
    (halfField x₀ y₀ w h (project p)) 1 * Θ1 p with hF
  set c₀ : ℝ × ℝ := (x₀ + w / 2, y₀ + h / 2) with hc₀
  have hmT : Measurable fun p => halfField x₀ y₀ w h (project p) :=
    (halfField_measurable x₀ y₀ w h).comp measurable_project
  have hFm : Measurable F := by
    simp only [hF]
    exact (((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp hmT).mul
      c0.measurable).add
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp hmT).mul c1.measurable)
  obtain ⟨B0, hB0⟩ := periodic_bound c0 p0
  obtain ⟨B1, hB1⟩ := periodic_bound c1 p1
  have hM : 0 ≤ 2 * max w h := by have := le_max_left w h; linarith
  have hFb : ∀ p, |F p| ≤ 2 * max w h * B0 + 2 * max w h * B1 := by
    intro p
    have hn := halfField_bounded x₀ y₀ w h hw hh (project p)
    have u0 : |(halfField x₀ y₀ w h (project p)) 0| ≤ 2 * max w h :=
      (PiLp.norm_apply_le _ 0).trans hn
    have u1 : |(halfField x₀ y₀ w h (project p)) 1| ≤ 2 * max w h :=
      (PiLp.norm_apply_le _ 1).trans hn
    simp only [hF]
    calc _ ≤ |(halfField x₀ y₀ w h (project p)) 0 * Θ0 p| +
          |(halfField x₀ y₀ w h (project p)) 1 * Θ1 p| := abs_add_le _ _
      _ ≤ 2 * max w h * B0 + 2 * max w h * B1 := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul u0 (hB0 p) (abs_nonneg _) hM)
          (mul_le_mul u1 (hB1 p) (abs_nonneg _) hM)
  have hFp : ∀ p k, F (p + lattice k) = F p := by
    intro p k
    simp only [hF, project_add_lattice, p0, p1]
  have hper1 : ∀ x y : ℝ, F (pl (x + 1, y)) = F (pl (x, y)) := fun x y => by
    have : pl (x + 1, y) = pl (x, y) + lattice ![1, 0] := by
      ext i; fin_cases i <;> simp [pl, lattice]
    rw [this, hFp]
  have hper2 : ∀ x y : ℝ, F (pl (x, y + 1)) = F (pl (x, y)) := fun x y => by
    have : pl (x, y + 1) = pl (x, y) + lattice ![0, 1] := by
      ext i; fin_cases i <;> simp [pl, lattice]
    rw [this, hFp]
  rw [integral_unitCell_pl]
  rw [cell_translate (f := fun y => F (pl y)) (hFm.comp continuous_pl.measurable)
    (fun y => hFb (pl y)) hper1 hper2 c₀]
  have hJ : ∀ s ∈ Ico (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ico (-(1 / 2 : ℝ)) (1 / 2),
      F (pl (c₀ + s)) = (hTB w h).indicator
            (fun s => -(4 * w * (s.2 / h)) * Θ0 (pl c₀ + pl s)) s +
          (hLR w h).indicator (fun s => 4 * h * (s.1 / w) * Θ1 (pl c₀ + pl s)) s := by
    intro s hs
    have hcen := centered_pl c₀ s hs.1 hs.2
    have hT : halfField x₀ y₀ w h (project (pl (c₀ + s))) = hField w h s :=
      congrArg (hField w h) hcen
    show (halfField x₀ y₀ w h (project (pl (c₀ + s)))) 0 * Θ0 (pl (c₀ + s)) +
      (halfField x₀ y₀ w h (project (pl (c₀ + s)))) 1 * Θ1 (pl (c₀ + s)) = _
    rw [hT]
    simp only [HalfField_hField_zero, HalfField_hField_one, pl_add]
    classical
    simp only [indicator_apply]
    split_ifs <;> ring
  rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) hJ,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro s hs
  rw [indicator_of_notMem (fun h' => hs (HalfField_hTB_subset_J hw hw1 hh hh1 h')),
    indicator_of_notMem (fun h' => hs (HalfField_hLR_subset_J hw hw1 hh hh1 h')), add_zero]

/-! ### The change of variables `y = (w s₁, h s₂)` -/

/-- If the integral of `f (w s₁, h s₂)` vanishes, so does the integral of `f`. -/
theorem HalfField_half_scale {w h : ℝ} {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hw : 0 < w) (hh : 0 < h)
    (h0 : ∫ s : ℝ × ℝ, f (w * s.1, h * s.2) = 0) : ∫ y, f y = 0 := by
  have hdet : LinearMap.det (lin2 w 0 0 h) ≠ 0 := by
    rw [lin2_det, mul_zero, sub_zero]; exact (mul_pos hw hh).ne'
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (ℝ × ℝ))) hdet
  have hc : Continuous (lin2 w 0 0 h) := LinearMap.continuous_of_finiteDimensional _
  have e := integral_map (μ := (volume : Measure (ℝ × ℝ))) hc.measurable.aemeasurable
    (f := f) hf.aestronglyMeasurable
  rw [hmap, integral_smul_measure] at e
  have e2 : ∫ s, f (lin2 w 0 0 h s) = 0 := by simpa [lin2_apply] using h0
  rw [e2, smul_eq_mul] at e
  have hpos : (ENNReal.ofReal |(LinearMap.det (lin2 w 0 0 h))⁻¹|).toReal ≠ 0 := by
    rw [ENNReal.toReal_ofReal (abs_nonneg _)]; exact abs_ne_zero.2 (inv_ne_zero hdet)
  exact (mul_eq_zero.1 e).resolve_left hpos

/-- A `C¹` function in the variables `(a s₁, b s₂)`. -/
theorem HalfField_c1fun_scale {Φ D1 D2 : ℝ × ℝ → ℝ} (hΦ : C1Fun Φ D1 D2) (a b : ℝ) :
    C1Fun (fun s => Φ (a * s.1, b * s.2)) (fun s => a * D1 (a * s.1, b * s.2))
      (fun s => b * D2 (a * s.1, b * s.2)) where
  cont := hΦ.cont.comp (by fun_prop)
  cont1 := continuous_const.mul (hΦ.cont1.comp (by fun_prop))
  cont2 := continuous_const.mul (hΦ.cont2.comp (by fun_prop))
  d1 := fun x y => by
    have h2 : HasDerivAt (fun s : ℝ => a * s) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    exact ((hΦ.d1 (a * x) (b * y)).comp x h2).congr_deriv (mul_comm _ _)
  d2 := fun x y => by
    have h2 : HasDerivAt (fun t : ℝ => b * t) b y := by
      simpa using (hasDerivAt_id y).const_mul b
    exact ((hΦ.d2 (a * x) (b * y)).comp y h2).congr_deriv (mul_comm _ _)

theorem HalfField_mem_hTB_scale {w h : ℝ} (hw : 0 < w) (hh : 0 < h) (s : ℝ × ℝ) :
    ((w * s.1, h * s.2) : ℝ × ℝ) ∈ hTB w h ↔ s ∈ TB (1 / 2) := by
  show (|w * s.1| / w ≤ |h * s.2| / h ∧ |h * s.2| / h < 1 / 2) ↔ (|s.1| ≤ |s.2| ∧ |s.2| < 1 / 2)
  rw [abs_mul, abs_mul, abs_of_pos hw, abs_of_pos hh, mul_div_cancel_left₀ _ hw.ne',
    mul_div_cancel_left₀ _ hh.ne']

theorem HalfField_mem_hLR_scale {w h : ℝ} (hw : 0 < w) (hh : 0 < h) (s : ℝ × ℝ) :
    ((w * s.1, h * s.2) : ℝ × ℝ) ∈ hLR w h ↔ s ∈ LR (1 / 2) := by
  show (|h * s.2| / h < |w * s.1| / w ∧ |w * s.1| / w < 1 / 2) ↔ (|s.2| < |s.1| ∧ |s.1| < 1 / 2)
  rw [abs_mul, abs_mul, abs_of_pos hw, abs_of_pos hh, mul_div_cancel_left₀ _ hw.ne',
    mul_div_cancel_left₀ _ hh.ne']

/-! ### Divergence -/

/-- The field of the half turn is divergence-free. -/
theorem halfField_divFree (x₀ y₀ w h : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1) :
    DivergenceFree (halfField x₀ y₀ w h) := by
  intro φ hφ
  have hφ1 : ContDiff ℝ 1 φ := contDiff_one_of_infty hφ.1
  have c0 : Continuous fun p => fderiv ℝ φ p e₀ :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have c1 : Continuous fun p => fderiv ℝ φ p e₁ :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have p0 : ∀ p k, fderiv ℝ φ (p + lattice k) e₀ = fderiv ℝ φ p e₀ := fun p k => by
    rw [fderiv_periodic_of_periodic hφ.2 p k]
  have p1 : ∀ p k, fderiv ℝ φ (p + lattice k) e₁ = fderiv ℝ φ p e₁ := fun p k => by
    rw [fderiv_periodic_of_periodic hφ.2 p k]
  have e : ∀ p, fderiv ℝ φ p (halfField x₀ y₀ w h (project p)) =
      (halfField x₀ y₀ w h (project p)) 0 * fderiv ℝ φ p e₀ +
        (halfField x₀ y₀ w h (project p)) 1 * fderiv ℝ φ p e₁ := fun p => fderiv_apply_eq _ _
  simp_rw [e]
  rw [HalfField_half_pairing x₀ y₀ w h hw hw1 hh hh1 c0 c1 p0 p1]
  have hC := HalfField_c1fun_scale (c1fun_of_contDiff hφ1 (pl (x₀ + w / 2, y₀ + h / 2))) w h
  have core := divFree_core hC (L := 1 / 2) (by norm_num)
  have core2 := congrArg (fun r => 2 * r) core
  simp only [mul_zero] at core2
  rw [← integral_const_mul] at core2
  have cp := continuous_pl
  refine HalfField_half_scale ?_ hw hh ?_
  · exact (Measurable.indicator (by fun_prop : Continuous fun s : ℝ × ℝ =>
        -(4 * w * (s.2 / h)) * fderiv ℝ φ (pl (x₀ + w / 2, y₀ + h / 2) + pl s) e₀).measurable
        (HalfField_measurableSet_hTB w h)).add
      (Measurable.indicator (by fun_prop : Continuous fun s : ℝ × ℝ =>
        4 * h * (s.1 / w) * fderiv ℝ φ (pl (x₀ + w / 2, y₀ + h / 2) + pl s) e₁).measurable
        (HalfField_measurableSet_hLR w h))
  · refine (integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)).trans core2
    classical
    simp only [indicator_apply, HalfField_mem_hTB_scale hw hh, HalfField_mem_hLR_scale hw hh,
      mul_div_cancel_left₀ _ hw.ne', mul_div_cancel_left₀ _ hh.ne']
    split_ifs <;> ring

end TwoThirds
