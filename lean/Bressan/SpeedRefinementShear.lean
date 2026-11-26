import Bressan.SpeedRefinementRounds

/-! # The smoothed shear of the columns

The left halves of the columns of width `1/n` move up by `1/4` and the right halves move down by
`1/4`. The velocity is `f(x) e₂` for a smoothing `f` of the step profile, with `|f| ≤ 1/4`. The
total variation of `f` over a period is at most `n`, so the cost is at most `n`, and `f` agrees with
the step profile off a set of arbitrarily small length. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology
namespace Bressan.Speed.Refinement
open Bressan.Repair Bressan.Shear

/-- The step profile: `1/4` on the left halves of the columns of width `1/n` and `-1/4` on the right
halves. -/
def step (n : ℕ) (x : ℝ) : ℝ := if Int.fract (n * x) < 1/2 then 1/4 else -1/4

/-- The inverse of the shear by the step profile, on the torus. -/
def shearBack (n : ℕ) (x : Torus) : Torus :=
  (x.1, x.2 - ((step n (representative x).1 : ℝ) : UnitAddCircle))

/-- The periodic window used to smooth the step profile. -/
def stepWindow (δ : ℝ) : ℝ → ℝ := Cutoff.periodicWindow (1/2) δ (1 - 2*δ) δ

/-- A smoothing of the step profile, with transitions of width `δ/n`. -/
def profile (n : ℕ) (δ : ℝ) (x : ℝ) : ℝ := 1/4 - (1/2) * stepWindow δ (n * x)

/-- The points where the smoothing may differ from the step profile. -/
def badSet (n : ℕ) (δ : ℝ) : Set ℝ :=
  {a | Int.fract ((n:ℝ) * a) ∈ Icc (1/2) (1/2 + δ) ∪ Icc (1 - 2*δ) 1}

section
variable {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/8)
include hδ hδ'

theorem stepWindow_smooth : ContDiff ℝ ∞ (stepWindow δ) :=
  Cutoff.smooth_periodicWindow (by norm_num) hδ hδ (by linarith) (by linarith)

theorem profile_smooth (n : ℕ) : ContDiff ℝ ∞ (profile n δ) :=
  contDiff_const.sub (contDiff_const.mul
    ((stepWindow_smooth hδ hδ').comp (contDiff_const.mul contDiff_id)))

theorem profile_abs (n : ℕ) (x : ℝ) : |profile n δ x| ≤ 1/4 := by
  have h := Cutoff.window_range (a := 1/2) (b := 1 - 2*δ) hδ hδ (by linarith) (Int.fract (n * x))
  unfold profile stepWindow Cutoff.periodicWindow
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem profile_eq_step (n : ℕ) {a : ℝ} (ha : a ∉ badSet n δ) : profile n δ a = step n a := by
  have t0 := Int.fract_nonneg ((n:ℝ) * a)
  have t1 := Int.fract_lt_one ((n:ℝ) * a)
  unfold profile stepWindow Cutoff.periodicWindow step
  by_cases h : Int.fract ((n:ℝ) * a) < 1/2
  · rw [if_pos h, Cutoff.outside_window hδ hδ (by linarith) (Or.inl h.le)]
    ring
  · rw [if_neg h, Cutoff.plateau hδ hδ]
    · ring
    simp only [badSet, mem_setOf_eq, mem_union, mem_Icc, not_or, not_and, not_le] at ha
    constructor
    · exact (ha.1 (le_of_not_gt h)).le
    · by_contra h'
      exact absurd (ha.2 (by linarith)) (not_lt.2 t1.le)

end

theorem profile_periodic (n : ℕ) (δ : ℝ) (x : ℝ) (k : ℤ) : profile n δ (x + k) = profile n δ x := by
  unfold profile stepWindow
  rw [show (n:ℝ) * (x + k) = n * x + ((n * k : ℤ) : ℝ) by push_cast; ring,
    Cutoff.periodicWindow_add_int]

theorem measurable_badSet (n : ℕ) (δ : ℝ) : MeasurableSet (badSet n δ) :=
  (measurableSet_Icc.union measurableSet_Icc).preimage
    (measurable_fract.comp (measurable_const.mul measurable_id))

theorem badSet_cover {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    badSet n δ ∩ Ioc 0 1 ⊆ ⋃ m ∈ Finset.range (n+1),
      (Icc (((m:ℝ) + 1/2)/n) (((m:ℝ) + 1/2 + δ)/n) ∪ Icc (((m:ℝ) + 1 - 2*δ)/n) (((m:ℝ) + 1)/n)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rintro a ⟨ha, ha0, ha1⟩
  have hna : 0 ≤ (n:ℝ) * a := by positivity
  set m := ⌊(n:ℝ) * a⌋₊ with hm
  have hfr : Int.fract ((n:ℝ) * a) = n * a - m := by
    rw [Int.fract, ← Int.natCast_floor_eq_floor hna, Int.cast_natCast]
  have hmn : m < n + 1 := by
    apply (Nat.floor_lt hna).2
    push_cast
    nlinarith
  simp only [mem_iUnion, Finset.mem_range]
  refine ⟨m, hmn, ?_⟩
  simp only [badSet, mem_setOf_eq, hfr, mem_union, mem_Icc] at ha
  rcases ha with h | h
  · left
    constructor
    · rw [div_le_iff₀ hn']; linarith
    · rw [le_div_iff₀ hn']; linarith
  · right
    constructor
    · rw [div_le_iff₀ hn']; linarith
    · rw [le_div_iff₀ hn']; linarith

theorem badSet_measure {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    volume (badSet n δ ∩ Ioc 0 1) ≤ ENNReal.ofReal (6 * δ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  calc volume (badSet n δ ∩ Ioc 0 1)
      ≤ volume (⋃ m ∈ Finset.range (n+1), (Icc (((m:ℝ) + 1/2)/n) (((m:ℝ) + 1/2 + δ)/n) ∪
          Icc (((m:ℝ) + 1 - 2*δ)/n) (((m:ℝ) + 1)/n))) := measure_mono (badSet_cover hn δ)
    _ ≤ ∑ m ∈ Finset.range (n+1), volume (Icc (((m:ℝ) + 1/2)/n) (((m:ℝ) + 1/2 + δ)/n) ∪
          Icc (((m:ℝ) + 1 - 2*δ)/n) (((m:ℝ) + 1)/n)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ m ∈ Finset.range (n+1), ENNReal.ofReal (3 * δ / n) := by
        apply Finset.sum_le_sum
        intro m _
        apply (measure_union_le _ _).trans
        rw [Real.volume_Icc, Real.volume_Icc,
          show ((m:ℝ) + 1/2 + δ)/n - ((m:ℝ) + 1/2)/n = δ/n by ring,
          show ((m:ℝ) + 1)/n - ((m:ℝ) + 1 - 2*δ)/n = 2*δ/n by ring,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        apply le_of_eq
        ring
    _ = ENNReal.ofReal (∑ m ∈ Finset.range (n+1), 3 * δ / n) :=
        (ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)).symm
    _ ≤ ENNReal.ofReal (6 * δ) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
        rw [mul_div_assoc', div_le_iff₀ hn']
        push_cast
        nlinarith

theorem profile_cost {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/8) :
    (∫ x in (0:ℝ)..1, |deriv (profile n δ) x|) ≤ n := by
  set g := stepWindow δ with hg
  have hs : ContDiff ℝ ∞ g := stepWindow_smooth hδ hδ'
  have cont : Continuous (deriv g) := hs.continuous_deriv (by decide)
  have dprof : ∀ x, deriv (profile n δ) x = -(1/2 * (deriv g (n * x) * n)) := by
    intro x
    have h1 : HasDerivAt (fun y => g (n * y)) (deriv g (n * x) * n) x := by
      have h0 : HasDerivAt (fun y : ℝ => (n:ℝ) * y) (n:ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (n:ℝ)
      exact (hs.differentiable (by decide) (n * x)).hasDerivAt.comp x h0
    exact ((h1.const_mul (1/2)).const_sub (1/4)).deriv
  have per : Function.Periodic (fun y => |deriv g y|) 1 := by
    intro y
    have hp1 : (fun z => g (z + 1)) = g := funext fun z => by
      simpa [hg, stepWindow] using Cutoff.periodicWindow_add_int (1/2) δ (1 - 2*δ) δ z 1
    change |deriv g (y + 1)| = |deriv g y|
    rw [← deriv_comp_add_const, hp1]
  have one : (∫ x in (0:ℝ)..1, |deriv g x|) ≤ 2 := by
    have eq : (∫ x in (0:ℝ)..1, |deriv g x|) =
        ∫ x in (0:ℝ)..1, |deriv (Cutoff.window (1/2) δ (1 - 2*δ) δ) x| := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro x hx
      have agree : g =ᶠ[𝓝 x] Cutoff.window (1/2) δ (1 - 2*δ) δ := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        change Cutoff.window (1/2) δ (1 - 2*δ) δ (Int.fract y) = _
        rw [Int.fract_eq_self.2 ⟨hy.1.le, hy.2⟩]
      change |deriv g x| = |deriv (Cutoff.window (1/2) δ (1 - 2*δ) δ) x|
      rw [agree.deriv_eq]
    rw [eq]
    exact Cutoff.variation hδ hδ (by norm_num)
  have many : (∫ x in (0:ℝ)..n, |deriv g x|) = n * ∫ x in (0:ℝ)..1, |deriv g x| := by
    have := per.intervalIntegral_add_zsmul_eq (n:ℤ) 0
      (fun _ _ => (cont.abs).intervalIntegrable _ _)
    simpa using this
  have scale : (n:ℝ) * (∫ x in (0:ℝ)..1, |deriv g (n * x)|) = ∫ x in (0:ℝ)..n, |deriv g x| := by
    have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun y => |deriv g y|) (c := (n:ℝ))
    simpa using this
  have eq : (∫ x in (0:ℝ)..1, |deriv (profile n δ) x|) =
      1/2 * ((n:ℝ) * ∫ x in (0:ℝ)..1, |deriv g (n * x)|) := by
    simp_rw [dprof]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2),
      Nat.abs_cast]
    ring
  rw [eq, scale, many]
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- The smoothed shear of the columns. Its inverse time-one map agrees with the inverse of the
step shear off a set of area at most `η`; its cost is at most `n` and its speed at most `1/4`. -/
theorem shear_approx {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η) :
    ∃ A : Approx (shearBack n) η, cost A.R.flow ≤ n ∧ SpeedBound A.R.flow (fun _ => 1/4) := by
  set δ := min (1/8) (η/6) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ' : δ ≤ 1/8 := min_le_left _ _
  have hδη : 6 * δ ≤ η := by have := min_le_right (1/8:ℝ) (η/6); linarith
  set f := profile n δ with hfdef
  have hf : ContDiff ℝ ∞ f := profile_smooth hδ hδ' n
  have per : ∀ x (k : ℤ), f (x + k) = f x := profile_periodic n δ
  let F := fun x : UnitAddCircle => ((f (repX x) : ℝ) : UnitAddCircle)
  have mF : Measurable F := (AddCircle.continuous_mk' 1).measurable.comp
      (hf.continuous.measurable.comp repX_measurable)
  have mB := measurable_badSet n δ
  let E := representative ⁻¹' (badSet n δ ×ˢ (univ : Set ℝ))
  have budget : volume E ≤ ENNReal.ofReal (6 * δ) := by
    rw [representative_preserving.measure_preimage (mB.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.restrict_apply (mB.prod MeasurableSet.univ)]
    have inc : (badSet n δ ×ˢ (univ : Set ℝ)) ∩ unitRoot.region ⊆
        (badSet n δ ∩ Ioc 0 1) ×ˢ Ioc (0:ℝ) 1 := fun _ h =>
      ⟨⟨h.1.1, by simpa [unitRoot, SquareCell.region] using h.2.1⟩,
        by simpa [unitRoot, SquareCell.region] using h.2.2⟩
    apply (measure_mono inc).trans
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    simp only [sub_zero, ENNReal.ofReal_one, mul_one]
    exact badSet_measure hn hδ
  refine ⟨⟨⟨Shear.flow f hf per, onCircle F mF, onCircle_preserving F mF, ?_⟩, E,
    representative_measurable (mB.prod MeasurableSet.univ), ?_, ?_⟩, ?_, ?_⟩
  · intro p
    have h : f (repX ((p 0 : ℝ) : UnitAddCircle)) = f (p 0) :=
      periodic_eq_of_coe per (AddCircle.coe_equivIoc (a := (0:ℝ)) (p := (1:ℝ)))
    ext1
    · change (((move f 1 p) 0 : ℝ) : UnitAddCircle) = ((p 0 : ℝ) : UnitAddCircle)
      exact congrArg (fun u : ℝ => (u : UnitAddCircle)) (move_horizontal _ _ _)
    · change (((move f 1 p) 1 : ℝ) : UnitAddCircle) = _ + F _
      simp [move, velocity, PiLp.add_apply, PiLp.smul_apply, F, h, project, planePair, wrap]
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top budget).trans
      ((ENNReal.toReal_ofReal (by positivity)).trans_le hδη)
  · intro x hx
    have hx' : (representative x).1 ∉ badSet n δ := fun h => hx ⟨h, mem_univ _⟩
    change (x.1, x.2 - F x.1) = (x.1, x.2 - ((step n (representative x).1 : ℝ) : UnitAddCircle))
    change (x.1, x.2 - ((f (representative x).1 : ℝ) : UnitAddCircle)) = _
    rw [hfdef, profile_eq_step hδ hδ' n hx']
  · change cost (Shear.flow f hf per) ≤ n
    rw [Shear.flow_cost]
    exact profile_cost hδ hδ'
  · intro t _ p
    change ‖f (horizontal p) • vertical‖ ≤ 1/4
    have hv : ‖vertical‖ = 1 := by simp [vertical]
    rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
    exact profile_abs hδ hδ' n _

end Bressan.Speed.Refinement
