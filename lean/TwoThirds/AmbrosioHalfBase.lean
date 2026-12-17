import TwoThirds.HalfFlow
import Superexponential.Ambrosio.TurnUniqueMain

/-!
# Uniqueness for the half-turn field: the scaled action and phase

The proof of `half_uniqueness` (`AmbrosioHalf.lean`) copies the shape of Superexponential's
`turnUniqueness`. With `Y = ctr (x₀ + w/2) (y₀ + h/2) 0`, the centered coordinates of the center of
`rect x₀ y₀ w h` in `[-1/2, 1/2)²` (`AmbrosioHalf_cen`: these are the coordinates `HalfFlow_cen` of
the field), and the scaling `S = diag(1/w, 1/h)` (`AmbrosioHalf_S`), put `z = S Y`
(`AmbrosioHalf_z`). Then `S u = 2 • squareField 1 1 z` for the field `u` of the half turn
(`AmbrosioHalf_field`), so

* the action `R = sup z = max(|Y₀|/w, |Y₁|/h)` is Lipschitz (`AmbrosioHalf_lipschitz_act`) and its
  derivative kills `u` off the null set `AmbrosioHalf_N` (`AmbrosioHalf_act_deriv`);
* the phase `E = phase z` turns at speed `iπ` along `u` inside the rectangle
  (`AmbrosioHalf_phase_deriv`, from `phaseDeriv_squareField`).

The null set `AmbrosioHalf_N` is made of the scaled diagonals `h |Y₀| = w |Y₁|`, the lines where `Y`
jumps and the boundary of the rectangle (`AmbrosioHalf_volume_N`).
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace TwoThirds

open Superexponential (Plane project lattice)
open Superexponential.Ambrosio.Turn

/-! ### The scaling -/

/-- The scaling `y ↦ (y₀/w, y₁/h)`. -/
def AmbrosioHalf_S (w h : ℝ) : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => vec (y 0 / w) (y 1 / h)
      map_add' := fun y z => by ext i; fin_cases i <;> simp [vec, add_div]
      map_smul' := fun c y => by ext i; fin_cases i <;> simp [vec, mul_div_assoc] }

theorem AmbrosioHalf_S_apply (w h : ℝ) (y : Plane) :
    AmbrosioHalf_S w h y = vec (y 0 / w) (y 1 / h) := by
  simp [AmbrosioHalf_S]

theorem AmbrosioHalf_S0 (w h : ℝ) (y : Plane) : AmbrosioHalf_S w h y 0 = y 0 / w := by
  rw [AmbrosioHalf_S_apply]; simp [vec]

theorem AmbrosioHalf_S1 (w h : ℝ) (y : Plane) : AmbrosioHalf_S w h y 1 = y 1 / h := by
  rw [AmbrosioHalf_S_apply]; simp [vec]

theorem AmbrosioHalf_sup_S {w h : ℝ} (hw : 0 < w) (hh : 0 < h) (y : Plane) :
    sup (AmbrosioHalf_S w h y) = max (|y 0| / w) (|y 1| / h) := by
  simp only [sup, AmbrosioHalf_S0, AmbrosioHalf_S1, abs_div, abs_of_pos hw, abs_of_pos hh]

theorem AmbrosioHalf_sup_le {w h : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
    (y : Plane) : sup y ≤ sup (AmbrosioHalf_S w h y) := by
  rw [AmbrosioHalf_sup_S hw hh]
  refine max_le_max ?_ ?_
  · rw [le_div_iff₀ hw]; nlinarith [abs_nonneg (y 0)]
  · rw [le_div_iff₀ hh]; nlinarith [abs_nonneg (y 1)]

theorem AmbrosioHalf_norm_S_le {w h : ℝ} (hw : 0 < w) (hh : 0 < h) (v : Plane) :
    ‖AmbrosioHalf_S w h v‖ ≤ (1 / w + 1 / h) * ‖v‖ := by
  have n0 : |v 0| / w ≤ ‖v‖ / w := div_le_div_of_nonneg_right (abs_apply_le_norm v 0) hw.le
  have n1 : |v 1| / h ≤ ‖v‖ / h := div_le_div_of_nonneg_right (abs_apply_le_norm v 1) hh.le
  have e : (1 / w + 1 / h) * ‖v‖ = ‖v‖ / w + ‖v‖ / h := by ring
  calc ‖AmbrosioHalf_S w h v‖
      ≤ |AmbrosioHalf_S w h v 0| + |AmbrosioHalf_S w h v 1| := norm_le_abs_add _
    _ = |v 0| / w + |v 1| / h := by
        rw [AmbrosioHalf_S0, AmbrosioHalf_S1, abs_div, abs_div, abs_of_pos hw, abs_of_pos hh]
    _ ≤ (1 / w + 1 / h) * ‖v‖ := by rw [e]; exact add_le_add n0 n1

/-! ### Centered coordinates and the field -/

open Superexponential.TurnFlow in
/-- The coordinates of the field of the half turn are the centered coordinates `ctr` of its
center. -/
theorem AmbrosioHalf_cen (x₀ y₀ w h : ℝ) (p : Plane) :
    HalfFlow_cen x₀ y₀ w h p =
      (ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0, ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1) := by
  have key : ∀ (i : Fin 2) (c : ℝ), liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 i = c →
      wrapCentered (p i - c) = ctr (x₀ + w / 2) (y₀ + h / 2) 0 p i := by
    intro i c hc
    rw [wrapCentered_congr (a := p i - c) (b := ctr (x₀ + w / 2) (y₀ + h / 2) 0 p i) ?_]
    · exact wrapCentered_of_mem (rep_mem_Ico _ i)
    · rw [Superexponential.Ambrosio.Turn.coe_eq_coe_iff]
      exact ⟨round (p i - c), by rw [ctr_apply, hc]; ring⟩
  rw [HalfFlow_cen_eq]
  exact Prod.ext (key 0 (x₀ + w / 2) (by simp [liftCenter]))
    (key 1 (y₀ + h / 2) (by simp [liftCenter]))

/-- In the scaled coordinates the field of the half turn is twice the square field of side `1`. -/
theorem AmbrosioHalf_S_hField {w h : ℝ} (hw : 0 < w) (hh : 0 < h) (y : ℝ × ℝ) :
    AmbrosioHalf_S w h (hField w h y) = (2 : ℝ) • squareField 1 1 (vec (y.1 / w) (y.2 / h)) := by
  have hw' := hw.ne'
  have hh' := hh.ne'
  have c0 : (vec (y.1 / w) (y.2 / h)) 0 = y.1 / w := by simp [vec]
  have c1 : (vec (y.1 / w) (y.2 / h)) 1 = y.2 / h := by simp [vec]
  have a0 : |y.1 / w| = |y.1| / w := by rw [abs_div, abs_of_pos hw]
  have a1 : |y.2 / h| = |y.2| / h := by rw [abs_div, abs_of_pos hh]
  unfold hField squareField
  rw [c0, c1, a0, a1]
  split_ifs <;> rw [AmbrosioHalf_S_apply] <;> ext i <;> fin_cases i <;> simp [vec] <;>
    (try field_simp) <;> (try ring)

/-- The scaled centered coordinates `z = S Y`. -/
def AmbrosioHalf_z (x₀ y₀ w h : ℝ) (p : Plane) : Plane :=
  AmbrosioHalf_S w h (ctr (x₀ + w / 2) (y₀ + h / 2) 0 p)

theorem AmbrosioHalf_field (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) (p : Plane) :
    AmbrosioHalf_S w h (halfField x₀ y₀ w h (project p)) =
      (2 : ℝ) • squareField 1 1 (AmbrosioHalf_z x₀ y₀ w h p) := by
  show AmbrosioHalf_S w h (hField w h (HalfFlow_cen x₀ y₀ w h p)) = _
  rw [AmbrosioHalf_cen, AmbrosioHalf_S_hField hw hh, AmbrosioHalf_z, AmbrosioHalf_S_apply]

/-! ### Derivatives off the jump lines -/

/-- Off the jump lines, `f ∘ S ∘ Y` has the derivative `f' ∘ S` (`Y` is a translation there). -/
theorem AmbrosioHalf_hasFDerivAt_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b w h : ℝ) {f : Plane → F} {L : Plane →L[ℝ] F} {p : Plane}
    (hk : ∀ i, ctr a b 0 p i ≠ -(1 / 2)) (hf : HasFDerivAt f L (AmbrosioHalf_S w h (ctr a b 0 p))) :
    HasFDerivAt (fun q => f (AmbrosioHalf_S w h (ctr a b 0 q))) (L.comp (AmbrosioHalf_S w h)) p := by
  let τ : Plane → Plane := fun q => q - liftCenter a b 0 - lattice (nearest (p - liftCenter a b 0))
  have heq := ctr_eventuallyEq a b 0 hk
  have hcp : ctr a b 0 p = τ p := heq.self_of_nhds
  have hτ : HasFDerivAt τ (ContinuousLinearMap.id ℝ Plane) p :=
    ((hasFDerivAt_id p).sub_const _).sub_const _
  rw [hcp] at hf
  have h1 := hf.comp p ((AmbrosioHalf_S w h).hasFDerivAt.comp p hτ)
  rw [ContinuousLinearMap.comp_id] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [heq] with q hq
  show f (AmbrosioHalf_S w h (ctr a b 0 q)) = f (AmbrosioHalf_S w h (τ q))
  rw [hq]

/-- Off the diagonals, `sup` is differentiable and its derivative kills the square field. -/
theorem AmbrosioHalf_sup_deriv {z : Plane} (hz : |z 0| ≠ |z 1|) :
    ∃ L : Plane →L[ℝ] ℝ, HasFDerivAt sup L z ∧ L (squareField 1 1 z) = 0 := by
  have hc0 : Continuous fun y : Plane => |y 0| :=
    continuous_abs.comp (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).continuous
  have hc1 : Continuous fun y : Plane => |y 1| :=
    continuous_abs.comp (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).continuous
  rcases lt_or_gt_of_ne hz with hlt | hlt
  · have hne : z 1 ≠ 0 := fun h' => by
      rw [h', abs_zero] at hlt; exact absurd hlt (not_lt.2 (abs_nonneg _))
    have hin : HasFDerivAt (fun y : Plane => y 1) (coord 1) z := (coord 1).hasFDerivAt
    refine ⟨_, ((hasDerivAt_abs hne).comp_hasFDerivAt z hin).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [(hc0.continuousAt).eventually_lt hc1.continuousAt hlt] with y hy
      exact sup_eq_right hy.le
    · simp [coord_apply, squareField_apply_one hlt]
  · have hne : z 0 ≠ 0 := fun h' => by
      rw [h', abs_zero] at hlt; exact absurd hlt (not_lt.2 (abs_nonneg _))
    have hin : HasFDerivAt (fun y : Plane => y 0) (coord 0) z := (coord 0).hasFDerivAt
    refine ⟨_, ((hasDerivAt_abs hne).comp_hasFDerivAt z hin).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [(hc1.continuousAt).eventually_lt hc0.continuousAt hlt] with y hy
      exact sup_eq_left hy.le
    · simp [coord_apply, squareField_apply_zero hlt]

/-! ### The null set -/

/-- The scaled diagonals, the jump lines of `Y` and the boundary of the rectangle. -/
def AmbrosioHalf_N (a b w h : ℝ) : Set Plane :=
  {p | h * |ctr a b 0 p 0| = w * |ctr a b 0 p 1|} ∪ {p | ∃ i, ctr a b 0 p i = -(1 / 2)} ∪
    {p | |ctr a b 0 p 0| = w / 2 ∨ |ctr a b 0 p 1| = h / 2}

theorem AmbrosioHalf_volume_N (a b : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    volume (AmbrosioHalf_N a b w h) = 0 := by
  have hL1 : h • coord 0 - w • coord 1 ≠ 0 := by
    intro H
    have := congrArg (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) H
    simp [coord] at this
    exact hh.ne' this
  have hL2 : h • coord 0 + w • coord 1 ≠ 0 := by
    intro H
    have := congrArg (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) H
    simp [coord] at this
    exact hh.ne' this
  refine volume_null_of_levels (fun k =>
    [(h • coord 0 - w • coord 1,
        h * (liftCenter a b 0 0 + k 0) - w * (liftCenter a b 0 1 + k 1)),
     (h • coord 0 + w • coord 1,
        h * (liftCenter a b 0 0 + k 0) + w * (liftCenter a b 0 1 + k 1)),
     (coord 0, liftCenter a b 0 0 + k 0 - 1 / 2), (coord 1, liftCenter a b 0 1 + k 1 - 1 / 2),
     (coord 0, liftCenter a b 0 0 + k 0 + w / 2), (coord 0, liftCenter a b 0 0 + k 0 - w / 2),
     (coord 1, liftCenter a b 0 1 + k 1 + h / 2), (coord 1, liftCenter a b 0 1 + k 1 - h / 2)])
    ?_ ?_
  · intro k Lb hLb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hLb
    rcases hLb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hL1, hL2, coord_ne_zero 0, coord_ne_zero 1, coord_ne_zero 0, coord_ne_zero 0,
      coord_ne_zero 1, coord_ne_zero 1]
  · intro p hp
    refine ⟨nearest (p - liftCenter a b 0), ?_⟩
    have h0 := ctr_apply' a b 0 p 0
    have h1 := ctr_apply' a b 0 p 1
    rcases hp with (hp | ⟨i, hi⟩) | hp
    · have hp' : h * |ctr a b 0 p 0| = w * |ctr a b 0 p 1| := hp
      have e : |h * ctr a b 0 p 0| = |w * ctr a b 0 p 1| := by
        rw [abs_mul, abs_mul, abs_of_pos hh, abs_of_pos hw]; exact hp'
      rcases abs_eq_abs.mp e with e' | e'
      · refine ⟨_, List.mem_cons_self .., ?_⟩
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
          coord_apply]
        linear_combination e' - h * h0 + w * h1
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
          coord_apply]
        linear_combination e' - h * h0 - w * h1
    · fin_cases i
      · refine ⟨(coord 0, liftCenter a b 0 0 + nearest (p - liftCenter a b 0) 0 - 1 / 2),
          by simp, ?_⟩
        simp only [coord_apply]; simp at hi; linarith
      · refine ⟨(coord 1, liftCenter a b 0 1 + nearest (p - liftCenter a b 0) 1 - 1 / 2),
          by simp, ?_⟩
        simp only [coord_apply]; simp at hi; linarith
    · rcases hp with hp | hp
      · rcases (abs_eq (by linarith : (0 : ℝ) ≤ w / 2)).mp hp with e | e
        · exact ⟨(coord 0, liftCenter a b 0 0 + nearest (p - liftCenter a b 0) 0 + w / 2),
            by simp, by simp only [coord_apply]; linarith⟩
        · exact ⟨(coord 0, liftCenter a b 0 0 + nearest (p - liftCenter a b 0) 0 - w / 2),
            by simp, by simp only [coord_apply]; linarith⟩
      · rcases (abs_eq (by linarith : (0 : ℝ) ≤ h / 2)).mp hp with e | e
        · exact ⟨(coord 1, liftCenter a b 0 1 + nearest (p - liftCenter a b 0) 1 + h / 2),
            by simp, by simp only [coord_apply]; linarith⟩
        · exact ⟨(coord 1, liftCenter a b 0 1 + nearest (p - liftCenter a b 0) 1 - h / 2),
            by simp, by simp only [coord_apply]; linarith⟩

theorem AmbrosioHalf_mem_N_of_zero (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) {p : Plane}
    (H : AmbrosioHalf_z x₀ y₀ w h p = 0) : p ∈ AmbrosioHalf_N (x₀ + w / 2) (y₀ + h / 2) w h := by
  have e0 : ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0 = 0 := by
    have := congrArg (fun v : Plane => v 0) H
    simp only [AmbrosioHalf_z, AmbrosioHalf_S0, PiLp.zero_apply] at this
    exact (div_eq_zero_iff.mp this).resolve_right hw.ne'
  have e1 : ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1 = 0 := by
    have := congrArg (fun v : Plane => v 1) H
    simp only [AmbrosioHalf_z, AmbrosioHalf_S1, PiLp.zero_apply] at this
    exact (div_eq_zero_iff.mp this).resolve_right hh.ne'
  refine Or.inl (Or.inl ?_)
  show h * |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0| = w * |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1|
  rw [e0, e1]; simp

theorem AmbrosioHalf_mem_N_of_sup (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) {p : Plane}
    (H : sup (AmbrosioHalf_z x₀ y₀ w h p) = 1 / 2) :
    p ∈ AmbrosioHalf_N (x₀ + w / 2) (y₀ + h / 2) w h := by
  rw [AmbrosioHalf_z, AmbrosioHalf_sup_S hw hh] at H
  refine Or.inr ?_
  show |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0| = w / 2 ∨ |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1| = h / 2
  rcases max_choice (|ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0| / w)
      (|ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1| / h) with e | e
  · rw [e, div_eq_iff hw.ne'] at H; left; linarith
  · rw [e, div_eq_iff hh.ne'] at H; right; linarith

/-! ### The action and the phase -/

theorem AmbrosioHalf_abs_ctr (a b : ℝ) (p : Plane) (i : Fin 2) :
    |ctr a b 0 p i| = wave (p i - liftCenter a b 0 i) := by
  rw [ctr_apply]; rfl

/-- The action `sup z` is Lipschitz. -/
theorem AmbrosioHalf_lipschitz_act (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    LipschitzWith (1 / w + 1 / h).toNNReal (fun p => sup (AmbrosioHalf_z x₀ y₀ w h p)) := by
  have hM : 0 ≤ 1 / w + 1 / h := by
    have := one_div_pos.2 hw; have := one_div_pos.2 hh; linarith
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [Real.coe_toNNReal _ hM, Real.dist_eq, dist_eq_norm]
  simp only [AmbrosioHalf_z, AmbrosioHalf_sup_S hw hh, AmbrosioHalf_abs_ctr]
  have key : ∀ i : Fin 2, |wave (p i - liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 i) -
      wave (q i - liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 i)| ≤ ‖p - q‖ := by
    intro i
    have := abs_wave_sub_le (p i - liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 i)
      (q i - liftCenter (x₀ + w / 2) (y₀ + h / 2) 0 i)
    rw [sub_sub_sub_cancel_right] at this
    exact this.trans (by simpa using abs_apply_le_norm (p - q) i)
  have n0 : 0 ≤ ‖p - q‖ := norm_nonneg _
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [← sub_div, abs_div, abs_of_pos hw]
    have := div_le_div_of_nonneg_right (key 0) hw.le
    have e : ‖p - q‖ / w = 1 / w * ‖p - q‖ := by ring
    have : 0 ≤ 1 / h * ‖p - q‖ := mul_nonneg (one_div_pos.2 hh).le n0
    rw [add_mul]; linarith
  · rw [← sub_div, abs_div, abs_of_pos hh]
    have := div_le_div_of_nonneg_right (key 1) hh.le
    have e : ‖p - q‖ / h = 1 / h * ‖p - q‖ := by ring
    have : 0 ≤ 1 / w * ‖p - q‖ := mul_nonneg (one_div_pos.2 hw).le n0
    rw [add_mul]; linarith

/-- Off the null set the action is differentiable and its derivative kills the field. -/
theorem AmbrosioHalf_act_deriv (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) {p : Plane}
    (hp : p ∉ AmbrosioHalf_N (x₀ + w / 2) (y₀ + h / 2) w h) :
    ∃ L : Plane →L[ℝ] ℝ, HasFDerivAt (fun q => sup (AmbrosioHalf_z x₀ y₀ w h q)) L p ∧
      L (halfField x₀ y₀ w h (project p)) = 0 := by
  have hk : ∀ i, ctr (x₀ + w / 2) (y₀ + h / 2) 0 p i ≠ -(1 / 2) :=
    fun i hi => hp (Or.inl (Or.inr ⟨i, hi⟩))
  have hd : |AmbrosioHalf_z x₀ y₀ w h p 0| ≠ |AmbrosioHalf_z x₀ y₀ w h p 1| := by
    intro H
    apply hp
    refine Or.inl (Or.inl ?_)
    show h * |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 0| = w * |ctr (x₀ + w / 2) (y₀ + h / 2) 0 p 1|
    rw [AmbrosioHalf_z, AmbrosioHalf_S0, AmbrosioHalf_S1, abs_div, abs_div, abs_of_pos hw,
      abs_of_pos hh, div_eq_div_iff hw.ne' hh.ne'] at H
    linear_combination H
  obtain ⟨L, hL, hLu⟩ := AmbrosioHalf_sup_deriv hd
  refine ⟨_, AmbrosioHalf_hasFDerivAt_comp _ _ w h hk hL, ?_⟩
  rw [ContinuousLinearMap.comp_apply, AmbrosioHalf_field x₀ y₀ hw hh, map_smul, hLu, smul_zero]

/-- Inside the rectangle, off the null set, the phase turns at speed `iπ` along the field. -/
theorem AmbrosioHalf_phase_deriv (x₀ y₀ : ℝ) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) {p : Plane}
    (hp : p ∉ AmbrosioHalf_N (x₀ + w / 2) (y₀ + h / 2) w h)
    (h0 : 0 < sup (AmbrosioHalf_z x₀ y₀ w h p)) (h1 : sup (AmbrosioHalf_z x₀ y₀ w h p) < 1 / 2) :
    ∃ L : Plane →L[ℝ] ℂ, HasFDerivAt (fun q => phase (AmbrosioHalf_z x₀ y₀ w h q)) L p ∧
      L (halfField x₀ y₀ w h (project p)) =
        (Real.pi : ℂ) * Complex.I * phase (AmbrosioHalf_z x₀ y₀ w h p) := by
  have hk : ∀ i, ctr (x₀ + w / 2) (y₀ + h / 2) 0 p i ≠ -(1 / 2) :=
    fun i hi => hp (Or.inl (Or.inr ⟨i, hi⟩))
  have hy : AmbrosioHalf_z x₀ y₀ w h p ≠ 0 := fun H => by rw [H] at h0; simp [sup] at h0
  refine ⟨_, AmbrosioHalf_hasFDerivAt_comp _ _ w h hk (hasFDerivAt_phase hy), ?_⟩
  have key := phaseDeriv_squareField (σ := 1) (ℓ := 1) (by norm_num) h0 h1
  rw [ContinuousLinearMap.comp_apply, AmbrosioHalf_field x₀ y₀ hw hh, map_smul]
  rw [AmbrosioHalf_z] at key ⊢
  rw [key, Complex.real_smul]
  push_cast
  ring

end TwoThirds
