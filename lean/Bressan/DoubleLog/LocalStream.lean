import Bressan.DoubleLog.Basic
import Bressan.SeparationStream

/-! # A local stream function for a divergence-free field on a disk

Used for the Poincare-type lemma in Section 6 of the paper on the double logarithmic lower bound:
a field that is smooth and divergence-free on a disk `B_R(y)` is a rotated gradient there,
`u = ∇^⊥ q = (-∂₂ q, ∂₁ q)`.

The stream function is the radial one `q(x) = ∫₀¹ (ũ₂(s(x-y)) (x-y)₁ - ũ₁(s(x-y)) (x-y)₂) ds` with
`ũ = u(· + y)`. It only uses values of `u` on segments from the centre `y`. To differentiate under
the integral sign we multiply `ũ` by a smooth cutoff equal to `1` on a smaller disk.

The proof of `hasFDerivAt_stream` (derivative of the radial stream function when the divergence is
only known along the segment from the origin) is adapted from `streamFunction_hasFDerivAt` in
`lean/Bressan/SeparationStream.lean` of this repository, with the divergence hypothesis weakened;
the parametric differentiation lemmas of that file are reused. -/
noncomputable section
open Set MeasureTheory Filter Bressan.Separation.Localize
open scoped ContDiff Topology
namespace Bressan.DoubleLog

/-- The radial stream function `ψ(p) = ∫₀¹ (f₂(sp) p₁ - f₁(sp) p₂) ds` of a plane field. -/
def radialStream (f : Plane → Plane) (p : Plane) : ℝ :=
  ∫ s in (0:ℝ)..1, (f (s • p) 1 * p 0 - f (s • p) 0 * p 1)

/-- The radial stream function of a smooth field is smooth. -/
theorem contDiff_radialStream {f : Plane → Plane} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (radialStream f) := by
  have hU : ContDiff ℝ ∞ (fun z : Plane × ℝ => f (z.2 • z.1)) :=
    hf.comp (contDiff_snd.smul contDiff_fst)
  have hF : ContDiff ℝ ∞ (Function.uncurry fun (q : Plane) (s : ℝ) =>
      f (s • q) 1 * q 0 - f (s • q) 0 * q 1) :=
    (((contDiff_coord 1).comp hU).mul ((contDiff_coord 0).comp contDiff_fst)).sub
      (((contDiff_coord 0).comp hU).mul ((contDiff_coord 1).comp contDiff_fst))
  exact contDiff_integral_param hF

/-- The radial stream function of a smooth field `f` has gradient `(f₂, -f₁)` at `p` if `f` is
divergence-free at the points of the segment from `0` to `p`. -/
theorem hasFDerivAt_radialStream {f : Plane → Plane} (hf : ContDiff ℝ ∞ f) {p : Plane}
    (hdiv : ∀ s ∈ Icc (0:ℝ) 1, Bressan.divergence f (s • p) = 0) :
    HasFDerivAt (radialStream f) (f p 1 • coordCLM 0 - f p 0 • coordCLM 1) p := by
  have hfd : ∀ q, HasFDerivAt f (fderiv ℝ f q) q :=
    fun q => (hf.differentiable (by simp) q).hasFDerivAt
  set F : Plane → ℝ → ℝ := fun q s => f (s • q) 1 * q 0 - f (s • q) 0 * q 1 with hF_def
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := by
    have hU : ContDiff ℝ ∞ (fun z : Plane × ℝ => f (z.2 • z.1)) :=
      hf.comp (contDiff_snd.smul contDiff_fst)
    exact (((contDiff_coord 1).comp hU).mul ((contDiff_coord 0).comp contDiff_fst)).sub
      (((contDiff_coord 0).comp hU).mul ((contDiff_coord 1).comp contDiff_fst))
  have h : HasFDerivAt (radialStream f) (∫ s in (0:ℝ)..1, fderiv ℝ (fun y => F y s) p) p :=
    hasFDerivAt_integral_param (hF.of_le (by simp)) p
  refine h.congr_fderiv ?_
  have hDF : ∀ s v, fderiv ℝ (fun y => F y s) p v =
      s * (fderiv ℝ f (s • p) v 1 * p 0 - fderiv ℝ f (s • p) v 0 * p 1) +
        (f (s • p) 1 * v 0 - f (s • p) 0 * v 1) := by
    intro s v
    have hs : HasFDerivAt (fun q : Plane => f (s • q))
        ((fderiv ℝ f (s • p)).comp (s • ContinuousLinearMap.id ℝ Plane)) p :=
      (hfd (s • p)).comp p ((hasFDerivAt_id p).const_smul s)
    have hc : ∀ i : Fin 2, HasFDerivAt (fun q : Plane => q i) (coordCLM i) p :=
      fun i => (coordCLM i).hasFDerivAt
    have hi : ∀ i : Fin 2, HasFDerivAt (fun q : Plane => f (s • q) i)
        ((coordCLM i).comp
          ((fderiv ℝ f (s • p)).comp (s • ContinuousLinearMap.id ℝ Plane))) p :=
      fun i => (coordCLM i).hasFDerivAt.comp p hs
    have hFs : HasFDerivAt (fun y => F y s) _ p := ((hi 1).mul (hc 0)).sub ((hi 0).mul (hc 1))
    rw [hFs.fderiv]
    simp
    ring
  have hg : ∀ (v : Plane) (s : ℝ),
      HasDerivAt (fun s : ℝ => s * (f (s • p) 1 * v 0 - f (s • p) 0 * v 1))
      ((f (s • p) 1 * v 0 - f (s • p) 0 * v 1) +
        s * (fderiv ℝ f (s • p) p 1 * v 0 - fderiv ℝ f (s • p) p 0 * v 1)) s := by
    intro v s
    have hl : HasDerivAt (fun s : ℝ => f (s • p)) (fderiv ℝ f (s • p) p) s := by
      have h1 : HasDerivAt (fun s : ℝ => s • p) p s := by
        simpa using (hasDerivAt_id s).smul_const p
      exact (hfd (s • p)).comp_hasDerivAt s h1
    have hli : ∀ i : Fin 2, HasDerivAt (fun s : ℝ => f (s • p) i) (fderiv ℝ f (s • p) p i) s :=
      fun i => (coordCLM i).hasFDerivAt.comp_hasDerivAt s hl
    have h2 : HasDerivAt (fun s : ℝ => s * (f (s • p) 1 * v 0 - f (s • p) 0 * v 1)) _ s :=
      (hasDerivAt_id s).mul (((hli 1).mul_const (v 0)).sub ((hli 0).mul_const (v 1)))
    refine h2.congr_deriv ?_
    simp
  have closed : ∀ (v : Plane) (s : ℝ), s ∈ Icc (0:ℝ) 1 →
      fderiv ℝ (fun y => F y s) p v =
      (f (s • p) 1 * v 0 - f (s • p) 0 * v 1) +
        s * (fderiv ℝ f (s • p) p 1 * v 0 - fderiv ℝ f (s • p) p 0 * v 1) := by
    intro v s hs
    have tr := hdiv s hs
    rw [divergence_eq] at tr
    rw [hDF, apply_decomp (fderiv ℝ f (s • p)) v 0, apply_decomp (fderiv ℝ f (s • p)) v 1,
      apply_decomp (fderiv ℝ f (s • p)) p 0, apply_decomp (fderiv ℝ f (s • p)) p 1]
    linear_combination (s * (p 0 * v 1 - p 1 * v 0)) * tr
  have hcont : Continuous (fun s => fderiv ℝ (fun y => F y s) p) :=
    (ContDiff.fderiv (n := 0) (f := fun (s : ℝ) (y : Plane) => F y s) (g := fun _ => p)
      (hF.comp (contDiff_snd.prodMk contDiff_fst)) contDiff_const (by simp)).continuous
  have hfc : Continuous (fun s : ℝ => fderiv ℝ f (s • p)) :=
    (hf.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)
  ext v
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable 0 1) v]
  rw [intervalIntegral.integral_congr (g := fun s => (f (s • p) 1 * v 0 - f (s • p) 0 * v 1) +
        s * (fderiv ℝ f (s • p) p 1 * v 0 - fderiv ℝ f (s • p) p 0 * v 1))
      (fun s hs => by
        rw [uIcc_of_le zero_le_one] at hs
        exact closed v s hs)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg v s)]
  · simp
  · apply Continuous.intervalIntegrable
    have c1 : Continuous (fun s : ℝ => f (s • p)) :=
      hf.continuous.comp (continuous_id.smul continuous_const)
    have c2 : Continuous (fun s : ℝ => fderiv ℝ f (s • p) p) :=
      (ContinuousLinearMap.apply ℝ Plane p).continuous.comp hfc
    have cc : ∀ i : Fin 2, Continuous (fun x : Plane => x i) :=
      fun i => (contDiff_coord (n := 0) i).continuous
    exact (((cc 1).comp c1).mul continuous_const |>.sub (((cc 0).comp c1).mul
      continuous_const)).add (continuous_id.mul ((((cc 1).comp c2).mul continuous_const).sub
      (((cc 0).comp c2).mul continuous_const)))

/-- The radial stream function only depends on the values of the field on the segments from `0`. -/
theorem radialStream_congr {f g : Plane → Plane} {ρ : ℝ}
    (h : ∀ x ∈ Metric.ball (0 : Plane) ρ, f x = g x) {p : Plane}
    (hp : p ∈ Metric.ball (0 : Plane) ρ) : radialStream f p = radialStream g p := by
  unfold radialStream
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hmem : s • p ∈ Metric.ball (0 : Plane) ρ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    rw [mem_ball_zero_iff] at hp
    calc s * ‖p‖ ≤ 1 * ‖p‖ := by gcongr; exact hs.2
      _ < ρ := by simpa using hp
  simp only [h _ hmem]

/-- A field smooth on `B_R(0)` agrees on a smaller disk `B_ρ(0)`, `ρ < R`, with a globally smooth
field. -/
theorem exists_contDiff_eqOn_ball {w : Plane → Plane} {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hw : ContDiffOn ℝ ∞ w (Metric.ball 0 R)) :
    ∃ g : Plane → Plane, ContDiff ℝ ∞ g ∧ ∀ x ∈ Metric.ball (0 : Plane) ρ, g x = w x := by
  set ρ' := (ρ + R) / 2 with hρ'
  let b : ContDiffBump (0 : Plane) := ⟨ρ, ρ', hρ, by rw [hρ']; linarith⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  refine ⟨fun x => b x • w x, ?_, fun x hx => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.ball (0 : Plane) R
    · exact hb.contDiffAt.smul
        (hw.contDiffAt (Metric.isOpen_ball.mem_nhds hx))
    · have hx' : x ∈ (Metric.closedBall (0 : Plane) ρ')ᶜ := by
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
        rw [hρ']; linarith
      have hev : (fun x => b x • w x) =ᶠ[𝓝 x] fun _ => (0 : Plane) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
        have : b y = 0 := by
          apply b.zero_of_le_dist
          rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
          rw [dist_zero_right]; exact hy.le
        simp [this]
      exact (contDiffAt_const).congr_of_eventuallyEq hev
  · have : b x = 1 := b.one_of_mem_closedBall (by
      simpa using (Metric.ball_subset_closedBall hx))
    simp [this]

/-- A divergence-free field that is smooth on a disk is a rotated gradient there:
`u = ∇^⊥ q = (-∂₂ q, ∂₁ q)`. -/
theorem exists_localStream {y : Plane} {R : ℝ} {u : Plane → Plane}
    (hu : ContDiffOn ℝ ∞ u (Metric.ball y R))
    (hdiv : ∀ x ∈ Metric.ball y R, Bressan.divergence u x = 0) :
    ∃ q : Plane → ℝ, ContDiffOn ℝ ∞ q (Metric.ball y R) ∧
      ∀ x ∈ Metric.ball y R,
        u x 0 = -(fderiv ℝ q x (EuclideanSpace.single 1 1)) ∧
        u x 1 = fderiv ℝ q x (EuclideanSpace.single 0 1) := by
  set w : Plane → Plane := fun x => u (x + y) with hw_def
  have hmaps : ∀ x ∈ Metric.ball (0 : Plane) R, x + y ∈ Metric.ball y R := by
    intro x hx
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hwc : ContDiffOn ℝ ∞ w (Metric.ball 0 R) :=
    hu.comp (contDiff_id.add contDiff_const).contDiffOn hmaps
  have hwdiv : ∀ x ∈ Metric.ball (0 : Plane) R, Bressan.divergence w x = 0 := by
    intro x hx
    have hd : fderiv ℝ w x = fderiv ℝ u (x + y) := by
      show fderiv ℝ (fun x => u (x + y)) x = _
      exact fderiv_comp_add_right y
    rw [Bressan.divergence, hd]
    exact hdiv _ (hmaps x hx)
  -- local statement near each point of the disk
  have local_ : ∀ p₀ ∈ Metric.ball (0 : Plane) R, ContDiffAt ℝ ∞ (radialStream w) p₀ ∧
      HasFDerivAt (radialStream w) (w p₀ 1 • coordCLM 0 - w p₀ 0 • coordCLM 1) p₀ := by
    intro p₀ hp₀
    have hp₀' : ‖p₀‖ < R := by simpa using hp₀
    set ρ := (‖p₀‖ + R) / 2 with hρ
    have hρpos : 0 < ρ := by rw [hρ]; linarith [norm_nonneg p₀]
    have hρR : ρ < R := by rw [hρ]; linarith
    have hp₀ρ : p₀ ∈ Metric.ball (0 : Plane) ρ := by
      rw [mem_ball_zero_iff, hρ]; linarith
    obtain ⟨g, hg, hgw⟩ := exists_contDiff_eqOn_ball hρpos hρR hwc
    have hev : radialStream g =ᶠ[𝓝 p₀] radialStream w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hp₀ρ] with p hp
      exact radialStream_congr hgw hp
    have hgdiv : ∀ s ∈ Icc (0:ℝ) 1, Bressan.divergence g (s • p₀) = 0 := by
      intro s hs
      have hmem : s • p₀ ∈ Metric.ball (0 : Plane) ρ := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        rw [mem_ball_zero_iff] at hp₀ρ
        calc s * ‖p₀‖ ≤ 1 * ‖p₀‖ := by gcongr; exact hs.2
          _ < ρ := by simpa using hp₀ρ
      have hge : g =ᶠ[𝓝 (s • p₀)] w := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with x hx using hgw x hx
      rw [Bressan.divergence, hge.fderiv_eq]
      exact hwdiv _ (Metric.ball_subset_ball hρR.le hmem)
    refine ⟨((contDiff_radialStream hg).contDiffAt).congr_of_eventuallyEq hev.symm, ?_⟩
    have h := hasFDerivAt_radialStream hg hgdiv
    rw [hgw p₀ hp₀ρ] at h
    exact h.congr_of_eventuallyEq hev.symm
  refine ⟨fun x => radialStream w (x - y), ?_, ?_⟩
  · intro x hx
    have hx' : x - y ∈ Metric.ball (0 : Plane) R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    exact ((local_ _ hx').1.comp x (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt
  · intro x hx
    have hx' : x - y ∈ Metric.ball (0 : Plane) R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    have h1 : HasFDerivAt (fun x : Plane => x - y) (ContinuousLinearMap.id ℝ Plane) x :=
      (hasFDerivAt_id x).sub_const y
    have h0 := HasFDerivAt.comp (g := radialStream w) x (by simpa using (local_ (x - y) hx').2) h1
    have h : HasFDerivAt (fun x => radialStream w (x - y)) _ x := h0
    rw [h.fderiv]
    have hwx : w (x - y) = u x := by simp [hw_def]
    simp [hwx]
