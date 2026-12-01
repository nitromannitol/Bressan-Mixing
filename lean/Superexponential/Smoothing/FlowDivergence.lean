import Superexponential.Smoothing.Base

/-! # The velocity of a flow with Jacobian one is divergence-free

For a flow in the sense of `IncompressibleFlow`, Liouville's formula expresses the time derivative
of the Jacobian determinant of `X_t` at `p` as the divergence of the velocity at `X_t(p)` times that
determinant. The determinant equals one for `0 ≤ t ≤ 1`, so the divergence vanishes on the range of
`X_t`, which has full area, and hence everywhere by continuity.

Adapted from `lean/Bressan/FlowDivergence.lean`,
in the formalization of the earlier papers in this repository. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace Superexponential.Smoothing

namespace FlowDivergence

/-- The first coordinate vector of the plane. -/
def e₀ : Plane := EuclideanSpace.single 0 1
/-- The second coordinate vector of the plane. -/
def e₁ : Plane := EuclideanSpace.single 1 1

theorem columns_apply (L : Plane →L[ℝ] Plane) (u : Plane) : L u = u 0 • L e₀ + u 1 • L e₁ := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext i
  fin_cases i <;> simp [e₀, e₁]

/-- The determinant of a linear map of the plane in terms of its columns. -/
theorem det_columns (L : Plane →L[ℝ] Plane) :
    L.toLinearMap.det = (L e₀) 0 * (L e₁) 1 - (L e₁) 0 * (L e₀) 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [b, LinearMap.toMatrix_apply, e₀, e₁]

/-- The trace of a linear map of the plane in terms of its columns. -/
theorem trace_columns (L : Plane →L[ℝ] Plane) :
    LinearMap.trace ℝ Plane L.toLinearMap = (L e₀) 0 + (L e₁) 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace_fin_two]
  simp [b, LinearMap.toMatrix_apply, e₀, e₁]

private def timeDir : ℝ × Plane := (1, 0)
private def spaceDir (u : Plane) : ℝ × Plane := (0, u)

private theorem time_slice (f : ℝ × Plane → Plane) (df : Differentiable ℝ f) (t : ℝ) (z : Plane) :
    HasDerivAt (fun s => f (s,z)) (fderiv ℝ f (t,z) timeDir) t :=
  (df (t,z)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))

private theorem space_slice (f : ℝ × Plane → Plane) (df : Differentiable ℝ f) (t : ℝ)
    (z u : Plane) : fderiv ℝ (fun w => f (t,w)) z u = fderiv ℝ f (t,z) (spaceDir u) := by
  let incl := ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane))
  have h : HasFDerivAt (fun w : Plane => (t,w)) incl z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  exact congrArg (fun L : Plane →L[ℝ] Plane => L u) (((df (t,z)).hasFDerivAt.comp z h).fderiv)

private theorem eval_diff {f : ℝ × Plane → Plane} (hf : ContDiff ℝ ∞ f) (k : ℝ × Plane)
    (q : ℝ × Plane) : HasFDerivAt (fun w => fderiv ℝ f w k)
    ((ContinuousLinearMap.apply ℝ Plane k).comp (fderiv ℝ (fderiv ℝ f) q)) q := by
  have df : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by decide)).differentiable (by simp)
  exact (ContinuousLinearMap.apply ℝ Plane k).hasFDerivAt.comp q (df q).hasFDerivAt

/-- The variational equation: for `0 < t < 1` each column of the spatial differential of the
flow moves with the differential of the velocity. Mixed derivatives commute by joint
smoothness. -/
theorem column_variation (X : IncompressibleFlow) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (z u : Plane) :
    HasDerivAt (fun s => fderiv ℝ (X.trajectory s) z u)
      (fderiv ℝ (X.velocity t) (X.trajectory t z) (fderiv ℝ (X.trajectory t) z u)) t := by
  let f := Function.uncurry X.trajectory
  let V := Function.uncurry X.velocity
  let q : ℝ × Plane := (t,z)
  have df : Differentiable ℝ f := X.smoothTrajectory.differentiable (by simp)
  have dV : Differentiable ℝ V := X.smoothVelocity.differentiable (by simp)
  have slice (s : ℝ) : fderiv ℝ (X.trajectory s) z u = fderiv ℝ f (s,z) (spaceDir u) :=
    space_slice f df s z u
  have ode : (fun w : ℝ × Plane => fderiv ℝ f w timeDir) =ᶠ[𝓝 q] (fun w => V (w.1, f w)) := by
    have hU : Ioo (0:ℝ) 1 ×ˢ (univ : Set Plane) ∈ 𝓝 q :=
      prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) univ_mem
    filter_upwards [hU] with w hw
    exact (time_slice f df w.1 w.2).unique (X.solves w.1 (Ioo_subset_Icc_self hw.1) w.2)
  have hG : HasFDerivAt (fun w : ℝ × Plane => V (w.1, f w))
      ((fderiv ℝ V (t, f q)).comp ((ContinuousLinearMap.fst ℝ ℝ Plane).prod (fderiv ℝ f q))) q :=
    have hin : HasFDerivAt (fun w : ℝ × Plane => (w.1, f w))
        ((ContinuousLinearMap.fst ℝ ℝ Plane).prod (fderiv ℝ f q)) q :=
      (hasFDerivAt_fst (p := q)).prodMk (df q).hasFDerivAt
    (dV (t, f q)).hasFDerivAt.comp (g := V) q hin
  have dode := (eval_diff X.smoothTrajectory timeDir q).fderiv
  rw [ode.fderiv_eq, hG.fderiv] at dode
  have identity := congrArg (fun L : ℝ × Plane →L[ℝ] Plane => L (spaceDir u)) dode
  change fderiv ℝ V (t, f q) (spaceDir (fderiv ℝ f q (spaceDir u))) =
    fderiv ℝ (fderiv ℝ f) q (spaceDir u) timeDir at identity
  have symm := (X.smoothTrajectory.contDiffAt (x := q)).isSymmSndFDerivAt (by simp; decide)
    |>.eq timeDir (spaceDir u)
  have d := (eval_diff X.smoothTrajectory (spaceDir u) q).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
  change HasDerivAt (fun s => fderiv ℝ f (s,z) (spaceDir u))
    (fderiv ℝ (fderiv ℝ f) q timeDir (spaceDir u)) t at d
  rw [symm, ← identity, ← space_slice V dV t (f q)] at d
  rw [show (fun s => fderiv ℝ (X.trajectory s) z u) =
    (fun s => fderiv ℝ f (s,z) (spaceDir u)) from funext slice, slice t]
  exact d

/-- For `0 < t < 1` the divergence of the velocity vanishes on the range of `X_t`. -/
theorem divergence_trajectory (X : IncompressibleFlow) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (z : Plane) : divergence (X.velocity t) (X.trajectory t z) = 0 := by
  let A := fderiv ℝ (X.velocity t) (X.trajectory t z)
  let J := fderiv ℝ (X.trajectory t) z
  have du := column_variation X ht z e₀
  have dw := column_variation X ht z e₁
  have ux := (EuclideanSpace.proj (0:Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t du
  have uy := (EuclideanSpace.proj (1:Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t du
  have wx := (EuclideanSpace.proj (0:Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t dw
  have wy := (EuclideanSpace.proj (1:Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t dw
  have d := (ux.mul wy).sub (wx.mul uy)
  change HasDerivAt (fun s => (fderiv ℝ (X.trajectory s) z e₀) 0 * (fderiv ℝ (X.trajectory s) z e₁) 1
      - (fderiv ℝ (X.trajectory s) z e₁) 0 * (fderiv ℝ (X.trajectory s) z e₀) 1)
    ((A (J e₀)) 0 * (J e₁) 1 + (J e₀) 0 * (A (J e₁)) 1 -
      ((A (J e₁)) 0 * (J e₀) 1 + (J e₁) 0 * (A (J e₀)) 1)) t at d
  have zero : HasDerivAt (fun s => (fderiv ℝ (X.trajectory s) z e₀) 0 *
      (fderiv ℝ (X.trajectory s) z e₁) 1 - (fderiv ℝ (X.trajectory s) z e₁) 0 *
      (fderiv ℝ (X.trajectory s) z e₀) 1) 0 t := by
    apply (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [← det_columns]
    exact X.jacobian s (Ioo_subset_Icc_self hs) z
  have value := zero.unique d
  have hdet : (J e₀) 0 * (J e₁) 1 - (J e₁) 0 * (J e₀) 1 = 1 := by
    rw [← det_columns]; exact X.jacobian t (Ioo_subset_Icc_self ht) z
  rw [columns_apply A (J e₀), columns_apply A (J e₁)] at value
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at value
  rw [divergence, trace_columns]
  change (A e₀) 0 + (A e₁) 1 = 0
  linear_combination (-1:ℝ) * value - ((A e₀) 0 + (A e₁) 1) * hdet

/-- The range of `X_t` is dense for `0 ≤ t ≤ 1`, since it has full area. -/
theorem range_dense (X : IncompressibleFlow) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Dense (range (X.trajectory t)) := by
  have hcont : Continuous (X.trajectory t) :=
    X.smoothTrajectory.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨K,hK,eq⟩ := isSigmaCompact_range hcont
  have hm : MeasurableSet (range (X.trajectory t)) := by
    rw [← eq]; exact MeasurableSet.iUnion (fun i => (hK i).isClosed.measurableSet)
  have measure := (X.preservesArea t ht).measure_preimage hm.compl.nullMeasurableSet
  have empty : X.trajectory t ⁻¹' (range (X.trajectory t))ᶜ = ∅ := by
    ext p
    simp
  rw [empty, measure_empty] at measure
  exact Measure.dense_of_ae (μ := volume) (ae_iff.mpr measure.symm)

theorem divergence_continuous (X : IncompressibleFlow) :
    Continuous (fun q : ℝ × Plane => divergence (X.velocity q.1) q.2) := by
  have cD : Continuous (fun q : ℝ × Plane => fderiv ℝ (X.velocity q.1) q.2) := by
    have h : ContDiff ℝ ∞ (fun q : (ℝ × Plane) × Plane => X.velocity q.1.1 q.2) :=
      X.smoothVelocity.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact (h.fderiv (n := 0) contDiff_snd (by decide)).continuous
  have eq : (fun q : ℝ × Plane => divergence (X.velocity q.1) q.2) =
      fun q => (EuclideanSpace.proj (0:Fin 2) : Plane →L[ℝ] ℝ)
          (fderiv ℝ (X.velocity q.1) q.2 e₀) +
        (EuclideanSpace.proj (1:Fin 2) : Plane →L[ℝ] ℝ) (fderiv ℝ (X.velocity q.1) q.2 e₁) := by
    funext q
    rw [divergence, trace_columns]
    rfl
  rw [eq]
  exact ((EuclideanSpace.proj (0:Fin 2) : Plane →L[ℝ] ℝ).continuous.comp
    (cD.clm_apply continuous_const)).add
    ((EuclideanSpace.proj (1:Fin 2) : Plane →L[ℝ] ℝ).continuous.comp
      (cD.clm_apply continuous_const))

end FlowDivergence

open FlowDivergence in
/-- The velocity of a flow whose Jacobian is one for `0 ≤ t ≤ 1` is divergence-free at those
times. -/
theorem _root_.Superexponential.IncompressibleFlow.divergence_free (X : IncompressibleFlow) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ p, divergence (X.velocity t) p = 0 := by
  have cont := divergence_continuous X
  have inner : ∀ t ∈ Ioo (0:ℝ) 1, ∀ p, divergence (X.velocity t) p = 0 := by
    intro t ht p
    have c : Continuous (fun p => divergence (X.velocity t) p) :=
      cont.comp (continuous_const.prodMk continuous_id)
    have eq := Continuous.ext_on (range_dense X (Ioo_subset_Icc_self ht)) c continuous_const
      (by rintro _ ⟨z, rfl⟩; exact divergence_trajectory X ht z)
    exact congrFun eq p
  intro t ht p
  have closed : IsClosed {s : ℝ | divergence (X.velocity s) p = 0} :=
    isClosed_eq (cont.comp (continuous_id.prodMk continuous_const)) continuous_const
  have sub := closed.closure_subset_iff.mpr (fun s hs => inner s hs p)
  rw [closure_Ioo zero_ne_one] at sub
  exact sub ht

end Superexponential.Smoothing
