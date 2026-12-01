import Superexponential.Smoothing.RoundedFlow

/-! Joint smoothness of the angular formula, including its branch cut and the origin.

Adapted from `lean/Bressan/RotationRegularity.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
namespace Superexponential.Smoothing.Smooth

theorem smooth_uvec : ContDiff ℝ ∞ uvec := Real.contDiff_cos.prodMk Real.contDiff_sin

theorem smooth_angular_profile {p : ℕ} (hp : 0 < p) : ContDiff ℝ ∞ (fθ p) :=
  contDiff_iff_contDiffAt.mpr fun θ =>
    (contDiffAt_Hp hp (uvec_ne_zero θ)).comp θ smooth_uvec.contDiffAt

theorem smooth_angular_time {p : ℕ} (hp : 0 < p) : ContDiff ℝ ∞ (τ p) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAt_τ hp x).differentiableAt,?_⟩
  rw [show deriv (τ p) = _ from funext (fun x => (hasDerivAt_τ hp x).deriv)]
  exact contDiff_const.div (contDiff_const.mul (smooth_angular_profile hp))
    (fun θ => (mul_pos two_pos (fθ_pos hp θ)).ne')

theorem smooth_inverse_time {p : ℕ} (hp : 0 < p) : ContDiff ℝ ∞ (Θ p) := by
  let e : ℝ ≃ₜ ℝ := {
    toFun := τ p, invFun := Θ p, left_inv := Θ_τ hp, right_inv := τ_Θ hp,
    continuous_toFun := continuous_τ hp, continuous_invFun := continuous_Θ hp }
  exact e.contDiff_symm_deriv (fun x => (one_div_pos.mpr (mul_pos two_pos (fθ_pos hp x))).ne')
    (hasDerivAt_τ hp) (smooth_angular_time hp)

theorem odd_field {p : ℕ} (hp : 0 < p) (g : ℝ → ℝ) (z : ℝ × ℝ) :
    rotField p g (-z) = -rotField p g z := by
  have hh := Hp_smul hp (-1) z
  have hx := dHx_smul hp (by norm_num : (-1:ℝ) ≠ 0) z
  have hy := dHy_smul hp (by norm_num : (-1:ℝ) ≠ 0) z
  simp at hh hx hy
  simp [rotField,hh,hx,hy]

theorem odd_flow {p : ℕ} (hp : 0 < p) (P : Profile) (t : ℝ) (z : ℝ × ℝ) :
    flow p P.g t (-z) = -flow p P.g t z := by
  have h (s : ℝ) : HasDerivAt (fun u => -flow p P.g u z) (rotField p P.g (-flow p P.g s z)) s := by
    rw [odd_field hp]; exact (hasDerivAt_flow hp P z s).neg
  have eq := congrFun (eq_flow_of_hasDerivAt hp P h) t
  simpa only [flow_zero hp] using eq.symm

def asComplex (z : ℝ × ℝ) : ℂ := ⟨z.1,z.2⟩

theorem smooth_asComplex : ContDiff ℝ ∞ asComplex := by
  change ContDiff ℝ ∞ (fun z : ℝ × ℝ => (⟨z.1,z.2⟩ : ℂ))
  simp only [Complex.mk_eq_add_mul_I]
  exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)

theorem smooth_angle_chart {z : ℝ × ℝ} (h : asComplex z ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ angle z := by
  have hh := (Complex.contDiffAt_log (n:=∞) h).restrict_scalars ℝ
  have res := Complex.imCLM.contDiff.contDiffAt.comp z (hh.comp z smooth_asComplex.contDiffAt)
  change ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (asComplex q).arg) z
  simpa only [Function.comp_apply, Function.comp_def, Complex.imCLM_apply, Complex.log_im] using res

theorem smooth_flow_chart {p : ℕ} (hp : 0 < p) (P : Profile) (t : ℝ) {z : ℝ × ℝ}
    (hz : z ≠ 0) (ha : asComplex z ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (Function.uncurry (flow p P.g)) (t,z) := by
  let E := fun q : ℝ × (ℝ × ℝ) => Hp p q.2
  let θ := fun q : ℝ × (ℝ × ℝ) => Θ p (τ p (angle q.2) + P.g (E q) * q.1)
  have he : ContDiffAt ℝ ∞ E (t,z) := (contDiffAt_Hp hp hz).comp (f:=Prod.snd) (g:=Hp p) (t,z) (contDiffAt_snd : ContDiffAt ℝ ∞ Prod.snd (t,z))
  have hθ : ContDiffAt ℝ ∞ θ (t,z) :=
    (smooth_inverse_time hp).contDiffAt.comp _ (((smooth_angular_time hp).contDiffAt.comp _
      ((smooth_angle_chart ha).comp (f:=Prod.snd) (g:=angle) (t,z) contDiffAt_snd)).add ((P.smooth.contDiffAt.comp _ he).mul contDiffAt_fst))
  have hf := (smooth_angular_profile hp).contDiffAt.comp _ hθ
  have hr := (he.div hf (fθ_pos hp (θ (t,z))).ne').sqrt (div_pos (Hp_pos hp hz) (fθ_pos hp _)).ne'
  exact hr.smul (smooth_uvec.contDiffAt.comp _ hθ)

theorem smooth_flow {p : ℕ} (hp : 0 < p) (P : Profile) :
    ContDiff ℝ ∞ (Function.uncurry (flow p P.g)) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t,z⟩
  by_cases zero : z = 0
  · subst z
    apply (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × (ℝ × ℝ) → _)).contDiffAt.congr_of_eventuallyEq
    have h : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (t,0), Hp p q.2 < P.a :=
      ((continuous_Hp p).comp continuous_snd).continuousAt.eventually_lt_const (by simpa [Hp_zero hp] using P.a_pos)
    filter_upwards [h] with q hq
    exact flow_of_g_eq_zero hp P.g (P.eq_zero_of_le _ hq.le) q.1
  · have zc : asComplex z ≠ 0 := by
      rintro he; apply zero; ext
      · exact congrArg Complex.re he
      · exact congrArg Complex.im he
    rcases Complex.mem_slitPlane_or_neg_mem_slitPlane zc with h|h
    · exact smooth_flow_chart hp P t zero h
    · have h' := smooth_flow_chart hp P t (neg_ne_zero.mpr zero) (show asComplex (-z) ∈ Complex.slitPlane from h)
      have changeSign : ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => (q.1,-q.2)) := contDiff_fst.prodMk contDiff_snd.neg
      have hn := (h'.comp (t,z) changeSign.contDiffAt).neg
      apply hn.congr_of_eventuallyEq
      filter_upwards with q
      change flow p P.g q.1 q.2 = -flow p P.g q.1 (-q.2)
      simp [odd_flow hp P]

end Superexponential.Smoothing.Smooth
