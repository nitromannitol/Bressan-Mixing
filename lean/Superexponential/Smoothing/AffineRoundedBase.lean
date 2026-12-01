import Superexponential.Smoothing.AffineSupport
import Superexponential.Smoothing.RoundedFlow

/-! Explicit support margin and time-rescaling estimates for the rounded-square field.

Adapted from `lean/Bressan/AffineRoundedBase.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
namespace Superexponential.Smoothing.AffineRect
open Set MeasureTheory Superexponential.Smoothing.Smooth
open scoped ContDiff ENNReal

def supportRadius (P : Profile) := Real.sqrt (max 0 (2*P.b))

theorem supportRadius_nonneg (P : Profile) : 0 ≤ supportRadius P := Real.sqrt_nonneg _

theorem supportRadius_lt (P : Profile) : supportRadius P < 1 := by
  unfold supportRadius
  rw [Real.sqrt_lt' (by norm_num)]
  apply max_lt (by norm_num) (by linarith [P.b_lt])

theorem sublevel_inner {p : ℕ} (hp : 0<p) (P : Profile) {z : Pair} (h : Hp p z ≤ P.b) :
    z ∈ Chart.inner (supportRadius P) := by
  have pos := supportRadius_nonneg P
  have ss : (supportRadius P)^2 = max 0 (2*P.b) := Real.sq_sqrt (le_max_left _ _)
  have level : Np p z ≤ supportRadius P := by
    rw [Hp_eq hp] at h
    nlinarith [le_max_right (0:ℝ) (2*P.b),Np_nonneg p z]
  exact ⟨abs_le.mp ((abs_fst_le_Np hp z).trans level),abs_le.mp ((abs_snd_le_Np hp z).trans level)⟩

def scaledField (p : ℕ) (P : Profile) (T : ℝ) (z : Pair) := T • rotField p P.g z
def scaledMotion (p : ℕ) (P : Profile) (T : ℝ) (t : ℝ) (z : Pair) := flow p P.g (T*t) z

theorem scaledField_support {p : ℕ} (hp : 0<p) (P : Profile) (T : ℝ) (z : Pair)
    (outside : z ∉ Chart.inner (supportRadius P)) : scaledField p P T z=0 := by
  have h := lt_of_not_ge (fun hh => outside (sublevel_inner hp P hh))
  simp [scaledField,rotField_eq_zero_of_Hp_gt P h]

theorem scaledMotion_support {p : ℕ} (hp : 0<p) (P : Profile) (T t : ℝ) (z : Pair)
    (outside : z ∉ Chart.inner (supportRadius P)) : scaledMotion p P T t z=z :=
  flow_of_Hp_gt hp P (lt_of_not_ge (fun hh => outside (sublevel_inner hp P hh))) _

theorem scaledMotion_solves {p : ℕ} (hp : 0<p) (P : Profile) (T t : ℝ) (z : Pair) :
    HasDerivAt (fun s => scaledMotion p P T s z) (scaledField p P T (scaledMotion p P T t z)) t := by
  have h := (hasDerivAt_flow hp P z (T*t)).scomp t ((hasDerivAt_id t).const_mul T)
  simpa only [scaledField,scaledMotion,Function.comp_def,id_eq,mul_one] using h

theorem entrySum_smul (T : ℝ) (L : Pair →L[ℝ] Pair) :
    entrySum (T • L)=|T| * entrySum L := by
  unfold entrySum
  simp only [FunLike.coe_smul,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul]
  ring

theorem scaledField_cost {p : ℕ} (hp : 0<p) (P : Profile) (T : ℝ) :
    ∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ (scaledField p P T) z)) =
      ENNReal.ofReal |T| * ∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ (rotField p P.g) z)) := by
  have eq (z : Pair) : fderiv ℝ (scaledField p P T) z=T • fderiv ℝ (rotField p P.g) z :=
    (((contDiff_rotField hp P).differentiable (by simp) z).hasFDerivAt.const_smul T).fderiv
  simp_rw [eq,entrySum_smul,ENNReal.ofReal_mul (abs_nonneg T)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

def missed (p : ℕ) (P : Profile) : Set Pair := {z | z ∈ rect (-1) 1 (-1) 1 ∧ P.g (Hp p z) ≠ 1}

theorem missed_measurable (p : ℕ) (P : Profile) : MeasurableSet (missed p P) :=
  (measurableSet_Ioo.prod measurableSet_Ioo).inter (measurableSet_eq_fun
    (P.smooth.continuous.comp (continuous_Hp p)).measurable measurable_const).compl

theorem scaledMotion_half {p : ℕ} (hp : 0<p) (P : Profile) (z : Pair) (h : z ∉ missed p P) :
    scaledMotion p P (2*Tq p) 1 z = halfTurn (-1) 1 (-1) 1 z := by
  by_cases inside : z ∈ rect (-1) 1 (-1) 1
  · have good : P.g (Hp p z)=1 := by by_contra hn; exact h ⟨inside,hn⟩
    rw [scaledMotion,mul_one,flow_two_Tq_of_g_eq_one hp P.g good,halfTurn_of_mem inside]
    ext <;> simp
  · rw [scaledMotion,flow_of_not_mem_square hp P inside,halfTurn_of_not_mem inside]

theorem scaledMotion_quarter {p : ℕ} (hp : 0<p) (P : Profile) (z : Pair) (h : z ∉ missed p P) :
    scaledMotion p P (Tq p) 1 z = Smooth.quarterTurn (-1) (-1) 2 z := by
  have ww : (-1:ℝ)+2=1 := by norm_num
  unfold Smooth.quarterTurn
  rw [ww]
  by_cases inside : z ∈ rect (-1) 1 (-1) 1
  · have good : P.g (Hp p z)=1 := by by_contra hn; exact h ⟨inside,hn⟩
    rw [scaledMotion,mul_one,flow_Tq_of_g_eq_one hp P.g good,if_pos inside]
    ext <;> dsimp [rot90] <;> ring
  · rw [scaledMotion,flow_of_not_mem_square hp P inside,if_neg inside]

end Superexponential.Smoothing.AffineRect
