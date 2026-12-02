import Bressan.DoubleLog.Steps

/-! # Step 1 of the proof of Proposition 8: frames and the Frobenius norm

Linear algebra on `Plane →L[ℝ] Plane` used to prove `localDecomposition_of`:
the Frobenius inner product `frobInner` and the norm `gradientSize` computed in any orthonormal
pair `(e, n)`, the projection `offPart U` onto a half-space (it is Lipschitz), and the existence of
an orthonormal frame `(e, n)` in which a traceless unit matrix `U` has zero diagonal and
`|⟨n, U e⟩| ≤ |⟨e, U n⟩|` (Step 1 of the proof of Proposition 8 of the paper).
-/

noncomputable section

open Set MeasureTheory

namespace Bressan.DoubleLog

/-- `(e, n)` is an orthonormal pair of the plane. -/
def OrthoPair (e n : Plane) : Prop := ‖e‖ = 1 ∧ ‖n‖ = 1 ∧ inner ℝ e n = 0

/-! ## The Frobenius inner product -/

theorem frobInner_self_dec (A : Plane →L[ℝ] Plane) : frobInner A A = gradientSize A ^ 2 := by
  unfold frobInner gradientSize
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => real_inner_self_eq_norm_sq _

/-- The Frobenius inner product is `trace (A† B)`, computed in any orthonormal basis. -/
theorem frobInner_eq_sum_basis (b : OrthonormalBasis (Fin 2) ℝ Plane) (A B : Plane →L[ℝ] Plane) :
    frobInner A B = ∑ i : Fin 2, inner ℝ (A (b i)) (B (b i)) := by
  have h1 := LinearMap.trace_eq_sum_inner ((ContinuousLinearMap.adjoint A * B).toLinearMap) b
  have h2 := LinearMap.trace_eq_sum_inner ((ContinuousLinearMap.adjoint A * B).toLinearMap)
    (EuclideanSpace.basisFun (Fin 2) ℝ)
  have h3 : ∀ (c : OrthonormalBasis (Fin 2) ℝ Plane), ∑ i : Fin 2, inner ℝ (c i)
      ((ContinuousLinearMap.adjoint A * B).toLinearMap (c i)) =
      ∑ i : Fin 2, inner ℝ (A (c i)) (B (c i)) := by
    intro c
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa using ContinuousLinearMap.adjoint_inner_right A (c i) (B (c i))
  rw [h3] at h1 h2
  unfold frobInner
  simp only [EuclideanSpace.basisFun_apply] at h2
  rw [← h2, h1]

theorem exists_orthonormalBasis {e n : Plane} (h : OrthoPair e n) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ Plane, b 0 = e ∧ b 1 = n := by
  obtain ⟨he, hn, hen⟩ := h
  have hon : Orthonormal ℝ ![e, n] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [he, hn, hen, real_inner_comm e n]
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ Plane := by simp
  refine ⟨(basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis ?_, ?_, ?_⟩
  · simpa using hon
  · simp
  · simp

theorem frobInner_eq_dec {e n : Plane} (h : OrthoPair e n) (A B : Plane →L[ℝ] Plane) :
    frobInner A B = inner ℝ (A e) (B e) + inner ℝ (A n) (B n) := by
  obtain ⟨b, h0, h1⟩ := exists_orthonormalBasis h
  rw [frobInner_eq_sum_basis b, Fin.sum_univ_two, h0, h1]

theorem gradientSize_sq_eq {e n : Plane} (h : OrthoPair e n) (A : Plane →L[ℝ] Plane) :
    gradientSize A ^ 2 = ‖A e‖ ^ 2 + ‖A n‖ ^ 2 := by
  rw [← frobInner_self_dec, frobInner_eq_dec h, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-! ## Expansion in an orthonormal pair -/

theorem trace_eq {e n : Plane} (h : OrthoPair e n) (A : Plane →L[ℝ] Plane) :
    LinearMap.trace ℝ Plane A.toLinearMap = inner ℝ e (A e) + inner ℝ n (A n) := by
  obtain ⟨b, h0, h1⟩ := exists_orthonormalBasis h
  rw [LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_two, h0, h1]
  rfl

theorem eq_inner_smul_add {e n : Plane} (h : OrthoPair e n) (w : Plane) :
    w = inner ℝ w e • e + inner ℝ w n • n := by
  obtain ⟨b, h0, h1⟩ := exists_orthonormalBasis h
  have := b.sum_repr' w
  rw [Fin.sum_univ_two, h0, h1, real_inner_comm w e, real_inner_comm w n] at this
  exact this.symm

theorem norm_smul_add_smul {e n : Plane} (h : OrthoPair e n) (a b : ℝ) :
    ‖a • e + b • n‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  obtain ⟨he, hn, hen⟩ := h
  rw [← Real.sqrt_sq (norm_nonneg (a • e + b • n))]
  congr 1
  rw [← real_inner_self_eq_norm_sq]
  have he' : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hn' : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    he', hn', hen, real_inner_comm e n]
  ring

theorem norm_smul_add_smul_le {e n : Plane} (h : OrthoPair e n) (a b : ℝ) :
    ‖a • e + b • n‖ ≤ |a| + |b| := by
  obtain ⟨he, hn, -⟩ := h
  refine (norm_add_le _ _).trans ?_
  simp [norm_smul, he, hn]

theorem abs_inner_le_norm_of {e : Plane} (he : ‖e‖ = 1) (w : Plane) : |inner ℝ w e| ≤ ‖w‖ := by
  simpa [he] using abs_real_inner_le_norm w e

theorem norm_sq_eq_inner_sq_dec {e n : Plane} (h : OrthoPair e n) (w : Plane) :
    ‖w‖ ^ 2 = (inner ℝ e w) ^ 2 + (inner ℝ n w) ^ 2 := by
  conv_lhs => rw [eq_inner_smul_add h w, norm_smul_add_smul h]
  rw [Real.sq_sqrt (by positivity), real_inner_comm e w, real_inner_comm n w]

theorem gradientSize_sq_entries {e n : Plane} (h : OrthoPair e n) (A : Plane →L[ℝ] Plane) :
    gradientSize A ^ 2 = (inner ℝ e (A e)) ^ 2 + (inner ℝ e (A n)) ^ 2 +
      (inner ℝ n (A e)) ^ 2 + (inner ℝ n (A n)) ^ 2 := by
  rw [gradientSize_sq_eq h, norm_sq_eq_inner_sq_dec h (A e), norm_sq_eq_inner_sq_dec h (A n)]
  ring

/-- The standard orthonormal pair of the plane. -/
theorem orthoPair_single : OrthoPair (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  refine ⟨by simp, by simp, ?_⟩
  rw [EuclideanSpace.inner_single_left]
  simp

theorem abs_frobInner_le (A B : Plane →L[ℝ] Plane) :
    |frobInner A B| ≤ gradientSize A * gradientSize B := by
  unfold frobInner gradientSize
  calc |∑ i : Fin 2, inner ℝ (A (EuclideanSpace.single i 1)) (B (EuclideanSpace.single i 1))|
      ≤ ∑ i : Fin 2, |inner ℝ (A (EuclideanSpace.single i 1)) (B (EuclideanSpace.single i 1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 2, ‖A (EuclideanSpace.single i 1)‖ * ‖B (EuclideanSpace.single i 1)‖ :=
        Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem norm_apply_le_gradientSize (A : Plane →L[ℝ] Plane) (u : Plane) :
    ‖A u‖ ≤ gradientSize A * ‖u‖ := by
  have h := orthoPair_single
  set e : Plane := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  set n : Plane := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hu := eq_inner_smul_add h u
  have hAu : A u = inner ℝ u e • A e + inner ℝ u n • A n := by
    calc A u = A (inner ℝ u e • e + inner ℝ u n • n) := congrArg A hu
      _ = _ := by rw [map_add, map_smul, map_smul]
  have h1 : ‖A u‖ ≤ |inner ℝ u e| * ‖A e‖ + |inner ℝ u n| * ‖A n‖ := by
    rw [hAu]
    refine (norm_add_le _ _).trans ?_
    simp [norm_smul]
  have h2 : ‖u‖ ^ 2 = (inner ℝ u e) ^ 2 + (inner ℝ u n) ^ 2 := by
    rw [norm_sq_eq_inner_sq_dec h u, real_inner_comm e u, real_inner_comm n u]
  have h3 := gradientSize_sq_eq h A
  have h4 : (|inner ℝ u e| * ‖A e‖ + |inner ℝ u n| * ‖A n‖) ^ 2 ≤ (gradientSize A * ‖u‖) ^ 2 := by
    rw [mul_pow, h2, h3]
    have := sq_abs (inner ℝ u e)
    have := sq_abs (inner ℝ u n)
    nlinarith [sq_nonneg (|inner ℝ u e| * ‖A n‖ - |inner ℝ u n| * ‖A e‖)]
  exact h1.trans (le_of_sq_le_sq h4 (mul_nonneg (gradientSize_nonneg A) (norm_nonneg _)))

theorem gradientSize_le_sqrt_two_mul_norm (A : Plane →L[ℝ] Plane) :
    gradientSize A ≤ Real.sqrt 2 * ‖A‖ := by
  unfold gradientSize
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have : ∀ i : Fin 2, ‖A (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 ≤ ‖A‖ ^ 2 := fun i => by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simpa using A.le_opNorm (EuclideanSpace.single i (1 : ℝ))
  calc ∑ i : Fin 2, ‖A (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 ≤ ∑ _i : Fin 2, ‖A‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => this i
    _ = 2 * ‖A‖ ^ 2 := by simp

/-- `gradientSize` is the `ℓ²` norm of the pair of columns. -/
theorem gradientSize_eq_norm_dec (A : Plane →L[ℝ] Plane) :
    gradientSize A = ‖(WithLp.toLp 2 (fun i : Fin 2 => A (EuclideanSpace.single i (1 : ℝ))) :
      PiLp 2 (fun _ : Fin 2 => Plane))‖ := by
  rw [PiLp.norm_eq_of_L2]
  rfl

theorem gradientSize_add_le_dec (A B : Plane →L[ℝ] Plane) :
    gradientSize (A + B) ≤ gradientSize A + gradientSize B := by
  simp only [gradientSize_eq_norm_dec]
  exact norm_add_le (WithLp.toLp 2 (fun i : Fin 2 => A (EuclideanSpace.single i (1 : ℝ))) :
      PiLp 2 (fun _ : Fin 2 => Plane)) (WithLp.toLp 2 (fun i : Fin 2 => B (EuclideanSpace.single i
        (1 : ℝ))) : PiLp 2 (fun _ : Fin 2 => Plane))

theorem gradientSize_smul_dec (c : ℝ) (A : Plane →L[ℝ] Plane) :
    gradientSize (c • A) = |c| * gradientSize A := by
  simp only [gradientSize_eq_norm_dec]
  rw [← Real.norm_eq_abs, ← norm_smul]
  rfl

theorem gradientSize_neg (A : Plane →L[ℝ] Plane) : gradientSize (-A) = gradientSize A := by
  rw [← neg_one_smul ℝ A, gradientSize_smul_dec]
  simp

theorem gradientSize_sub_le_dec (A B : Plane →L[ℝ] Plane) :
    gradientSize (A - B) ≤ gradientSize A + gradientSize B := by
  rw [sub_eq_add_neg]
  simpa [gradientSize_neg] using gradientSize_add_le_dec A (-B)

theorem abs_gradientSize_sub_le (A B : Plane →L[ℝ] Plane) :
    |gradientSize A - gradientSize B| ≤ gradientSize (A - B) := by
  rw [abs_sub_le_iff]
  constructor
  · have := gradientSize_add_le_dec (A - B) B
    simp only [sub_add_cancel] at this
    linarith
  · have := gradientSize_add_le_dec (B - A) A
    simp only [sub_add_cancel] at this
    have h := gradientSize_neg (A - B)
    rw [neg_sub] at h
    linarith

theorem continuous_gradientSize_dec : Continuous gradientSize := by
  unfold gradientSize
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    ((ContinuousLinearMap.apply ℝ Plane (EuclideanSpace.single i (1 : ℝ))).continuous.norm.pow 2))

theorem continuous_frobInner_left (U : Plane →L[ℝ] Plane) :
    Continuous (fun A : Plane →L[ℝ] Plane => frobInner A U) := by
  unfold frobInner
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((ContinuousLinearMap.apply ℝ Plane (EuclideanSpace.single i (1 : ℝ))).continuous.inner
    continuous_const)

theorem frobInner_comm (A B : Plane →L[ℝ] Plane) : frobInner A B = frobInner B A := by
  unfold frobInner
  exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _

theorem frobInner_sub_left (A B C : Plane →L[ℝ] Plane) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp [frobInner, inner_sub_left, Finset.sum_sub_distrib]

theorem frobInner_sub_right (A B C : Plane →L[ℝ] Plane) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp [frobInner, inner_sub_right, Finset.sum_sub_distrib]

theorem frobInner_smul_left (c : ℝ) (A B : Plane →L[ℝ] Plane) :
    frobInner (c • A) B = c * frobInner A B := by
  simp [frobInner, real_inner_smul_left, mul_add]

theorem frobInner_smul_right (c : ℝ) (A B : Plane →L[ℝ] Plane) :
    frobInner A (c • B) = c * frobInner A B := by
  simp [frobInner, real_inner_smul_right, mul_add]

/-! ## The part of a matrix that is not a multiple of `U` -/

theorem max_frobInner_le {U : Plane →L[ℝ] Plane} (hU : gradientSize U = 1) (A : Plane →L[ℝ] Plane) :
    max (frobInner A U) 0 ≤ gradientSize A := by
  refine max_le ?_ (gradientSize_nonneg A)
  have := abs_frobInner_le A U
  rw [hU, mul_one] at this
  exact (le_abs_self _).trans this

theorem gradientSize_offPart_le {U : Plane →L[ℝ] Plane} (hU : gradientSize U = 1)
    (A : Plane →L[ℝ] Plane) : gradientSize (offPart U A) ≤ gradientSize A := by
  have key : gradientSize (offPart U A) ^ 2 = gradientSize A ^ 2 -
      (2 * max (frobInner A U) 0 * frobInner A U - max (frobInner A U) 0 ^ 2) := by
    unfold offPart
    rw [← frobInner_self_dec, ← frobInner_self_dec, frobInner_sub_left, frobInner_sub_right,
      frobInner_sub_right, frobInner_smul_left, frobInner_smul_left, frobInner_smul_right,
      frobInner_smul_right, frobInner_comm U A, frobInner_self_dec U, hU]
    ring
  refine le_of_sq_le_sq ?_ (gradientSize_nonneg A)
  rw [key]
  rcases le_total (frobInner A U) 0 with h | h
  · rw [max_eq_right h]; simp
  · rw [max_eq_left h]; nlinarith

/-- The map `A ↦ offPart U A` is `2`-Lipschitz for `gradientSize` (it is in fact `1`-Lipschitz). -/
theorem gradientSize_offPart_sub_le {U : Plane →L[ℝ] Plane} (hU : gradientSize U = 1)
    (A B : Plane →L[ℝ] Plane) :
    gradientSize (offPart U A - offPart U B) ≤ 2 * gradientSize (A - B) := by
  have h1 : offPart U A - offPart U B =
      (A - B) - (max (frobInner A U) 0 - max (frobInner B U) 0) • U := by
    unfold offPart
    module
  have h2 : |max (frobInner A U) 0 - max (frobInner B U) 0| ≤ gradientSize (A - B) := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [← frobInner_sub_left]
    have := abs_frobInner_le (A - B) U
    rwa [hU, mul_one] at this
  rw [h1]
  refine (gradientSize_sub_le_dec _ _).trans ?_
  rw [gradientSize_smul_dec, hU, mul_one]
  linarith

theorem abs_gradientSize_offPart_sub_le {U : Plane →L[ℝ] Plane} (hU : gradientSize U = 1)
    (A B : Plane →L[ℝ] Plane) :
    |gradientSize (offPart U A) - gradientSize (offPart U B)| ≤ 2 * gradientSize (A - B) :=
  (abs_gradientSize_sub_le _ _).trans (gradientSize_offPart_sub_le hU A B)

/-! ## The frame of Step 1 -/

/-- Step 1 of the proof of Proposition 8: an orthonormal pair `(e, n)` in which `U` has zero
diagonal, with `|⟨n, U e⟩| ≤ |⟨e, U n⟩|`, so that `⟨e, U n⟩² ≥ 1/2`. -/
theorem exists_frame {U : Plane →L[ℝ] Plane} (htr : LinearMap.trace ℝ Plane U.toLinearMap = 0)
    (hU : gradientSize U = 1) :
    ∃ e n : Plane, OrthoPair e n ∧ inner ℝ e (U e) = 0 ∧ inner ℝ n (U n) = 0 ∧
      (inner ℝ n (U e)) ^ 2 ≤ (inner ℝ e (U n)) ^ 2 ∧
      (inner ℝ e (U n)) ^ 2 + (inner ℝ n (U e)) ^ 2 = 1 := by
  have h0 := orthoPair_single
  set e0 : Plane := EuclideanSpace.single (0 : Fin 2) (1 : ℝ) with he0
  set e1 : Plane := EuclideanSpace.single (1 : Fin 2) (1 : ℝ) with he1
  have h00 : inner ℝ e0 e0 = 1 := by rw [real_inner_self_eq_norm_sq, h0.1]; norm_num
  have h11 : inner ℝ e1 e1 = 1 := by rw [real_inner_self_eq_norm_sq, h0.2.1]; norm_num
  have h01 : inner ℝ e0 e1 = 0 := h0.2.2
  have h10 : inner ℝ e1 e0 = 0 := by rw [real_inner_comm]; exact h01
  set c : ℝ → Plane := fun s => Real.cos s • e0 + Real.sin s • e1 with hc_def
  set m : ℝ → Plane := fun s => (-Real.sin s) • e0 + Real.cos s • e1 with hm_def
  have hcm : ∀ s, OrthoPair (c s) (m s) := by
    intro s
    have h1 := Real.cos_sq_add_sin_sq s
    have h2 := Real.sin_sq_add_cos_sq s
    refine ⟨?_, ?_, ?_⟩
    · simp only [hc_def, norm_smul_add_smul h0, h1, Real.sqrt_one]
    · simp only [hm_def, norm_smul_add_smul h0, neg_sq, h2, Real.sqrt_one]
    · simp only [hc_def, hm_def, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, h00, h11, h01, h10]
      ring
  have hcont : Continuous c := by simp only [hc_def]; fun_prop
  have hf : Continuous fun s => inner ℝ (c s) (U (c s)) :=
    hcont.inner (U.continuous.comp hcont)
  have htr' := trace_eq h0 U
  rw [htr] at htr'
  have hc0 : c 0 = e0 := by simp [hc_def]
  have hc1 : c (Real.pi / 2) = e1 := by simp [hc_def]
  have hivt := intermediate_value_uIcc (a := 0) (b := Real.pi / 2) hf.continuousOn
  have hmem : (0 : ℝ) ∈ Set.uIcc (inner ℝ (c 0) (U (c 0)))
      (inner ℝ (c (Real.pi / 2)) (U (c (Real.pi / 2)))) := by
    rw [hc0, hc1, Set.mem_uIcc]
    rcases le_total (inner ℝ e0 (U e0)) 0 with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  obtain ⟨s, -, hs⟩ := hivt hmem
  have ho := hcm s
  have hd : inner ℝ (c s) (U (c s)) = 0 := hs
  have hdn : inner ℝ (m s) (U (m s)) = 0 := by
    have := trace_eq ho U
    rw [htr, hd] at this
    linarith
  have hent := gradientSize_sq_entries ho U
  rw [hU, hd, hdn] at hent
  by_cases hq : (inner ℝ (m s) (U (c s))) ^ 2 ≤ (inner ℝ (c s) (U (m s))) ^ 2
  · exact ⟨c s, m s, ho, hd, hdn, hq, by linarith⟩
  · refine ⟨m s, -c s, ⟨ho.2.1, by simpa using ho.1, ?_⟩, hdn, ?_, ?_, ?_⟩
    · rw [inner_neg_right, real_inner_comm, ho.2.2]; simp
    · simp [hd]
    · simp only [map_neg, inner_neg_left, inner_neg_right, neg_sq]
      linarith [not_le.mp hq]
    · simp only [map_neg, inner_neg_left, inner_neg_right, neg_sq]
      linarith

end Bressan.DoubleLog
