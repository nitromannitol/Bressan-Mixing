import Bressan.DoubleLog.Grid

/-! # The product bump `θ` of Step 2 of Section 6

For a one-dimensional bump `β` (`BumpSpec β`: smooth, values in `[0, 1]`, supported in `|s| < 3/4`,
integer translates summing to `1`, `|β'| ≤ 4`, `|β''| ≤ 40`) and a radius `ρ`, the product bump is
`θ(x) = β(x₀/(2ρ)) β(x₁/(2ρ))` (`theta`). This file proves, for `proofs/double-logarithmic-lower-bound.tex`,
Section 6, Step 2:

* `contDiff_theta`, `theta_nonneg`, `theta_le_one`, `theta_eq_zero`: `θ` is smooth, `0 ≤ θ ≤ 1`, and
  `θ` vanishes outside the disk of radius `5ρ/2`;
* `norm_fderiv_theta_le`, `norm_fderiv_fderiv_theta_le`, `abs_theta_sub_le`: `‖Dθ‖ ≤ 3/ρ`,
  `‖D²θ‖ ≤ 20/ρ²` and the Lipschitz bound;
* `hasSum_theta_grid`: the partition of unity, the translates of `θ` by the points of the lattice
  `ξ + 2ρℤ²` (indexed by `gridLatt`) sum to `1`.
-/

noncomputable section

open scoped ContDiff

namespace Bressan.DoubleLog

/-- The product bump `θ(x) = β(x₀/(2ρ)) β(x₁/(2ρ))` of Step 2 of Section 6. -/
def theta (β : ℝ → ℝ) (ρ : ℝ) (x : Plane) : ℝ := β (x 0 / (2 * ρ)) * β (x 1 / (2 * ρ))

/-- The properties of the one-dimensional bump `β`. -/
structure BumpSpec (β : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ β
  mem : ∀ s, 0 ≤ β s ∧ β s ≤ 1
  supp : ∀ s, 3 / 4 ≤ |s| → β s = 0
  sum : ∀ s, HasSum (fun k : ℤ => β (s - k)) 1
  d1 : ∀ s, |deriv β s| ≤ 4
  d2 : ∀ s, |deriv (deriv β) s| ≤ 40

/-! ## Products of two functions of the coordinates -/

/-- The product `b(x₀) b(x₁)`. -/
def prodCoord (b : ℝ → ℝ) (x : Plane) : ℝ := b (x 0) * b (x 1)

theorem hasFDerivAt_coord {f : ℝ → ℝ} {f' : ℝ} (i : Fin 2) {x : Plane} (hf : HasDerivAt f f' (x i)) :
    HasFDerivAt (fun y : Plane => f (y i)) (f' • (EuclideanSpace.proj i : Plane →L[ℝ] ℝ)) x :=
  hf.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i : Plane →L[ℝ] ℝ).hasFDerivAt

theorem contDiff_prodCoord {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (prodCoord b) :=
  (hb.comp (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).contDiff).mul
    (hb.comp (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).contDiff)

theorem hasFDerivAt_prodCoord {b b1 : ℝ → ℝ} (hb : ∀ s, HasDerivAt b (b1 s) s) (x : Plane) :
    HasFDerivAt (prodCoord b)
      (b (x 0) • (b1 (x 1) • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ)) +
        b (x 1) • (b1 (x 0) • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ))) x :=
  (hasFDerivAt_coord 0 (hb _)).mul (hasFDerivAt_coord 1 (hb _))

theorem fderiv_prodCoord_apply {b b1 : ℝ → ℝ} (hb : ∀ s, HasDerivAt b (b1 s) s) (x v : Plane) :
    fderiv ℝ (prodCoord b) x v = b (x 0) * (b1 (x 1) * v 1) + b (x 1) * (b1 (x 0) * v 0) := by
  rw [(hasFDerivAt_prodCoord hb x).fderiv]
  simp

theorem norm_plane_eq (v : Plane) : ‖v‖ = √(v 0 ^ 2 + v 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Cauchy-Schwarz in two variables. -/
theorem abs_mul_add_abs_mul_le (x y z t : ℝ) :
    |x * z| + |y * t| ≤ √(x ^ 2 + y ^ 2) * √(z ^ 2 + t ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [abs_mul, abs_mul]
  nlinarith [sq_nonneg (|x| * |t| - |y| * |z|), sq_abs x, sq_abs y, sq_abs z, sq_abs t,
    sq_nonneg (|x| * |z| - |y| * |t|), abs_nonneg x, abs_nonneg y, abs_nonneg z, abs_nonneg t]

theorem abs_add_abs_le_norm (v : Plane) : |v 0| + |v 1| ≤ 3 / 2 * ‖v‖ := by
  rw [norm_plane_eq]
  have h : (|v 0| + |v 1|) ^ 2 ≤ (3 / 2 * √(v 0 ^ 2 + v 1 ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (|v 0| - |v 1|), sq_abs (v 0), sq_abs (v 1)]
  exact le_of_sq_le_sq h (by positivity)

theorem norm_fderiv_prodCoord_le {b b1 : ℝ → ℝ} {B1 : ℝ} (hb : ∀ s, HasDerivAt b (b1 s) s)
    (hb0 : ∀ s, |b s| ≤ 1) (hb1 : ∀ s, |b1 s| ≤ B1) (x : Plane) :
    ‖fderiv ℝ (prodCoord b) x‖ ≤ 3 / 2 * B1 := by
  have hB : 0 ≤ B1 := (abs_nonneg _).trans (hb1 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_prodCoord_apply hb, Real.norm_eq_abs]
  have e1 : |b (x 0) * (b1 (x 1) * v 1)| ≤ B1 * |v 1| := by
    rw [abs_mul, abs_mul]
    have := mul_le_mul (hb0 (x 0)) (mul_le_mul_of_nonneg_right (hb1 (x 1)) (abs_nonneg (v 1)))
      (by positivity) zero_le_one
    linarith
  have e2 : |b (x 1) * (b1 (x 0) * v 0)| ≤ B1 * |v 0| := by
    rw [abs_mul, abs_mul]
    have := mul_le_mul (hb0 (x 1)) (mul_le_mul_of_nonneg_right (hb1 (x 0)) (abs_nonneg (v 0)))
      (by positivity) zero_le_one
    linarith
  have := abs_add_abs_le_norm v
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ B1 * |v 1| + B1 * |v 0| := add_le_add e1 e2
    _ ≤ 3 / 2 * B1 * ‖v‖ := by nlinarith

theorem fderiv_fderiv_prodCoord_apply {b b1 b2 : ℝ → ℝ} (hbs : ContDiff ℝ ∞ b)
    (hb : ∀ s, HasDerivAt b (b1 s) s) (hb' : ∀ s, HasDerivAt b1 (b2 s) s) (x w v : Plane) :
    fderiv ℝ (fderiv ℝ (prodCoord b)) x w v =
      (b (x 0) * (v 1 * (b2 (x 1) * w 1)) + b1 (x 1) * v 1 * (b1 (x 0) * w 0)) +
      (b (x 1) * (v 0 * (b2 (x 0) * w 0)) + b1 (x 0) * v 0 * (b1 (x 1) * w 1)) := by
  have hdiff : Differentiable ℝ (fderiv ℝ (prodCoord b)) :=
    ((contDiff_prodCoord hbs).fderiv_right (m := 1) (by decide)).differentiable one_ne_zero
  have h1 : HasFDerivAt (fun y => fderiv ℝ (prodCoord b) y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ (prodCoord b)) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x (hdiff x).hasFDerivAt
  have h2 := ((hasFDerivAt_coord 0 (x := x) (hb (x 0))).mul
    ((hasFDerivAt_coord 1 (x := x) (hb' (x 1))).mul_const (v 1))).add
    ((hasFDerivAt_coord 1 (x := x) (hb (x 1))).mul
      ((hasFDerivAt_coord 0 (x := x) (hb' (x 0))).mul_const (v 0)))
  have h3 : (fun y => fderiv ℝ (prodCoord b) y v) = _ := funext fun y =>
    fderiv_prodCoord_apply hb y v
  rw [h3] at h1
  have := congrArg (fun L => L w) (h1.unique h2)
  simpa using this

theorem abs_diag_le (v w : Plane) : |v 0 * w 0| + |v 1 * w 1| ≤ ‖v‖ * ‖w‖ := by
  rw [norm_plane_eq, norm_plane_eq]
  exact abs_mul_add_abs_mul_le _ _ _ _

theorem abs_offdiag_le (v w : Plane) : |v 1 * w 0| + |v 0 * w 1| ≤ ‖v‖ * ‖w‖ := by
  rw [norm_plane_eq, norm_plane_eq, add_comm (v 0 ^ 2)]
  exact abs_mul_add_abs_mul_le _ _ _ _

theorem norm_fderiv_fderiv_prodCoord_le {b b1 b2 : ℝ → ℝ} {B1 B2 : ℝ} (hbs : ContDiff ℝ ∞ b)
    (hb : ∀ s, HasDerivAt b (b1 s) s) (hb' : ∀ s, HasDerivAt b1 (b2 s) s)
    (hb0 : ∀ s, |b s| ≤ 1) (hb1 : ∀ s, |b1 s| ≤ B1) (hb2 : ∀ s, |b2 s| ≤ B2) (x : Plane) :
    ‖fderiv ℝ (fderiv ℝ (prodCoord b)) x‖ ≤ B1 ^ 2 + B2 := by
  have hB1 : 0 ≤ B1 := (abs_nonneg _).trans (hb1 0)
  have hB2 : 0 ≤ B2 := (abs_nonneg _).trans (hb2 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_fderiv_prodCoord_apply hbs hb hb', Real.norm_eq_abs]
  have t1 : |b (x 0) * (v 1 * (b2 (x 1) * w 1))| ≤ B2 * |v 1 * w 1| := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    have := mul_le_mul (hb0 (x 0)) (mul_le_mul_of_nonneg_left (hb2 (x 1)) (abs_nonneg (v 1)))
      (by positivity) zero_le_one
    nlinarith [abs_nonneg (w 1), abs_nonneg (v 1), mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (w 1))]
  have t2 : |b1 (x 1) * v 1 * (b1 (x 0) * w 0)| ≤ B1 ^ 2 * |v 1 * w 0| := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    have := mul_le_mul (hb1 (x 1)) (hb1 (x 0)) (abs_nonneg _) hB1
    nlinarith [abs_nonneg (w 0), abs_nonneg (v 1), mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (w 0))]
  have t3 : |b (x 1) * (v 0 * (b2 (x 0) * w 0))| ≤ B2 * |v 0 * w 0| := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    have := mul_le_mul (hb0 (x 1)) (mul_le_mul_of_nonneg_left (hb2 (x 0)) (abs_nonneg (v 0)))
      (by positivity) zero_le_one
    nlinarith [abs_nonneg (w 0), abs_nonneg (v 0), mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (w 0))]
  have t4 : |b1 (x 0) * v 0 * (b1 (x 1) * w 1)| ≤ B1 ^ 2 * |v 0 * w 1| := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    have := mul_le_mul (hb1 (x 0)) (hb1 (x 1)) (abs_nonneg _) hB1
    nlinarith [abs_nonneg (w 1), abs_nonneg (v 0), mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (w 1))]
  have c1 := abs_diag_le v w
  have c2 := abs_offdiag_le v w
  have n1 : 0 ≤ ‖v‖ * ‖w‖ := by positivity
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (|b (x 0) * (v 1 * (b2 (x 1) * w 1))| + |b1 (x 1) * v 1 * (b1 (x 0) * w 0)|) +
        (|b (x 1) * (v 0 * (b2 (x 0) * w 0))| + |b1 (x 0) * v 0 * (b1 (x 1) * w 1)|) :=
      add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ ≤ (B1 ^ 2 + B2) * ‖w‖ * ‖v‖ := by
      have e : (B1 ^ 2 + B2) * ‖w‖ * ‖v‖ = B2 * (‖v‖ * ‖w‖) + B1 ^ 2 * (‖v‖ * ‖w‖) := by ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left c1 hB2, mul_le_mul_of_nonneg_left c2 (sq_nonneg B1)]

/-! ## Properties of `θ` -/

variable {β : ℝ → ℝ} {ρ : ℝ}

theorem theta_eq_prodCoord (β : ℝ → ℝ) (ρ : ℝ) :
    theta β ρ = prodCoord fun s => β (s / (2 * ρ)) := rfl

theorem hasDerivAt_scale {g : ℝ → ℝ} (hg : Differentiable ℝ g) (s : ℝ) :
    HasDerivAt (fun s => g (s / (2 * ρ))) (deriv g (s / (2 * ρ)) / (2 * ρ)) s := by
  have := (hg (s / (2 * ρ))).hasDerivAt.comp s ((hasDerivAt_id s).div_const (2 * ρ))
  rw [mul_one_div] at this
  exact this

theorem contDiff_theta (h : BumpSpec β) (ρ : ℝ) : ContDiff ℝ ∞ (theta β ρ) :=
  contDiff_prodCoord (h.smooth.comp (contDiff_id.div_const _))

theorem theta_nonneg (h : BumpSpec β) (ρ : ℝ) (x : Plane) : 0 ≤ theta β ρ x :=
  mul_nonneg (h.mem _).1 (h.mem _).1

theorem theta_le_one (h : BumpSpec β) (ρ : ℝ) (x : Plane) : theta β ρ x ≤ 1 :=
  mul_le_one₀ (h.mem _).2 (h.mem _).1 (h.mem _).2

/-- `θ` vanishes outside the disk of radius `5ρ/2`. -/
theorem theta_eq_zero (h : BumpSpec β) (hρ : 0 < ρ) {x : Plane} (hx : 5 / 2 * ρ ≤ ‖x‖) :
    theta β ρ x = 0 := by
  have h2 : (0 : ℝ) < 2 * ρ := by positivity
  by_contra hne
  have hne0 : β (x 0 / (2 * ρ)) ≠ 0 := left_ne_zero_of_mul hne
  have hne1 : β (x 1 / (2 * ρ)) ≠ 0 := right_ne_zero_of_mul hne
  have a0 : |x 0 / (2 * ρ)| < 3 / 4 := lt_of_not_ge fun hc => hne0 (h.supp _ hc)
  have a1 : |x 1 / (2 * ρ)| < 3 / 4 := lt_of_not_ge fun hc => hne1 (h.supp _ hc)
  rw [abs_div, abs_of_pos h2, div_lt_iff₀ h2] at a0 a1
  have hn : ‖x‖ ^ 2 < (5 / 2 * ρ) ^ 2 := by
    rw [norm_plane_eq, Real.sq_sqrt (by positivity)]
    have e0 : |x 0| ^ 2 < (3 / 4 * (2 * ρ)) ^ 2 := by gcongr
    have e1 : |x 1| ^ 2 < (3 / 4 * (2 * ρ)) ^ 2 := by gcongr
    rw [sq_abs] at e0 e1
    nlinarith
  have := abs_lt_of_sq_lt_sq hn (by positivity)
  linarith [abs_lt.1 this]

theorem hasDerivAt_theta_aux (h : BumpSpec β) (s : ℝ) :
    HasDerivAt (fun s => β (s / (2 * ρ))) (deriv β (s / (2 * ρ)) / (2 * ρ)) s :=
  hasDerivAt_scale (h.smooth.differentiable (by simp)) s

theorem hasDerivAt_theta_aux' (h : BumpSpec β) (s : ℝ) :
    HasDerivAt (fun s => deriv β (s / (2 * ρ)) / (2 * ρ))
      (deriv (deriv β) (s / (2 * ρ)) / (2 * ρ) / (2 * ρ)) s :=
  (hasDerivAt_scale ((contDiff_infty_iff_deriv.1 h.smooth).2.differentiable (by simp)) s).div_const _

section bounds

variable (h : BumpSpec β) (hρ : 0 < ρ)
include h hρ

theorem norm_fderiv_theta_le (x : Plane) : ‖fderiv ℝ (theta β ρ) x‖ ≤ 3 / ρ := by
  have h2 : (0 : ℝ) < 2 * ρ := by positivity
  have := norm_fderiv_prodCoord_le (b := fun s => β (s / (2 * ρ)))
    (b1 := fun s => deriv β (s / (2 * ρ)) / (2 * ρ)) (B1 := 2 / ρ)
    (hasDerivAt_theta_aux h) (fun s => by rw [abs_of_nonneg (h.mem _).1]; exact (h.mem _).2)
    (fun s => by
      rw [abs_div, abs_of_pos h2, div_le_div_iff₀ h2 hρ]
      nlinarith [h.d1 (s / (2 * ρ))]) x
  rw [theta_eq_prodCoord]
  convert this using 1
  field_simp

theorem norm_fderiv_fderiv_theta_le (x : Plane) :
    ‖fderiv ℝ (fderiv ℝ (theta β ρ)) x‖ ≤ 20 / ρ ^ 2 := by
  have h2 : (0 : ℝ) < 2 * ρ := by positivity
  have hb2 := norm_fderiv_fderiv_prodCoord_le (b := fun s => β (s / (2 * ρ)))
    (b1 := fun s => deriv β (s / (2 * ρ)) / (2 * ρ))
    (b2 := fun s => deriv (deriv β) (s / (2 * ρ)) / (2 * ρ) / (2 * ρ)) (B1 := 2 / ρ) (B2 := 10 / ρ ^ 2)
    (h.smooth.comp (contDiff_id.div_const _)) (hasDerivAt_theta_aux h)
    (hasDerivAt_theta_aux' h) (fun s => by rw [abs_of_nonneg (h.mem _).1]; exact (h.mem _).2)
    (fun s => by
      rw [abs_div, abs_of_pos h2, div_le_div_iff₀ h2 hρ]
      nlinarith [h.d1 (s / (2 * ρ))])
    (fun s => by
      rw [abs_div, abs_div, abs_of_pos h2, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [h.d2 (s / (2 * ρ)), sq_nonneg ρ]) x
  rw [theta_eq_prodCoord]
  refine hb2.trans ?_
  have : 0 < ρ ^ 2 := by positivity
  rw [div_pow, ← add_div, div_le_div_iff_of_pos_right this]
  norm_num

end bounds

/-- Lipschitz bound: `|θ x - θ y| ≤ (3/ρ) ‖x - y‖`. -/
theorem abs_theta_sub_le (h : BumpSpec β) (hρ : 0 < ρ) (x y : Plane) :
    |theta β ρ x - theta β ρ y| ≤ 3 / ρ * ‖x - y‖ := by
  have := (convex_univ (𝕜 := ℝ) (E := Plane)).norm_image_sub_le_of_norm_fderiv_le
    (f := theta β ρ) (C := 3 / ρ) (fun z _ => ((contDiff_theta h ρ).differentiable (by simp)) z)
    (fun z _ => norm_fderiv_theta_le h hρ z) (Set.mem_univ y) (Set.mem_univ x)
  rwa [Real.norm_eq_abs] at this

/-! ## The partition of unity -/

theorem exists_fin_sub_mul {N : ℕ} (hN : 0 < N) (a : ℤ) :
    ∃ (f : Fin N) (k : ℤ), ((f : ℕ) : ℤ) - N * k = a := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have h0 : 0 ≤ a % N := Int.emod_nonneg _ hN'.ne'
  have h1 : a % N < N := Int.emod_lt_of_pos _ hN'
  refine ⟨⟨(a % N).toNat, by omega⟩, -(a / N), ?_⟩
  have := Int.emod_add_mul_ediv a N
  simp only [Int.toNat_of_nonneg h0]
  linarith

/-- The bijection `(ℓ, k) ↦ ℓ - N k` between the index set of `gridLatt` and `ℤ²`. -/
def gridEquiv {N : ℕ} (hN : 0 < N) : (Fin N × Fin N) × (Fin 2 → ℤ) ≃ ℤ × ℤ :=
  Equiv.ofBijective
    (fun p => (gridIdx p.1 0 - N * p.2 0, gridIdx p.1 1 - N * p.2 1))
    ⟨fun p p' hpp' => by
      by_contra hne
      obtain ⟨i, hi⟩ := exists_ne_of_ne hN hne
      rw [Prod.mk.injEq] at hpp'
      fin_cases i
      · exact hi hpp'.1
      · exact hi hpp'.2,
     fun m => by
      obtain ⟨f0, k0, e0⟩ := exists_fin_sub_mul hN m.1
      obtain ⟨f1, k1, e1⟩ := exists_fin_sub_mul hN m.2
      exact ⟨((f0, f1), ![k0, k1]), by simp [gridIdx, e0, e1]⟩⟩

/-- The partition of unity: the translates of `θ` by the points `y_ℓ - k` of the lattice `ξ + 2ρℤ²`
sum to `1`. -/
theorem hasSum_theta_grid (h : BumpSpec β) {N : ℕ} (hN : 0 < N) (hρ : 2 * ρ * N = 1) (ξ x : Plane) :
    HasSum (fun p : (Fin N × Fin N) × (Fin 2 → ℤ) => theta β ρ (x - gridLatt ξ ρ p)) 1 := by
  have hρ0 : 0 < ρ := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    by_contra hcon
    nlinarith [not_lt.1 hcon]
  have h2 : (2 * ρ) ≠ 0 := by positivity
  set s0 := (x 0 - ξ 0) / (2 * ρ)
  set s1 := (x 1 - ξ 1) / (2 * ρ)
  have hprod : HasSum (fun m : ℤ × ℤ => β (s0 - m.1) * β (s1 - m.2)) (1 * 1) :=
    (h.sum s0).mul (h.sum s1)
      (Summable.mul_of_nonneg (h.sum s0).summable (h.sum s1).summable
        (fun k => (h.mem _).1) (fun k => (h.mem _).1))
  rw [one_mul] at hprod
  rw [← (gridEquiv hN).hasSum_iff] at hprod
  convert hprod using 1
  ext p
  simp only [Function.comp, theta, gridEquiv, Equiv.ofBijective_apply, PiLp.sub_apply]
  rw [gridLatt_apply hρ, gridLatt_apply hρ]
  congr 2 <;> · simp only [s0, s1]; push_cast; field_simp; ring

end Bressan.DoubleLog
