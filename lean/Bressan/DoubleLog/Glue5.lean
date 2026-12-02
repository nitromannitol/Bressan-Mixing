import Bressan.DoubleLog.Glue4

/-! # Step 3 of Section 6: the integral of the densities

The integral of `θ(· - y_ℓ)` over the plane is `4ρ²` (the partition of unity integrates to the area of
the cell, divided by the `N²` grid points), so the bounded part contributes
`4ρ² · 2600 m/(40ρ)² = 6.5 m`; the disk `B_{4ρ}` has area `16πρ²`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace Bressan.DoubleLog

/-- The integral of the bump is `4ρ²`. -/
theorem lintegral_theta {β : ℝ → ℝ} (h : BumpSpec β) {N : ℕ} (hN : 0 < N) {ρ : ℝ}
    (hρ : 2 * ρ * N = 1) :
    ∫⁻ x, ENNReal.ofReal (theta β ρ x) = ENNReal.ofReal (4 * ρ ^ 2) := by
  set I := ∫⁻ x, ENNReal.ofReal (theta β ρ x) with hI
  have hmeasθ : Measurable (fun x => ENNReal.ofReal (theta β ρ x)) :=
    ENNReal.measurable_ofReal.comp (contDiff_theta h ρ).continuous.measurable
  let ξ : Plane := 0
  have hshift : ∀ y : Plane, ∫⁻ x, ENNReal.ofReal (theta β ρ (x - y)) = I := fun y =>
    lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (theta β ρ x)) y
  have hsum : ∀ z : Plane, ∑ ℓ : Fin N × Fin N, ∑' k : Fin 2 → ℤ,
      ENNReal.ofReal (theta β ρ ((z + lattice k) - gridPt ξ ρ ℓ)) = 1 := by
    intro z
    have hs := hasSum_theta_grid h hN hρ ξ z
    have h1 : ∑' p : (Fin N × Fin N) × (Fin 2 → ℤ), ENNReal.ofReal (theta β ρ (z - gridLatt ξ ρ p))
        = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => theta_nonneg h ρ _) hs.summable, hs.tsum_eq]
      simp
    rw [ENNReal.tsum_prod (f := fun (ℓ : Fin N × Fin N) (k : Fin 2 → ℤ) =>
      ENNReal.ofReal (theta β ρ (z - gridLatt ξ ρ (ℓ, k)))),
      tsum_fintype (L := SummationFilter.unconditional (Fin N × Fin N))] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun ℓ _ => tsum_congr fun k => ?_
    simp only [gridLatt]
    rw [show z - (gridPt ξ ρ ℓ - lattice k) = z + lattice k - gridPt ξ ρ ℓ by abel]
  have hint : ∫⁻ z in unitCell, ∑ ℓ : Fin N × Fin N, ∑' k : Fin 2 → ℤ,
      ENNReal.ofReal (theta β ρ ((z + lattice k) - gridPt ξ ρ ℓ)) = 1 := by
    simp only [hsum, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      volume_unitCell, mul_one]
  have hcell : ∫⁻ z in unitCell, ∑ ℓ : Fin N × Fin N, ∑' k : Fin 2 → ℤ,
      ENNReal.ofReal (theta β ρ ((z + lattice k) - gridPt ξ ρ ℓ)) = (N * N : ℕ) * I := by
    rw [lintegral_finsetSum]
    · have : ∀ ℓ : Fin N × Fin N, ∫⁻ z in unitCell, ∑' k : Fin 2 → ℤ,
          ENNReal.ofReal (theta β ρ ((z + lattice k) - gridPt ξ ρ ℓ)) = I := by
        intro ℓ
        rw [lintegral_cell_tsum_shift (g := fun z => ENNReal.ofReal (theta β ρ (z - gridPt ξ ρ ℓ)))
          (ENNReal.measurable_ofReal.comp
            ((contDiff_theta h ρ).continuous.measurable.comp (measurable_id.sub_const _)))]
        exact hshift _
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
    · intro ℓ _
      exact Measurable.tsum fun k => ENNReal.measurable_ofReal.comp
        ((contDiff_theta h ρ).continuous.measurable.comp
          ((measurable_id.add_const _).sub_const _))
  rw [hint] at hcell
  have hN0 : ((N * N : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : 0 < N * N := Nat.mul_pos hN hN
    exact_mod_cast this.ne'
  have hNt : ((N * N : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h4 : ((N * N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * ρ ^ 2) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    have : ((N * N : ℕ) : ℝ) * (4 * ρ ^ 2) = 1 := by
      push_cast; nlinarith [hρ]
    rw [this]; simp
  exact (ENNReal.mul_right_inj hN0 hNt).1 (hcell.symm.trans h4.symm)

namespace GlueData

variable {N : ℕ} {ρ : ℝ} {ξ : Plane} {v : Plane → Plane} {β : ℝ → ℝ} (D : GlueData N ρ ξ v)

theorem Bd_nonneg (hρ0 : 0 < ρ) (ℓ : Fin N × Fin N) : 0 ≤ D.Bd ℓ :=
  (gradientSize_nonneg _).trans
    ((D.loc ℓ).hBd _ (Metric.mem_ball_self (by linarith)))

theorem L_nonneg (hρ0 : 0 < ρ) (ℓ : Fin N × Fin N) : 0 ≤ D.L ℓ :=
  (norm_nonneg _).trans ((D.loc ℓ).hL _ (Metric.mem_ball_self (by linarith)))

/-- The integral of the density of one grid point. -/
theorem lintegral_Kell_le (h : BumpSpec β) (hN : 0 < N) (hρ0 : 0 < ρ) (hρ : 2 * ρ * N = 1)
    (ℓ : Fin N × Fin N) {m Λ : ℝ}
    (hshear : ∫⁻ x in Metric.ball (gridPt ξ ρ ℓ) (5 * ρ),
      ENNReal.ofReal |deriv (D.g ℓ) (inner ℝ (x - gridPt ξ ρ ℓ) (D.n ℓ))| ≤
        ENNReal.ofReal (126 * m))
    (hBd : D.Bd ℓ ≤ 2600 * m / (40 * ρ) ^ 2) (hL : D.L ℓ ≤ Λ) :
    ∫⁻ x, D.Kell β ℓ x ≤
      ENNReal.ofReal (11 * (126 * m) + 2600 * m / (40 * ρ) ^ 2 * (4 * ρ ^ 2) +
        126 * Λ / ρ * (Real.pi * (4 * ρ) ^ 2)) := by
  have hBd0 := D.Bd_nonneg hρ0 ℓ
  have hL0 := D.L_nonneg hρ0 ℓ
  set y := gridPt ξ ρ ℓ with hy
  have hm0 : 0 ≤ m := by
    have : 0 ≤ 2600 * m / (40 * ρ) ^ 2 := hBd0.trans hBd
    have h2 : 0 < (40 * ρ) ^ 2 := by positivity
    have := (div_nonneg_iff.1 this)
    rcases this with ⟨h1, _⟩ | ⟨_, h1⟩
    · linarith
    · linarith
  have hΛ0 : 0 ≤ Λ := hL0.trans hL
  have I1 : ∫⁻ x, 11 * glueShearDens ρ y (D.n ℓ) (D.g ℓ) x ≤ ENNReal.ofReal (11 * (126 * m)) := by
    rw [lintegral_const_mul _ (measurable_glueShearDens _ _ _ _)]
    have : ∫⁻ x, glueShearDens ρ y (D.n ℓ) (D.g ℓ) x ≤ ENNReal.ofReal (126 * m) := by
      refine le_trans ?_ hshear
      rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
      refine lintegral_mono fun x => ?_
      unfold glueShearDens
      by_cases hx : x ∈ Metric.ball y (4 * ρ)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem]
        exact Metric.ball_subset_ball (by linarith) hx
      · rw [Set.indicator_of_notMem hx]; exact zero_le
    calc (11 : ℝ≥0∞) * _ ≤ 11 * ENNReal.ofReal (126 * m) := by gcongr
      _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  have I2 : ∫⁻ x, ENNReal.ofReal (glueBump β ρ y x * D.Bd ℓ) ≤
      ENNReal.ofReal (2600 * m / (40 * ρ) ^ 2 * (4 * ρ ^ 2)) := by
    have : ∀ x, ENNReal.ofReal (glueBump β ρ y x * D.Bd ℓ) =
        ENNReal.ofReal (theta β ρ (x - y)) * ENNReal.ofReal (D.Bd ℓ) := fun x =>
      ENNReal.ofReal_mul (theta_nonneg h ρ _)
    simp only [this]
    have hmt : Measurable (fun x : Plane => ENNReal.ofReal (theta β ρ (x - y))) :=
      ENNReal.measurable_ofReal.comp
        ((contDiff_theta h ρ).continuous.measurable.comp (measurable_id.sub_const _))
    rw [lintegral_mul_const _ hmt]
    rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (theta β ρ x)) y,
      lintegral_theta h hN hρ, ← ENNReal.ofReal_mul (by positivity), mul_comm]
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  have I3 : ∫⁻ x, (Metric.ball y (4 * ρ)).indicator (fun _ => ENNReal.ofReal (126 * D.L ℓ / ρ)) x ≤
      ENNReal.ofReal (126 * Λ / ρ * (Real.pi * (4 * ρ) ^ 2)) := by
    rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet,
      volume_ball_plane y (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  have hb : Measurable (fun x => ENNReal.ofReal (glueBump β ρ y x * D.Bd ℓ)) :=
    ENNReal.measurable_ofReal.comp ((contDiff_glueBump h (ρ := ρ) (y := y)).continuous.measurable.mul_const _)
  unfold Kell glueBounded
  rw [lintegral_add_left ((measurable_glueShearDens _ _ _ _).const_mul _),
    lintegral_add_left hb]
  calc _ ≤ ENNReal.ofReal (11 * (126 * m)) + (ENNReal.ofReal (2600 * m / (40 * ρ) ^ 2 * (4 * ρ ^ 2)) +
        ENNReal.ofReal (126 * Λ / ρ * (Real.pi * (4 * ρ) ^ 2))) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), add_assoc]

theorem glue_nonneg_of_Bd_le {B m ρ : ℝ} (hρ0 : 0 < ρ) (hB : 0 ≤ B) (h : B ≤ 2600 * m / (40 * ρ) ^ 2) :
    0 ≤ m := by
  have h2 : 0 < (40 * ρ) ^ 2 := by positivity
  have : 0 ≤ 2600 * m / (40 * ρ) ^ 2 := hB.trans h
  have := (div_nonneg_iff.1 this)
  rcases this with ⟨h1, _⟩ | ⟨_, h1⟩
  · linarith
  · linarith

/-- The constants: `11 · 126 + 6.5 ≤ 1393`, `126 · 40000 · 16 π ≤ 10¹⁰`. -/
theorem glue_const_bound {m ρ A B : ℝ} (hm : 0 ≤ m) (hρ0 : 0 < ρ) (hF : 0 ≤ A * B) :
    11 * (126 * m) + 2600 * m / (40 * ρ) ^ 2 * (4 * ρ ^ 2) +
        126 * (40000 * ρ * (A * B)) / ρ * (Real.pi * (4 * ρ) ^ 2) ≤
      1393 * m + 10 ^ 10 * ρ ^ 2 * A * B := by
  have e1 : 2600 * m / (40 * ρ) ^ 2 * (4 * ρ ^ 2) = 6.5 * m := by
    field_simp; ring
  have e2 : 126 * (40000 * ρ * (A * B)) / ρ * (Real.pi * (4 * ρ) ^ 2) =
      80640000 * Real.pi * (ρ ^ 2 * (A * B)) := by
    field_simp; ring
  rw [e1, e2]
  have hπ := Real.pi_le_four
  have : 0 ≤ ρ ^ 2 * (A * B) := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 hπ) this]

/-- The integral of all the densities. -/
theorem lintegral_Ktot_le (h : BumpSpec β) (hN : 0 < N) (hρ0 : 0 < ρ) (hρ : 2 * ρ * N = 1)
    (m ν α₀ α₁ : Fin N × Fin N → ℝ)
    (hshear : ∀ ℓ, ∫⁻ x in Metric.ball (gridPt ξ ρ ℓ) (5 * ρ),
      ENNReal.ofReal |deriv (D.g ℓ) (inner ℝ (x - gridPt ξ ρ ℓ) (D.n ℓ))| ≤
        ENNReal.ofReal (126 * m ℓ))
    (hBd : ∀ ℓ, D.Bd ℓ ≤ 2600 * m ℓ / (40 * ρ) ^ 2)
    (hL : ∀ ℓ, D.L ℓ ≤ 40000 * ρ * ((α₀ ℓ / ρ + α₁ ℓ) ^ (2 / 3 : ℝ) * ν ℓ ^ (1 / 3 : ℝ))) :
    ∫⁻ x, D.Ktot β x ≤ ENNReal.ofReal (∑ ℓ, (1393 * m ℓ +
      10 ^ 10 * ρ ^ 2 * (α₀ ℓ / ρ + α₁ ℓ) ^ (2 / 3 : ℝ) * ν ℓ ^ (1 / 3 : ℝ))) := by
  unfold Ktot
  rw [lintegral_finsetSum _ fun ℓ _ => D.measurable_Kell h ℓ]
  have hper : ∀ ℓ : Fin N × Fin N, 0 ≤ 1393 * m ℓ +
      10 ^ 10 * ρ ^ 2 * (α₀ ℓ / ρ + α₁ ℓ) ^ (2 / 3 : ℝ) * ν ℓ ^ (1 / 3 : ℝ) ∧
      ∫⁻ x, D.Kell β ℓ x ≤ ENNReal.ofReal (1393 * m ℓ +
        10 ^ 10 * ρ ^ 2 * (α₀ ℓ / ρ + α₁ ℓ) ^ (2 / 3 : ℝ) * ν ℓ ^ (1 / 3 : ℝ)) := by
    intro ℓ
    have hm := glue_nonneg_of_Bd_le hρ0 (D.Bd_nonneg hρ0 ℓ) (hBd ℓ)
    have hF : 0 ≤ (α₀ ℓ / ρ + α₁ ℓ) ^ (2 / 3 : ℝ) * ν ℓ ^ (1 / 3 : ℝ) := by
      have := (D.L_nonneg hρ0 ℓ).trans (hL ℓ)
      exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 40000 * ρ)).1 this
    have hcb := glue_const_bound hm hρ0 hF
    refine ⟨?_, (D.lintegral_Kell_le h hN hρ0 hρ ℓ (hshear ℓ) (hBd ℓ) (hL ℓ)).trans
      (ENNReal.ofReal_le_ofReal hcb)⟩
    have : 0 ≤ 10 ^ 10 * ρ ^ 2 * ((α₀ ℓ / ρ + α₁ ℓ) ^ (2 / 3 : ℝ) * ν ℓ ^ (1 / 3 : ℝ)) := by
      positivity
    nlinarith
  calc _ ≤ ∑ ℓ : Fin N × Fin N, ENNReal.ofReal (1393 * m ℓ +
        10 ^ 10 * ρ ^ 2 * (α₀ ℓ / ρ + α₁ ℓ) ^ (2 / 3 : ℝ) * ν ℓ ^ (1 / 3 : ℝ)) :=
        Finset.sum_le_sum fun ℓ _ => (hper ℓ).2
    _ = _ := (ENNReal.ofReal_sum_of_nonneg fun ℓ _ => (hper ℓ).1).symm

open Classical in
/-- The averaging clause of `FrozenFieldStep`. -/
theorem average_bound (h : BumpSpec β) (hN : 0 < N) (hρ0 : 0 < ρ) (hρ : 2 * ρ * N = 1)
    (hρ8 : ρ ≤ 1 / 8) (m ν α₀ α₁ : Fin N × Fin N → ℝ)
    (hshear : ∀ ℓ, ∫⁻ x in Metric.ball (gridPt ξ ρ ℓ) (5 * ρ),
      ENNReal.ofReal |deriv (D.g ℓ) (inner ℝ (x - gridPt ξ ρ ℓ) (D.n ℓ))| ≤
        ENNReal.ofReal (126 * m ℓ))
    (hBd : ∀ ℓ, D.Bd ℓ ≤ 2600 * m ℓ / (40 * ρ) ^ 2)
    (hL : ∀ ℓ, D.L ℓ ≤ 40000 * ρ * ((α₀ ℓ / ρ + α₁ ℓ) ^ (2 / 3 : ℝ) * ν ℓ ^ (1 / 3 : ℝ)))
    (Φ : AreaMap) :
    ENNReal.ofReal (1 / (Real.pi * ρ ^ 2)) *
        ∫⁻ c in unitCell, ∫⁻ z in unitCell ∩ (Φ '' periodicBall c ρ),
          D.Sh β (fun x => Metric.infDist x (Φ '' periodicBall c ρ)ᶜ) z ≤
      ENNReal.ofReal (∑ ℓ, (1393 * m ℓ +
        10 ^ 10 * ρ ^ 2 * (α₀ ℓ / ρ + α₁ ℓ) ^ (2 / 3 : ℝ) * ν ℓ ^ (1 / 3 : ℝ))) := by
  have h1 := D.average_le h hρ0 hρ8 Φ
  have h2 := D.lintegral_Ktot_le h hN hρ0 hρ m ν α₀ α₁ hshear hBd hL
  have hpos : 0 < Real.pi * ρ ^ 2 := by positivity
  calc _ ≤ ENNReal.ofReal (1 / (Real.pi * ρ ^ 2)) *
        (ENNReal.ofReal (Real.pi * ρ ^ 2) * ∫⁻ x, D.Ktot β x) := by gcongr
    _ ≤ ENNReal.ofReal (1 / (Real.pi * ρ ^ 2)) *
        (ENNReal.ofReal (Real.pi * ρ ^ 2) * ENNReal.ofReal (∑ ℓ, (1393 * m ℓ +
        10 ^ 10 * ρ ^ 2 * (α₀ ℓ / ρ + α₁ ℓ) ^ (2 / 3 : ℝ) * ν ℓ ^ (1 / 3 : ℝ)))) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div,
          inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

end GlueData

end Bressan.DoubleLog
