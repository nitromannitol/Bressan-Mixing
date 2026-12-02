import Bressan.DoubleLog.EnergyGrowth

/-! # Measurability of the distance to the complement of a moving disk

For a family `Ψ` of area-preserving maps that follows a continuous periodic field `w` on
`[t₀, t₁]`, the distance `d(z, Ψ_t(B_ρ(c))ᶜ)` is jointly continuous in `(t, z, c)`, when `t` is
clamped to `[t₀, t₁]`. It is `W`-Lipschitz in `t` (`exists_lipschitz_frozen`), `1`-Lipschitz in
`z`, and continuous in `c` for fixed `t` (`AreaMap.uniformContinuity` and the translation
`periodicBall (c + h) ρ = periodicBall c ρ + h`). The main result is
`measurable_infDist_projIcc`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace Bressan.DoubleLog

open Bressan

/-- An `AreaMap` is uniformly continuous: it is continuous and equivariant. -/
lemma AreaMap.uniformContinuity (Φ : AreaMap) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ y y' : Plane, dist y y' < η → dist (Φ.toFun y) (Φ.toFun y') < ε := by
  have hK : IsCompact (Metric.closedBall (0 : Plane) 3) := isCompact_closedBall _ _
  have huc := hK.uniformContinuousOn_of_continuous Φ.continuous.continuousOn
  obtain ⟨η', hη', h⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine ⟨min η' 1, lt_min hη' one_pos, fun y y' hyy => ?_⟩
  obtain ⟨k, hk⟩ := exists_lattice_shift_mem_closedBall y
  have h1 : dist y y' < η' := hyy.trans_le (min_le_left _ _)
  have h2 : dist y y' < 1 := hyy.trans_le (min_le_right _ _)
  have hk' : y' + lattice k ∈ Metric.closedBall (0 : Plane) 3 := by
    rw [Metric.mem_closedBall] at hk ⊢
    calc dist (y' + lattice k) 0 ≤ dist (y' + lattice k) (y + lattice k) + dist (y + lattice k) 0 :=
          dist_triangle _ _ _
      _ ≤ dist y' y + 2 := by rw [dist_add_right]; linarith
      _ ≤ 3 := by rw [dist_comm]; linarith
  have := h _ (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 3) hk) _ hk'
    (by rw [dist_add_right]; exact h1)
  rwa [Φ.equivariant, Φ.equivariant, dist_add_right] at this

lemma mem_periodicBall_add_iff (y c h : Plane) (ρ : ℝ) :
    y ∈ periodicBall (c + h) ρ ↔ y - h ∈ periodicBall c ρ := by
  simp only [periodicBall, mem_iUnion, Metric.mem_ball, dist_eq_norm]
  refine exists_congr fun k => ?_
  have : y - (c + h + lattice k) = y - h - (c + lattice k) := by abel
  rw [this]

lemma infDist_compl_le_add (Φ : AreaMap) (z c h : Plane) {ρ ε : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 1 / 2) (hε : ∀ y, dist (Φ.toFun y) (Φ.toFun (y - h)) ≤ ε) :
    Metric.infDist z (Φ.toFun '' periodicBall c ρ)ᶜ ≤
      Metric.infDist z (Φ.toFun '' periodicBall (c + h) ρ)ᶜ + ε := by
  have hne := Φ.compl_image_nonempty (c + h) hρ0 hρ
  have : Metric.infDist z (Φ.toFun '' periodicBall c ρ)ᶜ - ε ≤
      Metric.infDist z (Φ.toFun '' periodicBall (c + h) ρ)ᶜ := by
    rw [Metric.le_infDist hne]
    intro q hq
    rw [← Φ.image_compl] at hq
    obtain ⟨y', hy', rfl⟩ := hq
    have hy : y' - h ∉ periodicBall c ρ := fun hh => hy' ((mem_periodicBall_add_iff _ _ _ _).2 hh)
    have hq' : Φ.toFun (y' - h) ∈ (Φ.toFun '' periodicBall c ρ)ᶜ := by
      rw [← Φ.image_compl]; exact ⟨_, hy, rfl⟩
    have h1 := Metric.infDist_le_dist_of_mem (x := z) hq'
    have h2 := dist_triangle z (Φ.toFun y') (Φ.toFun (y' - h))
    have h3 := hε y'
    linarith
  linarith

lemma continuousAt_infDist_compl_center (Φ : AreaMap) (z c : Plane) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 1 / 2) :
    ContinuousAt (fun c => Metric.infDist z (Φ.toFun '' periodicBall c ρ)ᶜ) c := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨η, hη, hu⟩ := Φ.uniformContinuity (half_pos hε)
  refine ⟨η, hη, fun c' hc' => ?_⟩
  have hh : c' = c + (c' - c) := by abel
  have hnorm : ‖c' - c‖ < η := by rwa [dist_eq_norm] at hc'
  have e1 := infDist_compl_le_add Φ z c (c' - c) hρ0 hρ (ε := ε / 2) (fun y => by
    refine (hu _ _ ?_).le
    rw [dist_eq_norm]; simpa using hnorm)
  have e2 := infDist_compl_le_add Φ z c' (-(c' - c)) hρ0 hρ (ε := ε / 2) (fun y => by
    refine (hu _ _ ?_).le
    rw [dist_eq_norm]; simpa [norm_sub_rev] using hnorm)
  rw [← hh] at e1
  have hh2 : c' + -(c' - c) = c := by abel
  rw [hh2] at e2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma abs_infDist_compl_time_le (Ψ : ℝ → AreaMap) {t₀ t₁ W : ℝ} (z c : Plane) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2)
    (hW : ∀ s ∈ Icc t₀ t₁, ∀ s' ∈ Icc t₀ t₁, ∀ y,
      dist ((Ψ s).toFun y) ((Ψ s').toFun y) ≤ W * |s - s'|)
    {s s' : ℝ} (hs : s ∈ Icc t₀ t₁) (hs' : s' ∈ Icc t₀ t₁) :
    dist (Metric.infDist z ((Ψ s).toFun '' periodicBall c ρ)ᶜ)
      (Metric.infDist z ((Ψ s').toFun '' periodicBall c ρ)ᶜ) ≤ W * |s - s'| := by
  have hZ : ∀ s s' : ℝ, dist ((fun _ : ℝ => z) s) ((fun _ : ℝ => z) s') ≤ 0 * |s - s'| := by
    intro s s'; simp
  have h1 := gapT_le_add (Z := fun _ => z) (Ψ := Ψ) (c := c) hρ0 hρ (hZ s s') (hW s hs s' hs')
  have h2 := gapT_le_add (Z := fun _ => z) (Ψ := Ψ) (c := c) hρ0 hρ (hZ s' s)
    (hW s' hs' s hs)
  rw [abs_sub_comm s' s] at h2
  simp only [gapT, zero_add] at h1 h2
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

/-- The distance to the complement of a moving disk is measurable in `(t, z, c)`, for `t`
clamped to `[t₀, t₁]`. -/
theorem measurable_infDist_projIcc (Ψ : ℝ → AreaMap) {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    {w : Plane → Plane} (hw : Continuous w) (hwper : ∀ p k, w (p + lattice k) = w p)
    (hc : ∀ y, ContinuousOn (fun s => Ψ s y) (Icc t₀ t₁))
    (hd : ∀ t ∈ Ioo t₀ t₁, ∀ y, HasDerivAt (fun s => Ψ s y) (w (Ψ t y)) t)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 8) :
    Measurable (fun q : ℝ × Plane × Plane =>
      Metric.infDist q.2.1 (Ψ (Set.projIcc t₀ t₁ h q.1) '' periodicBall q.2.2 ρ)ᶜ) := by
  have hρ2 : ρ < 1 / 2 := by linarith
  obtain ⟨W, hW0, hW⟩ := exists_lipschitz_frozen hw hwper hc hd
  set H : Icc t₀ t₁ × Plane × Plane → ℝ := fun q =>
    Metric.infDist q.2.1 ((Ψ q.1).toFun '' periodicBall q.2.2 ρ)ᶜ with hH
  have hHc : Continuous H := by
    rw [continuous_iff_continuousAt]
    rintro ⟨s, z, c⟩
    have hG : ContinuousAt (fun c' => H (s, z, c')) c :=
      continuousAt_infDist_compl_center (Ψ s) z c hρ0.le hρ2
    have hcont : ContinuousAt (fun p : Icc t₀ t₁ × Plane × Plane => H (s, z, p.2.2)) (s, z, c) :=
      ContinuousAt.comp (g := fun c' => H (s, z, c')) (x := (s, z, c)) (f := fun p : Icc t₀ t₁ × Plane × Plane => p.2.2)
        hG (continuous_snd.comp continuous_snd).continuousAt
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hb : ∀ p : Icc t₀ t₁ × Plane × Plane, dist (H p) (H (s, z, c)) ≤
        W * dist p.1 s + dist p.2.1 z + dist (H (s, z, p.2.2)) (H (s, z, c)) := by
      rintro ⟨s', z', c'⟩
      have e1 : dist (H (s', z', c')) (H (s, z', c')) ≤ W * dist s' s := by
        have := abs_infDist_compl_time_le Ψ z' c' hρ0.le hρ2 hW s'.2 s.2
        rwa [← Real.dist_eq] at this
      have e2 : dist (H (s, z', c')) (H (s, z, c')) ≤ dist z' z := by
        rw [Real.dist_eq, abs_le]
        have a1 := Metric.infDist_le_infDist_add_dist (x := z') (y := z)
          (s := ((Ψ s).toFun '' periodicBall c' ρ)ᶜ)
        have a2 := Metric.infDist_le_infDist_add_dist (x := z) (y := z')
          (s := ((Ψ s).toFun '' periodicBall c' ρ)ᶜ)
        rw [dist_comm z z'] at a2
        simp only [hH]
        constructor <;> linarith
      have e3 := dist_triangle (H (s', z', c')) (H (s, z', c')) (H (s, z, c))
      have e4 := dist_triangle (H (s, z', c')) (H (s, z, c')) (H (s, z, c))
      simp only at e1 e2 ⊢
      linarith
    refine squeeze_zero (fun _ => dist_nonneg) hb ?_
    have t1 : Tendsto (fun p : Icc t₀ t₁ × Plane × Plane => W * dist p.1 s) (𝓝 (s, z, c)) (𝓝 0) := by
      have : Tendsto (fun p : Icc t₀ t₁ × Plane × Plane => dist p.1 s) (𝓝 (s, z, c)) (𝓝 0) := by
        have := (continuous_fst.dist continuous_const (g := fun _ : Icc t₀ t₁ × Plane × Plane => s)).tendsto (s, z, c)
        simpa using this
      simpa using this.const_mul W
    have t2 : Tendsto (fun p : Icc t₀ t₁ × Plane × Plane => dist p.2.1 z) (𝓝 (s, z, c)) (𝓝 0) := by
      have := ((continuous_fst.comp continuous_snd).dist
        (continuous_const (y := z))).tendsto (s, z, c)
      simpa using this
    have t3 : Tendsto (fun p : Icc t₀ t₁ × Plane × Plane =>
        dist (H (s, z, p.2.2)) (H (s, z, c))) (𝓝 (s, z, c)) (𝓝 0) := by
      have := hcont.tendsto.dist (tendsto_const_nhds (x := H (s, z, c)))
      simpa using this
    simpa using (t1.add t2).add t3
  have hf : (fun q : ℝ × Plane × Plane =>
      Metric.infDist q.2.1 (Ψ (Set.projIcc t₀ t₁ h q.1) '' periodicBall q.2.2 ρ)ᶜ) =
      H ∘ (fun q : ℝ × Plane × Plane => (Set.projIcc t₀ t₁ h q.1, q.2)) := rfl
  rw [hf]
  exact (hHc.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)).measurable

end Bressan.DoubleLog
