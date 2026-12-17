import TwoThirds.AmbrosioSlideRecover

/-!
# Ambrosio's Theorem 6.4 for the slide (tex 445-449, 453)

`slide_uniqueness`: for a valid `Move.slide x y W h a cw` and any bounded field `u` equal almost
everywhere to `σ J∇H` (`H = aψ`, `σ = 1` if `cw`, `-1` otherwise: `AmbrosioSlide_sg`),
every regular Lagrangian flow `X` of `u` has the slide as its time-one map, almost everywhere.

The proof is that of `half_uniqueness`. Off the null set `N' = N ∪ {u ≠ σ J∇H}`:
* `H` is differentiable (`AmbrosioSlide_H_diff`) and `DH(u) = 0`, so `H`, hence the level, is
  constant along almost every trajectory (`action_const`);
* outside the rectangle the field vanishes, so the trajectory is constant, and the slide fixes it;
* on a level `C ∈ (0, min(1/2, W/(2a)))` the phase `E = exp(i (2π/P) Ξ)` turns at speed
  `2πσ/P` (`DΞ(u) = σ`, `AmbrosioSlide_region`), and it is Lipschitz along the trajectory
  (`AmbrosioSlide_E_lip`), so `E(γ 1) = exp(2πiσ/P) E(γ 0)` (`angle_advance`): the time moves by
  `σ` modulo `P`, which is the slide (`AmbrosioSlide_recover`).
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal

namespace TwoThirds

open Superexponential (Plane project IsRegularLagrangianFlow)
open Superexponential.Ambrosio (action_const angle_advance ae_not_mem_of_measure_zero)
open Superexponential.Ambrosio.Turn

theorem AmbrosioSlide_clm_apply (L : Plane →L[ℝ] ℝ) (v : Plane) :
    L v = v 0 * L (EuclideanSpace.single 0 1) + v 1 * L (EuclideanSpace.single 1 1) := by
  have hv : v = v 0 • (EuclideanSpace.single 0 1 : Plane) + v 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

section
variable (x y : ℝ) {W h a : ℝ}

theorem AmbrosioSlide_notN (ha : 0 < a) (hh : 0 < h) {p : Plane}
    (hp : p ∉ AmbrosioSlide_N x y W h a) :
    |AmbrosioSlide_Y x y W h p 0| ≠ W / 2 ∧ |AmbrosioSlide_Y x y W h p 1| ≠ h / 2 ∧
      AmbrosioSlide_Y x y W h p 0 ≠ 0 ∧ AmbrosioSlide_Y x y W h p 1 ≠ 0 ∧
      (h / 2 - |AmbrosioSlide_Y x y W h p 1|) / h ≠ (W / 2 - |AmbrosioSlide_Y x y W h p 0|) / a := by
  have hN : ¬(|AmbrosioSlide_Y x y W h p 0| = W / 2 ∨ |AmbrosioSlide_Y x y W h p 1| = h / 2 ∨
      AmbrosioSlide_Y x y W h p 0 = 0 ∨ AmbrosioSlide_Y x y W h p 1 = 0 ∨
      a * (h / 2 - |AmbrosioSlide_Y x y W h p 1|) =
        h * (W / 2 - |AmbrosioSlide_Y x y W h p 0|)) := hp
  simp only [not_or] at hN
  obtain ⟨n1, n2, n3, n4, n5⟩ := hN
  refine ⟨n1, n2, n3, n4, fun e => n5 ?_⟩
  rw [div_eq_div_iff hh.ne' ha.ne'] at e
  linear_combination e

theorem AmbrosioSlide_hk {W h : ℝ} (hW1 : W ≤ 1) (hh1 : h ≤ 1) {p : Plane}
    (h0 : |AmbrosioSlide_Y x y W h p 0| < W / 2) (h1 : |AmbrosioSlide_Y x y W h p 1| < h / 2) :
    ∀ i, AmbrosioSlide_Y x y W h p i ≠ -(1 / 2) := by
  rw [Fin.forall_fin_two]
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have := (abs_lt.1 h0).1; linarith
  · have := (abs_lt.1 h1).1; linarith

theorem AmbrosioSlide_eq_zero_of (v : Plane) (h0 : v 0 = 0) (h1 : v 1 = 0) : v = 0 := by
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- Inside the rectangle, off `N`: `H` and the time `Ξ` are differentiable and `DΞ(σ J∇H) = σ`. -/
theorem AmbrosioSlide_Xi_diff (hW1 : W ≤ 1) (hh1 : h ≤ 1) (ha : 0 < a) (hh : 0 < h) {p : Plane}
    (hp : p ∉ AmbrosioSlide_N x y W h a) (h0 : |AmbrosioSlide_Y x y W h p 0| < W / 2)
    (h1 : |AmbrosioSlide_Y x y W h p 1| < h / 2) (σ : ℝ) :
    ∃ LH LX : Plane →L[ℝ] ℝ, HasFDerivAt (AmbrosioSlide_H x y W h a) LH p ∧
      HasFDerivAt (AmbrosioSlide_Xi x y W h a) LX p ∧
      ∀ v : Plane, v 0 = -σ * LH (EuclideanSpace.single 1 1) →
        v 1 = σ * LH (EuclideanSpace.single 0 1) → LX v = σ := by
  obtain ⟨-, -, n3, n4, n5⟩ := AmbrosioSlide_notN x y ha hh hp
  have hk := AmbrosioSlide_hk x y hW1 hh1 h0 h1
  obtain ⟨LH, LX, hH, hX, hv⟩ := AmbrosioSlide_region ha hh h0 h1 n3 n4 n5 σ
  exact ⟨LH, LX, AmbrosioSlide_hasFDerivAt_comp x y W h hk hH,
    AmbrosioSlide_hasFDerivAt_comp x y W h hk hX, hv⟩

/-- Off `N`, `H` is differentiable. -/
theorem AmbrosioSlide_H_diff (hW1 : W ≤ 1) (hh1 : h ≤ 1) (ha : 0 < a) (hh : 0 < h) {p : Plane}
    (hp : p ∉ AmbrosioSlide_N x y W h a) :
    ∃ L : Plane →L[ℝ] ℝ, HasFDerivAt (AmbrosioSlide_H x y W h a) L p := by
  obtain ⟨n1, n2, -, -, -⟩ := AmbrosioSlide_notN x y ha hh hp
  by_cases hin : |AmbrosioSlide_Y x y W h p 0| < W / 2 ∧ |AmbrosioSlide_Y x y W h p 1| < h / 2
  · obtain ⟨LH, -, hH, -, -⟩ := AmbrosioSlide_Xi_diff x y hW1 hh1 ha hh hp hin.1 hin.2 0
    exact ⟨LH, hH⟩
  · have hout : W / 2 < |AmbrosioSlide_Y x y W h p 0| ∨ h / 2 < |AmbrosioSlide_Y x y W h p 1| := by
      by_contra hc
      push Not at hc
      exact hin ⟨lt_of_le_of_ne hc.1 n1, lt_of_le_of_ne hc.2 n2⟩
    have h0 : AmbrosioSlide_m x y W h a p < 0 := by
      unfold AmbrosioSlide_m
      rcases hout with ho | ho
      · exact min_lt_of_right_lt (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hh (by linarith)) ha)
      · exact min_lt_of_left_lt (by linarith)
    refine ⟨0, (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq ?_⟩
    filter_upwards [(AmbrosioSlide_m_cont x y W h a).continuousAt.eventually_lt
      continuousAt_const h0] with q hq
    simp only [AmbrosioSlide_H, AmbrosioSlide_psi, max_eq_left hq.le, mul_zero]

theorem AmbrosioSlide_H_lev (ha : 0 < a) (hh : 0 < h) (p : Plane) :
    AmbrosioSlide_H x y W h a p =
      a * (h * max 0 (AmbrosioSlide_levY W h a (AmbrosioSlide_Y x y W h p))) := by
  show a * AmbrosioSlide_psi x y W h a p = _
  rw [AmbrosioSlide_psi_lev x y ha hh]

/-- A point of level `0` is on the boundary of the rectangle; a point of negative level is
outside. -/
theorem AmbrosioSlide_lev_out (ha : 0 < a) (hh : 0 < h) {yv : Plane}
    (hl : AmbrosioSlide_levY W h a yv ≤ 0) : W / 2 ≤ |yv 0| ∨ h / 2 ≤ |yv 1| := by
  rw [AmbrosioSlide_levY_eq ha hh] at hl
  rcases min_le_iff.1 hl with e | e
  · right; rw [div_nonpos_iff] at e
    rcases e with ⟨-, e⟩ | ⟨e, -⟩ <;> linarith
  · left; rw [div_nonpos_iff] at e
    rcases e with ⟨-, e⟩ | ⟨e, -⟩ <;> linarith

end

/-- The endpoint of a Lipschitz trajectory on a regular slide level. -/
theorem AmbrosioSlide_phase_end (x y W h a : ℝ) (cw : Bool)
    (hW : 0 < W) (hW1 : W ≤ 1) (ha : 0 < a) (hh : 0 < h) (hh1 : h ≤ 1)
    {γ : ℝ → Plane} {z : Plane} (hγ0 : γ 0 = z) {C₀ K : ℝ} (hLsp : 0 < K)
    (hpos : 0 < C₀) (hC1 : 2 * C₀ < 1) (hC2 : 2 * C₀ < W / a)
    (hlev : ∀ t ∈ Icc (0 : ℝ) 1, AmbrosioSlide_levY W h a (AmbrosioSlide_Y x y W h (γ t)) = C₀)
    (hlip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s - γ t‖ ≤ K * |s - t|)
    {u : Plane → Plane} {N' : Set Plane} (hNsub : AmbrosioSlide_N x y W h a ⊆ N')
    (hdd : ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt γ (u (γ t)) t)
    (hav : volume {t | t ∈ Icc (0 : ℝ) 1 ∧ γ t ∈ N'} = 0)
    (hgood : ∀ p ∉ N', ∀ L : Plane →L[ℝ] ℝ, HasFDerivAt (AmbrosioSlide_H x y W h a) L p →
      u p 0 = -AmbrosioSlide_sg cw * L (EuclideanSpace.single 1 1) ∧
      u p 1 = AmbrosioSlide_sg cw * L (EuclideanSpace.single 0 1)) :
    project (γ 1) = (Move.slide x y W h a cw).map (project z) := by
  let σ := AmbrosioSlide_sg cw
  have hC₀ := hlev 0 ⟨le_rfl, zero_le_one⟩
  rw [hγ0] at hC₀
  have hP : 0 < 2 * (W / a) + 2 - 8 * C₀ := by linarith
  obtain ⟨K, hK⟩ := AmbrosioSlide_E_lip x y ha hh hW1 hh1 hLsp hpos hC1 hC2 hlip hlev
  have hEd : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ N' → ∃ L : Plane →L[ℝ] ℂ,
      HasFDerivAt (AmbrosioSlide_E x y W h a (2 * (W / a) + 2 - 8 * C₀)) L (γ t) ∧
      L (u (γ t)) = ((2 * Real.pi / (2 * (W / a) + 2 - 8 * C₀) * σ : ℝ) : ℂ) * Complex.I *
        AmbrosioSlide_E x y W h a (2 * (W / a) + 2 - 8 * C₀) (γ t) := by
    intro t ht hN
    have hl := hlev t (Ioo_subset_Icc_self ht)
    obtain ⟨c0, c1⟩ := AmbrosioSlide_bound_of_lev ha hh hl
    have i0 : |AmbrosioSlide_Y x y W h (γ t) 0| < W / 2 := by nlinarith
    have i1 : |AmbrosioSlide_Y x y W h (γ t) 1| < h / 2 := by nlinarith
    obtain ⟨LH, LX, hH, hXd, hv⟩ :=
      AmbrosioSlide_Xi_diff x y hW1 hh1 ha hh (fun h' => hN (hNsub h')) i0 i1 σ
    obtain ⟨g0, g1⟩ := hgood _ hN LH hH
    have hσ' := hv _ g0 g1
    have hg : HasDerivAt
        (fun θ : ℝ => Complex.exp (((2 * Real.pi / (2 * (W / a) + 2 - 8 * C₀) * θ : ℝ) : ℂ) *
          Complex.I))
        (Complex.exp (((2 * Real.pi / (2 * (W / a) + 2 - 8 * C₀) *
            AmbrosioSlide_Xi x y W h a (γ t) : ℝ) : ℂ) * Complex.I) *
          (((2 * Real.pi / (2 * (W / a) + 2 - 8 * C₀) : ℝ) : ℂ) * Complex.I))
        (AmbrosioSlide_Xi x y W h a (γ t)) := by
      have h1 : HasDerivAt
          (fun θ : ℝ => (((2 * Real.pi / (2 * (W / a) + 2 - 8 * C₀) * θ : ℝ) : ℂ) * Complex.I))
          (((2 * Real.pi / (2 * (W / a) + 2 - 8 * C₀) : ℝ) : ℂ) * Complex.I)
          (AmbrosioSlide_Xi x y W h a (γ t)) := by
        have := (((hasDerivAt_id' (AmbrosioSlide_Xi x y W h a (γ t))).const_mul
          (2 * Real.pi / (2 * (W / a) + 2 - 8 * C₀))).ofReal_comp).mul_const Complex.I
        simpa using this
      exact h1.cexp
    refine ⟨(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Complex.exp
        (((2 * Real.pi / (2 * (W / a) + 2 - 8 * C₀) * AmbrosioSlide_Xi x y W h a (γ t) : ℝ) : ℂ) *
          Complex.I) * (((2 * Real.pi / (2 * (W / a) + 2 - 8 * C₀) : ℝ) : ℂ) * Complex.I))).comp
        LX, hg.hasFDerivAt.comp (γ t) hXd, ?_⟩
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, hσ']
    simp only [AmbrosioSlide_E]
    rw [Complex.real_smul]
    push_cast
    ring
  have hadv := angle_advance (u := u) (N := N') (γ := γ)
    (2 * Real.pi / (2 * (W / a) + 2 - 8 * C₀) * σ) hdd hav
    (E := AmbrosioSlide_E x y W h a (2 * (W / a) + 2 - 8 * C₀)) hK
    (fun t _ => (AmbrosioSlide_norm_E _ _ _ _ _ _ _).le) hEd
  rw [hγ0] at hadv
  have hE : Complex.exp (((2 * Real.pi / (2 * (W / a) + 2 - 8 * C₀) *
        AmbrosioSlide_Xi x y W h a (γ 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi / (2 * (W / a) + 2 - 8 * C₀) * AmbrosioSlide_Xi x y W h a z +
        2 * Real.pi / (2 * (W / a) + 2 - 8 * C₀) * σ : ℝ) : ℂ) * Complex.I) := by
    have := hadv
    simp only [AmbrosioSlide_E] at this
    rw [this, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hE
  have hn' : (((2 * Real.pi / (2 * (W / a) + 2 - 8 * C₀) * AmbrosioSlide_Xi x y W h a (γ 1) : ℝ)) :
      ℂ) = ((2 * Real.pi / (2 * (W / a) + 2 - 8 * C₀) * AmbrosioSlide_Xi x y W h a z +
        2 * Real.pi / (2 * (W / a) + 2 - 8 * C₀) * σ + n * (2 * Real.pi) : ℝ) : ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hn]
    push_cast
    ring
  have hre := Complex.ofReal_inj.1 hn'
  have hκP : 2 * Real.pi / (2 * (W / a) + 2 - 8 * C₀) * (2 * (W / a) + 2 - 8 * C₀) =
      2 * Real.pi := div_mul_cancel₀ _ hP.ne'
  have hκ0 : 2 * Real.pi / (2 * (W / a) + 2 - 8 * C₀) ≠ 0 :=
    (div_pos (by positivity) hP).ne'
  have hΞ : AmbrosioSlide_Xi x y W h a (γ 1) =
      AmbrosioSlide_Xi x y W h a z + σ + n * (2 * (W / a) + 2 - 8 * C₀) := by
    apply mul_left_cancel₀ hκ0
    linear_combination hre - n * hκP
  exact AmbrosioSlide_recover x y cw hW hW1 ha hh hh1 hpos hC1 hC2 hC₀
    (hlev 1 ⟨zero_le_one, le_rfl⟩) n hΞ

/-- **Ambrosio's Theorem 6.4 for the slide** (tex 445-449, 453): every regular Lagrangian flow of a
bounded field equal almost everywhere to `σ J∇H` (`σ = 1` iff `cw`) has the slide as its time-one
map, almost everywhere. -/
theorem slide_uniqueness (x y W h a : ℝ) (cw : Bool) (hv : (Move.slide x y W h a cw).Valid)
    {u : Plane → Plane} {B : ℝ} (hB : ∀ z, ‖u z‖ ≤ B)
    (hae : ∀ᵐ p, u p 0 = -AmbrosioSlide_sg cw *
        lineDeriv ℝ (AmbrosioSlide_H x y W h a) p (EuclideanSpace.single 1 1) ∧
      u p 1 = AmbrosioSlide_sg cw *
        lineDeriv ℝ (AmbrosioSlide_H x y W h a) p (EuclideanSpace.single 0 1))
    (X : ℝ → Plane → Plane) (hX : IsRegularLagrangianFlow u X) :
    ∀ᵐ z, project (X 1 z) = (Move.slide x y W h a cw).map (project z) := by
  obtain ⟨hW, hW1, ha, hah, hh1⟩ := hv
  have hh : 0 < h := by linarith
  set σ := AmbrosioSlide_sg cw with hσ
  set G : Set Plane := {p | ¬(u p 0 = -σ *
      lineDeriv ℝ (AmbrosioSlide_H x y W h a) p (EuclideanSpace.single 1 1) ∧
    u p 1 = σ * lineDeriv ℝ (AmbrosioSlide_H x y W h a) p (EuclideanSpace.single 0 1))} with hGdef
  have hG : volume G = 0 := ae_iff.1 hae
  set N' := AmbrosioSlide_N x y W h a ∪ G with hN'def
  have hN' : volume N' = 0 := measure_union_null (AmbrosioSlide_volume_N x y W (a := a) hh) hG
  have hgood : ∀ p ∉ N', ∀ L : Plane →L[ℝ] ℝ, HasFDerivAt (AmbrosioSlide_H x y W h a) L p →
      u p 0 = -σ * L (EuclideanSpace.single 1 1) ∧ u p 1 = σ * L (EuclideanSpace.single 0 1) := by
    intro p hp L hL
    have hpG : ¬(¬(u p 0 = -σ *
        lineDeriv ℝ (AmbrosioSlide_H x y W h a) p (EuclideanSpace.single 1 1) ∧
      u p 1 = σ * lineDeriv ℝ (AmbrosioSlide_H x y W h a) p (EuclideanSpace.single 0 1))) :=
      fun h' => hp (Or.inr h')
    obtain ⟨g0, g1⟩ := not_not.1 hpG
    rw [(hL.hasLineDerivAt _).lineDeriv] at g0 g1
    exact ⟨g0, g1⟩
  have hRd : ∀ p ∉ N', ∃ L : Plane →L[ℝ] ℝ,
      HasFDerivAt (AmbrosioSlide_H x y W h a) L p ∧ L (u p) = 0 := by
    intro p hp
    obtain ⟨L, hL⟩ := AmbrosioSlide_H_diff x y hW1 hh1 ha hh (fun h' => hp (Or.inl h'))
    obtain ⟨g0, g1⟩ := hgood p hp L hL
    refine ⟨L, hL, ?_⟩
    rw [AmbrosioSlide_clm_apply, g0, g1]
    ring
  filter_upwards [hX.solves, hX.ae_hasDerivAt_traj, hX.ae_avoid_null hN',
    measure_eq_zero_iff_ae_notMem.1 hN'] with z hsol hdd hav hzN
  set γ : ℝ → Plane := fun t => X t z with hγ
  have hB1 : ∀ p, ‖u p‖ ≤ max B 1 := fun p => (hB p).trans (le_max_left _ _)
  have hLsp : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hγ0 : γ 0 = z := by
    have := (hsol 0 ⟨le_rfl, zero_le_one⟩).2
    simpa using this
  have hlip := lipschitz_of_solves (v := u) (γ := γ) (x := z) hsol hB1
  have hlipOn : LipschitzOnWith (max B 1).toNNReal γ (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hLsp.le]
    exact hlip t ht s hs
  have hact : ∀ t ∈ Icc (0 : ℝ) 1, AmbrosioSlide_H x y W h a (γ t) = AmbrosioSlide_H x y W h a z := by
    intro t ht
    have := action_const (u := u) (N := N') (γ := γ) hlipOn hdd hav
      (AmbrosioSlide_lipschitz x y W hh ha) hRd t ht
    rwa [hγ0] at this
  have hzN0 : z ∉ AmbrosioSlide_N x y W h a := fun h' => hzN (Or.inl h')
  obtain ⟨nz1, nz2, nz3, nz4, -⟩ := AmbrosioSlide_notN x y ha hh hzN0
  have hmax : ∀ t ∈ Icc (0 : ℝ) 1,
      max 0 (AmbrosioSlide_levY W h a (AmbrosioSlide_Y x y W h (γ t))) =
        max 0 (AmbrosioSlide_levY W h a (AmbrosioSlide_Y x y W h z)) := by
    intro t ht
    have e := hact t ht
    rw [AmbrosioSlide_H_lev x y ha hh, AmbrosioSlide_H_lev x y ha hh] at e
    exact mul_left_cancel₀ hh.ne' (mul_left_cancel₀ ha.ne' e)
  have hC0ne : AmbrosioSlide_levY W h a (AmbrosioSlide_Y x y W h z) ≠ 0 := by
    intro e
    rw [AmbrosioSlide_levY_eq ha hh] at e
    rcases min_choice ((h / 2 - |AmbrosioSlide_Y x y W h z 1|) / h)
        ((W / 2 - |AmbrosioSlide_Y x y W h z 0|) / a) with c | c <;> rw [c] at e
    · rcases div_eq_zero_iff.1 e with e' | e'
      · exact nz2 (by linarith)
      · exact hh.ne' e'
    · rcases div_eq_zero_iff.1 e with e' | e'
      · exact nz1 (by linarith)
      · exact ha.ne' e'
  rcases lt_or_gt_of_ne hC0ne with hneg | hpos
  · -- outside the rectangle: the field vanishes along the trajectory
    have hzero : ∀ᵐ τ : ℝ, τ ∈ Icc (0 : ℝ) 1 → u (γ τ) = 0 := by
      filter_upwards [ae_not_mem_of_measure_zero (γ := γ) hav] with τ hτ hτI
      have hτN := hτ hτI
      have hl : AmbrosioSlide_levY W h a (AmbrosioSlide_Y x y W h (γ τ)) ≤ 0 := by
        have e := hmax τ hτI
        rw [max_eq_left hneg.le] at e
        exact (le_max_right 0 _).trans e.le
      have hτN0 : γ τ ∉ AmbrosioSlide_N x y W h a := fun h' => hτN (Or.inl h')
      obtain ⟨m1, m2, -, -, -⟩ := AmbrosioSlide_notN x y ha hh hτN0
      have hout : W / 2 < |AmbrosioSlide_Y x y W h (γ τ) 0| ∨
          h / 2 < |AmbrosioSlide_Y x y W h (γ τ) 1| := by
        rcases AmbrosioSlide_lev_out ha hh hl with o | o
        · exact Or.inl (lt_of_le_of_ne o (Ne.symm m1))
        · exact Or.inr (lt_of_le_of_ne o (Ne.symm m2))
      obtain ⟨L, hL⟩ := AmbrosioSlide_H_diff x y hW1 hh1 ha hh hτN0
      obtain ⟨g0, g1⟩ := hgood _ hτN L hL
      have l1 := (hL.hasLineDerivAt (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).lineDeriv
      rw [AmbrosioSlide_lineDeriv_out x y W h ha hh hout] at l1
      have l0 := (hL.hasLineDerivAt (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).lineDeriv
      rw [AmbrosioSlide_lineDeriv_out x y W h ha hh hout] at l0
      refine AmbrosioSlide_eq_zero_of _ ?_ ?_
      · rw [g0, ← l1, mul_zero]
      · rw [g1, ← l0, mul_zero]
    have h1 : γ 1 = z := by
      have := (hsol 1 ⟨zero_le_one, le_rfl⟩).2
      change X 1 z = z + ∫ τ in (0 : ℝ)..1, u (γ τ) at this
      have hint : ∫ τ in (0 : ℝ)..1, u (γ τ) = 0 := by
        rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : Plane)) ?_]
        · simp
        · filter_upwards [hzero] with τ hτ hτI
          rw [uIoc_of_le zero_le_one] at hτI
          exact hτ (Ioc_subset_Icc_self hτI)
      rw [hint, add_zero] at this
      exact this
    change project (γ 1) = _
    rw [h1, AmbrosioSlide_map_out x y a cw hW hW1 hh hh1 (AmbrosioSlide_lev_out ha hh hneg.le)]
  · -- inside: the level is constant and the phase turns
    obtain ⟨C₀, hC₀⟩ : ∃ C₀, AmbrosioSlide_levY W h a (AmbrosioSlide_Y x y W h z) = C₀ := ⟨_, rfl⟩
    rw [hC₀] at hpos hmax
    have hlev : ∀ t ∈ Icc (0 : ℝ) 1,
        AmbrosioSlide_levY W h a (AmbrosioSlide_Y x y W h (γ t)) = C₀ := by
      intro t ht
      have e := hmax t ht
      rw [max_eq_right hpos.le] at e
      rcases le_total (AmbrosioSlide_levY W h a (AmbrosioSlide_Y x y W h (γ t))) 0 with hl | hl
      · rw [max_eq_left hl] at e; exfalso; linarith
      · rwa [max_eq_right hl] at e
    have ez := hC₀
    rw [AmbrosioSlide_levY_eq ha hh] at ez
    have b1 : C₀ ≤ (h / 2 - |AmbrosioSlide_Y x y W h z 1|) / h := by rw [← ez]; exact min_le_left _ _
    have b2 : C₀ ≤ (W / 2 - |AmbrosioSlide_Y x y W h z 0|) / a := by
      rw [← ez]; exact min_le_right _ _
    rw [le_div_iff₀ hh] at b1
    rw [le_div_iff₀ ha] at b2
    have p1 := abs_pos.2 nz4
    have p0 := abs_pos.2 nz3
    have hC1 : 2 * C₀ < 1 := by nlinarith
    have hC2 : 2 * C₀ < W / a := by rw [lt_div_iff₀ ha]; nlinarith
    exact AmbrosioSlide_phase_end x y W h a cw hW hW1 ha hh hh1 hγ0 hLsp hpos hC1 hC2
      hlev hlip (fun _ hp => Or.inl hp) hdd hav hgood

end TwoThirds
