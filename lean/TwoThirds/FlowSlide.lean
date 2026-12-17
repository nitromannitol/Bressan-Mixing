import TwoThirds.FlowSlideLocal
import TwoThirds.Basic

/-!
# Lemma A.1 for the slide: the static part (`.tex` lines 445-449)

The field of `Move.slide x y W h a cw` is `slideField`: in the local coordinates
`(rep (z₁ - x), rep (z₂ - y))` of the rectangle it is `σ a (-∂₂ψ, ∂₁ψ)`, `σ = ±1`, with the
function `ψ` of Appendix A, written region by region in `FlowSlideCore.lean`. It is measurable,
bounded by `2a + 2h`, divergence-free, and `|Dv|(𝕋²) ≤ 8 (a W + h²) ≤ 16 · cost`
(`FlowSlide_static`). The integrals over the unit cell are moved to local coordinates by
`FlowSlide_pairing`, modelled on `Superexponential.integral_pairing`.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus Plane project unitCell lattice pl)
open Superexponential.Smoothing.FlowDivergence (e₀ e₁)

/-- The local field `σ (c₀, c₁)` with the slope `k = a/h`. -/
def FlowSlide_loc (W h a σ : ℝ) (q : ℝ × ℝ) : Plane :=
  WithLp.toLp 2 ![FlowSlide_c0 W h (a / h) (σ * a) q, FlowSlide_c1 W h (a / h) (σ * h) q]

/-- The field of the slide of `rect x y W h` by `a`, clockwise if `cw`. -/
def slideField (x y W h a : ℝ) (cw : Bool) (z : TwoTorus) : Plane :=
  FlowSlide_loc W h a (if cw then 1 else -1)
    (rep (z.1 - (x : UnitAddCircle)), rep (z.2 - (y : UnitAddCircle)))

theorem FlowSlide_measRep : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

theorem FlowSlide_measField (x y W h a : ℝ) (cw : Bool) : Measurable (slideField x y W h a cw) := by
  have m0 : Measurable (FlowSlide_c0 W h (a / h) ((if cw then 1 else -1) * a)) :=
    ((measurable_one.indicator (FlowSlide_measT W h (a / h))).sub
      (measurable_one.indicator (FlowSlide_measB W h (a / h)))).const_mul _
  have m1 : Measurable (FlowSlide_c1 W h (a / h) ((if cw then 1 else -1) * h)) :=
    ((measurable_one.indicator (FlowSlide_measL W h (a / h))).sub
      (measurable_one.indicator (FlowSlide_measR W h (a / h)))).const_mul _
  exact (Superexponential.measurable_toLp_pair m0 m1).comp
    ((FlowSlide_measRep.comp (measurable_fst.sub_const _)).prodMk
      (FlowSlide_measRep.comp (measurable_snd.sub_const _)))

theorem FlowSlide_ind_le (S : Set (ℝ × ℝ)) (q : ℝ × ℝ) : |S.indicator (1 : ℝ × ℝ → ℝ) q| ≤ 1 := by
  classical
  simp only [indicator_apply, Pi.one_apply]
  split_ifs <;> simp

theorem FlowSlide_comp_le (σ a : ℝ) (hσ : |σ| = 1) (ha : 0 ≤ a) (S S' : Set (ℝ × ℝ))
    (q : ℝ × ℝ) : |σ * a * (S.indicator 1 q - S'.indicator 1 q)| ≤ 2 * a := by
  have i1 := FlowSlide_ind_le S q
  have i2 := FlowSlide_ind_le S' q
  have : |S.indicator (1 : ℝ × ℝ → ℝ) q - S'.indicator 1 q| ≤ 2 := by
    rw [abs_le] at i1 i2 ⊢; constructor <;> linarith
  rw [abs_mul, abs_mul, hσ, abs_of_nonneg ha, one_mul]
  linarith [mul_le_mul_of_nonneg_left this ha]

theorem FlowSlide_c0_le {W h k σ a : ℝ} (hσ : |σ| = 1) (ha : 0 ≤ a) (q : ℝ × ℝ) :
    |FlowSlide_c0 W h k (σ * a) q| ≤ 2 * a := FlowSlide_comp_le σ a hσ ha _ _ q

theorem FlowSlide_c1_le {W h k σ : ℝ} (hσ : |σ| = 1) (hh : 0 ≤ h) (q : ℝ × ℝ) :
    |FlowSlide_c1 W h k (σ * h) q| ≤ 2 * h := FlowSlide_comp_le σ h hσ hh _ _ q

theorem FlowSlide_norm_pair (u v : ℝ) : ‖(WithLp.toLp 2 ![u, v] : Plane)‖ ≤ |u| + |v| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  show √(‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ |u| + |v|
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ |u| + |v|)]
  exact Real.sqrt_le_sqrt (by nlinarith [abs_nonneg u, abs_nonneg v])

theorem FlowSlide_c0_zero {W h k : ℝ} (hk : 0 < k) (σa : ℝ) {q : ℝ × ℝ}
    (hq : q ∉ Ioo 0 W ×ˢ Ioo 0 h) : FlowSlide_c0 W h k σa q = 0 := by
  rw [FlowSlide_c0, indicator_of_notMem (fun h' => hq (FlowSlide_subT hk h')),
    indicator_of_notMem (fun h' => hq (FlowSlide_subB hk h')), sub_self, mul_zero]

theorem FlowSlide_c1_zero {W h k : ℝ} (hk : 0 < k) (σh : ℝ) {q : ℝ × ℝ}
    (hq : q ∉ Ioo 0 W ×ˢ Ioo 0 h) : FlowSlide_c1 W h k σh q = 0 := by
  rw [FlowSlide_c1, indicator_of_notMem (fun h' => hq (FlowSlide_subL hk h')),
    indicator_of_notMem (fun h' => hq (FlowSlide_subR hk h')), sub_self, mul_zero]

theorem FlowSlide_rep (b t : ℝ) (ht : t ∈ Ico (-(1 / 2 : ℝ)) (1 / 2)) :
    rep (((b + 1 / 2 + t : ℝ) : UnitAddCircle) - (b : UnitAddCircle)) = t + 1 / 2 := by
  rw [← AddCircle.coe_sub, show b + 1 / 2 + t - b = t + 1 / 2 by ring,
    rep_coe_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩]

section
variable {x y W h a : ℝ} {cw : Bool} (hW : 0 < W) (hW1 : W ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
  (ha : 0 < a)
include hW hW1 hh hh1 ha

/-- The pairing of the field with two continuous periodic functions, in local coordinates. -/
theorem FlowSlide_pairing {Θ0 Θ1 : Plane → ℝ} (c0 : Continuous Θ0) (c1 : Continuous Θ1)
    (p0 : ∀ p k, Θ0 (p + lattice k) = Θ0 p) (p1 : ∀ p k, Θ1 (p + lattice k) = Θ1 p) :
    ∫ p in unitCell, ((slideField x y W h a cw (project p)) 0 * Θ0 p +
        (slideField x y W h a cw (project p)) 1 * Θ1 p) =
      ∫ q, (FlowSlide_c0 W h (a / h) ((if cw then 1 else -1) * a) q * Θ0 (pl (x, y) + pl q) +
        FlowSlide_c1 W h (a / h) ((if cw then 1 else -1) * h) q * Θ1 (pl (x, y) + pl q)) := by
  have hσ := Superexponential.abs_sigma cw
  have hk : 0 < a / h := div_pos ha hh
  set F : Plane → ℝ := fun p => (slideField x y W h a cw (project p)) 0 * Θ0 p +
    (slideField x y W h a cw (project p)) 1 * Θ1 p with hF
  set G : ℝ × ℝ → ℝ := fun q =>
    FlowSlide_c0 W h (a / h) ((if cw then 1 else -1) * a) q * Θ0 (pl (x, y) + pl q) +
      FlowSlide_c1 W h (a / h) ((if cw then 1 else -1) * h) q * Θ1 (pl (x, y) + pl q) with hG
  have hmT : Measurable fun p => slideField x y W h a cw (project p) :=
    (FlowSlide_measField x y W h a cw).comp Superexponential.measurable_project
  have hFm : Measurable F :=
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp hmT).mul c0.measurable).add
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.comp hmT).mul c1.measurable)
  obtain ⟨B0, hB0⟩ := Superexponential.periodic_bound c0 p0
  obtain ⟨B1, hB1⟩ := Superexponential.periodic_bound c1 p1
  have hFb : ∀ p, |F p| ≤ (2 * a + 2 * h) * B0 + (2 * a + 2 * h) * B1 := by
    intro p
    have u0 : |(slideField x y W h a cw (project p)) 0| ≤ 2 * a + 2 * h :=
      (FlowSlide_c0_le hσ ha.le _).trans (by linarith)
    have u1 : |(slideField x y W h a cw (project p)) 1| ≤ 2 * a + 2 * h :=
      (FlowSlide_c1_le hσ hh.le _).trans (by linarith)
    calc |F p| ≤ |(slideField x y W h a cw (project p)) 0 * Θ0 p| +
          |(slideField x y W h a cw (project p)) 1 * Θ1 p| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul u0 (hB0 p) (abs_nonneg _) (by linarith))
          (mul_le_mul u1 (hB1 p) (abs_nonneg _) (by linarith))
  have hFp : ∀ p k, F (p + lattice k) = F p := by
    intro p k
    simp only [hF, Superexponential.project_add_lattice, p0, p1]
  have hper1 : ∀ s t : ℝ, F (pl (s + 1, t)) = F (pl (s, t)) := fun s t => by
    have : pl (s + 1, t) = pl (s, t) + lattice ![1, 0] := by
      ext i; fin_cases i <;> simp [pl, lattice]
    rw [this, hFp]
  have hper2 : ∀ s t : ℝ, F (pl (s, t + 1)) = F (pl (s, t)) := fun s t => by
    have : pl (s, t + 1) = pl (s, t) + lattice ![0, 1] := by
      ext i; fin_cases i <;> simp [pl, lattice]
    rw [this, hFp]
  rw [Superexponential.integral_unitCell_pl, Superexponential.TurnSlices.cell_translate
    (f := fun q => F (pl q)) (hFm.comp Superexponential.continuous_pl.measurable)
    (fun q => hFb (pl q)) hper1 hper2 (x + 1 / 2, y + 1 / 2)]
  have hJ : ∀ q ∈ Ico (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ico (-(1 / 2 : ℝ)) (1 / 2),
      F (pl ((x + 1 / 2, y + 1 / 2) + q)) = G (q + (1 / 2, 1 / 2)) := by
    intro q hq
    have e1 : project (pl ((x + 1 / 2, y + 1 / 2) + q)) =
        (((x + 1 / 2 + q.1 : ℝ) : UnitAddCircle), ((y + 1 / 2 + q.2 : ℝ) : UnitAddCircle)) := rfl
    have e2 : pl ((x + 1 / 2, y + 1 / 2) + q) = pl (x, y) + pl (q + (1 / 2, 1 / 2)) := by
      rw [← Superexponential.pl_add]
      congr 1
      ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
    simp only [hF, slideField, e1]
    rw [FlowSlide_rep x q.1 hq.1, FlowSlide_rep y q.2 hq.2, e2]
    rfl
  rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) hJ,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq => ?_),
    integral_add_right_eq_self G (1 / 2, 1 / 2)]
  have hq' : q + (1 / 2, 1 / 2) ∉ Ioo 0 W ×ˢ Ioo 0 h := by
    rintro ⟨⟨a1, a2⟩, b1, b2⟩
    simp only [Prod.fst_add, Prod.snd_add] at a1 a2 b1 b2
    exact hq ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  simp only [hG, FlowSlide_c0_zero hk _ hq', FlowSlide_c1_zero hk _ hq', zero_mul, add_zero]

/-- The field of the slide is divergence-free. -/
theorem FlowSlide_divFree : Superexponential.DivergenceFree (slideField x y W h a cw) := by
  intro φ hφ
  have hφ1 : ContDiff ℝ 1 φ := Superexponential.contDiff_one_of_infty hφ.1
  have c0 : Continuous fun p => fderiv ℝ φ p e₀ :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have c1 : Continuous fun p => fderiv ℝ φ p e₁ :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have p0 : ∀ p k, fderiv ℝ φ (p + lattice k) e₀ = fderiv ℝ φ p e₀ := fun p k => by
    rw [Superexponential.fderiv_periodic_of_periodic hφ.2 p k]
  have p1 : ∀ p k, fderiv ℝ φ (p + lattice k) e₁ = fderiv ℝ φ p e₁ := fun p k => by
    rw [Superexponential.fderiv_periodic_of_periodic hφ.2 p k]
  have e : ∀ p, fderiv ℝ φ p (slideField x y W h a cw (project p)) =
      (slideField x y W h a cw (project p)) 0 * fderiv ℝ φ p e₀ +
        (slideField x y W h a cw (project p)) 1 * fderiv ℝ φ p e₁ := fun p =>
    Superexponential.fderiv_apply_eq _ _
  simp_rw [e]
  rw [FlowSlide_pairing hW hW1 hh hh1 ha c0 c1 p0 p1]
  exact FlowSlide_div_core (Superexponential.c1fun_of_contDiff hφ1 (pl (x, y))) hW hh
    (div_pos ha hh) _ a (div_mul_cancel₀ a hh.ne')

/-- The total variation of the field of the slide is at most `8 (a W + h²)`. -/
theorem FlowSlide_tv (hah : a ≤ h) : Superexponential.totalVariation (slideField x y W h a cw) ≤
    ENNReal.ofReal (8 * (a * W + h ^ 2)) := by
  refine iSup_le fun ψ => iSup_le fun hψ => iSup_le fun hb => ENNReal.ofReal_le_ofReal ?_
  have hψ1 : ∀ i, ContDiff ℝ 1 (ψ i) := fun i => Superexponential.contDiff_one_of_infty (hψ i).1
  have hψd : ∀ i, Differentiable ℝ (ψ i) := fun i => (hψ1 i).differentiable one_ne_zero
  have c0 := Superexponential.continuous_divergence (hψ1 0)
  have c1 := Superexponential.continuous_divergence (hψ1 1)
  have per : ∀ i p k, Superexponential.divergence (ψ i) (p + lattice k) =
      Superexponential.divergence (ψ i) p := fun i p k => by
    rw [Superexponential.divergence, Superexponential.divergence,
      Superexponential.fderiv_periodic_of_periodic (hψ i).2 p k]
  simp only [Fin.sum_univ_two]
  rw [FlowSlide_pairing hW hW1 hh hh1 ha c0 c1 (per 0) (per 1)]
  have ediv : ∀ i p, Superexponential.divergence (ψ i) p = fderiv ℝ (fun q => ψ i q 0) p e₀ +
      fderiv ℝ (fun q => ψ i q 1) p e₁ := fun i p => by
    rw [Superexponential.divergence_eq_columns, Superexponential.fderiv_proj (hψd i),
      Superexponential.fderiv_proj (hψd i)]
  simp_rw [ediv]
  have hb' : ∀ q, (ψ 0 (pl (x, y) + pl q)) 0 ^ 2 + (ψ 0 (pl (x, y) + pl q)) 1 ^ 2 +
      (ψ 1 (pl (x, y) + pl q)) 0 ^ 2 + (ψ 1 (pl (x, y) + pl q)) 1 ^ 2 ≤ 1 := fun q => by
    have := hb (pl (x, y) + pl q)
    simp only [Fin.sum_univ_two, Superexponential.norm_sq_plane] at this
    linarith
  have key := FlowSlide_tv_core
    (Superexponential.c1fun_of_contDiff (g := fun q => ψ 0 q 0)
      (by exact (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.comp (hψ1 0)) (pl (x, y)))
    (Superexponential.c1fun_of_contDiff (g := fun q => ψ 0 q 1)
      (by exact (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.comp (hψ1 0)) (pl (x, y)))
    (Superexponential.c1fun_of_contDiff (g := fun q => ψ 1 q 0)
      (by exact (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.comp (hψ1 1)) (pl (x, y)))
    (Superexponential.c1fun_of_contDiff (g := fun q => ψ 1 q 1)
      (by exact (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.comp (hψ1 1)) (pl (x, y)))
    hb' hW hh (div_pos ha hh) (σ := if cw then 1 else -1) (Superexponential.abs_sigma cw)
    (div_mul_cancel₀ a hh.ne') hah
  exact (le_abs_self _).trans key

end

/-- Lemma A.1 for the slide, the static part: the field of a valid slide is measurable, bounded,
divergence-free, and `|Dv|(𝕋²) ≤ 16 · cost`. -/
theorem FlowSlide_static (x y W h a : ℝ) (cw : Bool) (hv : (Move.slide x y W h a cw).Valid) :
    Measurable (slideField x y W h a cw) ∧ (∃ B, ∀ z, ‖slideField x y W h a cw z‖ ≤ B) ∧
      Superexponential.DivergenceFree (slideField x y W h a cw) ∧
      Superexponential.totalVariation (slideField x y W h a cw) ≤
        ENNReal.ofReal (16 * (Move.slide x y W h a cw).cost) := by
  obtain ⟨hW, hW1, ha, hah, hh1⟩ := hv
  have hh : 0 < h := ha.trans_le hah
  have hσ := Superexponential.abs_sigma cw
  refine ⟨FlowSlide_measField x y W h a cw, ⟨2 * a + 2 * h, fun z => ?_⟩,
    FlowSlide_divFree hW hW1 hh hh1 ha,
    (FlowSlide_tv hW hW1 hh hh1 ha hah).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact (FlowSlide_norm_pair _ _).trans
      (add_le_add (FlowSlide_c0_le hσ ha.le _) (FlowSlide_c1_le hσ hh.le _))
  · simp only [Move.cost]
    nlinarith [mul_pos ha hW, sq_nonneg h]

end TwoThirds
