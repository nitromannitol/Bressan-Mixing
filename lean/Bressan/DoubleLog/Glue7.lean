import Bressan.DoubleLog.Glue6
import Bressan.DoubleLog.LocalStream
import Bressan.DoubleLog.Bump
import Bressan.DoubleLog.Steps

/-! # Proposition 8 gives the data of the gluing

The stream function of `verr` on the disk `B_{5ρ}(y)` with mean zero on `B_{3ρ}(y)`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace Bressan.DoubleLog

/-- A divergence-free field `u` smooth on a disk `B_{5ρ}(y)` is `∇^⊥ q` there, with `q` of mean
zero on `B_{3ρ}(y)`. -/
theorem glue_exists_stream_meanZero {y : Plane} {ρ : ℝ} (hρ0 : 0 < ρ) {u : Plane → Plane}
    (hu : ContDiffOn ℝ ∞ u (Metric.ball y (5 * ρ)))
    (hdiv : ∀ x ∈ Metric.ball y (5 * ρ), divergence u x = 0) :
    ∃ q : Plane → ℝ, ContDiffOn ℝ ∞ q (Metric.ball y (5 * ρ)) ∧
      (∀ x ∈ Metric.ball y (5 * ρ), u x = perpv (fderiv ℝ q x)) ∧
      ∫ x in Metric.ball y (3 * ρ), q x = 0 := by
  obtain ⟨q0, hq0, hq0u⟩ := exists_localStream hu hdiv
  set B := Metric.ball y (3 * ρ) with hB
  have hcl : Metric.closedBall y (3 * ρ) ⊆ Metric.ball y (5 * ρ) :=
    Metric.closedBall_subset_ball (by linarith)
  have hq0int : IntegrableOn q0 B :=
    ((hq0.continuousOn.mono hcl).integrableOn_compact (isCompact_closedBall y _)).mono_set
      Metric.ball_subset_closedBall
  have hvol : 0 < volume.real B := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (by linarith)).ne' measure_ball_lt_top.ne
  set c := (∫ x in B, q0 x) / volume.real B with hc
  refine ⟨fun x => q0 x - c, hq0.sub contDiffOn_const, ?_, ?_⟩
  · intro x hx
    have : fderiv ℝ (fun x => q0 x - c) x = fderiv ℝ q0 x := fderiv_sub_const c
    rw [this]
    ext i
    fin_cases i
    · simp [perpv_apply_zero, (hq0u x hx).1]
    · simp [perpv_apply_one, (hq0u x hx).2]
  · rw [integral_sub hq0int (integrableOn_const (C := c) measure_ball_lt_top.ne), setIntegral_const, smul_eq_mul, hc]
    field_simp
    ring

/-- Step 2 of Section 6 at one time, from Proposition 8: the glued field `w`. -/
theorem frozenFieldStep_of (hd : LocalDecomposition) : FrozenFieldStep := by
  intro v N ρ ξ U m ν α₀ α₁ hN1000 hρ hv hper hdiv hU hm hν hα₀ hα₁
  have hN : 0 < N := by omega
  have hNr : (1000 : ℝ) ≤ N := by exact_mod_cast hN1000
  have hρ0 : 0 < ρ := by nlinarith
  have hρ8 : ρ ≤ 1 / 8 := by nlinarith
  obtain ⟨β, b1, b2, b3, b4, b5, b6⟩ := exists_bump
  have hb : BumpSpec β := ⟨b1, b2, b3, b4, b5, b6⟩
  have hBpos : ∀ ℓ : Fin N × Fin N, gridPt ξ ρ ℓ ∈ Metric.ball (gridPt ξ ρ ℓ) (80 * ρ) :=
    fun ℓ => Metric.mem_ball_self (by linarith)
  have hν0 : ∀ ℓ, 0 ≤ ν ℓ := fun ℓ =>
    (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ => gradientSize_nonneg _).trans
      (hν ℓ)
  have hα₀0 : ∀ ℓ, 0 ≤ α₀ ℓ := fun ℓ => (gradientSize_nonneg _).trans (hα₀ ℓ _ (hBpos ℓ))
  have hα₁0 : ∀ ℓ, 0 ≤ α₁ ℓ := fun ℓ => (norm_nonneg (fderiv ℝ (fderiv ℝ v) (gridPt ξ ρ ℓ))).trans (hα₁ ℓ _ (hBpos ℓ))
  have e8 : 40 * ρ / 8 = 5 * ρ := by ring
  have H : ∀ ℓ : Fin N × Fin N, ∃ (e n : Plane) (g : ℝ → ℝ) (vbd verr : Plane → Plane),
      ‖e‖ = 1 ∧ ‖n‖ = 1 ∧ inner ℝ e n = 0 ∧
      ContDiffOn ℝ ∞ g (Ioo (-(5 * ρ)) (5 * ρ)) ∧
      ContDiffOn ℝ ∞ vbd (Metric.ball (gridPt ξ ρ ℓ) (5 * ρ)) ∧
      ContDiffOn ℝ ∞ verr (Metric.ball (gridPt ξ ρ ℓ) (5 * ρ)) ∧
      (∀ x ∈ Metric.ball (gridPt ξ ρ ℓ) (5 * ρ),
        v x = g (inner ℝ (x - gridPt ξ ρ ℓ) n) • e + vbd x + verr x) ∧
      ∫⁻ x in Metric.ball (gridPt ξ ρ ℓ) (5 * ρ),
          ENNReal.ofReal |deriv g (inner ℝ (x - gridPt ξ ρ ℓ) n)| ≤ ENNReal.ofReal (126 * m ℓ) ∧
      (∀ x ∈ Metric.ball (gridPt ξ ρ ℓ) (5 * ρ),
        gradientSize (fderiv ℝ vbd x) ≤ 2600 * m ℓ / (40 * ρ) ^ 2) ∧
      (∀ x ∈ Metric.ball (gridPt ξ ρ ℓ) (5 * ρ), divergence verr x = 0) ∧
      ∫⁻ x in Metric.ball (gridPt ξ ρ ℓ) (5 * ρ), ‖verr x‖ₑ ≤
        ENNReal.ofReal (1000 * (40 * ρ) * (ν ℓ + 40 * ρ * Real.sqrt (ν ℓ * α₀ ℓ))) ∧
      ∀ x ∈ Metric.ball (gridPt ξ ρ ℓ) (5 * ρ),
        ‖verr x‖ ≤ 1000 * (40 * ρ) * (α₀ ℓ / (40 * ρ) + α₁ ℓ) ^ (2 / 3 : ℝ) * ν ℓ ^ (1 / 3 : ℝ) := by
    intro ℓ
    have h80 : (80 : ℝ) * ρ = 2 * (40 * ρ) := by ring
    have := hd (40 * ρ) (gridPt ξ ρ ℓ) v (U ℓ) (m ℓ) (ν ℓ) (α₀ ℓ) (α₁ ℓ) (by positivity) hv hdiv
      (hU ℓ).1 (hU ℓ).2 (by rw [← h80]; exact hm ℓ) (by rw [← h80]; exact hν ℓ)
      (fun x hx => hα₀ ℓ x (by rwa [h80])) (fun x hx => hα₁ ℓ x (by rwa [h80]))
    rw [e8] at this
    obtain ⟨e, n, g, vbd, verr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := this
    exact ⟨e, n, g, vbd, verr, h1, h2, h3, h4, h5, h6, h7, h8, h10, h11, h12, h13⟩
  choose e n g vbd verr he hn hen hg hvbd hverr hdec hsh hBd hdivverr hl1 hLinf using H
  have Hq := fun ℓ : Fin N × Fin N => glue_exists_stream_meanZero hρ0 (hverr ℓ) (hdivverr ℓ)
  choose q hq hqv hmean using Hq
  set Bd : Fin N × Fin N → ℝ := fun ℓ => 2600 * m ℓ / (40 * ρ) ^ 2 with hBddef
  set L : Fin N × Fin N → ℝ := fun ℓ =>
    40000 * ρ * ((α₀ ℓ / ρ + α₁ ℓ) ^ (2 / 3 : ℝ) * ν ℓ ^ (1 / 3 : ℝ)) with hLdef
  have hL : ∀ ℓ, ∀ x ∈ Metric.ball (gridPt ξ ρ ℓ) (5 * ρ), ‖verr ℓ x‖ ≤ L ℓ := by
    intro ℓ x hx
    refine (hLinf ℓ x hx).trans ?_
    have h1 : (α₀ ℓ / (40 * ρ) + α₁ ℓ) ^ (2 / 3 : ℝ) ≤ (α₀ ℓ / ρ + α₁ ℓ) ^ (2 / 3 : ℝ) := by
      refine Real.rpow_le_rpow (by have := hα₀0 ℓ; have := hα₁0 ℓ; positivity) ?_ (by norm_num)
      have : α₀ ℓ / (40 * ρ) ≤ α₀ ℓ / ρ :=
        div_le_div_of_nonneg_left (hα₀0 ℓ) hρ0 (by linarith)
      linarith
    have h2 : 0 ≤ ν ℓ ^ (1 / 3 : ℝ) := Real.rpow_nonneg (hν0 ℓ) _
    calc 1000 * (40 * ρ) * (α₀ ℓ / (40 * ρ) + α₁ ℓ) ^ (2 / 3 : ℝ) * ν ℓ ^ (1 / 3 : ℝ)
        = 40000 * ρ * ((α₀ ℓ / (40 * ρ) + α₁ ℓ) ^ (2 / 3 : ℝ) * ν ℓ ^ (1 / 3 : ℝ)) := by ring
      _ ≤ L ℓ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h2) (by positivity)
  obtain ⟨D, hDg, hDn, hDBd, hDL, hDverr⟩ : ∃ D : GlueData N ρ ξ v,
      D.g = g ∧ D.n = n ∧ D.Bd = Bd ∧ D.L = L ∧ D.verr = verr :=
    ⟨{ e := e, n := n, g := g, vbd := vbd, verr := verr, q := q, Bd := Bd, L := L
       loc := fun ℓ => ⟨he ℓ, hn ℓ, hen ℓ, hg ℓ, hvbd ℓ, hverr ℓ, hdec ℓ, hBd ℓ, hL ℓ, hq ℓ,
        hqv ℓ, hmean ℓ⟩ }, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨D.wf β, D.Sh β, D.contDiff_wf hb hρ0 hN hρ hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun p k => D.wf_add_lattice hper k p
  · exact D.divergence_wf hb hρ0 hN hρ hv hdiv
  · have hK0 : ∀ ℓ, 0 ≤ 1000 * (40 * ρ) * (ν ℓ + 40 * ρ * Real.sqrt (ν ℓ * α₀ ℓ)) := fun ℓ => by
      have := hν0 ℓ
      positivity
    refine (D.lintegral_sub_wf_le hb hρ0 hN hρ _ hK0 (fun ℓ => by rw [hDverr]; exact hl1 ℓ)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have h1 := hν0 ℓ
    have h2 := Real.sqrt_nonneg (ν ℓ * α₀ ℓ)
    nlinarith [mul_nonneg hρ0.le h1, mul_nonneg (sq_nonneg ρ) h2]
  · intro C z p _ hr hrρ hdist
    exact D.Sh_pointwise hb hρ0 hN hρ hper C hr hrρ hdist
  · intro Dd hDd
    have hm1 : Measurable (fun r : (ℝ × Plane) × Plane =>
        (fun (a : ℝ × Plane) (x : Plane) => Dd a.1 x a.2) r.1 r.2) :=
      hDd.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    have hm2 : Measurable (fun r : (ℝ × Plane) × Plane =>
        D.Sh β ((fun (a : ℝ × Plane) (x : Plane) => Dd a.1 x a.2) r.1) r.2) :=
      D.measurable_Sh (β := β) hb (α := ℝ × Plane) (Dd := fun a x => Dd a.1 x a.2) hm1
    have hm3 : Measurable (fun q : ℝ × Plane × Plane => ((q.1, q.2.2), q.2.1)) :=
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
        (measurable_fst.comp measurable_snd)
    have hm4 : Measurable ((fun r : (ℝ × Plane) × Plane =>
        D.Sh β ((fun (a : ℝ × Plane) (x : Plane) => Dd a.1 x a.2) r.1) r.2) ∘
        (fun q : ℝ × Plane × Plane => ((q.1, q.2.2), q.2.1))) := hm2.comp hm3
    have e : ((fun r : (ℝ × Plane) × Plane =>
        D.Sh β ((fun (a : ℝ × Plane) (x : Plane) => Dd a.1 x a.2) r.1) r.2) ∘
        (fun q : ℝ × Plane × Plane => ((q.1, q.2.2), q.2.1))) =
        (fun q : ℝ × Plane × Plane => D.Sh β (fun x => Dd q.1 x q.2.2) q.2.1) := by
      funext q; rfl
    rw [e] at hm4
    exact hm4
  · intro d hd z k
    exact D.Sh_add_lattice hd k z
  · intro Φ
    exact D.average_bound hb hN hρ0 hρ hρ8 m ν α₀ α₁ (fun ℓ => by rw [hDg, hDn]; exact hsh ℓ)
      (fun ℓ => by rw [hDBd]) (fun ℓ => by rw [hDL]) Φ

end Bressan.DoubleLog
