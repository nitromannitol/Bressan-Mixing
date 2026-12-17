import TwoThirds.AmbrosioHamiltonian
import Superexponential.Ambrosio.TurnStability
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
Uniform limits of mollified trajectories for the slide. A linear observable whose velocity is
constant almost everywhere in a neighborhood has exactly that velocity along the limit trajectory
while it stays in the neighborhood. At a corner this will be a linear combination of the two
coordinates.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Topology BoundedContinuousFunction

namespace TwoThirds

open Superexponential (Plane)
open Superexponential.Ambrosio (bump mollify IsFlow)
open Superexponential.Ambrosio.Turn (norm_lt_of_normed_ne)

theorem AmbrosioSlide_mollify_norm {u : Plane → Plane} {B : ℝ} (hB : ∀ p, ‖u p‖ ≤ B)
    (δ : ℝ) (p : Plane) : ‖mollify δ u p‖ ≤ B := by
  unfold mollify
  have hn := ContDiffBump.integrable_normed (μ := (volume : Measure Plane)) (bump δ)
  have hi : ∫ z : Plane, (bump δ).normed volume z * B = B := by
    rw [integral_mul_const, ContDiffBump.integral_normed, one_mul]
  rw [← hi]
  apply norm_integral_le_of_norm_le (hn.mul_const B)
  filter_upwards with z
  rw [norm_smul, Real.norm_of_nonneg (ContDiffBump.nonneg_normed _ _)]
  exact mul_le_mul_of_nonneg_left (hB _) (ContDiffBump.nonneg_normed _ _)

theorem AmbrosioSlide_flow_lip {u : Plane → Plane} {K : ℝ≥0} (hB : ∀ p, ‖u p‖ ≤ K)
    {δ : ℝ} {φ : ℝ → Plane → Plane} (hφ : IsFlow (mollify δ u) φ) (p : Plane) :
    LipschitzOnWith K (fun t => φ t p) (Icc 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  have bound (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
      dist (φ b p) (φ a p) ≤ (K : ℝ) * (b - a) := by
    rw [dist_eq_norm]
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => φ t p)
      (f' := fun t => mollify δ u (φ t p)) (a := a) (b := b) ?_ ?_ b ⟨hab, le_rfl⟩
    · intro r hr
      exact (hφ.2 p r (Icc_subset_Icc ha.1 hb.2 hr)).mono (Icc_subset_Icc ha.1 hb.2)
    · intro r _
      exact AmbrosioSlide_mollify_norm hB δ _
  rcases le_total s t with h | h
  · rw [dist_comm (φ s p), Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact bound s t hs ht h
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    exact bound t s ht hs h

theorem AmbrosioSlide_subseq {γ : ℕ → ℝ → Plane} {K : ℝ≥0} {p : Plane}
    (hlip : ∀ n, LipschitzOnWith K (γ n) (Icc 0 1)) (h0 : ∀ n, γ n 0 = p) :
    ∃ (g : ℝ → Plane) (k : ℕ → ℕ), StrictMono k ∧ g 0 = p ∧
      LipschitzOnWith K g (Icc 0 1) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ (k n) t) (g t) < ε := by
  let I : Set ℝ := Icc (0 : ℝ) 1
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let F (n : ℕ) : I →ᵇ Plane :=
    BoundedContinuousFunction.mkOfCompact ⟨fun t => γ n t, (hlip n).continuousOn.restrict⟩
  have hF (n : ℕ) : LipschitzWith K (F n) :=
    LipschitzWith.of_dist_le_mul fun s t => (hlip n).dist_le_mul s s.2 t t.2
  have hcompact : IsCompact (closure (range F)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall p (K : ℝ)) (isCompact_closedBall _ _)
    · rintro _ t ⟨n, rfl⟩
      rw [Metric.mem_closedBall, ← h0 n]
      apply ((hlip n).dist_le_mul t t.2 0 ⟨le_rfl, zero_le_one⟩).trans
      rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_right K.coe_nonneg t.2.2
    · exact (LipschitzWith.uniformEquicontinuous (fun f : range F => (f.1 : I → Plane)) K
        (by rintro ⟨_, n, rfl⟩; exact hF n)).equicontinuous
  obtain ⟨G, -, k, hk, hlim⟩ := hcompact.tendsto_subseq fun n => subset_closure (mem_range_self n)
  let g (t : ℝ) : Plane := if ht : t ∈ I then G ⟨t, ht⟩ else p
  have hg (t : ℝ) (ht : t ∈ I) : g t = G ⟨t, ht⟩ := dif_pos ht
  have hpt (t : ℝ) (ht : t ∈ I) : Tendsto (fun n => γ (k n) t) atTop (𝓝 (g t)) := by
    rw [hg t ht]
    exact (continuous_eval_const (⟨t, ht⟩ : I)).continuousAt.tendsto.comp hlim
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  refine ⟨g, k, hk, tendsto_nhds_unique (hpt 0 h0I) (by simpa only [h0] using tendsto_const_nhds),
    LipschitzOnWith.of_dist_le_mul ?_, ?_⟩
  · intro s hs t ht
    exact le_of_tendsto ((hpt s hs).dist (hpt t ht))
      (Eventually.of_forall fun n => (hlip (k n)).dist_le_mul s hs t ht)
  · intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 hlim) ε hε] with n hn t ht
    rw [hg t ht]
    exact (BoundedContinuousFunction.dist_coe_le_dist (⟨t, ht⟩ : I)).trans_lt hn

/-- On a ball where a linear observable has constant velocity, convolution preserves it on the
smaller ball obtained by allowing for the support of the mollifier. -/
theorem AmbrosioSlide_mollify_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u : Plane → Plane} (hu : Measurable u) {B : ℝ} (hB : ∀ p, ‖u p‖ ≤ B)
    (L : Plane →L[ℝ] E) {p q : Plane} {r δ : ℝ} {v : E} (hδ : 0 < δ)
    (hq : dist q p + δ ≤ r) (hv : ∀ᵐ z : Plane, z ∈ Metric.ball p r → L (u z) = v) :
    L (mollify δ u q) = v := by
  let ρ := (bump δ).normed (volume : Measure Plane)
  have hρ : Integrable ρ := ContDiffBump.integrable_normed _
  have hint : Integrable (fun z => ρ z • u (q - z)) := by
    refine Integrable.mono' (hρ.mul_const B) ?_ ?_
    · exact (ContDiffBump.continuous_normed _).aestronglyMeasurable.smul
        (hu.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    · filter_upwards with z
      rw [norm_smul, Real.norm_of_nonneg (ContDiffBump.nonneg_normed _ _)]
      exact mul_le_mul_of_nonneg_left (hB _) (ContDiffBump.nonneg_normed _ _)
  unfold mollify
  change L (∫ z, ρ z • u (q - z)) = v
  rw [← L.integral_comp_comm hint]
  have hqsub : ∀ᵐ z : Plane, q - z ∈ Metric.ball p r → L (u (q - z)) = v :=
    ((volume : Measure Plane).measurePreserving_sub_left q).quasiMeasurePreserving.ae hv
  calc
    (∫ z, L (ρ z • u (q - z))) = ∫ z, ρ z • v := by
      refine integral_congr_ae ?_
      filter_upwards [hqsub] with z hz
      rw [map_smul]
      by_cases hzρ : ρ z = 0
      · rw [hzρ, zero_smul, zero_smul]
      · have hzn := norm_lt_of_normed_ne hδ hzρ
        have hdist := dist_triangle (q - z) q p
        rw [dist_eq_norm (q - z) q, sub_sub_cancel_left, norm_neg] at hdist
        rw [hz (Metric.mem_ball.2 (by linarith))]
    _ = v := by rw [integral_smul_const, ContDiffBump.integral_normed, one_smul]

/-- A linear observable with locally constant velocity is locally affine on a uniform limit
of mollified trajectories. -/
theorem AmbrosioSlide_limit_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u : Plane → Plane} (hu : Measurable u) {B : ℝ} (hB : ∀ p, ‖u p‖ ≤ B)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    {φ : ℕ → ℝ → Plane → Plane} (hφ : ∀ n, IsFlow (mollify (δ n) u) (φ n))
    {x : Plane} {g : ℝ → Plane} (hg : ContinuousOn g (Icc 0 1))
    (hlim : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (φ n t x) (g t) < ε)
    (L : Plane →L[ℝ] E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {r : ℝ} (hr : 0 < r) {v : E}
    (hv : ∀ᵐ z : Plane, z ∈ Metric.ball (g t) r → L (u z) = v) :
    ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, L (g s) = L (g t) + (s - t) • v := by
  have hnear := (hg t ht).tendsto.eventually (Metric.ball_mem_nhds (g t) (show 0 < r / 3 by positivity))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnear
  obtain ⟨e, he, hnear⟩ := hnear
  refine mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t he))
    self_mem_nhdsWithin) ?_
  rintro s ⟨hs, hsI⟩
  have hpt (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) : Tendsto (fun n => φ n b x) atTop (𝓝 (g b)) := by
    rw [Metric.tendsto_nhds]
    exact fun ε hε => (hlim ε hε).mono fun _ hn => hn b hb
  have hδsmall : ∀ᶠ n in atTop, δ n < r / 3 := by
    exact hδlim.eventually (p := fun d => d < r / 3) (gt_mem_nhds (by positivity))
  have hsmall (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
      (hab : a ≤ b) (hseg : Icc a b ⊆ Metric.ball t e) :
      L (g b) = L (g a) + (b - a) • v := by
    have heq : ∀ᶠ n in atTop, L (φ n b x) = L (φ n a x) + (b - a) • v := by
      filter_upwards [hδsmall, hlim (r / 3) (by positivity)] with n hn hdist
      let f : ℝ → E := fun j => L (φ n j x) - j • v
      have hd : ∀ j ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) j := by
        intro j hj
        have hjI := Icc_subset_Icc ha.1 hb.2 hj
        have hclose := dist_triangle (φ n j x) (g j) (g t)
        have hball : dist (g j) (g t) < r / 3 := hnear (hseg hj) hjI
        have heq := AmbrosioSlide_mollify_linear hu hB L (hδ n)
          (q := φ n j x) (by linarith [hdist j hjI]) hv
        have hL := L.hasFDerivAt.comp_hasDerivWithinAt j (hφ n |>.2 x j hjI)
        have hd := (hL.mono (Icc_subset_Icc ha.1 hb.2)).sub
          (((hasDerivAt_id j).smul_const v).hasDerivWithinAt)
        change HasDerivWithinAt f (L (mollify (δ n) u (φ n j x)) - (1 : ℝ) • v) _ _ at hd
        rwa [heq, one_smul, sub_self] at hd
      have hzero := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := fun _ => 0)
        (C := 0) hd (by simp) b ⟨hab, le_rfl⟩
      have hfb : f b = f a := sub_eq_zero.mp (by simpa using hzero)
      dsimp [f] at hfb
      rw [sub_smul]
      calc
        L (φ n b x) = (L (φ n b x) - b • v) + b • v := (sub_add_cancel _ _).symm
        _ = (L (φ n a x) - a • v) + b • v := by rw [hfb]
        _ = L (φ n a x) + (b • v - a • v) := by abel
    apply tendsto_nhds_unique_of_eventuallyEq
      (L.continuous.continuousAt.tendsto.comp (hpt b hb))
      ((L.continuous.continuousAt.tendsto.comp (hpt a ha)).add tendsto_const_nhds)
    exact heq
  rcases le_total t s with h | h
  · exact hsmall t s ht hsI h (by
      intro j hj
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hj.1)]
      have : |s - t| < e := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      rw [abs_of_nonneg (sub_nonneg.2 h)] at this
      linarith [hj.2])
  · have hst := hsmall s t hsI ht h (by
      intro j hj
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hj.2)]
      have : |s - t| < e := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      rw [abs_of_nonpos (sub_nonpos.2 h)] at this
      linarith [hj.1])
    change L (g s) = L (g t) + (s - t) • v
    rw [hst, add_assoc, ← add_smul, show t - s + (s - t) = 0 by ring, zero_smul, add_zero]

end TwoThirds
