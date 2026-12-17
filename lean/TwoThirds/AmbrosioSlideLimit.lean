import TwoThirds.AmbrosioSlideCrossing
import TwoThirds.AmbrosioSlideCompact
import Mathlib.Topology.Compactness.Lindelof

/-!
A limit trajectory on a regular level follows the slide field. A linear observable advancing at
unit speed makes each visit to a fixed exceptional point isolated. The exceptional points on the
level are countable, so almost every time on the trajectory lies in a regular open piece.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace TwoThirds

open Superexponential (Plane project)
open Superexponential.Ambrosio (mollify IsFlow)
open Superexponential.Ambrosio.Turn

section
variable {x y W h a : ℝ} {cw : Bool}

theorem AmbrosioSlide_limit_end (hv : (Move.slide x y W h a cw).Valid)
    {u : Plane → Plane} (hu : Measurable u) {K : ℝ≥0} (hK : 0 < K)
    (hb : ∀ p, ‖u p‖ ≤ K) (hae : AmbrosioSlide_matches x y W h a cw u)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    {φ : ℕ → ℝ → Plane → Plane} (hφ : ∀ n, IsFlow (mollify (δ n) u) (φ n))
    {z : Plane} {g : ℝ → Plane} (hg : LipschitzOnWith K g (Icc 0 1)) (hg0 : g 0 = z)
    (hlim : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (φ n t z) (g t) < ε)
    {C : ℝ} (hz : AmbrosioSlide_levY W h a (AmbrosioSlide_Y x y W h z) = C)
    (hC0 : 0 < C) (hC1 : 2 * C < 1) (hC2 : 2 * C < W / a) :
    project (g 1) = (Move.slide x y W h a cw).map (project z) := by
  obtain ⟨hW, hW1, ha, hah, hh1⟩ := hv
  have hh := ha.trans_le hah
  let H := AmbrosioSlide_Hs x y W h a cw
  let V := AmbrosioSlide_velocity x y W h a cw
  let N := AmbrosioSlide_N x y W h a
  have huV : u =ᵐ[volume] V := AmbrosioSlide_ae_velocity hW1 hh1 ha hh hae
  have hH : LipschitzWith (a + h).toNNReal H := AmbrosioSlide_Hs_lipschitz ha hh
  have hact (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : H (g t) = H z := by
    have hpt : Tendsto (fun n => φ n t z) atTop (𝓝 (g t)) :=
      Metric.tendsto_nhds.2 fun ε hε => (hlim ε hε).mono fun _ hn => hn t ht
    have hleft : Tendsto (fun n => |H (φ n t z) - H z|) atTop (𝓝 |H (g t) - H z|) :=
      ((hH.continuous.continuousAt.tendsto.comp hpt).sub tendsto_const_nhds).abs
    have hright : Tendsto (fun n => 2 * ((a + h).toNNReal : ℝ) * δ n) atTop (𝓝 0) := by
      simpa using hδlim.const_mul (2 * ((a + h).toNNReal : ℝ))
    have hle := le_of_tendsto_of_tendsto hleft hright (.of_forall fun n =>
      AmbrosioHam_conserved (hδ n) hH hu hb hae (hφ n) z t ht)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 hle)
  have hlev (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      AmbrosioSlide_levY W h a (AmbrosioSlide_Y x y W h (g t)) = C := by
    have e := hact t ht
    change AmbrosioSlide_sg cw * AmbrosioSlide_H x y W h a (g t) =
      AmbrosioSlide_sg cw * AmbrosioSlide_H x y W h a z at e
    have e' := mul_left_cancel₀ (AmbrosioSlide_sign_ne (cw := cw)) e
    rw [AmbrosioSlide_H_lev x y ha hh, AmbrosioSlide_H_lev x y ha hh, hz, max_eq_right hC0.le] at e'
    have hm := mul_left_cancel₀ hh.ne' (mul_left_cancel₀ ha.ne' e')
    by_cases hn : AmbrosioSlide_levY W h a (AmbrosioSlide_Y x y W h (g t)) ≤ 0
    · rw [max_eq_left hn] at hm
      linarith
    · rwa [max_eq_right (le_of_not_ge hn)] at hm
  have hlocal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) {E : Type} [NormedAddCommGroup E]
      [NormedSpace ℝ E] [CompleteSpace E] (L : Plane →L[ℝ] E) {v : E}
      (hL : ∀ᶠ q in 𝓝 (g t), L (V q) = v) :
      ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, L (g s) = L (g t) + (s - t) • v := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hL
    refine AmbrosioSlide_limit_linear hu hb hδ hδlim hφ hg.continuousOn hlim L ht hr ?_
    filter_upwards [huV] with q hq hmem
    rw [hq]
    exact hball hmem
  have hfiber (q : Plane) :
      {t | t ∈ Ioo (0 : ℝ) 1 ∧ g t = q}.Countable := by
    apply IsLindelof.countable_of_isDiscrete (IsLindelof.of_coe)
    apply IsDiscrete.of_nhdsWithin
    rintro t ⟨ht, hqt⟩
    rw [Filter.le_pure_iff]
    have htI := Ioo_subset_Icc_self ht
    obtain ⟨L, hL⟩ := AmbrosioSlide_crossing (cw := cw) hW1 hh1 ha hh (hlev t htI) hC0 hC1 hC2
    filter_upwards [(hlocal t htI L hL).filter_mono
      (nhdsWithin_mono _ (fun _ hs => Ioo_subset_Icc_self hs.1)), self_mem_nhdsWithin]
      with s hls hs
    have he : L (g t) = L (g t) + (s - t) • (1 : ℝ) := by
      simpa only [hqt, hs.2] using hls
    rw [smul_eq_mul, mul_one] at he
    exact show s = t by linarith
  have hN : volume {t | t ∈ Icc (0 : ℝ) 1 ∧ g t ∈ N} = 0 := by
    have hcount := AmbrosioSlide_countable_level (x := x) (y := y) ha hh hC0 hC1 hC2
    have hb := hcount.biUnion fun q _ => hfiber q
    refine measure_mono_null ?_ ((hb.union ((finite_singleton (1 : ℝ)).insert 0).countable).measure_zero _)
    rintro t ⟨ht, hpN⟩
    by_cases hi : t ∈ Ioo (0 : ℝ) 1
    · exact Or.inl (mem_iUnion.2 ⟨g t, mem_iUnion.2 ⟨⟨hpN, hlev t ht⟩, hi, rfl⟩⟩)
    · right
      simp only [mem_insert_iff, mem_singleton_iff]
      by_contra! hne
      exact hi ⟨lt_of_le_of_ne ht.1 hne.1.symm, lt_of_le_of_ne ht.2 hne.2⟩
  have hdd : ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt g (V (g t)) t := by
    filter_upwards [Superexponential.Ambrosio.ae_not_mem_of_measure_zero hN] with t htN ht
    have htI := Ioo_subset_Icc_self ht
    have hc := AmbrosioSlide_velocity_locally_constant (cw := cw) hW1 hh1 ha hh (htN htI)
    have he := hlocal t htI (ContinuousLinearMap.id ℝ Plane) hc
    rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds ht.1 ht.2)] at he
    have hd := (((hasDerivAt_id t).sub_const t).smul_const (V (g t))).const_add (g t)
    exact (by simpa only [id_eq, one_smul] using hd : HasDerivAt
      (fun s => g t + (s - t) • V (g t)) (V (g t)) t).congr_of_eventuallyEq he
  have hlip (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖g s - g t‖ ≤ (K : ℝ) * |s - t| := by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hg.dist_le_mul s hs t ht
  exact AmbrosioSlide_phase_end x y W h a cw hW hW1 ha hh hh1 hg0 (by exact_mod_cast hK)
    hC0 hC1 hC2 hlev hlip (Subset.refl N) hdd hN
    (fun p hp L hL => AmbrosioSlide_velocity_diff hW1 hh1 ha hh hp hL)

end
end TwoThirds
