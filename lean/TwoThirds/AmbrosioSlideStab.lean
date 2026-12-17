import TwoThirds.AmbrosioSlideLimit
import TwoThirds.MovesMeasure
import Superexponential.Ambrosio.Main

/-!
The mollified time-one maps converge pointwise away from the null set of the slide. Outside the
rectangle the trajectories are stationary for small mollifier scales. On each regular interior
level, Arzelà–Ascoli and approximate conservation identify all possible limits at time one.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace TwoThirds

open Superexponential (Plane TwoTorus project unitCell)
open Superexponential.Ambrosio (mollify IsFlow MollifiedFlowsConverge)

section
variable {x y W h a : ℝ} {cw : Bool}

theorem AmbrosioSlide_pointwise (hv : (Move.slide x y W h a cw).Valid)
    {v : TwoTorus → Plane} (hm : Measurable v) {B : ℝ} (hb : ∀ q, ‖v q‖ ≤ B)
    (hae : AmbrosioSlide_matches x y W h a cw (v ∘ project))
    {z : Plane} (hzN : z ∉ AmbrosioSlide_N x y W h a) {η : ℝ} (hη : 0 < η) :
    ∃ d > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) d, ∀ φ : ℝ → Plane → Plane,
      IsFlow (mollify δ (v ∘ project)) φ →
      dist (project (φ 1 z)) ((Move.slide x y W h a cw).map (project z)) < η := by
  have ⟨hW, hW1, ha, hah, hh1⟩ := hv
  have hh := ha.trans_le hah
  let u := v ∘ project
  let Y := AmbrosioSlide_Y x y W h
  have hu : Measurable u := hm.comp Superexponential.measurable_project
  have huB : ∀ p, ‖u p‖ ≤ B := fun p => hb (project p)
  obtain ⟨n0, n1, n2, n3, _⟩ := AmbrosioSlide_notN x y ha hh hzN
  by_cases ho : W / 2 < |Y z 0| ∨ h / 2 < |Y z 1|
  · obtain ⟨r, hr, hzB⟩ := Metric.eventually_nhds_iff.1
      (AmbrosioSlide_velocity_out (a := a) (cw := cw) ho)
    refine ⟨r, hr, ?_⟩
    intro δ hδ φ hφ
    have huz : ∀ᵐ p : Plane, p ∈ Metric.ball z r → u p = 0 := by
      filter_upwards [AmbrosioSlide_ae_velocity hW1 hh1 ha hh hae] with p hp hmem
      change (v ∘ project) p = 0
      rw [hp]
      exact hzB hmem
    have hw0 : mollify δ u z = 0 := by
      exact AmbrosioSlide_mollify_linear hu huB (ContinuousLinearMap.id ℝ Plane)
        hδ.1 (by simpa using hδ.2.le) huz
    change mollify δ (v ∘ project) z = 0 at hw0
    obtain ⟨hw, hper⟩ := Superexponential.Ambrosio.mollifySmooth v hm ⟨B, hb⟩ δ hδ.1
    obtain ⟨_, K, hK⟩ := Superexponential.Ambrosio.bounded_lipschitz_of_periodic hw hper
    have hs := Superexponential.Ambrosio.ODE.traj_eqOn_Icc hK
      (α := fun t => φ t z) (β := fun _ => z) (hφ.2 z)
      (fun t _ => by simpa only [hw0] using (hasDerivWithinAt_const (x := t) (c := z) (s := Icc 0 1)))
      (hφ.1 z)
    have hmap := AmbrosioSlide_map_out x y a cw hW hW1 hh hh1
      (p := z) (ho.imp le_of_lt le_of_lt)
    have he : φ 1 z = z := hs ⟨zero_le_one, le_rfl⟩
    rw [he, hmap, dist_self]
    exact hη
  · have hz0 : |Y z 0| < W / 2 := lt_of_le_of_ne (not_lt.1 (not_or.1 ho).1) n0
    have hz1 : |Y z 1| < h / 2 := lt_of_le_of_ne (not_lt.1 (not_or.1 ho).2) n1
    let C := AmbrosioSlide_levY W h a (Y z)
    have hC : C = min ((h / 2 - |Y z 1|) / h) ((W / 2 - |Y z 0|) / a) :=
      AmbrosioSlide_levY_eq ha hh _
    have hC0 : 0 < C := by
      rw [hC]
      exact lt_min (div_pos (sub_pos.2 hz1) hh) (div_pos (sub_pos.2 hz0) ha)
    have hC1 : 2 * C < 1 := by
      have hle : C ≤ (h / 2 - |Y z 1|) / h := hC.trans_le (min_le_left _ _)
      rw [le_div_iff₀ hh] at hle
      nlinarith [abs_pos.2 n3]
    have hC2 : 2 * C < W / a := by
      have hle : C ≤ (W / 2 - |Y z 0|) / a := hC.trans_le (min_le_right _ _)
      rw [le_div_iff₀ ha] at hle
      rw [lt_div_iff₀ ha]
      nlinarith [abs_pos.2 n2]
    by_contra! hfail
    have hseq (n : ℕ) := hfail (1 / ((n : ℝ) + 1)) (by positivity)
    choose δ hδ φ hφ hbad using hseq
    have hδlim : Tendsto δ atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hδ n).1.le) (fun n => (hδ n).2.le)
    let K := (max B 1).toNNReal
    have hK0 : 0 < K := Real.toNNReal_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _))
    have hKB (p : Plane) : ‖u p‖ ≤ (K : ℝ) := by
      exact (huB p).trans ((le_max_left B 1).trans (Real.le_coe_toNNReal _))
    obtain ⟨g, k, hk, hg0, hg, hlim⟩ := AmbrosioSlide_subseq
      (fun n => AmbrosioSlide_flow_lip hKB (hφ n) z) (fun n => (hφ n).1 z)
    have hend := AmbrosioSlide_limit_end hv hu hK0 hKB hae (fun n => (hδ (k n)).1)
      (hδlim.comp hk.tendsto_atTop) (fun n => hφ (k n)) hg hg0 hlim rfl hC0 hC1 hC2
    have hp : Tendsto (fun n => φ (k n) 1 z) atTop (𝓝 (g 1)) :=
      Metric.tendsto_nhds.2 fun ε hε => (hlim ε hε).mono fun _ hn => hn 1 ⟨zero_le_one, le_rfl⟩
    have hp' := Superexponential.Ambrosio.Turn.continuous_project.continuousAt.tendsto.comp hp
    rw [hend] at hp'
    obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.1 hp') η hη).exists
    exact (hbad (k n)).not_gt hn

theorem AmbrosioSlide_mollified_endpoint_measurable {v : TwoTorus → Plane} (hm : Measurable v)
    {B : ℝ} (hb : ∀ q, ‖v q‖ ≤ B) {δ : ℝ} (hδ : 0 < δ) {φ : ℝ → Plane → Plane}
    (hφ : IsFlow (mollify δ (v ∘ project)) φ) : Measurable (φ 1) := by
  obtain ⟨hw, hper⟩ := Superexponential.Ambrosio.mollifySmooth v hm ⟨B, hb⟩ δ hδ
  obtain ⟨F, hFs, hF0, hFd⟩ := Superexponential.Ambrosio.smoothFlows _ hw hper
  obtain ⟨_, K, hK⟩ := Superexponential.Ambrosio.bounded_lipschitz_of_periodic hw hper
  have e : φ 1 = F 1 := by
    funext p
    exact Superexponential.Ambrosio.ODE.traj_eqOn_Icc hK (hφ.2 p)
      (fun t _ => (hFd t p).hasDerivWithinAt) (by rw [hφ.1, hF0])
      (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  rw [e]
  exact (hFs.continuous.comp (continuous_const.prodMk continuous_id)).measurable

theorem slide_stability_of_field (hv : (Move.slide x y W h a cw).Valid)
    {v : TwoTorus → Plane} (hm : Measurable v) {B : ℝ} (hb : ∀ q, ‖v q‖ ≤ B)
    (hae : AmbrosioSlide_matches x y W h a cw (v ∘ project)) :
    MollifiedFlowsConverge (v ∘ project) (fun z => (Move.slide x y W h a cw).map (project z)) := by
  intro η hη
  by_contra! hfail
  have hseq (n : ℕ) := hfail (1 / ((n : ℝ) + 1)) (by positivity)
  choose δ hδ φ hφ hbad using hseq
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hδ n).1.le) (fun n => (hδ n).2.le)
  let S (n : ℕ) := {z : Plane | z ∈ unitCell ∧
    η ≤ dist (project (φ n 1 z)) ((Move.slide x y W h a cw).map (project z))}
  let T (n : ℕ) := ⋃ k ≥ n, S k
  have hSm (n : ℕ) : MeasurableSet (S n) := by
    have hφm := AmbrosioSlide_mollified_endpoint_measurable hm hb (hδ n).1 (hφ n)
    have hmap := (MovesM_mp hv).measurable.comp Superexponential.measurable_project
    exact Superexponential.Ambrosio.Mollify.measurableSet_unitCell.inter
      (measurableSet_le measurable_const ((Superexponential.measurable_project.comp hφm).dist hmap))
  have hTm (n : ℕ) : MeasurableSet (T n) := MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hSm k
  have hTcell (n : ℕ) : T n ⊆ unitCell := by
    simp only [T, iUnion_subset_iff]
    exact fun _ _ _ hz => hz.1
  have hTfin (n : ℕ) : volume (T n) ≠ ⊤ :=
    ne_top_of_le_ne_top Superexponential.Ambrosio.volume_unitCell_ne_top (measure_mono (hTcell n))
  have hanti : Antitone T := by
    intro i j hij z hz
    obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    obtain ⟨hkj, hzk⟩ := mem_iUnion.1 hk
    exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hij.trans hkj, hzk⟩⟩
  have hsub : (⋂ n, T n) ⊆ AmbrosioSlide_N x y W h a := by
    intro z hz
    by_contra hzN
    obtain ⟨d, hd, hpt⟩ := AmbrosioSlide_pointwise hv hm hb hae hzN hη
    have hev := hδlim.eventually (p := fun t => t < d) (gt_mem_nhds hd)
    obtain ⟨n, hn⟩ := eventually_atTop.1 hev
    obtain ⟨k, hk⟩ := mem_iUnion.1 (mem_iInter.1 hz n)
    obtain ⟨hkn, hzS⟩ := mem_iUnion.1 hk
    exact hzS.2.not_gt (hpt (δ k) ⟨(hδ k).1, hn k hkn⟩ (φ k) (hφ k))
  have ⟨_, _, ha, hah, _⟩ := hv
  have hnull := measure_mono_null hsub (AmbrosioSlide_volume_N x y W (a := a) (ha.trans_le hah))
  have htend := tendsto_measure_iInter_atTop (fun n => (hTm n).nullMeasurableSet) hanti ⟨0, hTfin 0⟩
  rw [hnull] at htend
  have hle (n : ℕ) : ENNReal.ofReal η ≤ volume (T n) := by
    have hs : S n ⊆ T n := by intro z hz; exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨le_rfl, hz⟩⟩
    have hbound := (lt_of_lt_of_le (hbad n) (measureReal_mono hs (hTfin n))).le
    exact (ENNReal.ofReal_le_ofReal hbound).trans_eq (ENNReal.ofReal_toReal (hTfin n))
  have hzero : ENNReal.ofReal η ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (.of_forall hle)
  exact (ENNReal.ofReal_pos.2 hη).not_ge hzero

/-- The time-one maps of slide-field mollifications converge in measure to the slide. -/
theorem slide_stability (x y W h a : ℝ) (cw : Bool) (hv : (Move.slide x y W h a cw).Valid) :
    MollifiedFlowsConverge (slideField x y W h a cw ∘ project)
      (fun p => (Move.slide x y W h a cw).map (project p)) := by
  obtain ⟨hm, ⟨_, hb⟩, _, _⟩ := FlowSlide_static x y W h a cw hv
  exact slide_stability_of_field hv hm hb (AmbrosioSlide_field_matches hv)

/-- The time-one maps of slide-field mollifications converge in measure to the time-one map of
any regular Lagrangian flow of that field. -/
theorem slide_stability_rlf (x y W h a : ℝ) (cw : Bool) (hv : (Move.slide x y W h a cw).Valid)
    {X : ℝ → Plane → Plane}
    (hX : Superexponential.IsRegularLagrangianFlow (slideField x y W h a cw ∘ project) X) :
    MollifiedFlowsConverge (slideField x y W h a cw ∘ project) (fun p => project (X 1 p)) :=
  (slide_stability x y W h a cw hv).congr_ae ((slideField_uniqueness hv hX).mono fun _ e => e.symm)

end
end TwoThirds
