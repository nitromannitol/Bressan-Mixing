import Bressan.DoubleLog.Steps
import Bressan.DoubleLog.Mixing
import Bressan.DoubleLog.Theorem
import Bressan.PlaneODE
import Bressan.PlaneODEVariation

/-! # Flows of frozen fields (`FrozenFlow`)

This file proves `frozen_flow : FrozenFlow`. For a smooth periodic divergence-free field `w`, the
flow `Z` of `w` on `[0, 1]` consists of area-preserving maps of the torus. We show this
(`flowAreaMap`): the maps are continuous, injective (uniqueness of solution curves), equivariant
(periodicity of `w` and uniqueness), preserve the area of measurable sets (Liouville,
`Separation.flow_area`) and are surjective (`surjective_of_volume_image`: the range is closed, and
has full area on the torus). The family `Ψ s = Z_{s - t₀} ∘ Φ₀`, with the time clamped to `[0, 1]`,
then has the properties of `FrozenFlow`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace Bressan.DoubleLog

open Bressan

/-! ## Composition of area-preserving maps -/

/-- The composition of two area-preserving maps. -/
def AreaMap.comp (A B : AreaMap) : AreaMap where
  toFun := A.toFun ∘ B.toFun
  continuous := A.continuous.comp B.continuous
  bijective := A.bijective.comp B.bijective
  equivariant := fun p k => by simp [B.equivariant, A.equivariant]
  preserving := A.preserving.comp B.preserving

@[simp] lemma AreaMap.comp_apply (A B : AreaMap) (p : Plane) :
    (A.comp B).toFun p = A.toFun (B.toFun p) := rfl

/-! ## A map that preserves the area of sets and is equivariant is an `AreaMap` -/

lemma isClosed_range_of_equivariant {F : Plane → Plane} (hc : Continuous F)
    (heq : ∀ p k, F (p + lattice k) = F p + lattice k) : IsClosed (range F) := by
  obtain ⟨B, hB⟩ := exists_bound_of_periodic (g := fun p => F p - p) (hc.sub continuous_id)
    (fun p k => by simp [heq])
  have hproper : IsProperMap F := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨hc, ?_⟩
    rw [← Metric.cobounded_eq_cocompact]
    refine tendsto_norm_atTop_iff_cobounded.mp ?_
    refine tendsto_atTop_mono (fun p => ?_)
      ((tendsto_norm_cobounded_atTop (E := Plane)).atTop_add (tendsto_const_nhds (x := -B)))
    have := hB p
    have h2 : ‖p‖ ≤ ‖F p‖ + ‖F p - p‖ := by
      calc ‖p‖ = ‖F p - (F p - p)‖ := by simp
        _ ≤ ‖F p‖ + ‖F p - p‖ := norm_sub_le _ _
    linarith
  exact hproper.isClosedMap.isClosed_range

lemma surjective_of_volume_image {F : Plane → Plane} (hc : Continuous F)
    (hinj : Function.Injective F) (heq : ∀ p k, F (p + lattice k) = F p + lattice k)
    (harea : ∀ Ω : Set Plane, MeasurableSet Ω → volume (F '' Ω) = volume Ω) :
    Function.Surjective F := by
  have hcell : MeasurableSet unitCell := TorusArea.unitCell_measurable
  have hRc : IsClosed (range F) := isClosed_range_of_equivariant hc heq
  have hRper : IsPer (range F) := by
    intro p k
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x - lattice k, ?_⟩
      have := heq (x - lattice k) k
      rw [sub_add_cancel, hx] at this
      exact (add_right_cancel this).symm
    · rintro ⟨x, rfl⟩
      exact ⟨x + lattice k, heq x k⟩
  -- the image of the cell injects into the torus
  have hno : NoTranslates (F '' unitCell) := by
    rintro _ ⟨u, hu, rfl⟩ k hk ⟨u', hu', he⟩
    have he' : F u' = F (u + lattice k) := by rw [he, heq]
    have h := hinj he'
    rw [← cellIndex_eq_zero_iff] at hu hu'
    rw [h, cellIndex_add, hu, zero_add] at hu'
    exact hk hu'
  have hmeas : MeasurableSet (F '' unitCell) :=
    (hc.measurableEmbedding hinj).measurableSet_image' hcell
  have h1 : volume (perSet (F '' unitCell) ∩ unitCell) = 1 := by
    rw [volume_perSet_inter_cell_eq hmeas hno, harea _ hcell, volume_unitCell]
  have h2 : perSet (F '' unitCell) ⊆ range F :=
    perSet_subset hRper (image_subset_range _ _)
  have h3 : volume (unitCell \ range F) = 0 := by
    have h4 : volume (unitCell ∩ range F) = 1 :=
      le_antisymm (volume_unitCell ▸ measure_mono inter_subset_left)
        (h1 ▸ measure_mono (by
          intro x hx; exact ⟨hx.2, h2 hx.1⟩))
    have := measure_inter_add_sdiff (μ := volume) unitCell hRc.measurableSet
    rw [h4, volume_unitCell] at this
    have hne : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
    have := (ENNReal.add_right_inj hne).1 (by rw [this, add_zero] : 1 + volume (unitCell \ range F) = 1 + 0)
    exact this
  have h5 : volume (range F)ᶜ = 0 := by
    have hper' : IsPer (range F)ᶜ := hRper.compl
    rw [volume_eq_tsum_cell hRc.measurableSet.compl]
    refine ENNReal.tsum_eq_zero.2 fun k => ?_
    rw [← volume_shift_inter_cell]
    have : shift k (range F)ᶜ = (range F)ᶜ := by
      ext y; exact (hper' y k)
    rw [this]
    exact measure_mono_null (t := unitCell \ range F) (fun x hx => ⟨hx.2, hx.1⟩) h3
  have : (range F)ᶜ = ∅ := by
    by_contra hne
    exact (hRc.isOpen_compl.measure_pos volume (nonempty_iff_ne_empty.2 hne)).ne' h5
  rw [compl_empty_iff] at this
  exact range_eq_univ.mp this

/-- An equivariant continuous injective map that preserves the area of measurable sets is an
`AreaMap`. -/
def AreaMap.ofVolumeImage (F : Plane → Plane) (hc : Continuous F) (hinj : Function.Injective F)
    (heq : ∀ p k, F (p + lattice k) = F p + lattice k)
    (harea : ∀ Ω : Set Plane, MeasurableSet Ω → volume (F '' Ω) = volume Ω) : AreaMap where
  toFun := F
  continuous := hc
  bijective := ⟨hinj, surjective_of_volume_image hc hinj heq harea⟩
  equivariant := heq
  preserving := ⟨hc.measurable, by
    ext A hA
    rw [Measure.map_apply hc.measurable hA]
    calc volume (F ⁻¹' A) = volume (F '' (F ⁻¹' A)) := (harea _ (hc.measurable hA)).symm
      _ = volume A := by rw [image_preimage_eq A (surjective_of_volume_image hc hinj heq harea)]⟩

/-! ## The flow of a frozen field -/

section Flow

variable {w : Plane → Plane}

lemma boundedLipschitz_frozen (hw : ContDiff ℝ ∞ w) (hper : ∀ p k, w (p + lattice k) = w p) :
    Separation.BoundedLipschitz (fun _ : ℝ => w) :=
  Separation.boundedLipschitz_of_periodic (f := fun _ : ℝ => w)
    (hw.comp contDiff_snd) (fun _ p k => hper p k)

lemma flow_equivariant (hw : ContDiff ℝ ∞ w) (hper : ∀ p k, w (p + lattice k) = w p)
    {Z : ℝ → Plane → Plane} (hZ : Separation.IsFlow (fun _ : ℝ => w) Z) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (p : Plane) (k : Fin 2 → ℤ) :
    Z τ (p + lattice k) = Z τ p + lattice k := by
  have hBL := boundedLipschitz_frozen hw hper
  have := Separation.curve_unique hBL (γ := fun s => Z s (p + lattice k))
    (δ := fun s => Z s p + lattice k) (hZ.2 _) (fun t ht => by
      have := (hZ.2 p t ht).add_const (lattice k)
      show HasDerivWithinAt _ (w (Z t p + lattice k)) _ _
      rw [hper]
      exact this) (by simp [hZ.1]) τ hτ
  exact this

variable (hw : ContDiff ℝ ∞ w) (hper : ∀ p k, w (p + lattice k) = w p)
  (hdiv : ∀ p, divergence w p = 0)

/-- The time-`τ` map of the flow of a frozen field, as an `AreaMap`, for `τ ∈ [0, 1]`. -/
def flowAreaMap {Z : ℝ → Plane → Plane} (hZ : Separation.IsFlow (fun _ : ℝ => w) Z) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : AreaMap :=
  AreaMap.ofVolumeImage (Z τ) (Separation.flow_continuous (boundedLipschitz_frozen hw hper) hZ τ hτ)
    (by
      obtain ⟨K, hK⟩ := (boundedLipschitz_frozen hw hper).lipschitz
      exact PlaneODE.flow_injective hK hZ.1 hZ.2 hτ)
    (flow_equivariant hw hper hZ hτ)
    (fun Ω hΩ => Separation.flow_area (boundedLipschitz_frozen hw hper)
      (fun t _ p => hdiv p) hZ τ hτ Ω hΩ)

end Flow

/-- A smooth periodic divergence-free field, frozen in time, moves an area-preserving map of the
torus through area-preserving maps. -/
theorem frozen_flow : FrozenFlow := by
  intro w hw hper hdiv Φ₀ t₀ t₁ h01 h1
  obtain ⟨Z, hZ⟩ := Separation.flow_exists (boundedLipschitz_frozen hw hper)
  set cl : ℝ → ℝ := fun s => max 0 (min (s - t₀) 1) with hcl
  have hclc : Continuous cl := continuous_const.max ((continuous_id.sub continuous_const).min
    continuous_const)
  have hclm : ∀ s, cl s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hcleq : ∀ s ∈ Icc t₀ (t₀ + 1), cl s = s - t₀ := fun s hs => by
    simp only [hcl, min_eq_left (show s - t₀ ≤ 1 by linarith [hs.2]),
      max_eq_right (show 0 ≤ s - t₀ by linarith [hs.1])]
  have hZc : ∀ q, Continuous fun s => Z (cl s) q := fun q =>
    (show ContinuousOn (fun s => Z s q) (Icc 0 1) from fun s hs =>
      (hZ.2 q s hs).continuousWithinAt).comp_continuous hclc hclm
  refine ⟨fun s => (flowAreaMap hw hper hdiv hZ (hclm s)).comp Φ₀, ?_, ?_, ?_⟩
  · funext p
    show Z (cl t₀) (Φ₀.toFun p) = Φ₀.toFun p
    have : cl t₀ = 0 := by simp [hcl]
    rw [this, hZ.1]
  · intro y
    exact (hZc (Φ₀.toFun y)).continuousOn
  · intro t ht y
    have ht' : t - t₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1' : HasDerivAt (fun s => Z s (Φ₀.toFun y)) (w (Z (t - t₀) (Φ₀.toFun y))) (t - t₀) :=
      (hZ.2 (Φ₀.toFun y) (t - t₀) (Ioo_subset_Icc_self ht')).hasDerivAt
        (Icc_mem_nhds ht'.1 ht'.2)
    have h2 := h1'.comp_sub_const t t₀
    have hev : (fun s => Z (s - t₀) (Φ₀.toFun y)) =ᶠ[𝓝 t]
        fun s => Z (cl s) (Φ₀.toFun y) := by
      filter_upwards [Ioo_mem_nhds ht.1 (show t < t₀ + 1 by linarith [ht.2])] with s hs
      rw [hcleq s ⟨hs.1.le, hs.2.le⟩]
    have h3 := h2.congr_of_eventuallyEq hev.symm
    have e : ((flowAreaMap hw hper hdiv hZ (hclm t)).comp Φ₀).toFun y =
        Z (t - t₀) (Φ₀.toFun y) := by
      show Z (cl t) (Φ₀.toFun y) = _
      rw [hcleq t ⟨ht.1.le, by linarith [ht.2]⟩]
    rw [e]
    exact h3

end Bressan.DoubleLog
