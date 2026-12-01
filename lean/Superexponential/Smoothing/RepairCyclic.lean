import Superexponential.Smoothing.RepairBalance

/-! # The ideal cyclic rearrangement inside a rectangle

Lebesgue area is preserved exactly. Half-open coordinate conventions make
the bijection literal on the cuts, as well as almost everywhere.

Adapted from `lean/Bressan/RepairCyclic.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
namespace Superexponential.Smoothing.Repair
open MeasureTheory Set
open scoped ENNReal

private theorem partition_preserving {X ι : Type*} [MeasurableSpace X] [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (μ : Measure X)
    (src dst : X → ι) (hd : Measurable dst) (f : ι → X → X)
    (hf : ∀ i, MeasurePreserving (f i) μ μ)
    (hF : Measurable (fun x => f (src x) x))
    (branch : ∀ i x, src x = i ↔ dst (f i x) = i) :
    MeasurePreserving (fun x => f (src x) x) μ μ := by
  refine ⟨hF, Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply hF hE]
  let out (i : ι) := E ∩ dst ⁻¹' {i}
  let inp (i : ι) := f i ⁻¹' out i
  have ho (i : ι) : MeasurableSet (out i) := hE.inter (hd (measurableSet_singleton i))
  have hi (i : ι) : MeasurableSet (inp i) := (hf i).measurable (ho i)
  have do' : Pairwise (fun i j => Disjoint (out i) (out j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨_,hxi⟩ ⟨_,hxj⟩
    exact hij ((show dst x = i from hxi).symm.trans hxj)
  have di' : Pairwise (fun i j => Disjoint (inp i) (inp j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨_,hxi⟩ ⟨_,hxj⟩
    exact hij (((branch i x).mpr hxi).symm.trans ((branch j x).mpr hxj))
  have inUnion : (fun x => f (src x) x) ⁻¹' E = ⋃ i, inp i := by
    ext x
    simp only [mem_iUnion]
    constructor
    · intro hx
      exact ⟨src x,hx,(branch _ x).mp rfl⟩
    · rintro ⟨i,h₁,h₂⟩
      change f (src x) x ∈ E
      rwa [(branch i x).mpr h₂]
  have outUnion : E = ⋃ i, out i := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun hx => ⟨dst x,hx,rfl⟩, fun ⟨_,hx,_⟩ => hx⟩
  calc
    _ = ∑' i, μ (inp i) := by rw [inUnion, measure_iUnion di' hi]
    _ = ∑' i, μ (out i) := tsum_congr fun i => (hf i).measure_preimage (ho i).nullMeasurableSet
    _ = _ := (outUnion.symm ▸ measure_iUnion do' ho).symm

private abbrev P := ℝ × ℝ

private def srcCode (a W t : ℝ) (Y : Set ℝ) (p : P) : Fin 3 := by
  classical
  exact if p ∈ Ioc a (a+W) ×ˢ Y then (if p.1 ≤ t then 0 else 1) else 2

private def dstCode (a W t : ℝ) (Y : Set ℝ) (p : P) : Fin 3 := by
  classical
  exact if p ∈ Ioc a (a+W) ×ˢ Y then (if a+W+(a-t) < p.1 then 0 else 1) else 2

private def displacement (a W t : ℝ) (i : Fin 3) : P :=
  if i = 0 then (a+W-t,0) else if i = 1 then (a-t,0) else (0,0)

private theorem code_transport (a W t : ℝ) (Y : Set ℝ) (ht : t ∈ Icc a (a+W))
    (i : Fin 3) (p : P) :
    srcCode a W t Y p = i ↔ dstCode a W t Y (p + displacement a W t i) = i := by
  rcases p with ⟨x,y⟩
  have ha := ht.1
  have hb := ht.2
  have h : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
  rcases h with rfl | rfl | rfl <;> by_cases hy : y ∈ Y <;>
    norm_num [srcCode, dstCode, displacement, Set.mem_prod, Set.mem_Ioc,
      Prod.fst_add, Prod.snd_add, hy] <;>
    split_ifs <;> grind


private lemma src_meas {a W t : ℝ} {Y : Set ℝ} (hY : MeasurableSet Y) :
    Measurable (srcCode a W t Y) := by
  classical
  exact Measurable.ite (measurableSet_Ioc.prod hY)
    (Measurable.ite (measurableSet_le measurable_fst measurable_const)
      measurable_const measurable_const) measurable_const

private lemma dst_meas {a W t : ℝ} {Y : Set ℝ} (hY : MeasurableSet Y) :
    Measurable (dstCode a W t Y) := by
  classical
  exact Measurable.ite (measurableSet_Ioc.prod hY)
    (Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      measurable_const measurable_const) measurable_const

/-- On the vertical slab section a shift sends the cut t to a, wrapping
the initial strip to the right. It is identically the identity outside it. -/
def horizontalCycle (a W t : ℝ) (Y : Set ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  p + displacement a W t (srcCode a W t Y p)

private lemma disp_meas (a W t : ℝ) : Measurable (displacement a W t) :=
  Measurable.of_discrete

theorem horizontalCycle_preserving (a W t : ℝ) (Y : Set ℝ) (hY : MeasurableSet Y)
    (ht : t ∈ Icc a (a+W)) : MeasurePreserving (horizontalCycle a W t Y) volume volume := by
  apply partition_preserving volume (srcCode a W t Y) (dstCode a W t Y) (dst_meas hY)
    (fun i x => x + displacement a W t i)
  · intro i
    exact measurePreserving_add_right volume _
  · exact measurable_id.add ((disp_meas _ _ _).comp (src_meas hY))
  · exact code_transport a W t Y ht

/-- The explicit measurable bijection underlying the ideal cyclic shift. -/
def cycleEquiv (a W t : ℝ) (Y : Set ℝ) (hY : MeasurableSet Y)
    (ht : t ∈ Icc a (a+W)) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun := horizontalCycle a W t Y
  invFun p := p - displacement a W t (dstCode a W t Y p)
  left_inv p := by
    have eq := (code_transport a W t Y ht (srcCode a W t Y p) p).mp rfl
    change horizontalCycle a W t Y p - displacement a W t (dstCode a W t Y (horizontalCycle a W t Y p)) = p
    rw [show dstCode a W t Y (horizontalCycle a W t Y p) = _ from eq]
    simp [horizontalCycle]
  right_inv p := by
    let i := dstCode a W t Y p
    have eq := (code_transport a W t Y ht i (p-displacement a W t i)).mpr
      (by simp [i])
    change p-displacement a W t i + displacement a W t (srcCode a W t Y (p-displacement a W t i)) = p
    rw [eq, sub_add_cancel]
  measurable_toFun := (horizontalCycle_preserving _ _ _ _ hY ht).measurable
  measurable_invFun := measurable_id.sub ((disp_meas _ _ _).comp (dst_meas hY))


theorem cycle_fixes_outside (a W t : ℝ) (Y : Set ℝ) (p : ℝ × ℝ)
    (hp : p ∉ Ioc a (a+W) ×ˢ Y) : horizontalCycle a W t Y p = p := by
  classical
  simp [horizontalCycle,srcCode, hp, displacement]

theorem cycle_preimage_left (a w t : ℝ) (Y : Set ℝ) (ht : t ∈ Icc a (a+w)) :
    horizontalCycle a (2*w) t Y ⁻¹' (Ioc a (a+w) ×ˢ Y) =
      Ioc t (t+w) ×ˢ Y := by
  classical
  ext ⟨x,y⟩
  have h1 := ht.1
  have h2 := ht.2
  simp only [mem_preimage, horizontalCycle, srcCode, mem_prod, mem_Ioc, Prod.fst_add, Prod.snd_add]
  split_ifs <;> norm_num [displacement] <;> grind

/-- A genuine measure-preserving bijection on the plane, equal to the
identity outside the specified rectangle and moving exactly half its
blue area into the left half of that rectangle. -/
theorem balanced_cycle_with_cut (E : Set (ℝ × ℝ)) (hE : MeasurableSet E) (hfin : volume E ≠ ∞)
    (Y : Set ℝ) (hY : MeasurableSet Y) (a w : ℝ) (hw : 0 ≤ w)
    (box : E ⊆ Ioc a (a+2*w) ×ˢ Y) :
    ∃ e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ),
      (∃ (t : ℝ) (ht : t ∈ Icc a (a+2*w)), e = cycleEquiv a (2*w) t Y hY ht) ∧
      MeasurePreserving e volume volume ∧
      (∀ p ∉ Ioc a (a+2*w) ×ˢ Y, e p = p) ∧
      volume.real ((e '' E) ∩ (Ioc a (a+w) ×ˢ Y)) = volume.real E / 2 := by
  obtain ⟨t,ht,half⟩ := exists_balanced_column E hE hfin a w hw (box.trans (prod_mono_right (subset_univ Y)))
  have ht' : t ∈ Icc a (a+2*w) := ⟨ht.1, by linarith [ht.2]⟩
  let e := cycleEquiv a (2*w) t Y hY ht'
  have he : MeasurePreserving e volume volume := horizontalCycle_preserving _ _ _ _ hY ht'
  refine ⟨e,⟨t,ht',rfl⟩,he,fun p hp => cycle_fixes_outside _ _ _ _ p hp,?_⟩
  have hpre : e ⁻¹' (Ioc a (a+w) ×ˢ Y) = Ioc t (t+w) ×ˢ Y := cycle_preimage_left a w t Y ht
  have restore : E ∩ (Ioc t (t+w) ×ˢ Y) = E ∩ (Ioc t (t+w) ×ˢ univ) := by
    ext p
    constructor
    · rintro ⟨hp,hx,_⟩
      exact ⟨hp,hx,mem_univ _⟩
    · rintro ⟨hp,hx,_⟩
      exact ⟨hp,hx,(box hp).2⟩
  have hvol := he.measure_preimage_equiv ((e '' E) ∩ (Ioc a (a+w) ×ˢ Y))
  rw [preimage_inter, e.injective.preimage_image, hpre, restore] at hvol
  exact ((congrArg ENNReal.toReal hvol).symm).trans half

theorem balanced_cycle (E : Set (ℝ × ℝ)) (hE : MeasurableSet E) (hfin : volume E ≠ ∞)
    (Y : Set ℝ) (hY : MeasurableSet Y) (a w : ℝ) (hw : 0 ≤ w)
    (box : E ⊆ Ioc a (a+2*w) ×ˢ Y) :
    ∃ e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ),
      MeasurePreserving e volume volume ∧
      (∀ p ∉ Ioc a (a+2*w) ×ˢ Y, e p = p) ∧
      volume.real ((e '' E) ∩ (Ioc a (a+w) ×ˢ Y)) = volume.real E / 2 := by
  obtain ⟨e,_,facts⟩ := balanced_cycle_with_cut E hE hfin Y hY a w hw box
  exact ⟨e,facts⟩

end Superexponential.Smoothing.Repair
