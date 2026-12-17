import TwoThirds.MovesMeasure
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-!
# The injective repair of a composition of moves (Ambrosio route, step 5)

`injectiveRepair : InjectiveRepair` (`Main.lean`).

* `InjRep_Good f`: `f` preserves area, maps null sets to null sets, and has a measurable left
  inverse almost everywhere. The shift and the half turn have an exact inverse (the opposite shift,
  the half turn itself); the slide is undone by the opposite slide off the ridges (`slideGood_inv`),
  and maps null sets to null sets (`slide_image_null`). The property passes to compositions
  (`InjRep_Good_comp`), so `compose ms` has it (`InjRep_compose`).
* `InjRep_repair`: a map `f` with `InjRep_Good f` agrees almost everywhere with an injective
  measure-preserving map `Ψ`. On the set `G` where the left inverse `g` undoes `f` and `f` misses
  the null circle `C = {z.1 = 0}`, `Ψ = f`; off `G` (a null set), `Ψ = j`, a measurable injection of
  the torus into `C` (`embeddingReal`, then `t ↦ 1/(1 + eᵗ)` into the circle). No Borel image theorem
  is needed. The images of any set under `Ψ` and `f` differ inside `C ∪ f(Gᶜ)`, a null set.
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-! ### Maps invertible almost everywhere -/

/-- `f` preserves area, maps null sets to null sets, and has a measurable left inverse a.e. -/
def InjRep_Good (f : TwoTorus → TwoTorus) : Prop :=
  MeasurePreserving f volume volume ∧ (∀ N : Set TwoTorus, volume N = 0 → volume (f '' N) = 0) ∧
    ∃ g : TwoTorus → TwoTorus, Measurable g ∧ ∀ᵐ z, g (f z) = z

theorem InjRep_Good_id : InjRep_Good id :=
  ⟨MeasurePreserving.id _, fun N hN => by rwa [image_id], id, measurable_id,
    Filter.Eventually.of_forall fun _ => rfl⟩

theorem InjRep_Good_comp {f k : TwoTorus → TwoTorus} (hf : InjRep_Good f) (hk : InjRep_Good k) :
    InjRep_Good (k ∘ f) := by
  obtain ⟨hfm, hfn, g, hg, hgf⟩ := hf
  obtain ⟨hkm, hkn, g', hg', hgk⟩ := hk
  refine ⟨hkm.comp hfm, fun N hN => ?_, g ∘ g', hg.comp hg', ?_⟩
  · rw [image_comp]; exact hkn _ (hfn N hN)
  · filter_upwards [hfm.quasiMeasurePreserving.ae hgk, hgf] with z h1 h2
    have h1' : g' (k (f z)) = f z := h1
    show g (g' (k (f z))) = z
    rw [h1', h2]

theorem InjRep_null_of_inv {f g : TwoTorus → TwoTorus} (hg : MeasurePreserving g volume volume)
    (hgf : ∀ z, g (f z) = z) {N : Set TwoTorus} (hN : volume N = 0) : volume (f '' N) = 0 := by
  refine measure_mono_null ?_ (hg.quasiMeasurePreserving.preimage_null hN)
  rintro _ ⟨z, hz, rfl⟩
  show g (f z) ∈ N
  rw [hgf]; exact hz

theorem InjRep_Good_of_inv {f g : TwoTorus → TwoTorus} (hf : MeasurePreserving f volume volume)
    (hg : MeasurePreserving g volume volume) (hgf : ∀ z, g (f z) = z) : InjRep_Good f :=
  ⟨hf, fun _ hN => InjRep_null_of_inv hg hgf hN, g, hg.measurable,
    Filter.Eventually.of_forall hgf⟩

/-! ### The three moves -/

/-- The opposite shift undoes the shift. -/
theorem InjRep_shift_inv (α β s : ℝ) (z : TwoTorus) :
    (Move.shift α β (-s)).map ((Move.shift α β s).map z) = z := by
  by_cases hz : z ∈ column α β
  · have hz' : down s z ∈ column α β := hz
    have e1 : (Move.shift α β s).map z = down s z := by simp only [Move.map, if_pos hz]
    have e2 : (Move.shift α β (-s)).map (down s z) = down (-s) (down s z) := by
      simp only [Move.map, if_pos hz']
    rw [e1, e2]
    refine Prod.ext rfl ?_
    show z.2 - (s : UnitAddCircle) - ((-s : ℝ) : UnitAddCircle) = z.2
    rw [AddCircle.coe_neg]; abel
  · have e1 : (Move.shift α β s).map z = z := by simp only [Move.map, if_neg hz]
    have e2 : (Move.shift α β (-s)).map z = z := by simp only [Move.map, if_neg hz]
    rw [e1, e2]

theorem InjRep_half_mem (x y w h : ℝ) :
    ∀ z ∈ rect x y w h, pt (2 * x + w) (2 * y + h) - z ∈ rect x y w h := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨(2 * x + w - p.1, 2 * y + h - p.2),
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩, ?_⟩
  show pt (2 * x + w - p.1) (2 * y + h - p.2) = pt (2 * x + w) (2 * y + h) - pt p.1 p.2
  simp only [pt, Prod.mk_sub_mk, AddCircle.coe_sub]

/-- The half turn is an involution. -/
theorem InjRep_half_inv (x y w h : ℝ) (z : TwoTorus) :
    (Move.half x y w h).map ((Move.half x y w h).map z) = z := by
  by_cases hz : z ∈ rect x y w h
  · have hz' := InjRep_half_mem x y w h z hz
    have e1 : (Move.half x y w h).map z = pt (2 * x + w) (2 * y + h) - z := by
      simp only [Move.map, if_pos hz]
    have e2 : (Move.half x y w h).map (pt (2 * x + w) (2 * y + h) - z) =
        pt (2 * x + w) (2 * y + h) - (pt (2 * x + w) (2 * y + h) - z) := by
      simp only [Move.map, if_pos hz']
    rw [e1, e2, sub_sub_cancel]
  · have e1 : (Move.half x y w h).map z = z := by simp only [Move.map, if_neg hz]
    rw [e1, e1]

/-- The opposite slide undoes the slide off the ridges, a null set. -/
theorem InjRep_slide_inv (x y W h a : ℝ) (cw : Bool) (hv : (Move.slide x y W h a cw).Valid) :
    ∀ᵐ z, (Move.slide x y W h a (!cw)).map ((Move.slide x y W h a cw).map z) = z := by
  obtain ⟨-, hW1, ha, hah, hh1⟩ := hv
  have hh : 0 < h := by linarith
  have hbad : volume ((fun p : ℝ × ℝ => pt p.1 p.2) ''
      (slideBox x y W h \ slideGood x y W h a)) = 0 :=
    pt_image_null (slideGood_null ha hh)
  rw [ae_iff]
  refine measure_mono_null ?_ hbad
  intro z hz
  simp only [mem_setOf_eq] at hz
  by_contra hzb
  apply hz
  by_cases hzR : z ∈ rect x y W h
  · obtain ⟨p, hp, e0⟩ := hzR
    have e0' : pt p.1 p.2 = z := e0
    subst e0'
    have hpg : p ∈ slideGood x y W h a := by
      by_contra hpg
      exact hzb ⟨p, ⟨hp, hpg⟩, rfl⟩
    obtain ⟨hK, hinv⟩ := slideGood_inv ha hh cw hpg
    obtain ⟨hK1, -⟩ := hK
    rw [slide_map_pt (x := x) (y := y) (W := W) (h := h) (a := a) cw hW1 hh1 hp,
      slide_map_pt (x := x) (y := y) (W := W) (h := h) (a := a) (!cw) hW1 hh1 hK1, hinv]
  · have e : (Move.slide x y W h a cw).map z = z := by simp only [Move.map, if_neg hzR]
    have e' : (Move.slide x y W h a (!cw)).map z = z := by simp only [Move.map, if_neg hzR]
    rw [e, e']

/-- Every valid move is invertible almost everywhere. -/
theorem InjRep_move {m : Move} (hm : m.Valid) : InjRep_Good m.map := by
  cases m with
  | shift α β s =>
    exact InjRep_Good_of_inv (MovesM_shift_mp α β s) (MovesM_shift_mp α β (-s))
      (InjRep_shift_inv α β s)
  | half x y w h =>
    exact InjRep_Good_of_inv (MovesM_half_mp x y w h hm) (MovesM_half_mp x y w h hm)
      (InjRep_half_inv x y w h)
  | slide x y W h a cw =>
    have hm' : (Move.slide x y W h a (!cw)).Valid := hm
    exact ⟨MovesM_mp hm, fun N hN => slide_image_null x y W h a cw hm hN,
      (Move.slide x y W h a (!cw)).map, (MovesM_mp hm').measurable, InjRep_slide_inv x y W h a cw hm⟩

/-- Every composition of valid moves is invertible almost everywhere. -/
theorem InjRep_compose : ∀ ms : List Move, (∀ m ∈ ms, m.Valid) → InjRep_Good (compose ms) := by
  intro ms
  induction ms using List.reverseRecOn with
  | nil =>
    intro _
    have : compose [] = id := by funext z; rfl
    rw [this]; exact InjRep_Good_id
  | append_singleton ms m ih =>
    intro hv
    rw [MovesM_compose_append]
    exact InjRep_Good_comp (ih fun m' hm' => hv m' (by simp [hm'])) (InjRep_move (hv m (by simp)))

/-! ### A measurable injection into a null circle -/

theorem InjRep_volume_singleton (u : UnitAddCircle) : volume ({u} : Set UnitAddCircle) = 0 := by
  rw [← Metric.closedBall_zero, AddCircle.volume_closedBall, mul_zero,
    min_eq_right (zero_le_one : (0 : ℝ) ≤ 1),
    ENNReal.ofReal_zero]

theorem InjRep_line_null : volume ({(0 : UnitAddCircle)} ×ˢ (univ : Set UnitAddCircle)) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, InjRep_volume_singleton, zero_mul]

theorem InjRep_eq_of_rep {a b : UnitAddCircle} (h : rep a = rep b) : a = b :=
  calc a = ((rep a : ℝ) : UnitAddCircle) := (MovesM_coe_rep a).symm
    _ = ((rep b : ℝ) : UnitAddCircle) := by rw [h]
    _ = b := MovesM_coe_rep b

/-- The circle `{z.1 = 0}`, written with `rep`. -/
def InjRep_C : Set TwoTorus := {z | rep z.1 = rep (0 : UnitAddCircle)}

theorem InjRep_C_measurable : MeasurableSet InjRep_C := by
  have h1 : Measurable fun z : TwoTorus => rep z.1 := mp_measurable_rep.comp measurable_fst
  exact measurableSet_eq_fun h1 measurable_const

theorem InjRep_C_null : volume InjRep_C = 0 :=
  measure_mono_null (fun z (hz : rep z.1 = rep (0 : UnitAddCircle)) =>
    (⟨InjRep_eq_of_rep hz, mem_univ _⟩ : z ∈ {(0 : UnitAddCircle)} ×ˢ (univ : Set UnitAddCircle)))
    InjRep_line_null

/-- A measurable injection of the torus into `InjRep_C`. -/
def InjRep_j (z : TwoTorus) : TwoTorus :=
  ((0 : UnitAddCircle),
    ((1 / (1 + Real.exp (embeddingReal (ℝ × ℝ) (rep z.1, rep z.2))) : ℝ) : UnitAddCircle))

theorem InjRep_j_mem (z : TwoTorus) : InjRep_j z ∈ InjRep_C := by
  show rep (InjRep_j z).1 = rep (0 : UnitAddCircle)
  rfl

theorem InjRep_j_measurable : Measurable InjRep_j := by
  have he : Measurable fun z : TwoTorus => embeddingReal (ℝ × ℝ) (rep z.1, rep z.2) :=
    (measurable_embeddingReal _).comp ((mp_measurable_rep.comp measurable_fst).prodMk
      (mp_measurable_rep.comp measurable_snd))
  have hd : Continuous fun t : ℝ => 1 / (1 + Real.exp t) :=
    continuous_const.div (continuous_const.add Real.continuous_exp) fun t => by positivity
  have hs : Continuous fun t : ℝ => ((1 / (1 + Real.exp t) : ℝ) : UnitAddCircle) :=
    QuotientAddGroup.continuous_mk.comp hd
  show Measurable fun z : TwoTorus => ((0 : UnitAddCircle),
    ((1 / (1 + Real.exp (embeddingReal (ℝ × ℝ) (rep z.1, rep z.2))) : ℝ) : UnitAddCircle))
  exact measurable_const.prodMk (hs.measurable.comp he)

theorem InjRep_j_injective : Function.Injective InjRep_j := by
  intro a b hab
  have h2 : ((1 / (1 + Real.exp (embeddingReal (ℝ × ℝ) (rep a.1, rep a.2))) : ℝ) :
      UnitAddCircle) =
      ((1 / (1 + Real.exp (embeddingReal (ℝ × ℝ) (rep b.1, rep b.2))) : ℝ) : UnitAddCircle) :=
    congrArg Prod.snd hab
  have hmem : ∀ t : ℝ, 1 / (1 + Real.exp t) ∈ Ioc (0 : ℝ) (0 + 1) := fun t => by
    have := Real.exp_pos t
    rw [zero_add]
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith
  have f1 : (AddCircle.equivIoc 1 0 ((1 / (1 + Real.exp (embeddingReal (ℝ × ℝ) (rep a.1, rep a.2))) :
      ℝ) : UnitAddCircle) : ℝ) =
      AddCircle.equivIoc 1 0 ((1 / (1 + Real.exp (embeddingReal (ℝ × ℝ) (rep b.1, rep b.2))) : ℝ) :
        UnitAddCircle) := by
    rw [h2]
  rw [AddCircle.equivIoc_coe_of_mem (hmem _), AddCircle.equivIoc_coe_of_mem (hmem _)] at f1
  have f2 := congrArg (fun r : ℝ => 1 / r) f1
  simp only [one_div_one_div] at f2
  have f3 := Real.exp_injective (add_left_cancel f2)
  have f4 := (measurableEmbedding_embeddingReal (ℝ × ℝ)).injective f3
  exact Prod.ext (InjRep_eq_of_rep (congrArg Prod.fst f4)) (InjRep_eq_of_rep (congrArg Prod.snd f4))

/-! ### The repair -/

/-- The good set: the left inverse `g` undoes `f`, and `f` misses `InjRep_C`. -/
def InjRep_G (f g : TwoTorus → TwoTorus) : Set TwoTorus :=
  ({z | rep (g (f z)).1 = rep z.1} ∩ {z | rep (g (f z)).2 = rep z.2}) ∩ f ⁻¹' InjRep_Cᶜ

open scoped Classical in
/-- The repaired map: `f` on the good set, `InjRep_j` off it. -/
def InjRep_Psi (f g : TwoTorus → TwoTorus) (z : TwoTorus) : TwoTorus :=
  if z ∈ InjRep_G f g then f z else InjRep_j z

theorem InjRep_G_inv {f g : TwoTorus → TwoTorus} {z : TwoTorus} (hz : z ∈ InjRep_G f g) :
    g (f z) = z := by
  have h : (rep (g (f z)).1 = rep z.1 ∧ rep (g (f z)).2 = rep z.2) ∧ f z ∉ InjRep_C := hz
  exact Prod.ext (InjRep_eq_of_rep h.1.1) (InjRep_eq_of_rep h.1.2)

theorem InjRep_G_C {f g : TwoTorus → TwoTorus} {z : TwoTorus} (hz : z ∈ InjRep_G f g) :
    f z ∉ InjRep_C := by
  have h : (rep (g (f z)).1 = rep z.1 ∧ rep (g (f z)).2 = rep z.2) ∧ f z ∉ InjRep_C := hz
  exact h.2

theorem InjRep_mem_G {f g : TwoTorus → TwoTorus} {z : TwoTorus} (h1 : g (f z) = z)
    (h2 : f z ∉ InjRep_C) : z ∈ InjRep_G f g := by
  show (rep (g (f z)).1 = rep z.1 ∧ rep (g (f z)).2 = rep z.2) ∧ f z ∉ InjRep_C
  exact ⟨⟨by rw [h1], by rw [h1]⟩, h2⟩

open scoped Classical in
/-- **The repair**: a map invertible almost everywhere agrees almost everywhere with an injective
measure-preserving map, with the same images of every set up to a null set. -/
theorem InjRep_repair {f : TwoTorus → TwoTorus} (hf : InjRep_Good f) (S : Set TwoTorus) :
    ∃ Ψ : TwoTorus → TwoTorus, MeasurePreserving Ψ volume volume ∧ Function.Injective Ψ ∧
      volume {z | Ψ z ≠ f z} = 0 ∧ volume ((Ψ '' S) ∆ (f '' S)) = 0 := by
  obtain ⟨hfm, hfn, g, hg, hgf⟩ := hf
  have hA : Measurable fun z => rep (g (f z)).1 :=
    mp_measurable_rep.comp (measurable_fst.comp (hg.comp hfm.measurable))
  have hB : Measurable fun z => rep (g (f z)).2 :=
    mp_measurable_rep.comp (measurable_snd.comp (hg.comp hfm.measurable))
  have hA' : Measurable fun z : TwoTorus => rep z.1 := mp_measurable_rep.comp measurable_fst
  have hB' : Measurable fun z : TwoTorus => rep z.2 := mp_measurable_rep.comp measurable_snd
  have hGm : MeasurableSet (InjRep_G f g) :=
    ((measurableSet_eq_fun hA hA').inter (measurableSet_eq_fun hB hB')).inter
      (hfm.measurable InjRep_C_measurable.compl)
  have hGc : volume (InjRep_G f g)ᶜ = 0 := by
    refine measure_mono_null (t := {z | ¬ g (f z) = z} ∪ f ⁻¹' InjRep_C) ?_
      (measure_union_null (ae_iff.1 hgf)
        (hfm.quasiMeasurePreserving.preimage_null InjRep_C_null))
    intro z hz
    by_cases h : g (f z) = z
    · right
      by_contra hc
      exact hz (InjRep_mem_G h hc)
    · left; exact h
  have hΨG : ∀ z ∈ InjRep_G f g, InjRep_Psi f g z = f z := fun z hz => by
    simp only [InjRep_Psi, if_pos hz]
  have hΨG' : ∀ z ∉ InjRep_G f g, InjRep_Psi f g z = InjRep_j z := fun z hz => by
    simp only [InjRep_Psi, if_neg hz]
  have hΨm : Measurable (InjRep_Psi f g) := by
    show Measurable fun z => if z ∈ InjRep_G f g then f z else InjRep_j z
    exact Measurable.ite hGm hfm.measurable InjRep_j_measurable
  have hae : ∀ᵐ z ∂volume, z ∈ InjRep_G f g := mem_ae_iff.2 hGc
  have hΨf : InjRep_Psi f g =ᵐ[volume] f := hae.mono hΨG
  refine ⟨InjRep_Psi f g, ⟨hΨm, by rw [Measure.map_congr hΨf]; exact hfm.map_eq⟩, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a ∈ InjRep_G f g <;> by_cases hb : b ∈ InjRep_G f g
    · rw [hΨG a ha, hΨG b hb] at hab
      calc a = g (f a) := (InjRep_G_inv ha).symm
        _ = g (f b) := by rw [hab]
        _ = b := InjRep_G_inv hb
    · rw [hΨG a ha, hΨG' b hb] at hab
      exact absurd (by rw [hab]; exact InjRep_j_mem b) (InjRep_G_C ha)
    · rw [hΨG' a ha, hΨG b hb] at hab
      exact absurd (by rw [← hab]; exact InjRep_j_mem a) (InjRep_G_C hb)
    · rw [hΨG' a ha, hΨG' b hb] at hab
      exact InjRep_j_injective hab
  · refine measure_mono_null ?_ hGc
    intro z hz hzG
    exact hz (hΨG z hzG)
  · refine measure_mono_null (t := InjRep_C ∪ f '' (InjRep_G f g)ᶜ) ?_
      (measure_union_null InjRep_C_null (hfn _ hGc))
    intro y hy
    rw [mem_symmDiff] at hy
    rcases hy with ⟨⟨z, hz, rfl⟩, hy⟩ | ⟨⟨z, hz, rfl⟩, hy⟩
    · by_cases hzG : z ∈ InjRep_G f g
      · exact (hy ⟨z, hz, (hΨG z hzG).symm⟩).elim
      · left; rw [hΨG' z hzG]; exact InjRep_j_mem z
    · by_cases hzG : z ∈ InjRep_G f g
      · exact (hy ⟨z, hz, hΨG z hzG⟩).elim
      · right; exact ⟨z, hzG, rfl⟩

/-- **`InjectiveRepair`** (`Main.lean`). -/
theorem injectiveRepair : InjectiveRepair := fun ms hv =>
  InjRep_repair (InjRep_compose ms hv) (stripes 1)

end TwoThirds
