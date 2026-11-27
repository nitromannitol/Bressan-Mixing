import Bressan.TwoDirectionsStretchSampling
import Bressan.TwoDirectionsBasic
import Bressan.TurnsStep1

/-! # Convergence of words with sampled profiles

A sampled shear converges at a moving input whenever the limiting transverse
coordinate is a continuity point of its profile. A turn is continuous off the
four lines through the sides of its rectangle. Every prefix preserves area. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology
namespace Bressan.TwoDirections.Stretch

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

local instance : NullSingletonClass (volume : Measure UnitAddCircle) where
  measure_singleton z := by
    rw [← (UnitAddCircle.measurePreserving_mk 0).measure_preimage (measurableSet_singleton z).nullMeasurableSet,
      Measure.restrict_apply (AddCircle.measurable_mk' (measurableSet_singleton z))]
    apply Set.Subsingleton.measure_zero
    intro x hx y hy
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ioc hx.2 hy.2).mp
    exact (show (x:UnitAddCircle) = z from hx.1).trans (show (y:UnitAddCircle) = z from hy.1).symm

private theorem tendsto_grid {u : ℕ → ℝ} {x : ℝ} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (⌊(n+1:ℝ) * u n⌋ : ℝ) / (n+1)) atTop (𝓝 x) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n : ℕ => u n - 1/(n+1:ℝ)) atTop (𝓝 x) by
      simpa using hu.sub tendsto_one_div_add_atTop_nhds_zero_nat) hu
  · intro n
    apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).2
    have h := Int.lt_floor_add_one (((n:ℝ)+1)*u n)
    field_simp
    rw [mul_comm (u n) _]
    linarith
  · intro n
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).2
    linarith [Int.floor_le (((n:ℝ)+1)*u n)]

private theorem profile_continuity {g : ℝ → ℝ} (hg : (Turns.Move.shear g).Valid) :
    ∀ᵐ x : UnitAddCircle ∂volume, x ≠ 0 ∧ ContinuousAt g (Turns.Step1.rep 0 x) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := hg.2.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  let S := Icc (0:ℝ) 1
  have good (v : ℝ → ℝ) (hv : MonotoneOn v S) :
      ∀ᵐ x : UnitAddCircle ∂volume, ContinuousWithinAt v S (Turns.Step1.rep 0 x) := by
    have hn := (hv.countable_not_continuousWithinAt.image ((↑) : ℝ → UnitAddCircle)).ae_notMem volume
    filter_upwards [hn] with x hx
    by_contra hc
    have hm := Turns.Step1.rep_mem 0 x
    apply hx
    exact ⟨_, ⟨⟨hm.1, by simpa using hm.2.le⟩,hc⟩, Turns.Step1.coe_rep 0 x⟩
  filter_upwards [volume.ae_ne (0:UnitAddCircle), good p hp, good q hq] with x hx h₁ h₂
  have hm := Turns.Step1.rep_mem 0 x
  have hpos : 0 < Turns.Step1.rep 0 x := lt_of_le_of_ne hm.1 (by
    intro he
    apply hx
    rw [← Turns.Step1.coe_rep 0 x, ← he]
    rfl)
  exact ⟨hx,(h₁.sub h₂).continuousAt (Icc_mem_nhds hpos (by simpa using hm.2))⟩

private theorem profile_limit {g : ℝ → ℝ} {f : ℕ → StepProfile}
    (hf : ∀ n (x : ℝ), (f n).value x = g (⌊(n+1:ℝ)*x⌋ / (n+1:ℝ)))
    {x : UnitAddCircle} (hx : x ≠ 0 ∧ ContinuousAt g (Turns.Step1.rep 0 x))
    {u : ℕ → UnitAddCircle} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => ((f n).value (Turns.Step1.rep 0 (u n)) : UnitAddCircle))
      atTop (𝓝 (g (Turns.Step1.rep 0 x) : UnitAddCircle)) := by
  have hrep := ((continuous_subtype_val.continuousAt.comp
    (AddCircle.continuousAt_equivIco 1 0 (by simpa using hx.1))).tendsto).comp hu
  simp_rw [hf]
  exact (AddCircle.continuous_mk' 1).continuousAt.tendsto.comp
    (hx.2.tendsto.comp (tendsto_grid hrep))

private theorem side_membership (a s : ℝ) {x : UnitAddCircle} (ha : x ≠ (a:UnitAddCircle))
    (hb : x ≠ (a+s:ℝ)) {u : ℕ → UnitAddCircle} (hu : Tendsto u atTop (𝓝 x)) :
    ∀ᶠ n in atTop, (Turns.Step1.rep a (u n) ∈ Ioo a (a+s) ↔ Turns.Step1.rep a x ∈ Ioo a (a+s)) := by
  have hv : Tendsto (fun n => Turns.Step1.rep a (u n)) atTop (𝓝 (Turns.Step1.rep a x)) :=
    ((continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 a ha)).tendsto).comp hu
  have hne (t : ℝ) (h : x ≠ (t:UnitAddCircle)) : Turns.Step1.rep a x ≠ t := by
    intro he
    apply h
    rw [← Turns.Step1.coe_rep a x, he]
  have hlo : a < Turns.Step1.rep a x :=
    lt_of_le_of_ne (Turns.Step1.rep_mem a x).1 (hne a ha).symm
  rcases (hne (a+s) hb).lt_or_gt with h | h
  · filter_upwards [hv.eventually (Ioo_mem_nhds hlo h)] with n hn
    exact iff_of_true hn ⟨hlo,h⟩
  · filter_upwards [hv.eventually (Ioi_mem_nhds h)] with n hn
    exact iff_of_false (fun hm => (not_lt_of_ge hn.le) hm.2) (fun hm => (not_lt_of_ge h.le) hm.2)

private theorem turn_limit (a b s t : ℝ) (k : Turns.TurnKind) (hv : (Turns.Move.turn a b s t k).Valid) :
    ∀ᵐ z : Turns.TwoTorus ∂volume, ∀ u : ℕ → Turns.TwoTorus, Tendsto u atTop (𝓝 z) →
      Tendsto (fun n => (Turns.Move.turn a b s t k).map (u n)) atTop
        (𝓝 ((Turns.Move.turn a b s t k).map z)) := by
  have h₁ : MeasurePreserving (@Prod.fst UnitAddCircle UnitAddCircle) volume volume := measurePreserving_fst
  have h₂ : MeasurePreserving (@Prod.snd UnitAddCircle UnitAddCircle) volume volume := measurePreserving_snd
  filter_upwards [h₁.quasiMeasurePreserving.ae (volume.ae_ne (a:UnitAddCircle)),
    h₁.quasiMeasurePreserving.ae (volume.ae_ne ((a+s:ℝ):UnitAddCircle)),
    h₂.quasiMeasurePreserving.ae (volume.ae_ne (b:UnitAddCircle)),
    h₂.quasiMeasurePreserving.ae (volume.ae_ne ((b+t:ℝ):UnitAddCircle))] with z ha hs hb ht
  intro u hu
  have hmem : ∀ᶠ n in atTop, (u n ∈ Turns.rect a b s t ↔ z ∈ Turns.rect a b s t) := by
    filter_upwards [side_membership a s ha hs hu.fst_nhds, side_membership b t hb ht hu.snd_nhds] with n hx hy
    simpa only [Turns.Step1.mem_rect_iff hv.1.2 hv.2.1.2] using and_congr hx hy
  let c : Turns.TwoTorus := (((a+s/2:ℝ):UnitAddCircle),((b+t/2:ℝ):UnitAddCircle))
  have hrot : Continuous (k.rotate c) := by cases k <;> unfold Turns.TurnKind.rotate <;> fun_prop
  by_cases hz : z ∈ Turns.rect a b s t
  · have h' := (hrot.tendsto z).comp hu
    simp only [Turns.Move.map, if_pos hz]
    apply h'.congr'
    filter_upwards [hmem] with n hn
    simp [hn.mpr hz,c]
  · simp only [Turns.Move.map, if_neg hz]
    apply hu.congr'
    filter_upwards [hmem] with n hn
    rw [if_neg (show u n ∉ Turns.rect a b s t from fun hm => hz (hn.mp hm))]

private theorem sample_move (m : Move) (hm : m.Valid) :
    ∃ w : ℕ → StepMove, (∀ n, (w n).Valid) ∧ (∀ n, (w n).toMove.turnCost = m.turnCost) ∧
      (∀ n, (w n).variation ≤ m.shearCost) ∧
      ∀ᵐ z ∂volume, ∀ u : ℕ → Turns.TwoTorus, Tendsto u atTop (𝓝 z) →
        Tendsto (fun n => (w n).toMove.map (u n)) atTop (𝓝 (m.map z)) := by
  rcases m with ((⟨a,b,s,t,k⟩ | g) | g)
  · exact ⟨fun _ => .turn a b s t k, fun _ => hm, fun _ => rfl, fun _ => le_rfl, turn_limit _ _ _ _ _ hm⟩
  · choose f hc hf using exists_grid_profile hm
    refine ⟨fun n => .shear (.vertical (f n)), fun _ => trivial, fun _ => rfl, hc, ?_⟩
    have h₁ : MeasurePreserving (@Prod.fst UnitAddCircle UnitAddCircle) volume volume := measurePreserving_fst
    filter_upwards [h₁.quasiMeasurePreserving.ae (profile_continuity hm)] with z hz
    intro u hu
    exact hu.fst_nhds.prodMk_nhds (hu.snd_nhds.add (profile_limit hf hz hu.fst_nhds))
  · choose f hc hf using exists_grid_profile hm
    refine ⟨fun n => .shear (.horizontal (f n)), fun _ => trivial, fun _ => rfl, hc, ?_⟩
    have h₂ : MeasurePreserving (@Prod.snd UnitAddCircle UnitAddCircle) volume volume := measurePreserving_snd
    filter_upwards [h₂.quasiMeasurePreserving.ae (profile_continuity hm)] with z hz
    intro u hu
    exact (hu.fst_nhds.add (profile_limit hf hz hu.snd_nhds)).prodMk_nhds hu.snd_nhds

private theorem sample_word (ms : List Move) (hms : ∀ m ∈ ms, m.Valid) :
    ∃ w : ℕ → List StepMove, (∀ n, ∀ m ∈ w n, m.Valid) ∧
      (∀ n, totalTurnCost (w n) = turnCost ms) ∧ (∀ n, totalVariation (w n) ≤ shearCost ms) ∧
      ∀ᵐ z ∂volume, ∀ u : ℕ → Turns.TwoTorus, Tendsto u atTop (𝓝 z) →
        Tendsto (fun n => compose ((w n).map StepMove.toMove) (u n)) atTop (𝓝 (compose ms z)) := by
  induction ms with
  | nil => exact ⟨fun _ => [], by simp, by simp [totalTurnCost], fun _ => le_rfl,
      ae_of_all _ fun _ _ h => h⟩
  | cons m ms ih =>
    have hm := hms m List.mem_cons_self
    obtain ⟨v,hv,ht,hv',hl⟩ := sample_move m hm
    obtain ⟨w,hw,hr,hσ,hc⟩ := ih (fun m' hm' => hms m' (List.mem_cons_of_mem m hm'))
    refine ⟨fun n => v n :: w n, ?_, ?_, ?_, ?_⟩
    · intro n m' hm'
      rcases List.mem_cons.mp hm' with rfl | h
      exacts [hv n, hw n _ h]
    · intro n
      exact congrArg₂ (· + ·) (ht n) (hr n)
    · intro n
      exact add_le_add (hv' n) (hσ n)
    · filter_upwards [hl,(Move.measurePreserving hm).quasiMeasurePreserving.ae hc] with z h₁ h₂
      intro u hu
      exact h₂ _ (h₁ u hu)

/-- Almost every initial point has a convergent sequence of sampled trajectories. -/
theorem exists_approximate_word (ms : List Move) (hms : ∀ m ∈ ms, m.Valid) :
    ∃ w : ℕ → List StepMove, (∀ n, ∀ m ∈ w n, m.Valid) ∧
      (∀ n, totalTurnCost (w n) = turnCost ms) ∧ (∀ n, totalVariation (w n) ≤ shearCost ms) ∧
      ∀ᵐ z ∂volume, Tendsto (fun n => compose ((w n).map StepMove.toMove) z) atTop
        (𝓝 (compose ms z)) := by
  obtain ⟨w,hw,ht,hv,hc⟩ := sample_word ms hms
  exact ⟨w,hw,ht,hv,hc.mono fun z hz => hz (fun _ => z) tendsto_const_nhds⟩

end Bressan.TwoDirections.Stretch
