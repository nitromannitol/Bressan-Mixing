import TwoThirds.EdgeTraceReady
import TwoThirds.EdgeExchangeMeasure
import TwoThirds.InjRepair

/-! # Conservation of same-color pairs along the Step 2 trace -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

/-- The region is unchanged by vertical translations. Completed swaps carry
it to itself and repeat in height by `s`. -/
def EdgeAction.ColorSafe (k t : ℕ) (s : ℝ) (E : Set TwoTorus) : EdgeAction → Prop
  | .swap A B d =>
    MeasurableSet A ∧ MeasurableSet B ∧ Disjoint A B ∧
      (∀ z ∈ A, z + d ∈ B) ∧ (∀ z ∈ B, z - d ∈ A) ∧
      (∀ z, up s z ∈ A ↔ z ∈ A) ∧ (∀ z, up s z ∈ B ↔ z ∈ B) ∧
      (∀ z, exchange A B d z ∈ E ↔ z ∈ E)
  | .finish x n => 0 ≤ x ∧ x + Par.e k t * n < 1

theorem Edge_measure_of_agree_pullback {X Y E : Set TwoTorus} {f g : TwoTorus → TwoTorus}
    (h : AgreeOn X (f ⁻¹' Y) E) (hE : ∀ z, f z ∈ E ↔ z ∈ E)
    (hf : MeasurePreserving f volume volume) (hg : MeasurePreserving g volume volume)
    (hinv : Function.RightInverse g f) :
    volume (X ∩ E) = volume (Y ∩ E) := by
  have hsets : (X ∩ E : Set TwoTorus) =ᵐ[volume] f ⁻¹' (Y ∩ E) := by
    filter_upwards [Edge_ae_of_agree h] with z hz
    apply propext
    change (z ∈ X ∧ z ∈ E) ↔ (f z ∈ Y ∧ f z ∈ E)
    rw [hE z]
    exact and_congr_left hz
  rw [measure_congr hsets, Edge_measure_preimage_inverse hf hg hinv]

theorem Edge_finTarget_agree_center {k J t n : ℕ} {x : ℝ} {Y : Set TwoTorus}
    (hx : 0 ≤ x) (hy : x + Par.e k t * n < 1) :
    AgreeOn (Edge_finTarget k J t n x Y) (Par.F k J) (column x (x + Par.e k t * n)) := by
  refine Edge_agree_of_eq_on fun z hz => ?_
  have hbounds := (mem_column_iff hx hy z).1 hz
  simp only [Edge_finTarget, mem_setOf_eq]
  constructor
  · rintro (hl | hr | hc)
    · exact (not_lt_of_ge hbounds.1 hl.2.1).elim
    · exact (not_lt_of_ge hbounds.2 hr.1).elim
    · exact hc.2
  · exact fun hzF => Or.inr (Or.inr ⟨hz, hzF⟩)

/-- An admissible Step 2 action transports the same-color pairs without
changing their total area in a region built from whole columns. -/
theorem EdgeAction.sameColor_volume {k J t : ℕ} {s : ℝ} {E X : Set TwoTorus} {op : EdgeAction}
    (hE : ∀ d z, up d z ∈ E ↔ z ∈ E)
    (hp : ∀ z, up s z ∈ stripes (Par.e k t) ↔ z ∈ stripes (Par.e k t))
    (hf : ∀ z, up s z ∈ Par.F k J ↔ z ∈ Par.F k J)
    (hready : op.Ready k t X) (hsafe : op.ColorSafe k t s E) :
    volume (Edge_sameColor s (op.image k J t X) ∩ E) = volume (Edge_sameColor s X ∩ E) := by
  cases op with
  | swap A B d =>
    obtain ⟨hA, hB, hdis, hAB, hBA, hTA, hTB, hloc⟩ := hsafe
    have hmp := Edge_exchange_measurePreserving hA hB hdis hAB hBA
    exact Edge_sameColor_volume (hE s) (Edge_agree_of_eq_on fun _ _ => Iff.rfl)
      (fun z _ => Edge_exchange_up hTA hTB z) hloc hmp hmp (Edge_exchange_invol hAB hBA hdis)
  | finish x n =>
    obtain ⟨hx, hy⟩ := hsafe
    let d := Par.V k * (Par.e k t * n) / 2
    let y := x + Par.e k t * n
    have hxy : x ≤ y := by
      have he : 0 ≤ Par.e k t := by simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; positivity
      exact le_add_of_nonneg_right (mul_nonneg he (Nat.cast_nonneg _))
    have hleft : AgreeOn (Edge_finTarget k J t n x X) X {z | 0 < rep z.1 ∧ rep z.1 < x} :=
      Edge_agree_of_eq_on (fun z hz => Edge_finTarget_left hx hy hz.1 hz.2)
    have hright : AgreeOn (Edge_finTarget k J t n x X) {z | up d z ∈ X} {z | y < rep z.1} :=
      Edge_agree_of_eq_on (fun z hz => Edge_finTarget_right hx hy hz)
    have h :=
      Edge_fin_sameColor hx hxy hy hp hf hready (Edge_finTarget_agree_center hx hy) hleft hright
    have hregion (z : TwoTorus) : (Move.shift y 1 (-d)).map z ∈ E ↔ z ∈ E := by
      classical
      simp only [Move.map]
      split
      · simpa only [down, up, AddCircle.coe_neg, sub_neg_eq_add] using hE d z
      · rfl
    exact Edge_measure_of_agree_pullback (Edge_agree_mono h (subset_univ E)) hregion
      (shift_aeBij y 1 (-d)).1 (shift_aeBij y 1 d).1 (InjRep_shift_inv y 1 d)

theorem Edge_trace_model_sameColor_volume {k J t : ℕ} {s : ℝ} {E X : Set TwoTorus} {ops : List EdgeAction}
    (hE : ∀ d z, up d z ∈ E ↔ z ∈ E)
    (hp : ∀ z, up s z ∈ stripes (Par.e k t) ↔ z ∈ stripes (Par.e k t))
    (hf : ∀ z, up s z ∈ Par.F k J ↔ z ∈ Par.F k J)
    (hready : Edge_trace_ready k J t ops X) (hsafe : ∀ op ∈ ops, op.ColorSafe k t s E) :
    volume (Edge_sameColor s (Edge_trace k J t ops X) ∩ E) = volume (Edge_sameColor s X ∩ E) := by
  induction ops generalizing X with
  | nil => rfl
  | cons op ops ih =>
    have htail : ∀ a ∈ ops, a.ColorSafe k t s E := fun a ha => hsafe a (List.mem_cons_of_mem _ ha)
    have hnext := hready.2
    refine Eq.trans ?_ (EdgeAction.sameColor_volume hE hp hf hready.1 (hsafe op List.mem_cons_self))
    apply ih <;> assumption

theorem Edge_trace_sameColor_volume {k J t : ℕ} {s : ℝ} {E X Z : Set TwoTorus} {ops : List EdgeAction}
    (hE : ∀ d z, up d z ∈ E ↔ z ∈ E)
    (hp : ∀ z, up s z ∈ stripes (Par.e k t) ↔ z ∈ stripes (Par.e k t))
    (hf : ∀ z, up s z ∈ Par.F k J ↔ z ∈ Par.F k J)
    (h : Edge_trace_matches k J t ops X Z) (hsafe : ∀ op ∈ ops, op.ColorSafe k t s E) :
    volume (Edge_sameColor s Z ∩ E) = volume (Edge_sameColor s X ∩ E) := by
  have hagree := Edge_sameColor_congr (hE s) (Edge_agree_mono h.2 (subset_univ E))
  have hsets : (Edge_sameColor s Z ∩ E : Set TwoTorus) =ᵐ[volume]
      (Edge_sameColor s (Edge_trace k J t ops X) ∩ E : Set TwoTorus) := by
    filter_upwards [Edge_ae_of_agree hagree] with z hz
    apply propext
    exact and_congr_left hz
  rw [measure_congr hsets, Edge_trace_model_sameColor_volume hE hp hf h.1 hsafe]

end TwoThirds
