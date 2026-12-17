import TwoThirds.ReserveRun
import TwoThirds.Sec4_GatherExchange

/-! ## Comparing actual moves with the artificial shifts away from reserves -/

noncomputable section
open Set MeasureTheory
namespace TwoThirds
open Superexponential (TwoTorus column)

variable {edge p : Fin 2 → ℝ} {lo hi g : ℝ} {k J t : ℕ}

theorem ReserveZone.sub (g : ℝ) (edge : Fin 2 → ℝ) (i : Fin 2) :
    column (edge i - g) (edge i) ⊆ ReserveZone edge g := by
  fin_cases i
  · exact subset_union_left
  · exact subset_union_right

theorem ReserveZone.measurable (edge : Fin 2 → ℝ) (g : ℝ) :
    MeasurableSet (ReserveZone edge g) :=
  (measurableSet_column _ _).union (measurableSet_column _ _)

theorem ReserveLayout.interior (h : ReserveLayout g lo hi edge) :
    ∀ᵐ z : TwoTorus, z ∈ ReserveZone edge g → rep z.1 ∈ ReserveOpen edge g := by
  have one : ∀ i, ∀ᵐ z : TwoTorus, z ∈ column (edge i - g) (edge i) →
      rep z.1 ∈ Ioo (edge i - g) (edge i) := by
    intro i
    rw [ae_iff]
    refine measure_mono_null ?_ (volume_lines
      (F := {(↑(edge i - g) : UnitAddCircle), ↑(edge i)}) (G := ∅)
        ((finite_singleton _).insert _) finite_empty)
    intro z hz
    left
    by_contra hout
    apply hz
    rintro ⟨x, ⟨hx, hx'⟩, ex⟩
    have hl : edge i - g < x := hx.lt_of_ne fun e => hout (Or.inl (ex.symm.trans (congrArg _ e.symm)))
    have hr : x < edge i := hx'.lt_of_ne fun e => hout (Or.inr (ex.symm.trans (congrArg _ e)))
    rw [← ex, rep_coe_of_mem ⟨(h.nonneg.trans (h.left i)).trans hx,
      hr.trans_le ((h.right i).trans h.top)⟩]
    exact ⟨hl, hr⟩
  filter_upwards [one 0, one 1] with z h₀ h₁ hz
  exact Or.imp h₀ h₁ hz

/-- The a.e. fixed set is invariant in both directions by preservation of its finite measure. -/
theorem reserve_fixed {f : TwoTorus → TwoTorus} (hf : AeBij f) {E : Set TwoTorus}
    (hm : MeasurableSet E) (hfix : ∀ᵐ z, z ∈ E → f z = z) :
    (∀ᵐ z, z ∉ E → f z ∉ E) ∧ ∀ X, AgreeOn (f '' X) X E := by
  have hout := Sec4_stays_outside hm hf.1 hfix
  refine ⟨hout, fun X => ?_⟩
  have key : ∀ᵐ z, f z ∈ E → f z = z := by
    filter_upwards [hout, hfix] with z ho hi he
    exact hi (by by_contra h; exact ho h he)
  apply Edge_agree_of_ae
  have bad := hf.2 _ (ae_iff.mp key)
  have good : ∀ᵐ w, w ∉ f '' {z | ¬(f z ∈ E → f z = z)} := by
    simpa only [ae_iff, not_not, setOf_mem_eq] using bad
  filter_upwards [good, hfix] with w hw hw' he
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h : f z = z := by
      by_contra hne
      exact hw ⟨z, fun h => hne (h he), rfl⟩
    rwa [h]
  · exact fun h => ⟨w, h, hw' he⟩

theorem ReserveEffect.append {E : Set TwoTorus} {a b ma mb : List Move}
    (ha : ReserveEffect E a ma) (hb : ReserveEffect E b mb) (hv : ∀ μ ∈ a, μ.Valid) :
    ReserveEffect E (a ++ b) (ma ++ mb) := by
  filter_upwards [ha, (compose_aeBij' a hv).1.quasiMeasurePreserving.ae hb] with z h h' hz
  obtain ⟨e, he⟩ := h hz
  obtain ⟨e', he'⟩ := h' he
  rw [compose_append, compose_append, ← e]
  exact ⟨e', he'⟩

theorem ReserveEffect.finish {x y θ : ℝ} {ms : List Move}
    (h : ReserveLayout g lo hi edge) (hg : 0 ≤ g) (i : Fin 2) (hx : edge i - g ≤ x) (hy : y ≤ edge i)
    (he : Sec4_Exterior x y θ ms) :
    ReserveEffect (ReserveZone edge g) ms [.shift (edge i) 1 θ] := by
  have hpos : ∀ᵐ z : TwoTorus, 0 < rep z.1 := by
    rw [ae_iff]
    refine measure_mono_null ?_ (volume_lines (F := {(0 : UnitAddCircle)}) (G := ∅)
      (finite_singleton _) finite_empty)
    intro z hz
    have e := le_antisymm (le_of_not_gt hz) (rep_mem z.1).1
    left
    change z.1 = 0
    rw [← coe_rep z.1, e, AddCircle.coe_zero]
  filter_upwards [hpos] with z hz hout
  have hn : z ∉ column (edge i - g) (edge i) := fun h' => hout (ReserveZone.sub g edge i h')

  have ho : rep z.1 < edge i - g ∨ edge i < rep z.1 := by
    by_contra! h'
    exact hn ⟨_, h', coe_rep _⟩
  have hb := h.nonneg.trans (h.left i)
  have eq := he.eq_tail_shift (by linarith : 0 ≤ edge i) hx (by linarith) hy hz ho
  refine ⟨eq, ?_⟩
  rw [eq]
  by_cases hin : z ∈ column (edge i) 1
  · simp only [Move.map, if_pos hin]
    exact hout
  · simpa only [Move.map, if_neg hin] using hout

end TwoThirds
