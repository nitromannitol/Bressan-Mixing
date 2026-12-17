import TwoThirds.Sec4_Exterior

/-!
# Replacing the shifts of a vertical exchange

Each shift of the ideal compression program comes from a finish on part of its reserve.
At the checkpoint between the two shifts, the ordinary moves preserve the reserves.
The replacement therefore agrees with the ideal program almost everywhere off them,
and has the same rigid shift on the right of the span.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- A measure-preserving map that fixes a region almost everywhere keeps its complement
invariant almost everywhere. The same statement will be used at each checkpoint. -/
theorem Sec4_stays_outside {E : Set TwoTorus} (hE : MeasurableSet E) {f : TwoTorus → TwoTorus}
    (hf : MeasurePreserving f volume volume) (hfix : ∀ᵐ z, z ∈ E → f z = z) :
    ∀ᵐ z, z ∉ E → f z ∉ E := by
  have hsub : E ≤ᵐ[volume] f ⁻¹' E := hfix.mono fun z hz h => by
    change f z ∈ E
    rwa [hz h]
  have he := ae_eq_of_ae_subset_of_measure_ge hsub
    (hf.measure_preimage hE.nullMeasurableSet).le hE.nullMeasurableSet (measure_ne_top _ _)
  filter_upwards [he] with z hz h
  change (z ∈ E) = (f z ∈ E) at hz
  rw [← hz]
  exact h

/-- Agreement of two realized stages off the reserves persists when they are composed. -/
theorem Sec4_compose_off_reserves {E : Set TwoTorus} {f f' g g' : TwoTorus → TwoTorus}
    (hm : MeasurePreserving f volume volume)
    (hf : ∀ᵐ z, z ∉ E → f' z = f z)
    (hstay : ∀ᵐ z, z ∉ E → f z ∉ E)
    (hg : ∀ᵐ z, z ∉ E → g' z = g z) :
    ∀ᵐ z, z ∉ E → g' (f' z) = g (f z) := by
  filter_upwards [hf, hstay, hm.quasiMeasurePreserving.ae hg] with z hz hsz hgz h
  rw [hz h, hgz (hsz h)]

/-- A replacement finish has the map of the ideal tail shift at every point to the
left or the right of the whole reserve. -/
theorem Sec4_Exterior.eq_tail_shift {a b x y d : ℝ} {ms : List Move}
    (he : Sec4_Exterior x y d ms) (hb₀ : 0 ≤ b)
    (ha : a ≤ x) (hay : a ≤ b) (hy : y ≤ b) {z : TwoTorus}
    (h0 : 0 < rep z.1) (hz : rep z.1 < a ∨ b < rep z.1) :
    compose ms z = (Move.shift b 1 d).map z := by
  cases hz with
  | inl h =>
    have hnot : z ∉ column b 1 := Edge_not_mem_column hb₀ le_rfl (Or.inl ⟨h0, lt_of_lt_of_le h hay⟩)
    rw [he.1 z h0 (lt_of_lt_of_le h ha)]
    simp [Move.map, hnot]
  | inr h =>
    have hmem : z ∈ column b 1 := ⟨rep z.1, ⟨h.le, (rep_mem z.1).2.le⟩, coe_rep _⟩
    rw [he.2 z (lt_of_le_of_lt hy h)]
    simp [Move.map, hmem]

private theorem Sec4_shift_first (a b d : ℝ) (z : TwoTorus) :
    ((Move.shift a b d).map z).1 = z.1 := by
  classical
  by_cases h : z ∈ column a b <;> simp [Move.map, h, down]

/-- Substitute the two actual finish sequences for the two ideal shifts of an exchange.
Here `E` includes the reserves and boundary lines. The ordinary moves need to preserve
their interiors only at the two shift checkpoints. -/
theorem Sec4_replace_vertical_exchange {E : Set TwoTorus} (hE : MeasurableSet E)
    (hhorizontal : ∀ z w : TwoTorus, z.1 = w.1 → (z ∈ E ↔ w ∈ E))
    {a b x₁ y₁ x₂ y₂ θ H : ℝ}
    (hb₀ : 0 ≤ b) (hab : a ≤ b) (hx₁ : a ≤ x₁) (hx₂ : a ≤ x₂)
    (hy₁ : y₁ ≤ b) (hy₂ : y₂ ≤ b)
    (hout : ∀ z ∉ E, 0 < rep z.1 ∧ (rep z.1 < a ∨ b < rep z.1))
    {first inner last : List Move}
    (hfirst : Sec4_Exterior x₁ y₁ θ first) (hlast : Sec4_Exterior x₂ y₂ (H - θ) last)
    (hinnerValid : ∀ μ ∈ inner, μ.Valid)
    (hinner : ∀ᵐ z, z ∈ E → compose inner z = z) :
    ∀ᵐ z, z ∉ E →
      compose ((first ++ inner) ++ last) z =
        compose ((([Move.shift b 1 θ]) ++ inner) ++ [Move.shift b 1 (H - θ)]) z := by
  let sh : TwoTorus → TwoTorus := (Move.shift b 1 θ).map
  have hsh : MeasurePreserving sh volume volume := (shift_aeBij b 1 θ).1
  have hstay := Sec4_stays_outside hE (compose_aeBij' inner hinnerValid).1 hinner
  filter_upwards [hsh.quasiMeasurePreserving.ae hstay] with z hinside hz
  have hs : sh z ∉ E := fun h =>
    hz ((hhorizontal (sh z) z (Sec4_shift_first b 1 θ z)).mp h)
  have hw := hout (compose inner (sh z)) (hinside hs)
  have h₁ := hfirst.eq_tail_shift hb₀ hx₁ hab hy₁ (hout z hz).1 (hout z hz).2
  have h₂ := hlast.eq_tail_shift hb₀ hx₂ hab hy₂ hw.1 hw.2
  simp only [compose_append, compose_cons, compose_nil]
  rw [h₁]
  exact h₂

end TwoThirds
