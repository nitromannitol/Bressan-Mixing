import TwoThirds.Sec4_ColumnSwap
import TwoThirds.Sec4_SwapModel
import TwoThirds.Sec4_GatherGeometry

/-!
# Placing finished reserves at the recut center

A full-column exchange moves a finished reserve of width `g` into its
neighboring slot and carries that slot's ordinary color back to the reserve.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column)

theorem Sec4_placeReserve (h21 : lemma_2_1_statement) {k t : ℕ} (hk : 5 ≤ k)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a + Par.g k t ≤ b) (hb : b + Par.g k t ≤ 1) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧ totalCost ms ≤ 20 * (b - a) ∧
      Sec4_Exterior a (b + Par.g k t) 0 ms ∧
      ∀ (X P Q : Set TwoTorus),
        (∀ z w : TwoTorus, z.2 = w.2 → (z ∈ P ↔ w ∈ P)) →
        (∀ z w : TwoTorus, z.2 = w.2 → (z ∈ Q ↔ w ∈ Q)) →
        AgreeOn X P (column a (a + Par.g k t)) →
        AgreeOn X Q (column b (b + Par.g k t)) →
        AgreeOn (compose ms '' X) Q (column a (a + Par.g k t)) ∧
        AgreeOn (compose ms '' X) P (column b (b + Par.g k t)) ∧
        AgreeOn (compose ms '' X) X (column a (a + Par.g k t) ∪ column b (b + Par.g k t))ᶜ := by
  have hN := Sec4_g_inv_nat (k := k) (t := t) hk
  have hg := Sec4_g_pos k t
  have he : a + (b - a) = b := by ring
  obtain ⟨ms, hv, hc, hext, h⟩ :=
    Sec4_swap_full_columns h21 hg hN (show Par.g k t ≤ b - a by linarith) ha (by rwa [he])
  rw [he] at hext h
  exact ⟨ms, hv, hc, hext, fun X P Q hP hQ hl hr =>
    Sec4_swapColumn_color hg.le hab ha hb hP hQ (h X) hl hr⟩

end TwoThirds
