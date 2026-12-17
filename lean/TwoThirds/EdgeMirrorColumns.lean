import TwoThirds.EdgeCoverActual
import TwoThirds.EdgeStep3Program

/-! # The ordinary columns and their paired grid indices -/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column)

theorem Edge_grid_natural {s x : ℝ} (hs : 0 < s)
    (hx : 0 ≤ x) (h : Edge_onGrid s x) : ∃ i : ℕ, x = (i : ℝ) * s := by
  obtain ⟨a, ha⟩ := h
  have h0 : (0 : ℝ) ≤ (a : ℝ) := nonneg_of_mul_nonneg_left (ha ▸ hx) hs
  have hi : (0 : ℤ) ≤ a := by exact_mod_cast h0
  have hi' : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hi
  exact ⟨a.toNat, by rwa [hi']⟩

theorem Edge_agree_aligned_column {e a b : ℝ} {N : ℕ} {X Y : Set TwoTorus}
    (he : 0 < e) (hN : (N : ℝ) * (e / 2) = 1) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (ga : Edge_onGrid (e / 2) a) (gb : Edge_onGrid (e / 2) b)
    (h : ∀ i j : ℕ, a ≤ (i : ℝ) * (e / 2) → (i : ℝ) * (e / 2) + e / 2 ≤ b →
      i < N → j < N → AgreeOn X Y (Edge_tile e i j)) :
    AgreeOn X Y (column a b) := by
  obtain ⟨lo, rfl⟩ := Edge_grid_natural (half_pos he) ha ga
  obtain ⟨hi, rfl⟩ := Edge_grid_natural (half_pos he) (ha.trans hab) gb
  have hhi : hi ≤ N := by
    rw [← hN] at hb
    exact_mod_cast (le_of_mul_le_mul_right hb (half_pos he))
  apply Edge_agree_grid_column he hN hhi
  intro i j hil hih hj
  have h1 : (lo : ℝ) ≤ i := by exact_mod_cast hil
  have h2 : (i : ℝ) + 1 ≤ hi := by exact_mod_cast (Nat.succ_le_of_lt hih)
  apply h i j (mul_le_mul_of_nonneg_right h1 (half_pos he).le) _ (hih.trans_le hhi) hj
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h2 (half_pos he).le

theorem Edge_mirror_parts {k t center N : ℕ} {κ : ℝ}
    (he : 0 < Par.e k t)
    (hc : (center : ℝ) * (Par.e k t / 2) = κ + Par.w k t / 2)
    (hN : (N : ℝ) * (Par.e k t / 2) = 1)
    (ha : 0 ≤ κ + Par.w k t / 2 - Par.rho k t / 4)
    (hb : κ + Par.w k t / 2 + Par.rho k t / 4 ≤ 1) :
    (∀ i : ℕ, Edge_partL k t κ (i * (Par.e k t / 2)) →
      i ≤ 2 * center - 1 ∧ i < N ∧ 2 * center - 1 - i < N ∧
      Edge_partR k t κ ((2 * center - 1 - i : ℕ) * (Par.e k t / 2))) ∧
    (∀ i : ℕ, Edge_partR k t κ (i * (Par.e k t / 2)) →
      i ≤ 2 * center - 1 ∧ i < N ∧ 2 * center - 1 - i < N ∧
      Edge_partL k t κ ((2 * center - 1 - i : ℕ) * (Par.e k t / 2))) := by
  let s := Par.e k t / 2
  let w := Par.w k t
  let ρ := Par.rho k t
  let C := 2 * center - 1
  have hs : 0 < s := half_pos he
  have hw : 0 < w := Edge_w_pos k t
  have hρ : 0 < ρ := by dsimp [ρ]; rw [Edge_rho_eq, Edge_m_eq]; positivity
  change 0 ≤ κ + w / 2 - ρ / 4 at ha
  change κ + w / 2 + ρ / 4 ≤ 1 at hb
  have h0 : 0 < center := by
    by_contra! h
    have h' : center = 0 := by omega
    simp [h'] at hc
    linarith
  have hC : (C : ℝ) * s = 2 * κ + w - s := by
    dsimp [C]
    rw [Nat.cast_sub (by omega)]
    push_cast
    change (2 * (center : ℝ) - 1) * s = _
    linear_combination 2 * hc
  have bnd (i : ℕ) (hl : (i : ℝ) * s + s ≤ κ + w / 2 + ρ / 4) : i < N := by
    have hlt : (i : ℝ) * s < 1 := by linarith
    rw [← hN] at hlt
    exact_mod_cast (lt_of_mul_lt_mul_right hlt hs.le)
  have index (i : ℕ) (hl : (i : ℝ) * s + s ≤ κ + w / 2 + ρ / 4) : i ≤ C := by
    have hlt : (i : ℝ) * s ≤ (C : ℝ) * s := by linarith
    exact_mod_cast (le_of_mul_le_mul_right hlt hs)
  have mate (i : ℕ) (hi : i ≤ C) :
      ((C - i : ℕ) : ℝ) * s = 2 * κ + w - s - (i : ℝ) * s := by
    rw [Nat.cast_sub hi, sub_mul, hC]
  constructor
  · intro i hi
    change κ + w / 2 - ρ / 4 ≤ (i : ℝ) * s ∧ (i : ℝ) * s + s ≤ κ - w at hi
    rcases hi with ⟨hl, hr⟩
    have h1 := index i (by linarith only [hr, hw, hρ])
    have hm := mate i h1
    exact ⟨h1, bnd i (by linarith only [hr, hw, hρ]), bnd (C - i) (by linarith only [hm, hl]),
      ⟨by change κ + 2 * w ≤ ((C - i : ℕ) : ℝ) * s; linarith only [hm, hr],
        by change ((C - i : ℕ) : ℝ) * s + s ≤ κ + w / 2 + ρ / 4; linarith only [hm, hl]⟩⟩
  · intro i hi
    change κ + 2 * w ≤ (i : ℝ) * s ∧ (i : ℝ) * s + s ≤ κ + w / 2 + ρ / 4 at hi
    rcases hi with ⟨hl, hr⟩
    have h1 := index i hr
    have hm := mate i h1
    exact ⟨h1, bnd i hr, bnd (C - i) (by linarith only [hm, hl, hw, hρ]),
      ⟨by change κ + w / 2 - ρ / 4 ≤ ((C - i : ℕ) : ℝ) * s; linarith only [hm, hr],
        by change ((C - i : ℕ) : ℝ) * s + s ≤ κ - w; linarith only [hm, hl]⟩⟩

end TwoThirds
