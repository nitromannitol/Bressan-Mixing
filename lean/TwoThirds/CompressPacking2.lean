import TwoThirds.CompressPacking

/-!
# Lemma 3.2, the packing: periodic rows and the composition of the rounds (`.tex` line 366)

* Rows of pieces whose index list is closed under the shift by one period are invariant under the
  moves by multiples of `H` (`Compress_rows_up`); this discharges the hypotheses of
  `Compress_halving`.
* With `θ = H - d`, the right pieces of the vertical exchange, in true coordinates, are the right
  pieces at the heights of the lower rectangles (`Compress_rows_down`), so a round is the 3-cycle of
  `.tex` line 366 (`Compress_packStep_cycle`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-! ## Periodic rows -/

theorem Compress_up_mem {c x y w t : ℝ} {z : TwoTorus} :
    up c z ∈ rect x (y + c) w t ↔ z ∈ rect x y w t := by
  rw [← Compress_mem_down, Compress_down_up]

theorem Compress_up_neg (c : ℝ) (z : TwoTorus) : up (-c) z = down c z := by
  refine Prod.ext rfl ?_
  simp [up, down, sub_eq_add_neg]

theorem Compress_up_zero (z : TwoTorus) : up 0 z = z := by
  simp [up]

theorem Compress_rect_sub_one (x y w t : ℝ) : rect x (y - 1) w t = rect x y w t := by
  have e : ∀ q : ℝ, ((q - 1 : ℝ) : UnitAddCircle) = (q : UnitAddCircle) := fun q => by
    rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
  ext z
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    refine ⟨(p, q + 1), ⟨hp, by linarith [hq.1], by linarith [hq.2]⟩, ?_⟩
    show ((p : UnitAddCircle), ((q + 1 : ℝ) : UnitAddCircle)) = ((p : UnitAddCircle), (q : UnitAddCircle))
    rw [← e (q + 1), add_sub_cancel_right]
  · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    refine ⟨(p, q - 1), ⟨hp, by linarith [hq.1], by linarith [hq.2]⟩, ?_⟩
    show ((p : UnitAddCircle), ((q - 1 : ℝ) : UnitAddCircle)) = ((p : UnitAddCircle), (q : UnitAddCircle))
    rw [e q]

theorem Compress_modK {k a K : ℕ} (hk : k < K) (ha : a ≤ K) :
    ((k + a) % K = k + a ∧ k + a < K) ∨ ((k + a) % K = k + a - K ∧ K ≤ k + a) := by
  rcases lt_or_ge (k + a) K with h | h
  · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
  · refine Or.inr ⟨?_, h⟩
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

/-- Rows whose index list is closed under `k ↦ (k + a) % K` are mapped into themselves by the move
up by `a u`, when `K u = 1`. -/
theorem Compress_rows_shift {b u y₀ : ℝ} {a K : ℕ} {ks : List ℕ} (hK : (K : ℝ) * u = 1)
    (haK : a ≤ K) (hlt : ∀ k ∈ ks, k < K) (hcl : ∀ k ∈ ks, (k + a) % K ∈ ks) {w : TwoTorus}
    (hw : w ∈ Compress_rows b u y₀ u ks) : up (a * u) w ∈ Compress_rows b u y₀ u ks := by
  obtain ⟨k, hk, hz⟩ := hw
  refine ⟨(k + a) % K, hcl k hk, ?_⟩
  have h1 : up (a * u) w ∈ rect b (y₀ + k * u + a * u) u u := Compress_up_mem.2 hz
  rcases Compress_modK (hlt k hk) haK with ⟨e, -⟩ | ⟨e, hle⟩
  · have : rect b (y₀ + ((k + a : ℕ) : ℝ) * u) u u = rect b (y₀ + k * u + a * u) u u := by
      congr 1
      push_cast
      ring
    rw [e, this]
    exact h1
  · have : rect b (y₀ + ((k + a - K : ℕ) : ℝ) * u) u u = rect b (y₀ + k * u + a * u) u u := by
      rw [← Compress_rect_sub_one b (y₀ + k * u + a * u)]
      congr 1
      rw [Nat.cast_sub hle]
      push_cast
      linear_combination (-1 : ℝ) * hK
    rw [e, this]
    exact h1

/-- Rows whose index list (in `[0, K)`) is closed under the shifts by one period
`Hu` forward and backward are invariant under the moves by multiples of `H = Hu u`. -/
theorem Compress_rows_up {b u y₀ H : ℝ} {Hu K : ℕ} {ks : List ℕ} (hHu : (Hu : ℝ) * u = H)
    (hK : (K : ℝ) * u = 1) (hHK : Hu ≤ K) (hlt : ∀ k ∈ ks, k < K)
    (hcl : ∀ k ∈ ks, (k + Hu) % K ∈ ks) (hcl' : ∀ k ∈ ks, (k + (K - Hu)) % K ∈ ks) (j : ℤ)
    (w : TwoTorus) :
    up (j * H) w ∈ Compress_rows b u y₀ u ks ↔ w ∈ Compress_rows b u y₀ u ks := by
  set R := Compress_rows b u y₀ u ks
  have hd : ∀ z, up (((K - Hu : ℕ) : ℝ) * u) z = up (-H) z := fun z => by
    refine Prod.ext rfl ?_
    simp only [up]
    congr 1
    rw [Nat.cast_sub hHK, sub_mul, hK, hHu, AddCircle.coe_sub, AddCircle.coe_period,
      AddCircle.coe_neg, zero_sub]
  have hup : ∀ z ∈ R, up H z ∈ R := fun z hz => by
    have := Compress_rows_shift hK hHK hlt hcl hz
    rwa [hHu] at this
  have hdn : ∀ z ∈ R, up (-H) z ∈ R := fun z hz => by
    rw [← hd]
    exact Compress_rows_shift hK (Nat.sub_le K Hu) hlt hcl' hz
  have h1 : ∀ z, up H z ∈ R ↔ z ∈ R := fun z => ⟨fun h => by
    have := hdn _ h
    rwa [Compress_up_up, neg_add_cancel, Compress_up_zero] at this, hup z⟩
  have h2 : ∀ z, up (-H) z ∈ R ↔ z ∈ R := fun z => ⟨fun h => by
    have := hup _ h
    rwa [Compress_up_up, add_neg_cancel, Compress_up_zero] at this, hdn z⟩
  revert w
  refine Int.induction_on j (fun w => by simp [up]) (fun n ih w => ?_) (fun n ih w => ?_)
  · have e : ((((n : ℤ) + 1 : ℤ)) : ℝ) * H = H + ((n : ℤ) : ℝ) * H := by push_cast; ring
    rw [e, ← Compress_up_up]
    exact (h1 _).trans (ih w)
  · have e : (((-(n : ℤ) - 1 : ℤ)) : ℝ) * H = -H + ((-(n : ℤ) : ℤ) : ℝ) * H := by
      push_cast; ring
    rw [e, ← Compress_up_up]
    exact (h2 _).trans (ih w)

/-! ## The 3-cycle -/

/-- With `θ = H - d`, the right pieces of the vertical exchange at the heights
`y₀ + d + k u` in the moved coordinates are, in true coordinates, the right pieces at the heights
`y₀ + k u`, for rows invariant under the move by `-H`. -/
theorem Compress_rows_down {α u y₀ d H : ℝ} {ks : List ℕ}
    (hper : ∀ w, up (-H) w ∈ Compress_rows α u y₀ u ks ↔ w ∈ Compress_rows α u y₀ u ks) :
    {w | down (H - d) w ∈ Compress_rows α u (y₀ + d) u ks} = Compress_rows α u y₀ u ks := by
  ext w
  have e : ∀ k : ℕ, down (H - d) w ∈ rect α (y₀ + d + k * u) u u ↔
      up (-H) w ∈ rect α (y₀ + k * u) u u := fun k => by
    rw [Compress_mem_down, Compress_up_neg, Compress_mem_down,
      show y₀ + d + (k : ℝ) * u + (H - d) = y₀ + k * u + H by ring]
  show (∃ k ∈ ks, down (H - d) w ∈ rect α (y₀ + d + k * u) u u) ↔ w ∈ Compress_rows α u y₀ u ks
  rw [← hper w]
  exact exists_congr fun k => and_congr_right fun _ => e k

/-- A packing round with `θ = H - d` and periodic rows: the upper left pieces `A` are exchanged
with the lower right pieces `R` (by `(u + g, H - d) ≡ (u + g, -d)` modulo `H`), then `R` with the
pieces `L` at distance `2u + g` to its left. So `A → L`, `R → A`, `L → R`: the 3-cycle of `.tex`
line 366, which moves the upper rectangle next to the lower one. -/
theorem Compress_packStep_cycle {α g u y₀ d H : ℝ} {ks : List ℕ}
    (hper : ∀ w, up (-H) w ∈ Compress_rows α u y₀ u ks ↔ w ∈ Compress_rows α u y₀ u ks) :
    Compress_packStep α g u y₀ d (H - d) ks =
      exchange (Compress_rows (α - g - 2 * u) u y₀ u ks) (Compress_rows α u y₀ u ks)
          (pt (2 * u + g) 0) ∘
        exchange (Compress_rows (α - g - u) u (y₀ + d) u ks) (Compress_rows α u y₀ u ks)
          (pt (u + g) 0 + ((0 : UnitAddCircle), ((H - d : ℝ) : UnitAddCircle))) := by
  unfold Compress_packStep
  rw [Compress_rows_down hper]

end TwoThirds
