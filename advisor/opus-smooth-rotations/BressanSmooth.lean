import Mathlib

/-!
# Bressan counterexample — smooth realization of rotations, strip exchanges and cyclic shifts

Formalization of the rotation/rearrangement part of §"Realization and cost" of
*A counterexample to Bressan's mixing conjecture* (Bou-Rabee–Cooperman).  The plane is `ℝ × ℝ` with
Lebesgue measure `volume`.  The spatial cost of a field `u` is `∫ |Du|`, where `|Du|` is
`entrySum (fderiv ℝ u x)`, the sum of the absolute values of the four Jacobian entries; it
dominates the operator norm (`norm_le_entrySum`) and the Frobenius norm
(`frobenius_le_entrySum`).  For an autonomous field run for time `T` the action
`∫₀ᵀ ∫ |Du|` is `T · ∫ |Du|`.

## Paper ↔ Lean

* `H_p(x,y) = ½ (x^{2p}+y^{2p})^{1/p}`, `K_p = {H_p < 1/2}`: `Hp`, `Kp`.
  Homogeneity `Hp_smul`, fourfold symmetry `Hp_rot90`, `K_p ⊆ (-1,1)²` (`Kp_subset_square`),
  `|(-1,1)² \ K_p| ≤ 4/p` (`volume_square_diff_Kp_le`), `|{H_p < E}| = 2E|K_p|` (`volume_Hp_lt`).
* Explicit first/second partial derivatives (`dHx`, …, `hasDerivAt_dHx_x`, …), convexity in the form
  `∂ₓₓH, ∂_yyH ≥ 0`, `2|∂ₓ∂_yH| ≤ ΔH` (`dHxx_nonneg`, `two_abs_dHxy_le`), `|∇H_p| ≤ √(2H_p)`
  (`abs_dHx_le_Np`), Euler's identity (`euler_Hp`).
* Cutoff `G(H_p)` with `G' = g` (`Profile`): field `rotField p g = g(H_p)(-∂_yH_p, ∂ₓH_p)`,
  which is the Hamiltonian field `(-∂_y(G∘H_p), ∂ₓ(G∘H_p))` (`rotField_hamiltonian`),
  smooth (`contDiff_rotField`), compactly supported in `K_p` (`hasCompactSupport_rotField`,
  `tsupport_rotField_subset`), divergence free (`divergence_rotField`).
* **Uniform cost** (`lintegral_entrySum_fderiv_rotField_le`): `∫ |Dv| ≤ 32 ∫ |g'|` for every
  `p ≥ 1` and every admissible `g` — uniform in `p` and in the thinness of the discarded energy
  bands (proof: integration by parts on lines, `|∂ₓH| ≤ 1` on the support, the substitution
  `E = H_p(x,y)`, Tonelli).  Explicit profile with `∫|g'| = 2`: `integral_abs_deriv_bumpProfile`.
* **Exact rotation** of the explicit flow `flow` (`hasDerivAt_flow`, unique: `eq_flow_of_hasDerivAt`;
  group law `flow_add`; bijective `flow_bijective`; **area preserving** `measurePreserving_flow`):
  on levels where `g = 1`, time `T_p = τ(π/2)` gives the quarter-turn (`flow_Tq_of_g_eq_one`),
  time `-T_p` the clockwise quarter-turn (`flow_neg_Tq_of_g_eq_one`), time `2T_p` the half-turn
  (`flow_two_Tq_of_g_eq_one`); `T_p ∈ (0, π]` (`Tq_pos`, `Tq_le_pi`).  The proof uses the angular
  ODE `θ' = 2 g(E) f(θ)`, `f(θ) = H_p(cos θ, sin θ)`, which is π/2-periodic.
* Packaged statements:
  - `smooth_quarterTurn_square` — square `(-1,1)²`, all three rotations, error area `< δ`,
    `∫|Dv| ≤ 64`.
  - `smooth_halfTurn_rect` — rectangle `(a,b)×(c,d)`, half-turn, `∫|Du| ≤ 16 max(b-a,d-c)²`
    (affine conjugation multiplies the cost by at most `det · cond = max(s₁,s₂)²`,
    `lintegral_entrySum_conjField_le`).
  - `smooth_quarterTurn_square'` — square `(a,a+s)×(c,c+s)`, both quarter-turns, `∫|Du| ≤ 16 s²`.
  - `smooth_stripExchange_row` — exchange of `L` and `H` in one row by four smooth half-turns,
    total `∫|Du| ≤ 64 max(b-a,d-c)²`.
  - `smooth_cyclicShiftX`, `smooth_cyclicShiftY` — horizontal/vertical cyclic shifts by three
    smooth half-turns, total `≤ 48 max(b-a,d-c)²`, uniformly in the shift.
* Exact rearrangement identities: `halfTurns_eq_stripExchange`, `halfTurns_eq_cyclicShiftX`,
  `halfTurns_eq_cyclicShiftY` (and a.e. versions), `quarterTurn_quarterTurn`, `quarterTurnCW_quarterTurn`; the ideal half-turn
  preserves area (`measurePreserving_halfTurn`).

All results are proved from Mathlib without `sorry` or additional axioms.
-/

noncomputable section
open Set MeasureTheory
open scoped Classical

namespace BressanSmooth

/-- Version-neutral form of `if_pos` (avoids deprecation churn across Lean releases). -/
theorem ite_pos' {p : Prop} [Decidable p] (h : p) {α : Sort*} {x y : α} :
    (if p then x else y) = x := by simp [h]

/-- Version-neutral form of `if_neg`. -/
theorem ite_neg' {p : Prop} [Decidable p] (h : ¬p) {α : Sort*} {x y : α} :
    (if p then x else y) = y := by simp [h]

/-! ## Part A. Exact rectangle rearrangements -/

section Rearrangements

variable {a b c d w s m : ℝ}

/-- The open rectangle `(a,b) × (c,d)`. -/
def rect (a b c d : ℝ) : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d

lemma mem_rect {z : ℝ × ℝ} : z ∈ rect a b c d ↔ a < z.1 ∧ z.1 < b ∧ c < z.2 ∧ z.2 < d := by
  simp [rect, and_assoc]

/-- The half-turn of the open rectangle `(a,b)×(c,d)` about its centre, extended by the
identity off the rectangle. -/
def halfTurn (a b c d : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if z ∈ rect a b c d then (a + b - z.1, c + d - z.2) else z

lemma halfTurn_of_mem {z : ℝ × ℝ} (h : z ∈ rect a b c d) :
    halfTurn a b c d z = (a + b - z.1, c + d - z.2) := ite_pos' h

lemma halfTurn_of_not_mem {z : ℝ × ℝ} (h : z ∉ rect a b c d) : halfTurn a b c d z = z :=
  ite_neg' h

lemma halfTurn_mem {z : ℝ × ℝ} (h : z ∈ rect a b c d) : halfTurn a b c d z ∈ rect a b c d := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_rect.1 h
  rw [halfTurn_of_mem h]
  exact mem_rect.2 ⟨by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith,
    by dsimp only; linarith⟩

/-- The half-turn is an involution. -/
lemma halfTurn_halfTurn (z : ℝ × ℝ) : halfTurn a b c d (halfTurn a b c d z) = z := by
  by_cases h : z ∈ rect a b c d
  · rw [halfTurn_of_mem (halfTurn_mem h), halfTurn_of_mem h]
    ext <;> dsimp only <;> ring
  · rw [halfTurn_of_not_mem h, halfTurn_of_not_mem h]

/-- The counterclockwise quarter-turn of the open square `(a,a+s)×(c,c+s)` about its centre,
extended by the identity off the square.  In the notation of the paper (square
`[e-4R,e) × [b,b+4R)`), the point `(x,y)` goes to `(e-(y-b), b+x-(e-4R))`. -/
def quarterTurn (a c s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if z ∈ rect a (a + s) c (c + s) then (a + c + s - z.2, c - a + z.1) else z

lemma quarterTurn_of_mem {z : ℝ × ℝ} (h : z ∈ rect a (a + s) c (c + s)) :
    quarterTurn a c s z = (a + c + s - z.2, c - a + z.1) := ite_pos' h

lemma quarterTurn_of_not_mem {z : ℝ × ℝ} (h : z ∉ rect a (a + s) c (c + s)) :
    quarterTurn a c s z = z := ite_neg' h

lemma quarterTurn_mem {z : ℝ × ℝ} (h : z ∈ rect a (a + s) c (c + s)) :
    quarterTurn a c s z ∈ rect a (a + s) c (c + s) := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_rect.1 h
  rw [quarterTurn_of_mem h]
  exact mem_rect.2 ⟨by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith,
    by dsimp only; linarith⟩

/-- Paper's formula: the quarter-turn of the square `[e-4R,e) × [b0,b0+4R)` sends `(x,y)` to
`(e-(y-b0), b0+x-(e-4R))`. -/
lemma quarterTurn_paper_formula (e R b0 : ℝ) {z : ℝ × ℝ}
    (h : z ∈ rect (e - 4 * R) (e - 4 * R + 4 * R) b0 (b0 + 4 * R)) :
    quarterTurn (e - 4 * R) b0 (4 * R) z = (e - (z.2 - b0), b0 + z.1 - (e - 4 * R)) := by
  rw [quarterTurn_of_mem h]; ext <;> dsimp only <;> ring

/-- Two quarter-turns of a square make its half-turn. -/
lemma quarterTurn_quarterTurn (z : ℝ × ℝ) :
    quarterTurn a c s (quarterTurn a c s z) = halfTurn a (a + s) c (c + s) z := by
  by_cases h : z ∈ rect a (a + s) c (c + s)
  · rw [quarterTurn_of_mem (quarterTurn_mem h), quarterTurn_of_mem h, halfTurn_of_mem h]
    ext <;> dsimp only <;> ring
  · rw [quarterTurn_of_not_mem h, quarterTurn_of_not_mem h, halfTurn_of_not_mem h]

/-- The exchange of the two strips `(a,a+w)` and `(b-w,b)` of the row `(c,d)` by horizontal
translations; the middle gap `(a+w,b-w)` and everything else is fixed. -/
def stripExchange (a b w c d : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if c < z.2 ∧ z.2 < d then
    if a < z.1 ∧ z.1 < a + w then (z.1 + (b - a - w), z.2)
    else if b - w < z.1 ∧ z.1 < b then (z.1 - (b - a - w), z.2)
    else z
  else z

/-- **Strip exchange by four half-turns** (paper, §Realization and cost).  In a row `(c,d)`,
a half-turn of the whole rectangle spanned by `L = (a,a+w)`, the gap and `H = (b-w,b)`, followed
by half-turns of the three resulting subrectangles, exchanges `L` and `H` by pure horizontal
translations, fixes the gap and restores `y`.  The identity holds off the two vertical lines
`x = a+w`, `x = b-w`. -/
theorem halfTurns_eq_stripExchange (hw : 0 ≤ w) (hgap : a + w ≤ b - w) (z : ℝ × ℝ)
    (h1 : z.1 ≠ a + w) (h2 : z.1 ≠ b - w) :
    halfTurn a (a + w) c d (halfTurn (a + w) (b - w) c d (halfTurn (b - w) b c d
      (halfTurn a b c d z))) = stripExchange a b w c d z := by
  obtain ⟨x, y⟩ := z
  dsimp only at h1 h2
  by_cases hy : c < y ∧ y < d
  swap
  · have hn : ∀ p q : ℝ, ((p, y) : ℝ × ℝ) ∉ rect p q c d := fun p q hm =>
      hy ⟨(mem_rect.1 hm).2.2.1, (mem_rect.1 hm).2.2.2⟩
    have hn' : ∀ p q : ℝ, ((x, y) : ℝ × ℝ) ∉ rect p q c d := fun p q hm =>
      hy ⟨(mem_rect.1 hm).2.2.1, (mem_rect.1 hm).2.2.2⟩
    rw [halfTurn_of_not_mem (hn' _ _), halfTurn_of_not_mem (hn' _ _), halfTurn_of_not_mem (hn' _ _),
      halfTurn_of_not_mem (hn' _ _)]
    simp [stripExchange, hy]
  obtain ⟨hy1, hy2⟩ := hy
  have hyc : c < c + d - y := by linarith
  have hyd : c + d - y < d := by linarith
  unfold stripExchange
  rw [ite_pos' ⟨hy1, hy2⟩]
  -- case analysis on the position of `x`
  rcases le_or_gt x a with hxa | hxa
  · -- left of the row rectangle: everything fixes the point
    have n0 : ((x, y) : ℝ × ℝ) ∉ rect a b c d := fun hm => by
      have := (mem_rect.1 hm).1; dsimp only at this; linarith
    have n1 : ((x, y) : ℝ × ℝ) ∉ rect (b - w) b c d := fun hm => by
      have := (mem_rect.1 hm).1; dsimp only at this; linarith
    have n2 : ((x, y) : ℝ × ℝ) ∉ rect (a + w) (b - w) c d := fun hm => by
      have := (mem_rect.1 hm).1; dsimp only at this; linarith
    have n3 : ((x, y) : ℝ × ℝ) ∉ rect a (a + w) c d := fun hm => by
      have := (mem_rect.1 hm).1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n0, halfTurn_of_not_mem n1, halfTurn_of_not_mem n2,
      halfTurn_of_not_mem n3, ite_neg' (by intro h; linarith [h.1]), ite_neg' (by intro h; linarith [h.1])]
  rcases le_or_gt b x with hxb | hxb
  · have n0 : ((x, y) : ℝ × ℝ) ∉ rect a b c d := fun hm => by
      have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    have n1 : ((x, y) : ℝ × ℝ) ∉ rect (b - w) b c d := fun hm => by
      have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    have n2 : ((x, y) : ℝ × ℝ) ∉ rect (a + w) (b - w) c d := fun hm => by
      have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    have n3 : ((x, y) : ℝ × ℝ) ∉ rect a (a + w) c d := fun hm => by
      have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n0, halfTurn_of_not_mem n1, halfTurn_of_not_mem n2,
      halfTurn_of_not_mem n3, ite_neg' (by intro h; linarith [h.2]), ite_neg' (by intro h; linarith [h.2])]
  have m0 : ((x, y) : ℝ × ℝ) ∈ rect a b c d := mem_rect.2 ⟨hxa, hxb, hy1, hy2⟩
  rw [halfTurn_of_mem m0]
  dsimp only
  rcases lt_or_gt_of_ne h1 with hL | hL
  · -- `x ∈ L = (a, a+w)`: lands in `H`, is turned back, and is translated right
    have m1 : ((a + b - x, c + d - y) : ℝ × ℝ) ∈ rect (b - w) b c d :=
      mem_rect.2 ⟨by dsimp only; linarith, by dsimp only; linarith, hyc, hyd⟩
    rw [halfTurn_of_mem m1]
    dsimp only
    have n2 : ((b - w + b - (a + b - x), c + d - (c + d - y)) : ℝ × ℝ) ∉ rect (a + w) (b - w) c d :=
      fun hm => by have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n2]
    have n3 : ((b - w + b - (a + b - x), c + d - (c + d - y)) : ℝ × ℝ) ∉ rect a (a + w) c d :=
      fun hm => by have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n3, ite_pos' ⟨hxa, hL⟩]
    ext <;> dsimp only <;> ring
  rcases lt_or_gt_of_ne h2 with hG | hG
  · -- `x` in the gap: turned twice inside the gap
    have n1 : ((a + b - x, c + d - y) : ℝ × ℝ) ∉ rect (b - w) b c d :=
      fun hm => by have := (mem_rect.1 hm).1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n1]
    have m2 : ((a + b - x, c + d - y) : ℝ × ℝ) ∈ rect (a + w) (b - w) c d :=
      mem_rect.2 ⟨by dsimp only; linarith, by dsimp only; linarith, hyc, hyd⟩
    rw [halfTurn_of_mem m2]
    dsimp only
    have n3 : ((a + w + (b - w) - (a + b - x), c + d - (c + d - y)) : ℝ × ℝ) ∉ rect a (a + w) c d :=
      fun hm => by have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n3, ite_neg' (by intro h; linarith [h.2]),
      ite_neg' (by intro h; linarith [h.1])]
    ext <;> dsimp only <;> ring
  · -- `x ∈ H = (b-w, b)`: lands in `L`, is turned back, and is translated left
    have n1 : ((a + b - x, c + d - y) : ℝ × ℝ) ∉ rect (b - w) b c d :=
      fun hm => by have := (mem_rect.1 hm).1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n1]
    have n2 : ((a + b - x, c + d - y) : ℝ × ℝ) ∉ rect (a + w) (b - w) c d :=
      fun hm => by have := (mem_rect.1 hm).1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n2]
    have m3 : ((a + b - x, c + d - y) : ℝ × ℝ) ∈ rect a (a + w) c d :=
      mem_rect.2 ⟨by dsimp only; linarith, by dsimp only; linarith, hyc, hyd⟩
    rw [halfTurn_of_mem m3, ite_neg' (by intro h; linarith [h.2]), ite_pos' ⟨hG, hxb⟩]
    ext <;> dsimp only <;> ring

/-- The cyclic shift of the row interval `(a,b)` (inside the row `(c,d)`) moving `(a,m)` to the
right end and `(m,b)` to the left end, i.e. `x ↦ x + (b - m)` taken cyclically mod `b - a`. -/
def cyclicShiftX (a b m c d : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if c < z.2 ∧ z.2 < d then
    if a < z.1 ∧ z.1 < m then (z.1 + (b - m), z.2)
    else if m < z.1 ∧ z.1 < b then (z.1 - (m - a), z.2)
    else z
  else z

/-- **Cyclic shift by three half-turns** (paper, §Realization and cost): a half-turn of the whole
rectangle followed by half-turns of the two subrectangles `(a, a+b-m)` and `(a+b-m, b)` exchanges
the order of `(a,m)` and `(m,b)` by translations and preserves `y`; valid off the line `x = m`. -/
theorem halfTurns_eq_cyclicShiftX (ham : a ≤ m) (hmb : m ≤ b) (z : ℝ × ℝ) (hz : z.1 ≠ m) :
    halfTurn a (a + b - m) c d (halfTurn (a + b - m) b c d (halfTurn a b c d z)) =
      cyclicShiftX a b m c d z := by
  obtain ⟨x, y⟩ := z
  dsimp only at hz
  by_cases hy : c < y ∧ y < d
  swap
  · have hn' : ∀ p q : ℝ, ((x, y) : ℝ × ℝ) ∉ rect p q c d := fun p q hm =>
      hy ⟨(mem_rect.1 hm).2.2.1, (mem_rect.1 hm).2.2.2⟩
    rw [halfTurn_of_not_mem (hn' _ _), halfTurn_of_not_mem (hn' _ _), halfTurn_of_not_mem (hn' _ _)]
    simp [cyclicShiftX, hy]
  obtain ⟨hy1, hy2⟩ := hy
  have hyc : c < c + d - y := by linarith
  have hyd : c + d - y < d := by linarith
  unfold cyclicShiftX
  rw [ite_pos' ⟨hy1, hy2⟩]
  rcases le_or_gt x a with hxa | hxa
  · have n0 : ((x, y) : ℝ × ℝ) ∉ rect a b c d := fun hm => by
      have := (mem_rect.1 hm).1; dsimp only at this; linarith
    have n1 : ((x, y) : ℝ × ℝ) ∉ rect (a + b - m) b c d := fun hm => by
      have := (mem_rect.1 hm).1; dsimp only at this; linarith
    have n2 : ((x, y) : ℝ × ℝ) ∉ rect a (a + b - m) c d := fun hm => by
      have := (mem_rect.1 hm).1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n0, halfTurn_of_not_mem n1, halfTurn_of_not_mem n2,
      ite_neg' (by intro h; linarith [h.1]), ite_neg' (by intro h; linarith [h.1])]
  rcases le_or_gt b x with hxb | hxb
  · have n0 : ((x, y) : ℝ × ℝ) ∉ rect a b c d := fun hm => by
      have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    have n1 : ((x, y) : ℝ × ℝ) ∉ rect (a + b - m) b c d := fun hm => by
      have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    have n2 : ((x, y) : ℝ × ℝ) ∉ rect a (a + b - m) c d := fun hm => by
      have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n0, halfTurn_of_not_mem n1, halfTurn_of_not_mem n2,
      ite_neg' (by intro h; linarith [h.2]), ite_neg' (by intro h; linarith [h.2])]
  have m0 : ((x, y) : ℝ × ℝ) ∈ rect a b c d := mem_rect.2 ⟨hxa, hxb, hy1, hy2⟩
  rw [halfTurn_of_mem m0]
  dsimp only
  rcases lt_or_gt_of_ne hz with hL | hL
  · have m1 : ((a + b - x, c + d - y) : ℝ × ℝ) ∈ rect (a + b - m) b c d :=
      mem_rect.2 ⟨by dsimp only; linarith, by dsimp only; linarith, hyc, hyd⟩
    rw [halfTurn_of_mem m1]
    dsimp only
    have n2 : ((a + b - m + b - (a + b - x), c + d - (c + d - y)) : ℝ × ℝ) ∉
        rect a (a + b - m) c d :=
      fun hm => by have := (mem_rect.1 hm).2.1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n2, ite_pos' ⟨hxa, hL⟩]
    ext <;> dsimp only <;> ring
  · have n1 : ((a + b - x, c + d - y) : ℝ × ℝ) ∉ rect (a + b - m) b c d :=
      fun hm => by have := (mem_rect.1 hm).1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n1]
    have m2 : ((a + b - x, c + d - y) : ℝ × ℝ) ∈ rect a (a + b - m) c d :=
      mem_rect.2 ⟨by dsimp only; linarith, by dsimp only; linarith, hyc, hyd⟩
    rw [halfTurn_of_mem m2, ite_neg' (by intro h; linarith [h.2]), ite_pos' ⟨hL, hxb⟩]
    ext <;> dsimp only <;> ring

/-- Vertical lines are Lebesgue-null in the plane. -/
lemma volume_vertical_line (k : ℝ) : volume {z : ℝ × ℝ | z.1 = k} = 0 := by
  have : {z : ℝ × ℝ | z.1 = k} = ({k} : Set ℝ) ×ˢ (univ : Set ℝ) := by
    ext z; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- The strip exchange identity holds almost everywhere. -/
theorem halfTurns_ae_eq_stripExchange (hw : 0 ≤ w) (hgap : a + w ≤ b - w) :
    (fun z => halfTurn a (a + w) c d (halfTurn (a + w) (b - w) c d (halfTurn (b - w) b c d
      (halfTurn a b c d z)))) =ᵐ[volume] stripExchange a b w c d := by
  have hnull : volume ({z : ℝ × ℝ | z.1 = a + w} ∪ {z : ℝ × ℝ | z.1 = b - w}) = 0 :=
    measure_union_null (volume_vertical_line _) (volume_vertical_line _)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz
  simp only [mem_union, not_or] at hz
  exact halfTurns_eq_stripExchange hw hgap z hz.1 hz.2

/-- The cyclic shift identity holds almost everywhere. -/
theorem halfTurns_ae_eq_cyclicShiftX (ham : a ≤ m) (hmb : m ≤ b) :
    (fun z => halfTurn a (a + b - m) c d (halfTurn (a + b - m) b c d (halfTurn a b c d z))) =ᵐ[volume]
      cyclicShiftX a b m c d := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_vertical_line m)] with z hz
  exact halfTurns_eq_cyclicShiftX ham hmb z hz

end Rearrangements

/-! ## Part B. The Hamiltonian `H_p(x,y) = ½ (x^{2p}+y^{2p})^{1/p}` -/

section Hamiltonian

/-- `s_p(x,y) = x^{2p} + y^{2p}`. -/
def sP (p : ℕ) (z : ℝ × ℝ) : ℝ := z.1 ^ (2 * p) + z.2 ^ (2 * p)

/-- The Hamiltonian of the paper, `H_p(x,y) = ½ (x^{2p} + y^{2p})^{1/p}`. -/
def Hp (p : ℕ) (z : ℝ × ℝ) : ℝ := (1 / 2) * sP p z ^ ((1 : ℝ) / p)

/-- `K_p = {H_p < 1/2}`. -/
def Kp (p : ℕ) : Set (ℝ × ℝ) := {z | Hp p z < 1 / 2}

/-- The `ℓ^{2p}`-norm `N_p = s_p^{1/(2p)}`; we show `H_p = N_p^2 / 2`. -/
def Np (p : ℕ) (z : ℝ × ℝ) : ℝ := sP p z ^ ((1 : ℝ) / (2 * p))

/-- The Euclidean counterclockwise quarter-turn of the plane about the origin. -/
def rot90 (z : ℝ × ℝ) : ℝ × ℝ := (-z.2, z.1)

variable {p : ℕ}

lemma even_pow_nonneg' (x : ℝ) (p : ℕ) : 0 ≤ x ^ (2 * p) := (even_two_mul p).pow_nonneg x

lemma sP_nonneg (p : ℕ) (z : ℝ × ℝ) : 0 ≤ sP p z :=
  add_nonneg (even_pow_nonneg' _ _) (even_pow_nonneg' _ _)

lemma sP_pos (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < sP p z := by
  have : 2 * p ≠ 0 := by omega
  rcases eq_or_ne z.1 0 with h1 | h1
  · have h2 : z.2 ≠ 0 := fun h2 => hz (Prod.ext h1 h2)
    exact add_pos_of_nonneg_of_pos (even_pow_nonneg' _ _) ((even_two_mul p).pow_pos h2)
  · exact add_pos_of_pos_of_nonneg ((even_two_mul p).pow_pos h1) (even_pow_nonneg' _ _)

lemma sP_zero (hp : 0 < p) : sP p 0 = 0 := by
  simp [sP, zero_pow (show 2 * p ≠ 0 by omega)]

lemma Np_nonneg (p : ℕ) (z : ℝ × ℝ) : 0 ≤ Np p z := Real.rpow_nonneg (sP_nonneg p z) _

lemma Np_pos (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < Np p z :=
  Real.rpow_pos_of_pos (sP_pos hp hz) _

lemma Np_pow (hp : 0 < p) (z : ℝ × ℝ) : Np p z ^ (2 * p) = sP p z := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold Np
  rw [← Real.rpow_natCast, ← Real.rpow_mul (sP_nonneg p z)]
  have : (1 : ℝ) / (2 * p) * ((2 * p : ℕ) : ℝ) = 1 := by push_cast; field_simp
  rw [this, Real.rpow_one]

lemma Hp_eq (hp : 0 < p) (z : ℝ × ℝ) : Hp p z = Np p z ^ 2 / 2 := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold Hp Np
  rw [← Real.rpow_natCast, ← Real.rpow_mul (sP_nonneg p z)]
  have : (1 : ℝ) / (2 * p) * ((2 : ℕ) : ℝ) = 1 / p := by push_cast; field_simp
  rw [this]; ring

lemma Hp_nonneg (hp : 0 < p) (z : ℝ × ℝ) : 0 ≤ Hp p z := by
  rw [Hp_eq hp]; positivity

lemma Hp_pos (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < Hp p z := by
  rw [Hp_eq hp]; have := Np_pos hp hz; positivity

lemma Hp_zero (hp : 0 < p) : Hp p 0 = 0 := by
  have hp' : (1 : ℝ) / p ≠ 0 := by
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa using this
  simp only [Hp, sP_zero hp]
  rw [Real.zero_rpow hp']; ring

/-- Uniqueness characterisation of `N_p`. -/
lemma Np_eq_of_pow (hp : 0 < p) {z : ℝ × ℝ} {r : ℝ} (hr : 0 ≤ r) (h : sP p z = r ^ (2 * p)) :
    Np p z = r := by
  rw [← pow_left_inj₀ (Np_nonneg p z) hr (by omega : 2 * p ≠ 0), Np_pow hp, h]

lemma abs_fst_le_Np (hp : 0 < p) (z : ℝ × ℝ) : |z.1| ≤ Np p z := by
  rw [← pow_le_pow_iff_left₀ (abs_nonneg _) (Np_nonneg p z) (by omega : 2 * p ≠ 0), Np_pow hp,
    (even_two_mul p).pow_abs]
  exact le_add_of_nonneg_right (even_pow_nonneg' _ _)

lemma abs_snd_le_Np (hp : 0 < p) (z : ℝ × ℝ) : |z.2| ≤ Np p z := by
  rw [← pow_le_pow_iff_left₀ (abs_nonneg _) (Np_nonneg p z) (by omega : 2 * p ≠ 0), Np_pow hp,
    (even_two_mul p).pow_abs]
  exact le_add_of_nonneg_left (even_pow_nonneg' _ _)

/-- Degree-one homogeneity of `N_p`. -/
lemma Np_smul (hp : 0 < p) (c : ℝ) (z : ℝ × ℝ) : Np p (c • z) = |c| * Np p z := by
  apply Np_eq_of_pow hp (mul_nonneg (abs_nonneg c) (Np_nonneg p z))
  rw [mul_pow, Np_pow hp, (even_two_mul p).pow_abs]
  simp only [sP, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow]
  ring

/-- Degree-two homogeneity of `H_p`: `H_p(c z) = c² H_p(z)`. -/
lemma Hp_smul (hp : 0 < p) (c : ℝ) (z : ℝ × ℝ) : Hp p (c • z) = c ^ 2 * Hp p z := by
  rw [Hp_eq hp, Hp_eq hp, Np_smul hp, mul_pow, sq_abs]; ring

/-- Fourfold rotational symmetry of `s_p`. -/
lemma sP_rot90 (p : ℕ) (z : ℝ × ℝ) : sP p (rot90 z) = sP p z := by
  simp only [sP, rot90, (even_two_mul p).neg_pow]; ring

/-- Fourfold rotational symmetry of `H_p`: `H_p(-y,x) = H_p(x,y)`. -/
lemma Hp_rot90 (p : ℕ) (z : ℝ × ℝ) : Hp p (rot90 z) = Hp p z := by
  simp only [Hp, sP_rot90]

lemma Np_rot90 (p : ℕ) (z : ℝ × ℝ) : Np p (rot90 z) = Np p z := by
  simp only [Np, sP_rot90]

lemma Hp_lt_half_iff (hp : 0 < p) (z : ℝ × ℝ) : Hp p z < 1 / 2 ↔ Np p z < 1 := by
  rw [Hp_eq hp]
  constructor
  · intro h
    by_contra h'
    have h'' := not_lt.mp h'
    nlinarith
  · intro h
    have := Np_nonneg p z
    nlinarith

lemma Hp_le_half_iff (hp : 0 < p) (z : ℝ × ℝ) : Hp p z ≤ 1 / 2 ↔ Np p z ≤ 1 := by
  rw [Hp_eq hp]
  have := Np_nonneg p z
  constructor
  · intro h
    by_contra h'
    have h'' := not_le.mp h'
    nlinarith
  · intro h
    nlinarith

/-- `K_p` lies in the open square `(-1,1)²`. -/
lemma Kp_subset_square (hp : 0 < p) : Kp p ⊆ rect (-1) 1 (-1) 1 := by
  intro z hz
  have hN : Np p z < 1 := (Hp_lt_half_iff hp z).1 hz
  have h1 := abs_fst_le_Np hp z
  have h2 := abs_snd_le_Np hp z
  rw [mem_rect]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [linarith [neg_abs_le z.1]; linarith [le_abs_self z.1];
    linarith [neg_abs_le z.2]; linarith [le_abs_self z.2]]

/-- The side `m_p = 2p/(2p+1)` of a square contained in `K_p`. -/
def innerSide (p : ℕ) : ℝ := (1 + 1 / (2 * p : ℝ))⁻¹

lemma innerSide_pow_le (hp : 0 < p) : innerSide p ^ (2 * p) ≤ 1 / 2 := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have key : 1 + ((2 * p : ℕ) : ℝ) * (1 / (2 * p : ℝ)) ≤ (1 + 1 / (2 * p : ℝ)) ^ (2 * p) :=
    one_add_mul_le_pow (by have : (0 : ℝ) ≤ 1 / (2 * p) := by positivity
                           linarith) _
  have e : ((2 * p : ℕ) : ℝ) * (1 / (2 * p : ℝ)) = 1 := by push_cast; field_simp
  rw [e] at key
  have key' : (2 : ℝ) ≤ (1 + 1 / (2 * p : ℝ)) ^ (2 * p) := by linarith
  unfold innerSide
  rw [inv_pow, show (1 : ℝ) / 2 = 2⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num : (0 : ℝ) < 2) key'

lemma innerSide_pos (hp : 0 < p) : 0 < innerSide p := by
  unfold innerSide; positivity

lemma one_sub_innerSide (hp : 0 < p) : 1 - innerSide p = 1 / (2 * p + 1) := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  unfold innerSide
  field_simp
  ring

/-- The open square `(-m_p, m_p)²` lies in `K_p`. -/
lemma inner_square_subset_Kp (hp : 0 < p) :
    rect (-innerSide p) (innerSide p) (-innerSide p) (innerSide p) ⊆ Kp p := by
  intro z hz
  obtain ⟨h1, h2, h3, h4⟩ := mem_rect.1 hz
  have hm := innerSide_pos hp
  have hx : |z.1| < innerSide p := abs_lt.2 ⟨h1, h2⟩
  have hy : |z.2| < innerSide p := abs_lt.2 ⟨h3, h4⟩
  have hn : 2 * p ≠ 0 := by omega
  have ex : z.1 ^ (2 * p) < innerSide p ^ (2 * p) := by
    rw [← (even_two_mul p).pow_abs]
    exact pow_lt_pow_left₀ hx (abs_nonneg _) hn
  have ey : z.2 ^ (2 * p) < innerSide p ^ (2 * p) := by
    rw [← (even_two_mul p).pow_abs]
    exact pow_lt_pow_left₀ hy (abs_nonneg _) hn
  have hs : sP p z < 1 ^ (2 * p) := by
    rw [one_pow]; unfold sP; linarith [innerSide_pow_le hp]
  show Hp p z < 1 / 2
  rw [Hp_lt_half_iff hp, ← pow_lt_pow_iff_left₀ (Np_nonneg p z) zero_le_one hn, Np_pow hp]
  exact hs

/-- **`K_p` fills the square**: `|(-1,1)² \ K_p| ≤ 4/p`. -/
theorem volume_square_diff_Kp_le (hp : 0 < p) :
    volume (rect (-1) 1 (-1) 1 \ Kp p) ≤ ENNReal.ofReal (4 / p) := by
  set m := innerSide p with hm_def
  have hm := innerSide_pos hp
  have hm1 : m < 1 := by
    have := one_sub_innerSide hp
    have : (0 : ℝ) < 1 / (2 * p + 1) := by positivity
    linarith
  set I : Set ℝ := Ioo (-1 : ℝ) 1 with hI
  set A1 : Set ℝ := Ioc (-1 : ℝ) (-m) with hA1
  set A2 : Set ℝ := Ico m (1 : ℝ) with hA2
  have hsub : rect (-1) 1 (-1) 1 \ Kp p ⊆ ((A1 ×ˢ I ∪ A2 ×ˢ I) ∪ (I ×ˢ A1 ∪ I ×ˢ A2)) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := hz
    obtain ⟨h1, h2, h3, h4⟩ := mem_rect.1 hz1
    have hnot : z ∉ rect (-m) m (-m) m := fun h => hz2 (inner_square_subset_Kp hp h)
    rw [mem_rect] at hnot
    simp only [hI, hA1, hA2, mem_union, mem_prod, mem_Ioc, mem_Ioo, mem_Ico]
    by_cases a1 : -m < z.1
    · by_cases a2 : z.1 < m
      · by_cases a3 : -m < z.2
        · have a4 : m ≤ z.2 := not_lt.mp fun a4 => hnot ⟨a1, a2, a3, a4⟩
          right; right; exact ⟨⟨h1, h2⟩, a4, h4⟩
        · have a3 := not_lt.mp a3
          right; left; exact ⟨⟨h1, h2⟩, h3, a3⟩
      · have a2 := not_lt.mp a2
        left; right; exact ⟨⟨a2, h2⟩, h3, h4⟩
    · have a1 := not_lt.mp a1
      left; left; exact ⟨⟨h1, a1⟩, h3, h4⟩
  have hvol : ∀ (A B : Set ℝ), volume (A ×ˢ B) = volume A * volume B := fun A B => by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
  have vI : volume I = ENNReal.ofReal 2 := by rw [hI, Real.volume_Ioo]; norm_num
  have vA1 : volume A1 = ENNReal.ofReal (1 - m) := by rw [hA1, Real.volume_Ioc]; ring_nf
  have vA2 : volume A2 = ENNReal.ofReal (1 - m) := by rw [hA2, Real.volume_Ico]
  have h1m : 0 ≤ 1 - m := by linarith
  calc volume (rect (-1) 1 (-1) 1 \ Kp p)
      ≤ volume ((A1 ×ˢ I ∪ A2 ×ˢ I) ∪ (I ×ˢ A1 ∪ I ×ˢ A2)) := measure_mono hsub
    _ ≤ (volume (A1 ×ˢ I) + volume (A2 ×ˢ I)) + (volume (I ×ˢ A1) + volume (I ×ˢ A2)) := by
        refine (measure_union_le _ _).trans (add_le_add ?_ ?_) <;> exact measure_union_le _ _
    _ = ENNReal.ofReal (8 * (1 - m)) := by
        simp only [hvol, vI, vA1, vA2]
        rw [← ENNReal.ofReal_mul h1m, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (4 / p) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hm_def, one_sub_innerSide hp]
        have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
        rw [mul_one_div, div_le_div_iff₀ (by positivity) hp']
        nlinarith

end Hamiltonian

/-! ### Explicit derivatives of `H_p` -/

section Derivatives

variable {p : ℕ}

/-- `∂ₓ H_p = 2 H_p x^{2p-1} / s_p` (with the convention `a/0 = 0` at the origin). -/
def dHx (p : ℕ) (z : ℝ × ℝ) : ℝ := 2 * Hp p z * z.1 ^ (2 * p - 1) / sP p z

/-- `∂_y H_p = 2 H_p y^{2p-1} / s_p`. -/
def dHy (p : ℕ) (z : ℝ × ℝ) : ℝ := 2 * Hp p z * z.2 ^ (2 * p - 1) / sP p z

/-- `∂ₓₓ H_p`. -/
def dHxx (p : ℕ) (z : ℝ × ℝ) : ℝ :=
  2 * Hp p z * ((2 * p - 1 : ℝ) * z.1 ^ (2 * p - 2) / sP p z
    - (2 * p - 2 : ℝ) * z.1 ^ (4 * p - 2) / sP p z ^ 2)

/-- `∂_yy H_p`. -/
def dHyy (p : ℕ) (z : ℝ × ℝ) : ℝ :=
  2 * Hp p z * ((2 * p - 1 : ℝ) * z.2 ^ (2 * p - 2) / sP p z
    - (2 * p - 2 : ℝ) * z.2 ^ (4 * p - 2) / sP p z ^ 2)

/-- `∂ₓ∂_y H_p`. -/
def dHxy (p : ℕ) (z : ℝ × ℝ) : ℝ :=
  -(2 * Hp p z * ((2 * p - 2 : ℝ) * z.1 ^ (2 * p - 1) * z.2 ^ (2 * p - 1) / sP p z ^ 2))

lemma sP_swap (p : ℕ) (z : ℝ × ℝ) : sP p z.swap = sP p z := by
  simp only [sP, Prod.fst_swap, Prod.snd_swap]; ring

lemma Hp_swap (p : ℕ) (z : ℝ × ℝ) : Hp p z.swap = Hp p z := by simp only [Hp, sP_swap]

lemma Np_swap (p : ℕ) (z : ℝ × ℝ) : Np p z.swap = Np p z := by simp only [Np, sP_swap]

lemma dHy_eq_dHx_swap (p : ℕ) (z : ℝ × ℝ) : dHy p z = dHx p z.swap := by
  simp only [dHy, dHx, Hp_swap, sP_swap, Prod.fst_swap]

lemma dHyy_eq_dHxx_swap (p : ℕ) (z : ℝ × ℝ) : dHyy p z = dHxx p z.swap := by
  simp only [dHyy, dHxx, Hp_swap, sP_swap, Prod.fst_swap]

lemma dHxy_swap (p : ℕ) (z : ℝ × ℝ) : dHxy p z.swap = dHxy p z := by
  simp only [dHxy, Hp_swap, sP_swap, Prod.fst_swap, Prod.snd_swap]; ring

lemma hasDerivAt_sP_x (p : ℕ) (x y : ℝ) :
    HasDerivAt (fun x => sP p (x, y)) (((2 * p : ℕ) : ℝ) * x ^ (2 * p - 1)) x := by
  have := (hasDerivAt_pow (2 * p) x).add_const (y ^ (2 * p)); exact this

lemma hasDerivAt_sP_y (p : ℕ) (x y : ℝ) :
    HasDerivAt (fun y => sP p (x, y)) (((2 * p : ℕ) : ℝ) * y ^ (2 * p - 1)) y := by
  have := (hasDerivAt_pow (2 * p) y).const_add (x ^ (2 * p)); exact this

/-- `∂ₓ H_p = dHx` along horizontal lines avoiding the origin. -/
lemma hasDerivAt_Hp_x (hp : 0 < p) {x y : ℝ} (hz : ((x, y) : ℝ × ℝ) ≠ 0) :
    HasDerivAt (fun x => Hp p (x, y)) (dHx p (x, y)) x := by
  have hS : sP p (x, y) ≠ 0 := (sP_pos hp hz).ne'
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := ((hasDerivAt_sP_x p x y).rpow_const (p := 1 / (p : ℝ)) (Or.inl hS)).const_mul (1 / 2)
  refine h1.congr_deriv ?_
  unfold dHx Hp
  rw [Real.rpow_sub_one hS]
  push_cast
  field_simp

lemma hasDerivAt_Hp_y (hp : 0 < p) {x y : ℝ} (hz : ((x, y) : ℝ × ℝ) ≠ 0) :
    HasDerivAt (fun y => Hp p (x, y)) (dHy p (x, y)) y := by
  have hz' : ((y, x) : ℝ × ℝ) ≠ 0 := fun h => hz (by
    simp only [Prod.mk_eq_zero] at h ⊢; exact ⟨h.2, h.1⟩)
  have h := hasDerivAt_Hp_x hp hz'
  have e : (fun y' => Hp p (y', x)) = fun y' => Hp p (x, y') := by
    funext y'; exact (Hp_swap p (x, y')).symm ▸ rfl
  rw [e] at h
  rwa [dHy_eq_dHx_swap]

/-- `∂ₓ (∂ₓ H_p) = dHxx` along horizontal lines avoiding the origin. -/
lemma hasDerivAt_dHx_x (hp : 0 < p) {x y : ℝ} (hz : ((x, y) : ℝ × ℝ) ≠ 0) :
    HasDerivAt (fun x => dHx p (x, y)) (dHxx p (x, y)) x := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hS : sP (k + 1) (x, y) ≠ 0 := (sP_pos hp hz).ne'
  have h := (((hasDerivAt_Hp_x hp hz).const_mul 2).mul (hasDerivAt_pow (2 * (k + 1) - 1) x)).div
    (hasDerivAt_sP_x (k + 1) x y) hS
  refine h.congr_deriv ?_
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have e2 : 2 * (k + 1) - 2 = 2 * k := by omega
  have e3 : 4 * (k + 1) - 2 = 4 * k + 2 := by omega
  have e4 : 2 * k + 1 - 1 = 2 * k := by omega
  simp only [Pi.mul_apply]
  unfold dHxx dHx
  simp only [e1, e2, e3, e4]
  have hS' : x ^ (2 * (k + 1)) + y ^ (2 * (k + 1)) ≠ 0 := hS
  simp only [sP] at hS ⊢
  push_cast
  field_simp
  ring

/-- `∂_y (∂ₓ H_p) = dHxy` along vertical lines avoiding the origin. -/
lemma hasDerivAt_dHx_y (hp : 0 < p) {x y : ℝ} (hz : ((x, y) : ℝ × ℝ) ≠ 0) :
    HasDerivAt (fun y => dHx p (x, y)) (dHxy p (x, y)) y := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hS : sP (k + 1) (x, y) ≠ 0 := (sP_pos hp hz).ne'
  have h := (((hasDerivAt_Hp_y hp hz).const_mul 2).mul_const (x ^ (2 * (k + 1) - 1))).div
    (hasDerivAt_sP_y (k + 1) x y) hS
  refine h.congr_deriv ?_
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  unfold dHxy dHy
  simp only [e1]
  simp only [sP] at hS ⊢
  push_cast
  field_simp
  ring

lemma hasDerivAt_dHy_y (hp : 0 < p) {x y : ℝ} (hz : ((x, y) : ℝ × ℝ) ≠ 0) :
    HasDerivAt (fun y => dHy p (x, y)) (dHyy p (x, y)) y := by
  have hz' : ((y, x) : ℝ × ℝ) ≠ 0 := fun h => hz (by
    simp only [Prod.mk_eq_zero] at h ⊢; exact ⟨h.2, h.1⟩)
  have h := hasDerivAt_dHx_x hp hz'
  have e : (fun y' => dHx p (y', x)) = fun y' => dHy p (x, y') := by
    funext y'; rw [dHy_eq_dHx_swap]; rfl
  rw [e] at h
  rwa [dHyy_eq_dHxx_swap]

lemma hasDerivAt_dHy_x (hp : 0 < p) {x y : ℝ} (hz : ((x, y) : ℝ × ℝ) ≠ 0) :
    HasDerivAt (fun x => dHy p (x, y)) (dHxy p (x, y)) x := by
  have hz' : ((y, x) : ℝ × ℝ) ≠ 0 := fun h => hz (by
    simp only [Prod.mk_eq_zero] at h ⊢; exact ⟨h.2, h.1⟩)
  have h := hasDerivAt_dHx_y hp hz'
  have e : (fun x' => dHx p (y, x')) = fun x' => dHy p (x', y) := by
    funext x'; rw [dHy_eq_dHx_swap]; rfl
  rw [e] at h
  have e2 : dHxy p (y, x) = dHxy p (x, y) := dHxy_swap p (x, y)
  rwa [e2] at h

/-! ### Inequalities for the derivatives -/

/-- Euler's identity for the degree-two homogeneous `H_p`. -/
lemma euler_Hp (hp : 0 < p) (z : ℝ × ℝ) : z.1 * dHx p z + z.2 * dHy p z = 2 * Hp p z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [dHx, dHy, Hp_zero hp]
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hS : sP (k + 1) z ≠ 0 := (sP_pos hp hz).ne'
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  unfold dHx dHy
  simp only [e1]
  simp only [sP] at hS ⊢
  field_simp
  ring

lemma abs_dHx_le_Np (hp : 0 < p) (z : ℝ × ℝ) : |dHx p z| ≤ Np p z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [show dHx p 0 = 0 by simp [dHx, sP_zero hp]]; simpa using Np_nonneg p 0
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hN := Np_pos hp hz
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hx : |z.1| ^ (2 * k + 1) ≤ Np (k + 1) z ^ (2 * k + 1) :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_fst_le_Np hp z) _
  unfold dHx
  rw [e1, Hp_eq hp, ← Np_pow hp z, abs_div, abs_mul, abs_mul, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < Np (k + 1) z ^ (2 * (k + 1))),
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity : (0 : ℝ) < Np (k + 1) z ^ 2 / 2)]
  rw [div_le_iff₀ (by positivity)]
  have h2 : 0 ≤ Np (k + 1) z ^ 2 := by positivity
  calc 2 * (Np (k + 1) z ^ 2 / 2) * |z.1| ^ (2 * k + 1) = Np (k + 1) z ^ 2 * |z.1| ^ (2 * k + 1) := by
        ring
    _ ≤ Np (k + 1) z ^ 2 * Np (k + 1) z ^ (2 * k + 1) := mul_le_mul_of_nonneg_left hx h2
    _ = Np (k + 1) z * Np (k + 1) z ^ (2 * (k + 1)) := by ring

lemma abs_dHy_le_Np (hp : 0 < p) (z : ℝ × ℝ) : |dHy p z| ≤ Np p z := by
  rw [dHy_eq_dHx_swap, ← Np_swap]; exact abs_dHx_le_Np hp _

lemma dHx_nonneg (hp : 0 < p) {z : ℝ × ℝ} (hx : 0 ≤ z.1) : 0 ≤ dHx p z := by
  unfold dHx
  have := Hp_nonneg hp z
  have := sP_nonneg p z
  positivity

lemma dHx_nonpos (hp : 0 < p) {z : ℝ × ℝ} (hx : z.1 ≤ 0) : dHx p z ≤ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  unfold dHx
  rw [e1]
  have h1 := Hp_nonneg hp z
  have h2 := sP_nonneg (k + 1) z
  have h3 : z.1 ^ (2 * k + 1) ≤ 0 := Odd.pow_nonpos ⟨k, rfl⟩ hx
  apply div_nonpos_of_nonpos_of_nonneg _ h2
  nlinarith

/-- Closed form of `∂ₓₓ H_p` exhibiting its sign. -/
lemma dHxx_eq (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) :
    dHxx p z = 2 * Hp p z * z.1 ^ (2 * p - 2) * (z.1 ^ (2 * p) + (2 * p - 1 : ℝ) * z.2 ^ (2 * p)) /
      sP p z ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hS : sP (k + 1) z ≠ 0 := (sP_pos hp hz).ne'
  have e2 : 2 * (k + 1) - 2 = 2 * k := by omega
  have e3 : 4 * (k + 1) - 2 = 4 * k + 2 := by omega
  unfold dHxx
  simp only [e2, e3]
  simp only [sP] at hS ⊢
  push_cast
  field_simp
  ring

lemma dHxx_nonneg (hp : 0 < p) (z : ℝ × ℝ) : 0 ≤ dHxx p z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [dHxx, Hp_zero hp]
  rw [dHxx_eq hp hz]
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have e2 : 2 * (k + 1) - 2 = 2 * k := by omega
  rw [e2]
  have h1 := Hp_nonneg hp z
  have h2 := even_pow_nonneg' z.1 k
  have h3 := even_pow_nonneg' z.1 (k + 1)
  have h4 := even_pow_nonneg' z.2 (k + 1)
  have h5 : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  positivity

lemma dHyy_nonneg (hp : 0 < p) (z : ℝ × ℝ) : 0 ≤ dHyy p z := by
  rw [dHyy_eq_dHxx_swap]; exact dHxx_nonneg hp _

/-- Convexity of `H_p` in the form `2|∂ₓ∂_y H_p| ≤ ∂ₓₓ H_p + ∂_yy H_p`. -/
lemma two_abs_dHxy_le (hp : 0 < p) (z : ℝ × ℝ) : 2 * |dHxy p z| ≤ dHxx p z + dHyy p z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [dHxx, dHyy, dHxy, Hp_zero hp]
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hSpos := sP_pos hp hz
  have hH := Hp_nonneg hp z
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have e2 : 2 * (k + 1) - 2 = 2 * k := by omega
  have e3 : 4 * (k + 1) - 2 = 4 * k + 2 := by omega
  have hc : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) - 2 := by push_cast; linarith
  have a1 : z.1 ^ (2 * k) = (|z.1| ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm k 2, (even_two_mul k).pow_abs]
  have a2 : z.2 ^ (2 * k) = (|z.2| ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm k 2, (even_two_mul k).pow_abs]
  have a3 : z.1 ^ (4 * k + 2) = (|z.1| ^ k) ^ 4 * |z.1| ^ 2 := by
    rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring, ← (even_two_mul (2 * k + 1)).pow_abs z.1]; ring
  have a4 : z.2 ^ (4 * k + 2) = (|z.2| ^ k) ^ 4 * |z.2| ^ 2 := by
    rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring, ← (even_two_mul (2 * k + 1)).pow_abs z.2]; ring
  have a5 : |z.1| ^ (2 * k + 1) = (|z.1| ^ k) ^ 2 * |z.1| := by ring
  have a6 : |z.2| ^ (2 * k + 1) = (|z.2| ^ k) ^ 2 * |z.2| := by ring
  have hS : sP (k + 1) z = (|z.1| ^ k) ^ 2 * |z.1| ^ 2 + (|z.2| ^ k) ^ 2 * |z.2| ^ 2 := by
    unfold sP
    rw [← (even_two_mul (k + 1)).pow_abs z.1, ← (even_two_mul (k + 1)).pow_abs z.2]
    ring
  unfold dHxx dHyy dHxy
  simp only [e1, e2, e3]
  simp only [abs_neg, abs_mul, abs_div, abs_pow, abs_two, abs_of_nonneg hH, abs_of_nonneg hc,
    abs_of_pos hSpos]
  rw [a1, a2, a3, a4, a5, a6, hS]
  rw [hS] at hSpos
  have hS0 := hSpos.ne'
  rw [← sub_nonneg]
  convert (show (0 : ℝ) ≤ 2 * (Np (k + 1) z ^ 2 / 2) * ((|z.1| ^ k) ^ 4 * |z.1| ^ 2 +
      (|z.2| ^ k) ^ 4 * |z.2| ^ 2 + (2 * k + 1) * (|z.1| ^ k) ^ 2 * (|z.2| ^ k) ^ 2 * (|z.1| - |z.2|) ^ 2
      + 2 * (|z.1| ^ k) ^ 2 * (|z.2| ^ k) ^ 2 * |z.1| * |z.2|) /
      ((|z.1| ^ k) ^ 2 * |z.1| ^ 2 + (|z.2| ^ k) ^ 2 * |z.2| ^ 2) ^ 2 by positivity) using 1
  rw [Hp_eq hp]
  push_cast
  field_simp
  ring

end Derivatives

/-! ## Part C. The cutoff Hamiltonian `G(H_p)` and its rotation field -/

section Field

open scoped ContDiff

variable {p : ℕ}

/-- An admissible profile `g = G'` for the cutoff Hamiltonian `G ∘ H_p`: smooth, nonnegative,
vanishing on `(-∞, a]` (near energy zero) and on `[b, ∞)` with `0 < a`, `b < 1/2`
(near and above energy `1/2`). -/
structure Profile where
  g : ℝ → ℝ
  a : ℝ
  b : ℝ
  smooth : ContDiff ℝ ∞ g
  nonneg : ∀ E, 0 ≤ g E
  a_pos : 0 < a
  b_lt : b < 1 / 2
  eq_zero_of_le : ∀ E, E ≤ a → g E = 0
  eq_zero_of_ge : ∀ E, b ≤ E → g E = 0

namespace Profile

variable (P : Profile)

lemma differentiable : Differentiable ℝ P.g := P.smooth.differentiable (by simp)

lemma continuous_deriv : Continuous (deriv P.g) := P.smooth.continuous_deriv (by simp)

lemma deriv_eq_zero_of_lt {E : ℝ} (hE : E < P.a) : deriv P.g E = 0 := by
  have : P.g =ᶠ[nhds E] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hE] with x hx using P.eq_zero_of_le x (le_of_lt hx)
  rw [this.deriv_eq, deriv_const]

lemma deriv_eq_zero_of_gt {E : ℝ} (hE : P.b < E) : deriv P.g E = 0 := by
  have : P.g =ᶠ[nhds E] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hE] with x hx using P.eq_zero_of_ge x (le_of_lt hx)
  rw [this.deriv_eq, deriv_const]

end Profile

/-- The rotation field of the Hamiltonian `G ∘ H_p` with `G' = g`:
`v = g(H_p) · (-∂_y H_p, ∂ₓ H_p)`. -/
def rotField (p : ℕ) (g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-(g (Hp p z) * dHy p z), g (Hp p z) * dHx p z)

lemma continuous_sP (p : ℕ) : Continuous (sP p) := by
  unfold sP; fun_prop

lemma continuous_Hp (p : ℕ) : Continuous (Hp p) := by
  have h : Continuous fun z => sP p z ^ ((1 : ℝ) / p) :=
    (Real.continuous_rpow_const (by positivity)).comp (continuous_sP p)
  exact continuous_const.mul h

lemma contDiff_sP (p : ℕ) : ContDiff ℝ ∞ (sP p) := by
  unfold sP
  exact (contDiff_fst.pow _).add (contDiff_snd.pow _)

lemma contDiffAt_Hp (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (Hp p) z := by
  have h := ((contDiff_sP p).contDiffAt (x := z)).rpow_const_of_ne (p := (1 : ℝ) / p)
    (sP_pos hp hz).ne'
  exact contDiffAt_const.mul h

lemma contDiffAt_dHx (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (dHx p) z := by
  have h1 : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => 2 * Hp p w * w.1 ^ (2 * p - 1)) z :=
    (contDiffAt_const.mul (contDiffAt_Hp hp hz)).mul (contDiffAt_fst.pow _)
  exact h1.div ((contDiff_sP p).contDiffAt) (sP_pos hp hz).ne'

lemma contDiffAt_dHy (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (dHy p) z := by
  have h1 : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => 2 * Hp p w * w.2 ^ (2 * p - 1)) z :=
    (contDiffAt_const.mul (contDiffAt_Hp hp hz)).mul (contDiffAt_snd.pow _)
  exact h1.div ((contDiff_sP p).contDiffAt) (sP_pos hp hz).ne'

/-- The field vanishes where `H_p < a`, in particular near the origin. -/
lemma rotField_eq_zero_of_Hp_lt (P : Profile) {z : ℝ × ℝ} (hz : Hp p z < P.a) :
    rotField p P.g z = 0 := by
  simp [rotField, P.eq_zero_of_le _ hz.le]

/-- The field vanishes where `H_p > b`, in particular off `K_p`. -/
lemma rotField_eq_zero_of_Hp_gt (P : Profile) {z : ℝ × ℝ} (hz : P.b < Hp p z) :
    rotField p P.g z = 0 := by
  simp [rotField, P.eq_zero_of_ge _ hz.le]

/-- **Smoothness** of the rotation field. -/
theorem contDiff_rotField (hp : 0 < p) (P : Profile) : ContDiff ℝ ∞ (rotField p P.g) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · have hev : rotField p P.g =ᶠ[nhds (0 : ℝ × ℝ)] fun _ => 0 := by
      have hopen : IsOpen {w : ℝ × ℝ | Hp p w < P.a} := isOpen_lt (continuous_Hp p) continuous_const
      have hmem : (0 : ℝ × ℝ) ∈ {w : ℝ × ℝ | Hp p w < P.a} := by
        show Hp p 0 < P.a; rw [Hp_zero hp]; exact P.a_pos
      filter_upwards [hopen.mem_nhds hmem] with w hw using rotField_eq_zero_of_Hp_lt P hw
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hg : ContDiffAt ℝ ∞ (fun w => P.g (Hp p w)) z :=
      P.smooth.contDiffAt.comp z (contDiffAt_Hp hp hz)
    exact ((hg.mul (contDiffAt_dHy hp hz)).neg).prodMk (hg.mul (contDiffAt_dHx hp hz))

/-- The field is supported in `{H_p ≤ b} ⊆ K_p`. -/
lemma support_rotField_subset (P : Profile) :
    Function.support (rotField p P.g) ⊆ {z | Hp p z ≤ P.b} := by
  intro z hz
  by_contra h
  exact hz (rotField_eq_zero_of_Hp_gt P (not_le.mp h))

lemma isCompact_Hp_le (hp : 0 < p) (c : ℝ) (hc : c ≤ 1 / 2) : IsCompact {z : ℝ × ℝ | Hp p z ≤ c} := by
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_le (continuous_Hp p) continuous_const)
  intro z hz
  have hN : Np p z ≤ 1 := (Hp_le_half_iff hp z).1 (le_trans hz hc)
  have h1 := abs_le.1 ((abs_fst_le_Np hp z).trans hN)
  have h2 := abs_le.1 ((abs_snd_le_Np hp z).trans hN)
  exact ⟨⟨h1.1, h1.2⟩, ⟨h2.1, h2.2⟩⟩

/-- The field has compact support. -/
theorem hasCompactSupport_rotField (hp : 0 < p) (P : Profile) : HasCompactSupport (rotField p P.g) := by
  apply HasCompactSupport.intro (isCompact_Hp_le hp P.b P.b_lt.le)
  intro z hz
  exact rotField_eq_zero_of_Hp_gt P (not_le.mp hz)

/-- The closed support of the field lies in `K_p ⊆ (-1,1)²`. -/
theorem tsupport_rotField_subset (P : Profile) :
    tsupport (rotField p P.g) ⊆ Kp p := by
  have hcl : IsClosed {z : ℝ × ℝ | Hp p z ≤ P.b} := isClosed_le (continuous_Hp p) continuous_const
  refine (closure_minimal (support_rotField_subset P) hcl).trans ?_
  intro z hz
  exact lt_of_le_of_lt hz P.b_lt

lemma Hp_axis_x (hp : 0 < p) (x : ℝ) : Hp p (x, 0) = x ^ 2 / 2 := by
  rw [Hp_eq hp, Np_eq_of_pow hp (abs_nonneg x) (by
    simp [sP, zero_pow (show 2 * p ≠ 0 by omega), (even_two_mul p).pow_abs]), sq_abs]

lemma Hp_axis_y (hp : 0 < p) (y : ℝ) : Hp p (0, y) = y ^ 2 / 2 := by
  have := Hp_axis_x hp (p := p) y
  rwa [← Hp_swap] at this

/-- **`v` is the Hamiltonian field of `G ∘ H_p`**: if `G' = g`, then at every point
`v = (-∂_y (G ∘ H_p), ∂ₓ (G ∘ H_p))` (partial derivatives along coordinate lines). -/
theorem rotField_hamiltonian (hp : 0 < p) (P : Profile) {G : ℝ → ℝ}
    (hG : ∀ E, HasDerivAt G (P.g E) E) (z : ℝ × ℝ) :
    HasDerivAt (fun x => G (Hp p (x, z.2))) (rotField p P.g z).2 z.1 ∧
      HasDerivAt (fun y => G (Hp p (z.1, y))) (-(rotField p P.g z).1) z.2 := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hg0 : P.g 0 = 0 := P.eq_zero_of_le 0 P.a_pos.le
    have h0 : rotField p P.g 0 = 0 := by
      simp [rotField, Hp_zero hp, hg0]
    rw [h0]
    have hsq : ∀ t : ℝ, HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := fun t => by
      have := (hasDerivAt_pow 2 t).div_const 2
      convert this using 1; push_cast; ring
    constructor
    · have e : (fun x => G (Hp p (x, (0 : ℝ × ℝ).2))) = fun x => G (x ^ 2 / 2) := by
        funext x; rw [Prod.snd_zero, Hp_axis_x hp]
      rw [e]
      exact ((hG ((0 : ℝ) ^ 2 / 2)).comp (0 : ℝ) (hsq 0)).congr_deriv (by simp [hg0])
    · have e : (fun y => G (Hp p ((0 : ℝ × ℝ).1, y))) = fun y => G (y ^ 2 / 2) := by
        funext y; rw [Prod.fst_zero, Hp_axis_y hp]
      rw [e]
      exact ((hG ((0 : ℝ) ^ 2 / 2)).comp (0 : ℝ) (hsq 0)).congr_deriv (by simp [hg0])
  · obtain ⟨x, y⟩ := z
    constructor
    · exact ((hG (Hp p (x, y))).comp x (hasDerivAt_Hp_x hp hz)).congr_deriv (by simp [rotField])
    · exact ((hG (Hp p (x, y))).comp y (hasDerivAt_Hp_y hp hz)).congr_deriv (by simp [rotField])

/-- `∂ₓ v` in closed form. -/
def dxField (p : ℕ) (g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-(deriv g (Hp p z) * dHx p z * dHy p z + g (Hp p z) * dHxy p z),
    deriv g (Hp p z) * dHx p z * dHx p z + g (Hp p z) * dHxx p z)

/-- `∂_y v` in closed form. -/
def dyField (p : ℕ) (g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-(deriv g (Hp p z) * dHy p z * dHy p z + g (Hp p z) * dHyy p z),
    deriv g (Hp p z) * dHy p z * dHx p z + g (Hp p z) * dHxy p z)

lemma hasDerivAt_rotField_x (hp : 0 < p) (P : Profile) {x y : ℝ} (hz : ((x, y) : ℝ × ℝ) ≠ 0) :
    HasDerivAt (fun x => rotField p P.g (x, y)) (dxField p P.g (x, y)) x := by
  have hG : HasDerivAt (fun x => P.g (Hp p (x, y))) (deriv P.g (Hp p (x, y)) * dHx p (x, y)) x :=
    (P.differentiable _).hasDerivAt.comp x (hasDerivAt_Hp_x hp hz)
  have h1 := (hG.mul (hasDerivAt_dHy_x hp hz)).neg
  have h2 := hG.mul (hasDerivAt_dHx_x hp hz)
  exact h1.prodMk h2

lemma hasDerivAt_rotField_y (hp : 0 < p) (P : Profile) {x y : ℝ} (hz : ((x, y) : ℝ × ℝ) ≠ 0) :
    HasDerivAt (fun y => rotField p P.g (x, y)) (dyField p P.g (x, y)) y := by
  have hG : HasDerivAt (fun y => P.g (Hp p (x, y))) (deriv P.g (Hp p (x, y)) * dHy p (x, y)) y :=
    (P.differentiable _).hasDerivAt.comp y (hasDerivAt_Hp_y hp hz)
  have h1 := (hG.mul (hasDerivAt_dHy_y hp hz)).neg
  have h2 := hG.mul (hasDerivAt_dHx_y hp hz)
  exact h1.prodMk h2

/-- The first column of the Jacobian matrix of `v` is `∂ₓ v`. -/
lemma fderiv_rotField_apply_e1 (hp : 0 < p) (P : Profile) {z : ℝ × ℝ} (hz : z ≠ 0) :
    fderiv ℝ (rotField p P.g) z (1, 0) = dxField p P.g z := by
  obtain ⟨x, y⟩ := z
  have hd : DifferentiableAt ℝ (rotField p P.g) (x, y) :=
    ((contDiff_rotField hp P).differentiable (by simp)) _
  have hc : HasDerivAt (fun t : ℝ => ((t, y) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have h := hd.hasFDerivAt.comp_hasDerivAt x hc
  exact h.unique (hasDerivAt_rotField_x hp P hz)

/-- The second column of the Jacobian matrix of `v` is `∂_y v`. -/
lemma fderiv_rotField_apply_e2 (hp : 0 < p) (P : Profile) {z : ℝ × ℝ} (hz : z ≠ 0) :
    fderiv ℝ (rotField p P.g) z (0, 1) = dyField p P.g z := by
  obtain ⟨x, y⟩ := z
  have hd : DifferentiableAt ℝ (rotField p P.g) (x, y) :=
    ((contDiff_rotField hp P).differentiable (by simp)) _
  have hc : HasDerivAt (fun t : ℝ => ((x, t) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have h := hd.hasFDerivAt.comp_hasDerivAt y hc
  exact h.unique (hasDerivAt_rotField_y hp P hz)

/-- **The field is divergence free**: `∂ₓ v₁ + ∂_y v₂ = 0`. -/
theorem divergence_rotField (hp : 0 < p) (P : Profile) (z : ℝ × ℝ) :
    (fderiv ℝ (rotField p P.g) z (1, 0)).1 + (fderiv ℝ (rotField p P.g) z (0, 1)).2 = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hev : rotField p P.g =ᶠ[nhds (0 : ℝ × ℝ)] fun _ => 0 := by
      have hopen : IsOpen {w : ℝ × ℝ | Hp p w < P.a} := isOpen_lt (continuous_Hp p) continuous_const
      have hmem : (0 : ℝ × ℝ) ∈ {w : ℝ × ℝ | Hp p w < P.a} := by
        show Hp p 0 < P.a; rw [Hp_zero hp]; exact P.a_pos
      filter_upwards [hopen.mem_nhds hmem] with w hw using rotField_eq_zero_of_Hp_lt P hw
    rw [hev.fderiv_eq]; simp
  rw [fderiv_rotField_apply_e1 hp P hz, fderiv_rotField_apply_e2 hp P hz]
  simp only [dxField, dyField]
  ring

/-! ### Matrix norms -/

/-- The sum of the absolute values of the four entries of the matrix of `L : ℝ² → ℝ²`.
It dominates the Frobenius norm and every operator norm (see `norm_le_entrySum`). -/
def entrySum (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ :=
  |(L (1, 0)).1| + |(L (0, 1)).1| + |(L (1, 0)).2| + |(L (0, 1)).2|

lemma entrySum_nonneg (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) : 0 ≤ entrySum L := by
  unfold entrySum; positivity

/-- The operator norm (for the sup norm on `ℝ × ℝ`) is bounded by `entrySum`. -/
lemma norm_le_entrySum (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ‖L‖ ≤ entrySum L := by
  apply ContinuousLinearMap.opNorm_le_bound _ (entrySum_nonneg L)
  intro w
  have hw : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  have hL : L w = w.1 • L (1, 0) + w.2 • L (0, 1) := by
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
  have h1 : |w.1| ≤ ‖w‖ := by simpa using norm_fst_le w
  have h2 : |w.2| ≤ ‖w‖ := by simpa using norm_snd_le w
  rw [hL, Prod.norm_def]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.norm_eq_abs]
  have A := abs_nonneg (L (1, 0)).1
  have B := abs_nonneg (L (0, 1)).1
  have C := abs_nonneg (L (1, 0)).2
  have D := abs_nonneg (L (0, 1)).2
  unfold entrySum
  apply max_le
  · calc |w.1 * (L (1, 0)).1 + w.2 * (L (0, 1)).1|
        ≤ |w.1| * |(L (1, 0)).1| + |w.2| * |(L (0, 1)).1| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ‖w‖ * |(L (1, 0)).1| + ‖w‖ * |(L (0, 1)).1| := by gcongr
      _ ≤ _ := by nlinarith [norm_nonneg w]
  · calc |w.1 * (L (1, 0)).2 + w.2 * (L (0, 1)).2|
        ≤ |w.1| * |(L (1, 0)).2| + |w.2| * |(L (0, 1)).2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ‖w‖ * |(L (1, 0)).2| + ‖w‖ * |(L (0, 1)).2| := by gcongr
      _ ≤ _ := by nlinarith [norm_nonneg w]

/-- The Frobenius norm is bounded by `entrySum`. -/
lemma frobenius_le_entrySum (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    Real.sqrt ((L (1, 0)).1 ^ 2 + (L (0, 1)).1 ^ 2 + (L (1, 0)).2 ^ 2 + (L (0, 1)).2 ^ 2) ≤
      entrySum L := by
  rw [Real.sqrt_le_iff]
  refine ⟨entrySum_nonneg L, ?_⟩
  unfold entrySum
  have A := abs_nonneg (L (1, 0)).1
  have B := abs_nonneg (L (0, 1)).1
  have C := abs_nonneg (L (1, 0)).2
  have D := abs_nonneg (L (0, 1)).2
  rw [← sq_abs (L (1, 0)).1, ← sq_abs (L (0, 1)).1, ← sq_abs (L (1, 0)).2, ← sq_abs (L (0, 1)).2]
  nlinarith [mul_nonneg A B, mul_nonneg A C, mul_nonneg A D, mul_nonneg B C, mul_nonneg B D,
    mul_nonneg C D]

/-- The two one-dimensional integrands controlling the cost (horizontal and vertical). -/
def costX (p : ℕ) (g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  |deriv g (Hp p z)| * dHx p z ^ 2 + g (Hp p z) * dHxx p z

def costY (p : ℕ) (g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  |deriv g (Hp p z)| * dHy p z ^ 2 + g (Hp p z) * dHyy p z

/-- **Pointwise bound on the Jacobian** using convexity of `H_p`:
`|Dv| ≤ 2 (|g'(H)| (∂ₓH)² + g(H) ∂ₓₓH) + 2 (|g'(H)| (∂_yH)² + g(H) ∂_yyH)`. -/
lemma entrySum_fderiv_le (hp : 0 < p) (P : Profile) (z : ℝ × ℝ) :
    entrySum (fderiv ℝ (rotField p P.g) z) ≤ 2 * costX p P.g z + 2 * costY p P.g z := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hev : rotField p P.g =ᶠ[nhds (0 : ℝ × ℝ)] fun _ => 0 := by
      have hopen : IsOpen {w : ℝ × ℝ | Hp p w < P.a} := isOpen_lt (continuous_Hp p) continuous_const
      have hmem : (0 : ℝ × ℝ) ∈ {w : ℝ × ℝ | Hp p w < P.a} := by
        show Hp p 0 < P.a; rw [Hp_zero hp]; exact P.a_pos
      filter_upwards [hopen.mem_nhds hmem] with w hw using rotField_eq_zero_of_Hp_lt P hw
    rw [hev.fderiv_eq]
    have h0 : Hp p 0 < P.a := by rw [Hp_zero hp]; exact P.a_pos
    simp [entrySum, costX, costY, P.eq_zero_of_le _ h0.le, P.deriv_eq_zero_of_lt h0]
  unfold entrySum
  rw [fderiv_rotField_apply_e1 hp P hz, fderiv_rotField_apply_e2 hp P hz]
  simp only [dxField, dyField, costX, costY]
  set G1 := P.g (Hp p z)
  set G2 := deriv P.g (Hp p z)
  have hG1 : 0 ≤ G1 := P.nonneg _
  have hxx := dHxx_nonneg hp z
  have hyy := dHyy_nonneg hp z
  have hxy := two_abs_dHxy_le hp z
  have e1 : |-(G2 * dHx p z * dHy p z + G1 * dHxy p z)| ≤
      |G2| * |dHx p z| * |dHy p z| + G1 * |dHxy p z| := by
    rw [abs_neg]
    calc _ ≤ |G2 * dHx p z * dHy p z| + |G1 * dHxy p z| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hG1]
  have e2 : |-(G2 * dHy p z * dHy p z + G1 * dHyy p z)| ≤ |G2| * dHy p z ^ 2 + G1 * dHyy p z := by
    rw [abs_neg]
    calc _ ≤ |G2 * dHy p z * dHy p z| + |G1 * dHyy p z| := abs_add_le _ _
      _ = _ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hG1, abs_of_nonneg hyy, ← sq_abs (dHy p z)]
        ring
  have e3 : |G2 * dHx p z * dHx p z + G1 * dHxx p z| ≤ |G2| * dHx p z ^ 2 + G1 * dHxx p z := by
    calc _ ≤ |G2 * dHx p z * dHx p z| + |G1 * dHxx p z| := abs_add_le _ _
      _ = _ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hG1, abs_of_nonneg hxx, ← sq_abs (dHx p z)]
        ring
  have e4 : |G2 * dHy p z * dHx p z + G1 * dHxy p z| ≤
      |G2| * |dHx p z| * |dHy p z| + G1 * |dHxy p z| := by
    calc _ ≤ |G2 * dHy p z * dHx p z| + |G1 * dHxy p z| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hG1]; ring
  have hcross : 2 * (|dHx p z| * |dHy p z|) ≤ dHx p z ^ 2 + dHy p z ^ 2 := by
    rw [← sq_abs (dHx p z), ← sq_abs (dHy p z)]
    nlinarith [sq_nonneg (|dHx p z| - |dHy p z|)]
  have hG2 := abs_nonneg G2
  have m1 : |G2| * (2 * (|dHx p z| * |dHy p z|)) ≤ |G2| * (dHx p z ^ 2 + dHy p z ^ 2) :=
    mul_le_mul_of_nonneg_left hcross hG2
  have m2 : G1 * (2 * |dHxy p z|) ≤ G1 * (dHxx p z + dHyy p z) := mul_le_mul_of_nonneg_left hxy hG1
  nlinarith [e1, e2, e3, e4, m1, m2]

end Field

/-! ## Part D. The uniform cost bound -/

section Cost

open scoped ContDiff

variable {p : ℕ}

lemma Hp_ge_half_of_one_le_abs_fst (hp : 0 < p) {z : ℝ × ℝ} (h : 1 ≤ |z.1|) : 1 / 2 ≤ Hp p z := by
  rw [Hp_eq hp]
  have := abs_fst_le_Np hp z
  nlinarith

lemma Hp_ge_half_of_one_le_abs_snd (hp : 0 < p) {z : ℝ × ℝ} (h : 1 ≤ |z.2|) : 1 / 2 ≤ Hp p z := by
  rw [Hp_eq hp]
  have := abs_snd_le_Np hp z
  nlinarith

lemma costX_nonneg (hp : 0 < p) (P : Profile) (z : ℝ × ℝ) : 0 ≤ costX p P.g z := by
  unfold costX
  have := P.nonneg (Hp p z)
  have := dHxx_nonneg hp z
  positivity

lemma costY_eq_costX_swap (p : ℕ) (g : ℝ → ℝ) (z : ℝ × ℝ) : costY p g z = costX p g z.swap := by
  simp only [costY, costX, Hp_swap, dHy_eq_dHx_swap, dHyy_eq_dHxx_swap]

lemma costY_nonneg (hp : 0 < p) (P : Profile) (z : ℝ × ℝ) : 0 ≤ costY p P.g z := by
  rw [costY_eq_costX_swap]; exact costX_nonneg hp P _

lemma costX_eq_zero_of_Hp_gt (P : Profile) {z : ℝ × ℝ} (h : P.b < Hp p z) : costX p P.g z = 0 := by
  simp [costX, P.eq_zero_of_ge _ h.le, P.deriv_eq_zero_of_gt h]

lemma costX_eq_zero_of_Hp_lt (P : Profile) {z : ℝ × ℝ} (h : Hp p z < P.a) : costX p P.g z = 0 := by
  simp [costX, P.eq_zero_of_le _ h.le, P.deriv_eq_zero_of_lt h]

lemma contDiffAt_dHxx (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (dHxx p) z := by
  have hS := (sP_pos hp hz).ne'
  have hsP : ContDiffAt ℝ ∞ (sP p) z := (contDiff_sP p).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => (2 * p - 1 : ℝ) * w.1 ^ (2 * p - 2)) z :=
    contDiffAt_const.mul (contDiffAt_fst.pow _)
  have h2 : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => (2 * p - 2 : ℝ) * w.1 ^ (4 * p - 2)) z :=
    contDiffAt_const.mul (contDiffAt_fst.pow _)
  exact (contDiffAt_const.mul (contDiffAt_Hp hp hz)).mul
    ((h1.div hsP hS).sub (h2.div (hsP.pow 2) (pow_ne_zero 2 hS)))

/-- The horizontal cost density is continuous on the whole plane. -/
lemma continuous_costX (hp : 0 < p) (P : Profile) : Continuous (costX p P.g) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · have hev : costX p P.g =ᶠ[nhds (0 : ℝ × ℝ)] fun _ => 0 := by
      have hopen : IsOpen {w : ℝ × ℝ | Hp p w < P.a} := isOpen_lt (continuous_Hp p) continuous_const
      have hmem : (0 : ℝ × ℝ) ∈ {w : ℝ × ℝ | Hp p w < P.a} := by
        show Hp p 0 < P.a; rw [Hp_zero hp]; exact P.a_pos
      filter_upwards [hopen.mem_nhds hmem] with w hw using costX_eq_zero_of_Hp_lt P hw
    exact continuousAt_const.congr hev.symm
  · have h1 : Continuous fun w => |deriv P.g (Hp p w)| :=
      continuous_abs.comp (P.continuous_deriv.comp (continuous_Hp p))
    have h2 : Continuous fun w => P.g (Hp p w) := P.smooth.continuous.comp (continuous_Hp p)
    exact (h1.continuousAt.mul ((contDiffAt_dHx hp hz).continuousAt.pow 2)).add
      (h2.continuousAt.mul (contDiffAt_dHxx hp hz).continuousAt)

lemma continuous_costY (hp : 0 < p) (P : Profile) : Continuous (costY p P.g) := by
  have : costY p P.g = costX p P.g ∘ Prod.swap := funext (costY_eq_costX_swap p P.g)
  rw [this]; exact (continuous_costX hp P).comp continuous_swap

/-- `|g'|` is integrable (it is continuous and supported in `[a,b]`). -/
lemma Profile.integrable_abs_deriv (P : Profile) : Integrable (fun E => |deriv P.g E|) := by
  apply Continuous.integrable_of_hasCompactSupport (continuous_abs.comp P.continuous_deriv)
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc P.a P.b))
  intro E hE
  simp only [mem_Icc, not_and_or, not_le] at hE
  rcases hE with h | h
  · show |deriv P.g E| = 0
    rw [P.deriv_eq_zero_of_lt h, abs_zero]
  · show |deriv P.g E| = 0
    rw [P.deriv_eq_zero_of_gt h, abs_zero]

/-- An interval integral of a nonnegative integrable function is bounded by its full integral. -/
lemma abs_intervalIntegral_le_integral {F : ℝ → ℝ} (hF : ∀ x, 0 ≤ F x) (hFi : Integrable F)
    (c d : ℝ) : |∫ x in c..d, F x| ≤ ∫ x, F x := by
  rcases le_total c d with h | h
  · rw [intervalIntegral.integral_of_le h,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc (fun x _ => hF x))]
    exact setIntegral_le_integral hFi (Filter.Eventually.of_forall hF)
  · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le h,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc (fun x _ => hF x))]
    exact setIntegral_le_integral hFi (Filter.Eventually.of_forall hF)

/-- **Cost on one horizontal line.**  For `y ≠ 0`,
`∫_{-1}^{1} (|g'(H)| (∂ₓH)² + g(H) ∂ₓₓH) dx ≤ 4 ∫ |g'|`.
Integration by parts turns `g(H) ∂ₓₓH` into `-g'(H) (∂ₓH)²`; then `|∂ₓH| ≤ 1` on the support and
the substitution `E = H(x,y)` on `x ≤ 0` and `x ≥ 0` give the bound. -/
lemma line_integral_costX_le (hp : 0 < p) (P : Profile) {y : ℝ} (hy : y ≠ 0) :
    ∫ x in (-1 : ℝ)..1, costX p P.g (x, y) ≤ 4 * ∫ E, |deriv P.g E| := by
  have hz : ∀ x : ℝ, ((x, y) : ℝ × ℝ) ≠ 0 := fun x h => hy (congrArg Prod.snd h)
  have cline : Continuous fun x : ℝ => ((x, y) : ℝ × ℝ) := continuous_id.prodMk continuous_const
  have cH : Continuous fun x : ℝ => Hp p (x, y) := (continuous_Hp p).comp cline
  have cdHx : Continuous fun x : ℝ => dHx p (x, y) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_dHx_x hp (hz x)).continuousAt
  have cdHxx : Continuous fun x : ℝ => dHxx p (x, y) :=
    continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := dHxx p)
      (f := fun t : ℝ => ((t, y) : ℝ × ℝ)) (x := x) (contDiffAt_dHxx hp (hz x)).continuousAt
      cline.continuousAt
  have cG : Continuous fun x : ℝ => P.g (Hp p (x, y)) := P.smooth.continuous.comp cH
  have cG' : Continuous fun x : ℝ => deriv P.g (Hp p (x, y)) := P.continuous_deriv.comp cH
  have cA : Continuous fun x : ℝ => |deriv P.g (Hp p (x, y))| * dHx p (x, y) ^ 2 :=
    (continuous_abs.comp cG').mul (cdHx.pow 2)
  have cB : Continuous fun x : ℝ => P.g (Hp p (x, y)) * dHxx p (x, y) := cG.mul cdHxx
  have cC : Continuous fun x : ℝ => deriv P.g (Hp p (x, y)) * dHx p (x, y) * dHx p (x, y) :=
    (cG'.mul cdHx).mul cdHx
  have cD : Continuous fun x : ℝ => |deriv P.g (Hp p (x, y))| * |dHx p (x, y)| :=
    (continuous_abs.comp cG').mul (continuous_abs.comp cdHx)
  -- integration by parts
  have hFTC : ∫ x in (-1 : ℝ)..1, (deriv P.g (Hp p (x, y)) * dHx p (x, y) * dHx p (x, y) +
      P.g (Hp p (x, y)) * dHxx p (x, y)) = 0 := by
    have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun x => P.g (Hp p (x, y)) * dHx p (x, y))
        (deriv P.g (Hp p (x, y)) * dHx p (x, y) * dHx p (x, y) +
          P.g (Hp p (x, y)) * dHxx p (x, y)) x := by
      intro x _
      have hG : HasDerivAt (fun x => P.g (Hp p (x, y))) (deriv P.g (Hp p (x, y)) * dHx p (x, y)) x :=
        (P.differentiable _).hasDerivAt.comp x (hasDerivAt_Hp_x hp (hz x))
      exact hG.mul (hasDerivAt_dHx_x hp (hz x))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((cC.add cB).intervalIntegrable _ _)]
    have h1 : P.g (Hp p (1, y)) = 0 :=
      P.eq_zero_of_ge _ (P.b_lt.le.trans (Hp_ge_half_of_one_le_abs_fst hp (by simp)))
    have h2 : P.g (Hp p (-1, y)) = 0 :=
      P.eq_zero_of_ge _ (P.b_lt.le.trans (Hp_ge_half_of_one_le_abs_fst hp (by simp)))
    simp [h1, h2]
  rw [intervalIntegral.integral_add (cC.intervalIntegrable _ _) (cB.intervalIntegrable _ _)] at hFTC
  have hCA : -∫ x in (-1 : ℝ)..1, deriv P.g (Hp p (x, y)) * dHx p (x, y) * dHx p (x, y) ≤
      ∫ x in (-1 : ℝ)..1, |deriv P.g (Hp p (x, y))| * dHx p (x, y) ^ 2 := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_mono_on (by norm_num) (cC.neg.intervalIntegrable _ _)
      (cA.intervalIntegrable _ _)
    intro x _
    have e : -(deriv P.g (Hp p (x, y)) * dHx p (x, y) * dHx p (x, y)) =
        (-deriv P.g (Hp p (x, y))) * dHx p (x, y) ^ 2 := by ring
    rw [Pi.neg_apply, e]
    exact mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg _)
  -- `|∂ₓH| ≤ 1` where `g'(H) ≠ 0`
  have hAD : ∫ x in (-1 : ℝ)..1, |deriv P.g (Hp p (x, y))| * dHx p (x, y) ^ 2 ≤
      ∫ x in (-1 : ℝ)..1, |deriv P.g (Hp p (x, y))| * |dHx p (x, y)| := by
    apply intervalIntegral.integral_mono_on (by norm_num) (cA.intervalIntegrable _ _)
      (cD.intervalIntegrable _ _)
    intro x _
    by_cases h : P.b < Hp p (x, y)
    · simp [P.deriv_eq_zero_of_gt h]
    · have hH : Hp p (x, y) < 1 / 2 := lt_of_le_of_lt (not_lt.mp h) P.b_lt
      have hN : Np p (x, y) < 1 := (Hp_lt_half_iff hp _).1 hH
      have hd : |dHx p (x, y)| ≤ 1 := (abs_dHx_le_Np hp _).trans hN.le
      have : dHx p (x, y) ^ 2 ≤ |dHx p (x, y)| := by
        rw [← sq_abs]; nlinarith [abs_nonneg (dHx p (x, y))]
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  -- split at `0` and substitute `E = H_p(x,y)` on each half
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (cD.intervalIntegrable (μ := volume) (-1) 0) (cD.intervalIntegrable (μ := volume) 0 1))
  have hsubst : ∀ c d : ℝ, ∫ x in c..d, |deriv P.g (Hp p (x, y))| * dHx p (x, y) =
      ∫ E in Hp p (c, y)..Hp p (d, y), |deriv P.g E| := fun c d =>
    intervalIntegral.integral_comp_mul_deriv (f := fun x => Hp p (x, y))
      (f' := fun x => dHx p (x, y)) (g := fun E => |deriv P.g E|)
      (fun x _ => hasDerivAt_Hp_x hp (hz x)) cdHx.continuousOn (continuous_abs.comp P.continuous_deriv)
  have hR : ∫ x in (0 : ℝ)..1, |deriv P.g (Hp p (x, y))| * |dHx p (x, y)| ≤ ∫ E, |deriv P.g E| := by
    have e : ∫ x in (0 : ℝ)..1, |deriv P.g (Hp p (x, y))| * |dHx p (x, y)| =
        ∫ x in (0 : ℝ)..1, |deriv P.g (Hp p (x, y))| * dHx p (x, y) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      simp only [abs_of_nonneg (dHx_nonneg hp (show 0 ≤ ((x, y) : ℝ × ℝ).1 from hx.1))]
    rw [e, hsubst]
    exact (le_abs_self _).trans (abs_intervalIntegral_le_integral (fun _ => abs_nonneg _)
      P.integrable_abs_deriv _ _)
  have hL : ∫ x in (-1 : ℝ)..0, |deriv P.g (Hp p (x, y))| * |dHx p (x, y)| ≤ ∫ E, |deriv P.g E| := by
    have e : ∫ x in (-1 : ℝ)..0, |deriv P.g (Hp p (x, y))| * |dHx p (x, y)| =
        -∫ x in (-1 : ℝ)..0, |deriv P.g (Hp p (x, y))| * dHx p (x, y) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
      simp only [abs_of_nonpos (dHx_nonpos hp (show ((x, y) : ℝ × ℝ).1 ≤ 0 from hx.2))]
      ring
    rw [e, hsubst]
    exact (neg_le_abs _).trans (abs_intervalIntegral_le_integral (fun _ => abs_nonneg _)
      P.integrable_abs_deriv _ _)
  have hF : ∫ x in (-1 : ℝ)..1, costX p P.g (x, y) =
      ∫ x in (-1 : ℝ)..1, (|deriv P.g (Hp p (x, y))| * dHx p (x, y) ^ 2 +
        P.g (Hp p (x, y)) * dHxx p (x, y)) := rfl
  rw [intervalIntegral.integral_add (cA.intervalIntegrable _ _) (cB.intervalIntegrable _ _)] at hF
  linarith

/-- **Horizontal part of the cost**: `∫_{ℝ²} (|g'(H)| (∂ₓH)² + g(H) ∂ₓₓH) ≤ 8 ∫ |g'|`. -/
theorem lintegral_costX_le (hp : 0 < p) (P : Profile) :
    ∫⁻ z, ENNReal.ofReal (costX p P.g z) ≤ ENNReal.ofReal (8 * ∫ E, |deriv P.g E|) := by
  have hmeas : Measurable fun z => ENNReal.ofReal (costX p P.g z) :=
    ENNReal.measurable_ofReal.comp (continuous_costX hp P).measurable
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hmeas.aemeasurable]
  set c := ∫ E, |deriv P.g E| with hc_def
  have hc : 0 ≤ c := integral_nonneg (fun E => abs_nonneg _)
  have hinner : ∀ y : ℝ, y ≠ 0 → ∫⁻ x, ENNReal.ofReal (costX p P.g (x, y)) ≤
      (Ioo (-1 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (4 * c)) y := by
    intro y hy
    by_cases hy1 : y ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hy1]
      have hsupp : Function.support (fun x => ENNReal.ofReal (costX p P.g (x, y))) ⊆ Ioc (-1) 1 := by
        intro x hx
        by_contra hx'
        apply hx
        have h1 : 1 ≤ |x| := by
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx'
          rcases hx' with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        show ENNReal.ofReal (costX p P.g (x, y)) = 0
        rw [costX_eq_zero_of_Hp_gt P (lt_of_lt_of_le P.b_lt (Hp_ge_half_of_one_le_abs_fst hp h1))]
        simp
      rw [← setLIntegral_eq_of_support_subset hsupp]
      have hcont : Continuous fun x : ℝ => costX p P.g (x, y) :=
        (continuous_costX hp P).comp (continuous_id.prodMk continuous_const)
      rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall (fun x => costX_nonneg hp P _))]
      apply ENNReal.ofReal_le_ofReal
      rw [← intervalIntegral.integral_of_le (by norm_num)]
      exact line_integral_costX_le hp P hy
    · rw [indicator_of_notMem hy1]
      have h1 : 1 ≤ |y| := by
        simp only [mem_Ioo, not_and_or, not_lt] at hy1
        rcases hy1 with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have h0 : ∀ x, costX p P.g (x, y) = 0 := fun x =>
        costX_eq_zero_of_Hp_gt P (lt_of_lt_of_le P.b_lt (Hp_ge_half_of_one_le_abs_snd hp h1))
      simp [h0]
  calc ∫⁻ y, ∫⁻ x, ENNReal.ofReal (costX p P.g (x, y))
      ≤ ∫⁻ y, (Ioo (-1 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (4 * c)) y := by
        apply lintegral_mono_ae
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := 0))] with y hy
        exact hinner y hy
    _ = ENNReal.ofReal (4 * c) * volume (Ioo (-1 : ℝ) 1) :=
        lintegral_indicator_const measurableSet_Ioo _
    _ = ENNReal.ofReal (8 * c) := by
        rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- **Uniform cost of the smooth rotation field** (paper, §Realization and cost):
for every `p ≥ 1` and every admissible profile `g = G'`,
`∫_{ℝ²} |D v| ≤ 32 ∫ |g'|`, where `|D v|` is the sum of the absolute values of the four entries
of the Jacobian matrix (which dominates the operator and Frobenius norms).  The bound is uniform
in `p` and in the thinness of the discarded energy bands. -/
theorem lintegral_entrySum_fderiv_rotField_le (hp : 0 < p) (P : Profile) :
    ∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ (rotField p P.g) z)) ≤
      ENNReal.ofReal (32 * ∫ E, |deriv P.g E|) := by
  set c := ∫ E, |deriv P.g E| with hc_def
  have hc : 0 ≤ c := integral_nonneg (fun E => abs_nonneg _)
  have hX := lintegral_costX_le hp P
  have hmX : Measurable fun z => ENNReal.ofReal (costX p P.g z) :=
    ENNReal.measurable_ofReal.comp (continuous_costX hp P).measurable
  have hmY : Measurable fun z => ENNReal.ofReal (costY p P.g z) :=
    ENNReal.measurable_ofReal.comp (continuous_costY hp P).measurable
  have hY : ∫⁻ z, ENNReal.ofReal (costY p P.g z) = ∫⁻ z, ENNReal.ofReal (costX p P.g z) := by
    simp_rw [costY_eq_costX_swap]
    rw [Measure.volume_eq_prod]
    exact lintegral_prod_swap (fun z => ENNReal.ofReal (costX p P.g z))
  calc ∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ (rotField p P.g) z))
      ≤ ∫⁻ z, (2 * ENNReal.ofReal (costX p P.g z) + 2 * ENNReal.ofReal (costY p P.g z)) := by
        apply lintegral_mono
        intro z
        calc ENNReal.ofReal (entrySum (fderiv ℝ (rotField p P.g) z))
            ≤ ENNReal.ofReal (2 * costX p P.g z + 2 * costY p P.g z) :=
              ENNReal.ofReal_le_ofReal (entrySum_fderiv_le hp P z)
          _ = _ := by
              rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (costX_nonneg hp P z))
                (mul_nonneg zero_le_two (costY_nonneg hp P z)), ENNReal.ofReal_mul zero_le_two,
                ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    _ ≤ 2 * ENNReal.ofReal (8 * c) + 2 * ENNReal.ofReal (8 * c) := by
        rw [lintegral_add_left (hmX.const_mul 2), lintegral_const_mul _ hmX,
          lintegral_const_mul _ hmY, hY]
        rw [← hc_def] at hX
        gcongr
    _ = ENNReal.ofReal (32 * c) := by
        have h8 : 0 ≤ 2 * (8 * c) := mul_nonneg zero_le_two (mul_nonneg (by norm_num) hc)
        rw [show (32 : ℝ) * c = 2 * (8 * c) + 2 * (8 * c) by ring, ENNReal.ofReal_add h8 h8,
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

end Cost

/-! ## Part E. The flow of the rotation field and the exact quarter-turn -/

section Flow

open scoped ContDiff
open Real

variable {p : ℕ}

/-- The unit vector `(cos θ, sin θ)`. -/
def uvec (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- The angular profile `f(θ) = H_p(cos θ, sin θ)`. -/
def fθ (p : ℕ) (θ : ℝ) : ℝ := Hp p (uvec θ)

lemma uvec_add_pi_div_two (θ : ℝ) : uvec (θ + π / 2) = rot90 (uvec θ) := by
  simp [uvec, rot90, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

lemma uvec_ne_zero (θ : ℝ) : uvec θ ≠ 0 := by
  intro h
  have h1 : Real.cos θ = 0 := congrArg Prod.fst h
  have h2 : Real.sin θ = 0 := congrArg Prod.snd h
  have := Real.cos_sq_add_sin_sq θ
  rw [h1, h2] at this; norm_num at this

lemma fθ_add_pi_div_two (p : ℕ) (θ : ℝ) : fθ p (θ + π / 2) = fθ p θ := by
  simp only [fθ, uvec_add_pi_div_two, Hp_rot90]

lemma fθ_le_half (hp : 0 < p) (θ : ℝ) : fθ p θ ≤ 1 / 2 := by
  rw [fθ, Hp_le_half_iff hp, ← pow_le_pow_iff_left₀ (Np_nonneg _ _) zero_le_one (by omega : 2 * p ≠ 0),
    Np_pow hp, one_pow]
  have h1 : Real.cos θ ^ (2 * p) ≤ Real.cos θ ^ 2 := by
    rw [pow_mul]; exact pow_le_of_le_one (sq_nonneg _) (Real.cos_sq_le_one θ) (by omega)
  have h2 : Real.sin θ ^ (2 * p) ≤ Real.sin θ ^ 2 := by
    rw [pow_mul]; exact pow_le_of_le_one (sq_nonneg _) (Real.sin_sq_le_one θ) (by omega)
  have := Real.cos_sq_add_sin_sq θ
  show Real.cos θ ^ (2 * p) + Real.sin θ ^ (2 * p) ≤ 1
  linarith

lemma quarter_le_fθ (hp : 0 < p) (θ : ℝ) : 1 / 4 ≤ fθ p θ := by
  rw [fθ, Hp_eq hp]
  have h1 := abs_fst_le_Np hp (uvec θ)
  have h2 := abs_snd_le_Np hp (uvec θ)
  have c1 : Real.cos θ ^ 2 ≤ Np p (uvec θ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have c2 : Real.sin θ ^ 2 ≤ Np p (uvec θ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have := Real.cos_sq_add_sin_sq θ
  linarith

lemma fθ_pos (hp : 0 < p) (θ : ℝ) : 0 < fθ p θ := lt_of_lt_of_le (by norm_num) (quarter_le_fθ hp θ)

lemma continuous_uvec : Continuous uvec := Real.continuous_cos.prodMk Real.continuous_sin

lemma continuous_fθ (p : ℕ) : Continuous (fθ p) := (continuous_Hp p).comp continuous_uvec

lemma hasDerivAt_uvec (θ : ℝ) : HasDerivAt uvec (-Real.sin θ, Real.cos θ) θ :=
  (Real.hasDerivAt_cos θ).prodMk (Real.hasDerivAt_sin θ)

/-- The Fréchet derivative of `H_p` away from the origin is `w ↦ w₁ ∂ₓH + w₂ ∂_yH`. -/
lemma hasFDerivAt_Hp (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) :
    HasFDerivAt (Hp p) (fderiv ℝ (Hp p) z) z :=
  ((contDiffAt_Hp hp hz).differentiableAt (by simp)).hasFDerivAt

lemma fderiv_Hp_apply (hp : 0 < p) {z : ℝ × ℝ} (hz : z ≠ 0) (w : ℝ × ℝ) :
    fderiv ℝ (Hp p) z w = w.1 * dHx p z + w.2 * dHy p z := by
  obtain ⟨x, y⟩ := z
  have e1 : fderiv ℝ (Hp p) (x, y) (1, 0) = dHx p (x, y) := by
    have hc : HasDerivAt (fun t : ℝ => ((t, y) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    have h := (hasFDerivAt_Hp hp hz).comp_hasDerivAt x hc
    exact h.unique (hasDerivAt_Hp_x hp hz)
  have e2 : fderiv ℝ (Hp p) (x, y) (0, 1) = dHy p (x, y) := by
    have hc : HasDerivAt (fun t : ℝ => ((x, t) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    have h := (hasFDerivAt_Hp hp hz).comp_hasDerivAt y hc
    exact h.unique (hasDerivAt_Hp_y hp hz)
  have hw : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, e1, e2, smul_eq_mul, smul_eq_mul]

/-- The derivative of the angular profile. -/
def dfθ (p : ℕ) (θ : ℝ) : ℝ := -Real.sin θ * dHx p (uvec θ) + Real.cos θ * dHy p (uvec θ)

lemma hasDerivAt_fθ (hp : 0 < p) (θ : ℝ) : HasDerivAt (fθ p) (dfθ p θ) θ := by
  have h := (hasFDerivAt_Hp hp (uvec_ne_zero θ)).comp_hasDerivAt θ (hasDerivAt_uvec θ)
  rw [fderiv_Hp_apply hp (uvec_ne_zero θ)] at h
  exact h

/-- Euler's identity on the unit circle: `cos θ ∂ₓH + sin θ ∂_yH = 2 f(θ)`. -/
lemma euler_uvec (hp : 0 < p) (θ : ℝ) :
    Real.cos θ * dHx p (uvec θ) + Real.sin θ * dHy p (uvec θ) = 2 * fθ p θ :=
  euler_Hp hp (uvec θ)

/-- In the frame `(uvec, uvec^⊥)`, `J∇H(uvec) = -f' uvec + 2 f uvec^⊥` (first component). -/
lemma frame_fst (hp : 0 < p) (θ : ℝ) :
    dfθ p θ * Real.cos θ + 2 * fθ p θ * Real.sin θ = dHy p (uvec θ) := by
  unfold dfθ
  linear_combination (-Real.sin θ) * euler_uvec hp θ + dHy p (uvec θ) * Real.cos_sq_add_sin_sq θ

/-- In the frame `(uvec, uvec^⊥)`, `J∇H(uvec) = -f' uvec + 2 f uvec^⊥` (second component). -/
lemma frame_snd (hp : 0 < p) (θ : ℝ) :
    -(dfθ p θ * Real.sin θ) + 2 * fθ p θ * Real.cos θ = dHx p (uvec θ) := by
  unfold dfθ
  linear_combination (-Real.cos θ) * euler_uvec hp θ + dHx p (uvec θ) * Real.cos_sq_add_sin_sq θ

lemma sP_smul (p : ℕ) (c : ℝ) (z : ℝ × ℝ) : sP p (c • z) = c ^ (2 * p) * sP p z := by
  simp only [sP, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow]; ring

/-- Degree-one homogeneity of `∂ₓH_p`. -/
lemma dHx_smul (hp : 0 < p) {c : ℝ} (hc : c ≠ 0) (z : ℝ × ℝ) : dHx p (c • z) = c * dHx p z := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  unfold dHx
  rw [Hp_smul hp, sP_smul, e1]
  simp only [Prod.smul_fst, smul_eq_mul, mul_pow]
  rcases eq_or_ne (sP (k + 1) z) 0 with h | h
  · simp [h]
  · field_simp
    ring

lemma dHy_smul (hp : 0 < p) {c : ℝ} (hc : c ≠ 0) (z : ℝ × ℝ) : dHy p (c • z) = c * dHy p z := by
  rw [dHy_eq_dHx_swap, dHy_eq_dHx_swap, show (c • z).swap = c • z.swap from rfl, dHx_smul hp hc]

/-! ### Angular time and its inverse -/

/-- The angular time `τ(θ) = ∫₀^θ dφ / (2 f(φ))` needed by the flow of `H_p` to turn from angle `0`
to angle `θ`. -/
def τ (p : ℕ) (θ : ℝ) : ℝ := ∫ φ in (0 : ℝ)..θ, 1 / (2 * fθ p φ)

/-- The quarter period `T_p = τ(π/2)`. -/
def Tq (p : ℕ) : ℝ := τ p (π / 2)

lemma continuous_inv_fθ (hp : 0 < p) : Continuous fun φ => 1 / (2 * fθ p φ) :=
  continuous_const.div (continuous_const.mul (continuous_fθ p))
    (fun φ => by have := fθ_pos hp φ; positivity)

lemma hasDerivAt_τ (hp : 0 < p) (θ : ℝ) : HasDerivAt (τ p) (1 / (2 * fθ p θ)) θ :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_inv_fθ hp).intervalIntegrable _ _)
    ((continuous_inv_fθ hp).stronglyMeasurableAtFilter _ _) (continuous_inv_fθ hp).continuousAt

lemma continuous_τ (hp : 0 < p) : Continuous (τ p) :=
  continuous_iff_continuousAt.2 fun θ => (hasDerivAt_τ hp θ).continuousAt

lemma τ_strictMono (hp : 0 < p) : StrictMono (τ p) := by
  apply strictMono_of_deriv_pos
  intro θ
  rw [(hasDerivAt_τ hp θ).deriv]
  have := fθ_pos hp θ
  positivity

lemma τ_add_pi_div_two (hp : 0 < p) (θ : ℝ) : τ p (θ + π / 2) = τ p θ + Tq p := by
  have hint := continuous_inv_fθ (p := p) hp
  unfold τ Tq
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2) (hint.intervalIntegrable _ _)
    (hint.intervalIntegrable _ _)]
  have : ∫ φ in (π / 2)..(θ + π / 2), 1 / (2 * fθ p φ) = ∫ φ in (0 : ℝ)..θ, 1 / (2 * fθ p φ) := by
    have h := intervalIntegral.integral_comp_add_right (fun φ => 1 / (2 * fθ p φ)) (π / 2)
      (a := 0) (b := θ)
    simp only [zero_add] at h
    rw [← h]
    congr 1
    funext φ
    rw [fθ_add_pi_div_two]
  rw [this, add_comm]
  rfl

lemma le_τ (hp : 0 < p) {θ : ℝ} (hθ : 0 ≤ θ) : θ ≤ τ p θ := by
  have h := intervalIntegral.integral_mono_on hθ (continuous_const.intervalIntegrable (μ := volume) 0 θ)
    ((continuous_inv_fθ hp).intervalIntegrable 0 θ) (f := fun _ => (1 : ℝ))
    (fun φ _ => by
      have h1 := fθ_le_half hp φ
      have h2 := fθ_pos hp φ
      rw [le_div_iff₀ (by positivity)]; linarith)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h
  exact h

lemma τ_le (hp : 0 < p) {θ : ℝ} (hθ : θ ≤ 0) : τ p θ ≤ θ := by
  have h := intervalIntegral.integral_mono_on hθ (continuous_const.intervalIntegrable (μ := volume) θ 0)
    ((continuous_inv_fθ hp).intervalIntegrable θ 0) (f := fun _ => (1 : ℝ))
    (fun φ _ => by
      have h1 := fθ_le_half hp φ
      have h2 := fθ_pos hp φ
      rw [le_div_iff₀ (by positivity)]; linarith)
  unfold τ
  rw [intervalIntegral.integral_symm]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
  linarith

lemma τ_surjective (hp : 0 < p) : Function.Surjective (τ p) := by
  apply (continuous_τ hp).surjective
  · exact Filter.tendsto_atTop_mono' Filter.atTop
      (Filter.eventually_atTop.2 ⟨0, fun θ hθ => le_τ hp hθ⟩) Filter.tendsto_id
  · exact Filter.tendsto_atBot_mono' Filter.atBot
      (Filter.eventually_atBot.2 ⟨0, fun θ hθ => τ_le hp hθ⟩) Filter.tendsto_id

lemma Tq_pos (hp : 0 < p) : 0 < Tq p :=
  lt_of_lt_of_le (by positivity) (le_τ hp (by positivity : (0 : ℝ) ≤ π / 2))

/-- The quarter period is at most `π`. -/
lemma Tq_le_pi (hp : 0 < p) : Tq p ≤ π := by
  have h := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ π / 2)
    ((continuous_inv_fθ hp).intervalIntegrable (μ := volume) 0 (π / 2))
    (continuous_const.intervalIntegrable 0 (π / 2)) (g := fun _ => (2 : ℝ))
    (fun φ _ => by
      have h1 := quarter_le_fθ hp φ
      rw [div_le_iff₀ (by linarith)]; linarith)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  unfold Tq τ
  linarith

/-- The inverse `Θ = τ⁻¹` of the angular time. -/
def Θ (p : ℕ) (s : ℝ) : ℝ := Function.invFun (τ p) s

lemma τ_Θ (hp : 0 < p) (s : ℝ) : τ p (Θ p s) = s := Function.invFun_eq (τ_surjective hp s)

lemma Θ_τ (hp : 0 < p) (θ : ℝ) : Θ p (τ p θ) = θ :=
  Function.leftInverse_invFun (τ_strictMono hp).injective θ

lemma continuous_Θ (hp : 0 < p) : Continuous (Θ p) := by
  set e := StrictMono.orderIsoOfSurjective (τ p) (τ_strictMono hp) (τ_surjective hp)
  have : Θ p = ⇑e.symm := by
    funext s
    have h1 : τ p (e.symm s) = s := by
      have := e.apply_symm_apply s
      rwa [StrictMono.coe_orderIsoOfSurjective] at this
    rw [← h1, Θ_τ hp, h1]
  rw [this]; exact e.symm.continuous

lemma hasDerivAt_Θ (hp : 0 < p) (s : ℝ) : HasDerivAt (Θ p) (2 * fθ p (Θ p s)) s := by
  have h := HasDerivAt.of_local_left_inverse (continuous_Θ hp).continuousAt (hasDerivAt_τ hp (Θ p s))
    (by have := fθ_pos hp (Θ p s); positivity) (Filter.Eventually.of_forall (τ_Θ hp))
  rwa [one_div, inv_inv] at h

lemma Θ_add_Tq (hp : 0 < p) (s : ℝ) : Θ p (s + Tq p) = Θ p s + π / 2 := by
  have : s + Tq p = τ p (Θ p s + π / 2) := by rw [τ_add_pi_div_two hp, τ_Θ hp]
  rw [this, Θ_τ hp]

/-! ### The explicit flow -/

/-- The point with energy `E` on the ray of angle `θ`: `√(E/f(θ)) (cos θ, sin θ)`. -/
def rayPt (p : ℕ) (E θ : ℝ) : ℝ × ℝ := Real.sqrt (E / fθ p θ) • uvec θ

lemma Hp_rayPt (hp : 0 < p) {E : ℝ} (hE : 0 ≤ E) (θ : ℝ) : Hp p (rayPt p E θ) = E := by
  have hf := fθ_pos hp θ
  rw [rayPt, Hp_smul hp, Real.sq_sqrt (div_nonneg hE hf.le)]
  change E / fθ p θ * fθ p θ = E
  field_simp

/-- Polar angle of a point of the plane (`Complex.arg`). -/
def angle (z : ℝ × ℝ) : ℝ := Complex.arg (⟨z.1, z.2⟩ : ℂ)

/-- Euclidean modulus of a point of the plane. -/
def eucl (z : ℝ × ℝ) : ℝ := ‖(⟨z.1, z.2⟩ : ℂ)‖

lemma eucl_smul_uvec_angle (z : ℝ × ℝ) : eucl z • uvec (angle z) = z := by
  ext
  · show ‖(⟨z.1, z.2⟩ : ℂ)‖ * Real.cos (Complex.arg ⟨z.1, z.2⟩) = z.1
    rw [Complex.norm_mul_cos_arg]
  · show ‖(⟨z.1, z.2⟩ : ℂ)‖ * Real.sin (Complex.arg ⟨z.1, z.2⟩) = z.2
    rw [Complex.norm_mul_sin_arg]

lemma Hp_eq_eucl_sq (hp : 0 < p) (z : ℝ × ℝ) : Hp p z = eucl z ^ 2 * fθ p (angle z) := by
  conv_lhs => rw [← eucl_smul_uvec_angle z]
  rw [Hp_smul hp]; rfl

lemma rayPt_angle (hp : 0 < p) (z : ℝ × ℝ) : rayPt p (Hp p z) (angle z) = z := by
  have hf := fθ_pos hp (angle z)
  have hr : 0 ≤ eucl z := norm_nonneg _
  rw [rayPt, Hp_eq_eucl_sq hp, mul_div_assoc, div_self hf.ne', mul_one, Real.sqrt_sq hr,
    eucl_smul_uvec_angle]

lemma rot90_smul (c : ℝ) (w : ℝ × ℝ) : rot90 (c • w) = c • rot90 w := by
  ext <;> simp [rot90]

lemma dHx_zero (hp : 0 < p) : dHx p 0 = 0 := by simp [dHx, Hp_zero hp]

lemma dHy_zero (hp : 0 < p) : dHy p 0 = 0 := by simp [dHy, Hp_zero hp]

lemma rotField_zero (hp : 0 < p) (g : ℝ → ℝ) : rotField p g 0 = 0 := by
  simp [rotField, dHx_zero hp, dHy_zero hp]

/-- `∂_θ` of the energy-`E` ray point: `J∇H/(2f)`. -/
lemma hasDerivAt_rayPt (hp : 0 < p) {E : ℝ} (hE : 0 < E) (θ : ℝ) :
    HasDerivAt (rayPt p E)
      ((1 / (2 * fθ p θ)) • ((-(dHy p (rayPt p E θ)), dHx p (rayPt p E θ)) : ℝ × ℝ)) θ := by
  have hf := fθ_pos hp θ
  have hl0 : 0 < Real.sqrt (E / fθ p θ) := Real.sqrt_pos.2 (div_pos hE hf)
  have hl2 : Real.sqrt (E / fθ p θ) ^ 2 = E / fθ p θ := Real.sq_sqrt (div_pos hE hf).le
  have h1 : HasDerivAt (fun θ => E / fθ p θ) ((0 * fθ p θ - E * dfθ p θ) / fθ p θ ^ 2) θ :=
    (hasDerivAt_const θ E).div (hasDerivAt_fθ hp θ) hf.ne'
  have h2 := h1.sqrt (div_pos hE hf).ne'
  have h3 := h2.smul (hasDerivAt_uvec θ)
  refine h3.congr_deriv ?_
  have hfr := frame_fst hp θ
  have hsn := frame_snd hp θ
  rw [rayPt, dHx_smul hp hl0.ne', dHy_smul hp hl0.ne']
  generalize Real.sqrt (E / fθ p θ) = l at hl0 hl2 ⊢
  have hE' : E = l ^ 2 * fθ p θ := by rw [hl2]; field_simp
  subst hE'
  rw [← hfr, ← hsn]
  ext
  · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, uvec]
    field_simp
    ring
  · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, uvec]
    field_simp
    ring

/-- **The explicit flow** of `v = g(H_p)·(-∂_yH_p, ∂ₓH_p)`: the point `z` keeps its energy
`E = H_p(z)` and its angular time `τ` advances at the constant rate `g(E)`. -/
def flow (p : ℕ) (g : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  rayPt p (Hp p z) (Θ p (τ p (angle z) + g (Hp p z) * t))

lemma flow_zero (hp : 0 < p) (g : ℝ → ℝ) (z : ℝ × ℝ) : flow p g 0 z = z := by
  simp only [flow, mul_zero, add_zero, Θ_τ hp, rayPt_angle hp]

/-- Conservation of energy along the flow. -/
lemma Hp_flow (hp : 0 < p) (g : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : Hp p (flow p g t z) = Hp p z :=
  Hp_rayPt hp (Hp_nonneg hp z) _

/-- **The flow solves the ODE** `∂ₜ Φ(t,z) = v(Φ(t,z))`. -/
theorem hasDerivAt_flow (hp : 0 < p) (P : Profile) (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun t => flow p P.g t z) (rotField p P.g (flow p P.g t z)) t := by
  rcases (Hp_nonneg hp z).eq_or_lt with hE | hE
  · have h0 : ∀ t, flow p P.g t z = 0 := fun t => by
      simp only [flow, ← hE, zero_div, Real.sqrt_zero, zero_smul, rayPt]
    rw [show (fun t => flow p P.g t z) = fun _ => (0 : ℝ × ℝ) from funext h0, h0 t, rotField_zero hp]
    exact hasDerivAt_const t 0
  · have hs : HasDerivAt (fun t => τ p (angle z) + P.g (Hp p z) * t) (P.g (Hp p z)) t := by
      have := ((hasDerivAt_id t).const_mul (P.g (Hp p z))).const_add (τ p (angle z))
      simpa using this
    have hθ := (hasDerivAt_Θ hp (τ p (angle z) + P.g (Hp p z) * t)).comp t hs
    have h := (hasDerivAt_rayPt hp hE (Θ p (τ p (angle z) + P.g (Hp p z) * t))).scomp t hθ
    refine h.congr_deriv ?_
    have hf := fθ_pos hp (Θ p (τ p (angle z) + P.g (Hp p z) * t))
    rw [rotField, Hp_flow hp]
    simp only [flow]
    ext
    · simp only [Prod.smul_fst, smul_eq_mul]; field_simp
    · simp only [Prod.smul_snd, smul_eq_mul]; field_simp

/-- Points whose energy level is not moved (`g(H_p(z)) = 0`) stay fixed. -/
lemma flow_of_g_eq_zero (hp : 0 < p) (g : ℝ → ℝ) {z : ℝ × ℝ} (hg : g (Hp p z) = 0) (t : ℝ) :
    flow p g t z = z := by
  simp only [flow, hg, zero_mul, add_zero, Θ_τ hp, rayPt_angle hp]

/-- On levels where `g = 1`, advancing by the quarter period applies the quarter-turn. -/
lemma flow_add_Tq (hp : 0 < p) (g : ℝ → ℝ) {z : ℝ × ℝ} (hg : g (Hp p z) = 1) (t : ℝ) :
    flow p g (t + Tq p) z = rot90 (flow p g t z) := by
  simp only [flow, hg, one_mul]
  rw [← add_assoc, Θ_add_Tq hp, rayPt, rayPt, uvec_add_pi_div_two, fθ_add_pi_div_two, rot90_smul]

/-- **Exact quarter-turn**: on the energy levels where `g = 1`, the flow at the quarter period
`T_p = τ(π/2)` is the Euclidean counterclockwise quarter-turn. -/
theorem flow_Tq_of_g_eq_one (hp : 0 < p) (g : ℝ → ℝ) {z : ℝ × ℝ} (hg : g (Hp p z) = 1) :
    flow p g (Tq p) z = rot90 z := by
  have := flow_add_Tq hp g hg 0
  rwa [zero_add, flow_zero hp] at this

/-- **Exact half-turn**: on the energy levels where `g = 1`, the flow at time `2 T_p` is `z ↦ -z`. -/
theorem flow_two_Tq_of_g_eq_one (hp : 0 < p) (g : ℝ → ℝ) {z : ℝ × ℝ} (hg : g (Hp p z) = 1) :
    flow p g (2 * Tq p) z = -z := by
  rw [two_mul, flow_add_Tq hp g hg, flow_Tq_of_g_eq_one hp g hg]
  ext <;> simp [rot90]

/-- The flow fixes every point outside `{H_p ≤ b}`, in particular outside `K_p` and outside the
square `(-1,1)²`. -/
lemma flow_of_Hp_gt (hp : 0 < p) (P : Profile) {z : ℝ × ℝ} (hz : P.b < Hp p z) (t : ℝ) :
    flow p P.g t z = z :=
  flow_of_g_eq_zero hp P.g (P.eq_zero_of_ge _ hz.le) t

lemma flow_of_not_mem_square (hp : 0 < p) (P : Profile) {z : ℝ × ℝ}
    (hz : z ∉ rect (-1) 1 (-1) 1) (t : ℝ) : flow p P.g t z = z := by
  apply flow_of_Hp_gt hp P
  by_contra h
  exact hz (Kp_subset_square hp (lt_of_le_of_lt (not_lt.mp h) P.b_lt))

/-- **Uniqueness**: every solution of `γ' = v(γ)` on `ℝ` is a flow line. -/
theorem eq_flow_of_hasDerivAt (hp : 0 < p) (P : Profile) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (rotField p P.g (γ t)) t) : γ = fun t => flow p P.g t (γ 0) := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hasCompactSupport_rotField hp P)
    (contDiff_rotField hp P) (by simp)
  exact ODE_solution_unique_univ (v := fun _ => rotField p P.g) (s := fun _ => univ) (K := K)
    (fun _ => hK.lipschitzOnWith) (fun t => ⟨hγ t, mem_univ _⟩)
    (fun t => ⟨hasDerivAt_flow hp P (γ 0) t, mem_univ _⟩) (t₀ := 0) (flow_zero hp P.g _).symm

/-- **Group law** of the flow. -/
theorem flow_add (hp : 0 < p) (P : Profile) (s t : ℝ) (z : ℝ × ℝ) :
    flow p P.g (s + t) z = flow p P.g s (flow p P.g t z) := by
  have hγ : ∀ u, HasDerivAt (fun u => flow p P.g (u + t) z) (rotField p P.g (flow p P.g (u + t) z)) u :=
    fun u => by
      have := (hasDerivAt_flow hp P z (u + t)).scomp u ((hasDerivAt_id u).add_const t)
      simpa [Function.comp_def] using this
  have := congrFun (eq_flow_of_hasDerivAt hp P hγ) s
  simpa using this

/-- Each time-`t` map of the flow is a bijection of the plane, with inverse the time-`(-t)` map. -/
theorem flow_neg_flow (hp : 0 < p) (P : Profile) (t : ℝ) (z : ℝ × ℝ) :
    flow p P.g (-t) (flow p P.g t z) = z := by
  rw [← flow_add hp P, neg_add_cancel, flow_zero hp]

theorem flow_bijective (hp : 0 < p) (P : Profile) (t : ℝ) : Function.Bijective (flow p P.g t) := by
  refine ⟨fun z w h => ?_, fun w => ⟨flow p P.g (-t) w, ?_⟩⟩
  · have := congrArg (flow p P.g (-t)) h
    rwa [flow_neg_flow hp P, flow_neg_flow hp P] at this
  · have := flow_neg_flow hp P (-t) w
    rwa [neg_neg] at this

end Flow

/-! ## Part G. The flow maps preserve area -/

section MeasurePreserving

open scoped ContDiff
open Real

variable {p : ℕ}

lemma uvec_add_two_pi (θ : ℝ) : uvec (θ + 2 * π) = uvec θ := by
  simp [uvec, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma fθ_add_two_pi (p : ℕ) (θ : ℝ) : fθ p (θ + 2 * π) = fθ p θ := by
  have : θ + 2 * π = θ + π / 2 + π / 2 + π / 2 + π / 2 := by ring
  rw [this, fθ_add_pi_div_two, fθ_add_pi_div_two, fθ_add_pi_div_two, fθ_add_pi_div_two]

lemma rayPt_add_two_pi (p : ℕ) (E θ : ℝ) : rayPt p E (θ + 2 * π) = rayPt p E θ := by
  simp only [rayPt, fθ_add_two_pi, uvec_add_two_pi]

lemma τ_add_two_pi (hp : 0 < p) (θ : ℝ) : τ p (θ + 2 * π) = τ p θ + 4 * Tq p := by
  have : θ + 2 * π = θ + π / 2 + π / 2 + π / 2 + π / 2 := by ring
  rw [this, τ_add_pi_div_two hp, τ_add_pi_div_two hp, τ_add_pi_div_two hp, τ_add_pi_div_two hp]
  ring

lemma Θ_add_four_Tq (hp : 0 < p) (s : ℝ) : Θ p (s + 4 * Tq p) = Θ p s + 2 * π := by
  have : s + 4 * Tq p = τ p (Θ p s + 2 * π) := by rw [τ_add_two_pi hp, τ_Θ hp]
  rw [this, Θ_τ hp]

lemma continuous_rayPt (hp : 0 < p) : Continuous fun q : ℝ × ℝ => rayPt p q.1 q.2 := by
  unfold rayPt
  have hf : Continuous fun q : ℝ × ℝ => fθ p q.2 := (continuous_fθ p).comp continuous_snd
  have hdiv : Continuous fun q : ℝ × ℝ => q.1 / fθ p q.2 :=
    continuous_fst.div hf (fun q => (fθ_pos hp q.2).ne')
  exact (Real.continuous_sqrt.comp hdiv).smul (continuous_uvec.comp continuous_snd)

/-- **Translation invariance over a period**: for an `L`-periodic `h`,
`∫_{(α, α+L)} h(s + c) ds = ∫_{(α, α+L)} h(s) ds`. -/
lemma lintegral_Ioo_periodic_add {h : ℝ → ENNReal} {L : ℝ} (hL : 0 < L)
    (hper : Function.Periodic h L) (α c : ℝ) :
    ∫⁻ s in Ioo α (α + L), h (s + c) = ∫⁻ s in Ioo α (α + L), h s := by
  have : Fact (0 < L) := ⟨hL⟩
  rw [setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume)),
    setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume))]
  have hH : ∀ s : ℝ, h s = hper.lift (s : AddCircle L) := fun s => (hper.lift_coe s).symm
  calc ∫⁻ s in Ioc α (α + L), h (s + c)
      = ∫⁻ b : AddCircle L, hper.lift (b + (c : AddCircle L)) := by
        rw [← AddCircle.lintegral_preimage L α]
        congr 1
    _ = ∫⁻ b : AddCircle L, hper.lift b := lintegral_add_right_eq_self _ _
    _ = ∫⁻ s in Ioc α (α + L), h s := by
        rw [← AddCircle.lintegral_preimage L α]
        congr 1

/-- **Radial substitution** `E = r² c`: `∫_{r>0} r K(r²c) dr = (2c)⁻¹ ∫_{E>0} K(E) dE`. -/
lemma lintegral_radial {c : ℝ} (hc : 0 < c) (K : ℝ → ENNReal) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * K (r ^ 2 * c) =
      ENNReal.ofReal (1 / (2 * c)) * ∫⁻ E in Ioi (0 : ℝ), K E := by
  have himage : (fun r : ℝ => r ^ 2 * c) '' Ioi 0 = Ioi 0 := by
    ext E
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩; positivity
    · intro hE
      refine ⟨Real.sqrt (E / c), Real.sqrt_pos.2 (div_pos hE hc), ?_⟩
      rw [Real.sq_sqrt (div_pos hE hc).le]; field_simp
  have hinj : InjOn (fun r : ℝ => r ^ 2 * c) (Ioi 0) := by
    intro r hr s hs h
    have h' : r ^ 2 = s ^ 2 := by
      have := mul_right_cancel₀ hc.ne' h
      exact this
    exact (pow_left_inj₀ (le_of_lt hr) (le_of_lt hs) two_ne_zero).1 h'
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ => r ^ 2 * c) (2 * r * c) (Ioi 0) r := by
    intro r _
    have := ((hasDerivAt_pow 2 r).mul_const c).hasDerivWithinAt (s := Ioi 0)
    convert this using 1; push_cast; ring
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj K
  rw [himage] at h
  have h2 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |2 * r * c| * K (r ^ 2 * c) =
      ENNReal.ofReal (2 * c) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * K (r ^ 2 * c) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr' : (0 : ℝ) < r := hr
    dsimp only
    rw [abs_of_pos (mul_pos (mul_pos two_pos hr') hc), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2; ring
  rw [h, h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  rw [show 1 / (2 * c) * (2 * c) = 1 by field_simp, ENNReal.ofReal_one, one_mul]

/-- **Angular substitution** `s = τ(θ)`, `ds = dθ / (2 f(θ))`. -/
lemma lintegral_angular (hp : 0 < p) (H : ℝ → ENNReal) :
    ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (1 / (2 * fθ p θ)) * H (τ p θ) =
      ∫⁻ s in Ioo (τ p (-π)) (τ p π), H s := by
  have himage : τ p '' Ioo (-π) π = Ioo (τ p (-π)) (τ p π) := by
    have := OrderIso.image_Ioo (StrictMono.orderIsoOfSurjective (τ p) (τ_strictMono hp)
      (τ_surjective hp)) (-π) π
    simpa [StrictMono.coe_orderIsoOfSurjective] using this
  have hderiv : ∀ θ ∈ Ioo (-π) π, HasDerivWithinAt (τ p) (1 / (2 * fθ p θ)) (Ioo (-π) π) θ :=
    fun θ _ => (hasDerivAt_τ hp θ).hasDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv
    ((τ_strictMono hp).injective.injOn) H
  rw [himage] at h
  rw [h]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro θ _
  have := fθ_pos hp θ
  dsimp only
  rw [abs_of_pos (by positivity)]

lemma angle_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-π) π) : angle (r • uvec θ) = θ := by
  unfold angle uvec
  have : (⟨(r • (Real.cos θ, Real.sin θ)).1, (r • (Real.cos θ, Real.sin θ)).2⟩ : ℂ) =
      (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [this, Complex.arg_real_mul _ hr, Complex.arg_cos_add_sin_mul_I ⟨hθ.1, hθ.2.le⟩]

lemma measurable_angle : Measurable angle := by
  have : Measurable fun z : ℝ × ℝ => (⟨z.1, z.2⟩ : ℂ) := Complex.measurableEquivRealProd.symm.measurable
  exact Complex.measurable_arg.comp this

lemma continuous_g_Hp (P : Profile) : Continuous fun z => P.g (Hp p z) :=
  P.smooth.continuous.comp (continuous_Hp p)

lemma measurable_flow (hp : 0 < p) (P : Profile) (t : ℝ) : Measurable (flow p P.g t) := by
  have h1 : Measurable fun z => Θ p (τ p (angle z) + P.g (Hp p z) * t) :=
    (continuous_Θ hp).measurable.comp (((continuous_τ hp).measurable.comp measurable_angle).add
      ((continuous_g_Hp P).measurable.mul_const t))
  exact (continuous_rayPt hp).measurable.comp ((continuous_Hp p).measurable.prodMk h1)

/-- **Integrals along the flow** do not depend on the time: in energy/angular-time coordinates
`(E, s)` the area element is `dE ds` and the flow is the shear `s ↦ s + g(E) t`, periodic in `s`. -/
theorem lintegral_comp_flow (hp : 0 < p) (P : Profile) (t : ℝ) {F : ℝ × ℝ → ENNReal}
    (hF : Measurable F) :
    ∫⁻ z, F (flow p P.g t z) =
      ∫⁻ E in Ioi (0 : ℝ), ∫⁻ s in Ioo (τ p (-π)) (τ p (-π) + 4 * Tq p), F (rayPt p E (Θ p s)) := by
  have hpt : ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ENNReal.ofReal q.1 • F (flow p P.g t (polarCoord.symm q)) =
        ENNReal.ofReal q.1 * F (rayPt p (q.1 ^ 2 * fθ p q.2)
          (Θ p (τ p q.2 + P.g (q.1 ^ 2 * fθ p q.2) * t))) := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hsymm : polarCoord.symm (r, θ) = r • uvec θ := by
      rw [polarCoord_symm_apply]; ext <;> simp [uvec]
    rw [hsymm, smul_eq_mul]
    simp only [flow, Hp_smul hp, angle_polar hr hθ]
    rfl
  have cE : Continuous fun q : ℝ × ℝ => q.1 ^ 2 * fθ p q.2 :=
    (continuous_fst.pow 2).mul ((continuous_fθ p).comp continuous_snd)
  have hmeas1 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal q.1 * F (rayPt p (q.1 ^ 2 * fθ p q.2)
      (Θ p (τ p q.2 + P.g (q.1 ^ 2 * fθ p q.2) * t))) := by
    have hc : Continuous fun q : ℝ × ℝ => rayPt p (q.1 ^ 2 * fθ p q.2)
        (Θ p (τ p q.2 + P.g (q.1 ^ 2 * fθ p q.2) * t)) :=
      (continuous_rayPt hp).comp (cE.prodMk ((continuous_Θ hp).comp
        (((continuous_τ hp).comp continuous_snd).add ((P.smooth.continuous.comp cE).mul continuous_const))))
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul (hF.comp hc.measurable)
  have hmeas2 : Measurable (Function.uncurry fun (θ E : ℝ) => ENNReal.ofReal (1 / (2 * fθ p θ)) *
      F (rayPt p E (Θ p (τ p θ + P.g E * t)))) := by
    have hc : Continuous fun q : ℝ × ℝ => rayPt p q.2 (Θ p (τ p q.1 + P.g q.2 * t)) :=
      (continuous_rayPt hp).comp (continuous_snd.prodMk ((continuous_Θ hp).comp
        (((continuous_τ hp).comp continuous_fst).add
          ((P.smooth.continuous.comp continuous_snd).mul continuous_const))))
    have hc2 : Continuous fun q : ℝ × ℝ => 1 / (2 * fθ p q.1) :=
      continuous_const.div (continuous_const.mul ((continuous_fθ p).comp continuous_fst))
        (fun q => by have := fθ_pos hp q.1; positivity)
    exact (ENNReal.measurable_ofReal.comp hc2.measurable).mul (hF.comp hc.measurable)
  have hτπ : τ p π = τ p (-π) + 4 * Tq p := by
    have := τ_add_two_pi hp (-π)
    rwa [show -π + 2 * π = π by ring] at this
  have hper : ∀ E, Function.Periodic (fun s => F (rayPt p E (Θ p s))) (4 * Tq p) := fun E s => by
    simp only [Θ_add_four_Tq hp, rayPt_add_two_pi]
  calc ∫⁻ z, F (flow p P.g t z)
      = ∫⁻ q in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal q.1 * F (rayPt p (q.1 ^ 2 * fθ p q.2)
          (Θ p (τ p q.2 + P.g (q.1 ^ 2 * fθ p q.2) * t))) := by
        rw [← lintegral_comp_polarCoord_symm, polarCoord_target]
        exact setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpt
    _ = ∫⁻ θ in Ioo (-π) π, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * F (rayPt p (r ^ 2 * fθ p θ)
          (Θ p (τ p θ + P.g (r ^ 2 * fθ p θ) * t))) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact lintegral_prod_symm _ hmeas1.aemeasurable
    _ = ∫⁻ θ in Ioo (-π) π, ∫⁻ E in Ioi (0 : ℝ), ENNReal.ofReal (1 / (2 * fθ p θ)) *
          F (rayPt p E (Θ p (τ p θ + P.g E * t))) := by
        apply lintegral_congr; intro θ
        rw [lintegral_radial (fθ_pos hp θ) (fun E => F (rayPt p E (Θ p (τ p θ + P.g E * t)))),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ E in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (1 / (2 * fθ p θ)) *
          F (rayPt p E (Θ p (τ p θ + P.g E * t))) :=
        lintegral_lintegral_swap hmeas2.aemeasurable
    _ = ∫⁻ E in Ioi (0 : ℝ), ∫⁻ s in Ioo (τ p (-π)) (τ p π), F (rayPt p E (Θ p (s + P.g E * t))) := by
        apply lintegral_congr; intro E
        exact lintegral_angular hp (fun s => F (rayPt p E (Θ p (s + P.g E * t))))
    _ = ∫⁻ E in Ioi (0 : ℝ), ∫⁻ s in Ioo (τ p (-π)) (τ p (-π) + 4 * Tq p),
          F (rayPt p E (Θ p s)) := by
        rw [hτπ]
        apply lintegral_congr; intro E
        exact lintegral_Ioo_periodic_add (h := fun s => F (rayPt p E (Θ p s)))
          (by have := Tq_pos hp; positivity) (hper E) _ _

/-- **The flow maps preserve area**: every time-`t` map of the rotation field is a
measure-preserving bijection of the plane. -/
theorem measurePreserving_flow (hp : 0 < p) (P : Profile) (t : ℝ) :
    MeasurePreserving (flow p P.g t) volume volume := by
  refine ⟨measurable_flow hp P t, ?_⟩
  ext B hB
  rw [Measure.map_apply (measurable_flow hp P t) hB]
  have hind : Measurable (B.indicator (1 : ℝ × ℝ → ENNReal)) := measurable_one.indicator hB
  have h1 : volume (flow p P.g t ⁻¹' B) = ∫⁻ z, B.indicator 1 (flow p P.g t z) := by
    rw [← lintegral_indicator_one ((measurable_flow hp P t) hB)]
    congr 1
  have h2 : volume B = ∫⁻ z, B.indicator 1 (flow p P.g 0 z) := by
    simp only [flow_zero hp]
    rw [lintegral_indicator_one hB]
  rw [h1, h2, lintegral_comp_flow hp P t hind, lintegral_comp_flow hp P 0 hind]

end MeasurePreserving

/-! ## Part F. Explicit profiles, sublevel areas, and the smooth quarter-turn of the square -/

section Square

open scoped ContDiff Pointwise
open Real

variable {p : ℕ}

lemma volume_rect {a b c d : ℝ} (hab : a ≤ b) :
    volume (rect a b c d) = ENNReal.ofReal ((b - a) * (d - c)) := by
  rw [rect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by linarith)]

lemma volume_Kp_le (hp : 0 < p) : volume (Kp p) ≤ 4 := by
  calc volume (Kp p) ≤ volume (rect (-1) 1 (-1) 1) := measure_mono (Kp_subset_square hp)
    _ = 4 := by rw [volume_rect (by norm_num)]; norm_num

lemma measurableSet_Hp_lt (p : ℕ) (E : ℝ) : MeasurableSet {z : ℝ × ℝ | Hp p z < E} :=
  measurableSet_lt (continuous_Hp p).measurable measurable_const

/-- **Area of sublevel sets** (paper, §Realization and cost): `|{H_p < E}| = 2E |K_p|`. -/
theorem volume_Hp_lt (hp : 0 < p) {E : ℝ} (hE : 0 < E) :
    volume {z : ℝ × ℝ | Hp p z < E} = ENNReal.ofReal (2 * E) * volume (Kp p) := by
  have h2E : (0 : ℝ) < 2 * E := by linarith
  have hr : 0 < Real.sqrt (2 * E) := Real.sqrt_pos.2 h2E
  have hset : {z : ℝ × ℝ | Hp p z < E} = Real.sqrt (2 * E) • Kp p := by
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    show Hp p z < E ↔ Hp p ((Real.sqrt (2 * E))⁻¹ • z) < 1 / 2
    rw [Hp_smul hp, inv_pow, Real.sq_sqrt h2E.le, inv_mul_lt_iff₀ h2E]
    constructor <;> intro h <;> linarith
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hset, Measure.addHaar_smul, hfin, Real.sq_sqrt h2E.le, abs_of_pos h2E]

/-- The thin band of energies `[c, 1/2)` has area at most `4 (1 - 2c)`. -/
lemma volume_band_le (hp : 0 < p) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 2) :
    volume {z : ℝ × ℝ | c ≤ Hp p z ∧ Hp p z < 1 / 2} ≤ ENNReal.ofReal (4 * (1 - 2 * c)) := by
  have hsplit : Kp p = {z : ℝ × ℝ | Hp p z < c} ∪ {z : ℝ × ℝ | c ≤ Hp p z ∧ Hp p z < 1 / 2} := by
    ext z
    simp only [Kp, mem_union]
    show Hp p z < 1 / 2 ↔ Hp p z < c ∨ (c ≤ Hp p z ∧ Hp p z < 1 / 2)
    constructor
    · intro h
      by_cases h' : Hp p z < c
      · exact Or.inl h'
      · exact Or.inr ⟨not_lt.mp h', h⟩
    · rintro (h | h)
      · linarith
      · exact h.2
  have hdisj : Disjoint {z : ℝ × ℝ | Hp p z < c} {z : ℝ × ℝ | c ≤ Hp p z ∧ Hp p z < 1 / 2} := by
    rw [Set.disjoint_left]
    intro z h1 h2
    exact absurd h2.1 (not_le.mpr h1)
  have hmeas : MeasurableSet {z : ℝ × ℝ | c ≤ Hp p z ∧ Hp p z < 1 / 2} :=
    (measurableSet_le measurable_const (continuous_Hp p).measurable).inter (measurableSet_Hp_lt p _)
  have hK := volume_Kp_le hp
  have hKfin : volume (Kp p) ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hK
  have heq := measure_union hdisj hmeas (μ := volume)
  rw [← hsplit, volume_Hp_lt hp hc] at heq
  set B := volume {z : ℝ × ℝ | c ≤ Hp p z ∧ Hp p z < 1 / 2}
  set K := (volume (Kp p)).toReal with hKdef
  have hKeq : volume (Kp p) = ENNReal.ofReal K := (ENNReal.ofReal_toReal hKfin).symm
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hK4 : K ≤ 4 := by
    have := ENNReal.toReal_mono (by norm_num) hK
    simpa using this
  rw [hKeq, ← ENNReal.ofReal_mul (by linarith)] at heq
  have hB : B = ENNReal.ofReal K - ENNReal.ofReal (2 * c * K) :=
    ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (by rw [add_comm]; exact heq.symm)
  rw [hB, ← ENNReal.ofReal_sub _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

/-! ### An explicit admissible profile -/

/-- The profile `g(E) = st((E-a)/(a'-a)) · st((b-E)/(b-b'))` built from Mathlib's
`Real.smoothTransition`; it vanishes on `(-∞,a] ∪ [b,∞)` and equals `1` on `[a',b']`. -/
def bumpFun (a a' b' b : ℝ) (E : ℝ) : ℝ :=
  Real.smoothTransition ((E - a) / (a' - a)) * Real.smoothTransition ((b - E) / (b - b'))

/-- Admissible-profile structure on `bumpFun`. -/
def bumpProfile {a a' b' b : ℝ} (ha : 0 < a) (haa : a < a') (hbb : b' < b) (hb : b < 1 / 2) :
    Profile where
  g := bumpFun a a' b' b
  a := a
  b := b
  smooth := by
    unfold bumpFun
    exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  nonneg := fun E => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  a_pos := ha
  b_lt := hb
  eq_zero_of_le := fun E hE => by
    simp only [bumpFun]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)), zero_mul]
  eq_zero_of_ge := fun E hE => by
    simp only [bumpFun]
    rw [Real.smoothTransition.zero_of_nonpos (x := (b - E) / (b - b'))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]

lemma bumpFun_eq_one {a a' b' b E : ℝ} (haa : a < a') (hbb : b' < b) (h1 : a' ≤ E) (h2 : E ≤ b') :
    bumpFun a a' b' b E = 1 := by
  unfold bumpFun
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [le_div_iff₀ (by linarith)]; linarith

lemma bumpFun_le_one (a a' b' b E : ℝ) : bumpFun a a' b' b E ≤ 1 := by
  unfold bumpFun
  calc _ ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- A profile vanishes to first order wherever it vanishes (it is nonnegative). -/
lemma Profile.deriv_eq_zero_of_eq_zero (P : Profile) {E : ℝ} (hE : P.g E = 0) : deriv P.g E = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact Filter.Eventually.of_forall fun y => by rw [hE]; exact P.nonneg y

/-- **Total variation of the explicit profile**: `∫ |g'| = 2`. -/
theorem integral_abs_deriv_bumpProfile {a a' b' b : ℝ} (ha : 0 < a) (haa : a < a') (hab : a' < b')
    (hbb : b' < b) (hb : b < 1 / 2) :
    ∫ E, |deriv (bumpProfile ha haa hbb hb).g E| = 2 := by
  set P := bumpProfile ha haa hbb hb with hP
  have hg : P.g = bumpFun a a' b' b := rfl
  set u : ℝ → ℝ := fun E => Real.smoothTransition ((E - a) / (a' - a)) with hu
  set w : ℝ → ℝ := fun E => Real.smoothTransition ((b - E) / (b - b')) with hw
  have hu_mono : Monotone u := fun x y hxy => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hw_anti : Antitone w := fun x y hxy => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hleft : ∀ E, E < b' → deriv P.g E = deriv u E := by
    intro E hE
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Iio_mem_nhds hE] with x hx
    show bumpFun a a' b' b x = u x
    simp only [bumpFun, hu]
    rw [Real.smoothTransition.one_of_one_le (x := (b - x) / (b - b')), mul_one]
    rw [le_div_iff₀ (by linarith)]; have : x < b' := hx; linarith
  have hright : ∀ E, a' < E → deriv P.g E = deriv w E := by
    intro E hE
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds hE] with x hx
    show bumpFun a a' b' b x = w x
    simp only [bumpFun, hw]
    rw [Real.smoothTransition.one_of_one_le (x := (x - a) / (a' - a)), one_mul]
    rw [le_div_iff₀ (by linarith)]; have : a' < x := hx; linarith
  set c := (a' + b') / 2 with hc
  have hac : a < c := by rw [hc]; linarith
  have hcb : c < b := by rw [hc]; linarith
  have hcont : Continuous fun E => |deriv P.g E| := continuous_abs.comp P.continuous_deriv
  have hdiff : ∀ x ∈ uIcc a c, DifferentiableAt ℝ P.g x := fun x _ => P.differentiable x
  have hdiff' : ∀ x ∈ uIcc c b, DifferentiableAt ℝ P.g x := fun x _ => P.differentiable x
  -- reduce to `[a, b]`
  have hfull : ∫ E, |deriv P.g E| = ∫ E in a..b, |deriv P.g E| := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with h | h
    · rw [P.deriv_eq_zero_of_eq_zero (P.eq_zero_of_le x h), abs_zero]
    · rw [P.deriv_eq_zero_of_gt h, abs_zero]
  rw [hfull, ← intervalIntegral.integral_add_adjacent_intervals (b := c)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h1 : ∫ E in a..c, |deriv P.g E| = ∫ E in a..c, deriv P.g E := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hac.le] at hx
    have hxb : x < b' := by have := hx.2; rw [hc] at this; linarith
    show |deriv P.g x| = deriv P.g x
    rw [abs_of_nonneg (by rw [hleft x hxb]; exact hu_mono.deriv_nonneg)]
  have h2 : ∫ E in c..b, |deriv P.g E| = ∫ E in c..b, -deriv P.g E := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hcb.le] at hx
    have hxa : a' < x := by have := hx.1; rw [hc] at this; linarith
    show |deriv P.g x| = -deriv P.g x
    rw [abs_of_nonpos (by rw [hright x hxa]; exact hw_anti.deriv_nonpos)]
  rw [h1, h2, intervalIntegral.integral_neg,
    intervalIntegral.integral_deriv_eq_sub hdiff (P.continuous_deriv.intervalIntegrable _ _),
    intervalIntegral.integral_deriv_eq_sub hdiff' (P.continuous_deriv.intervalIntegrable _ _)]
  have gc : P.g c = 1 := bumpFun_eq_one haa hbb (by rw [hc]; linarith) (by rw [hc]; linarith)
  rw [gc, P.eq_zero_of_le a le_rfl, P.eq_zero_of_ge b le_rfl]
  ring

/-- The exceptional set of the quarter-turn is contained in the boundary layer of the square, the
low-energy core and the high-energy band. -/
lemma bad_subset {a' b' : ℝ} (S : Set (ℝ × ℝ)) (hS : ∀ z ∈ S, a' ≤ Hp p z → Hp p z ≤ b' → z ∉ S) :
    S ⊆ (rect (-1) 1 (-1) 1 \ Kp p) ∪ {z | Hp p z < a'} ∪ {z | b' ≤ Hp p z ∧ Hp p z < 1 / 2} ∪
      (S \ rect (-1) 1 (-1) 1) := by
  intro z hz
  by_cases h1 : a' ≤ Hp p z
  · by_cases h2 : Hp p z ≤ b'
    · exact absurd hz (hS z hz h1 h2)
    · by_cases hK : z ∈ Kp p
      · exact Or.inl (Or.inr ⟨(not_le.mp h2).le, hK⟩)
      · by_cases hR : z ∈ rect (-1) 1 (-1) 1
        · exact Or.inl (Or.inl (Or.inl ⟨hR, hK⟩))
        · exact Or.inr ⟨hz, hR⟩
  · exact Or.inl (Or.inl (Or.inr (not_le.mp h1)))

/-- On levels where `g = 1`, the flow at time `-T_p` is the clockwise quarter-turn. -/
theorem flow_neg_Tq_of_g_eq_one (hp : 0 < p) (g : ℝ → ℝ) {z : ℝ × ℝ} (hg : g (Hp p z) = 1) :
    flow p g (-Tq p) z = (z.2, -z.1) := by
  have h := flow_add_Tq hp g hg (-Tq p)
  rw [neg_add_cancel, flow_zero hp] at h
  have h1 : z.1 = -(flow p g (-Tq p) z).2 := congrArg Prod.fst h
  have h2 : z.2 = (flow p g (-Tq p) z).1 := congrArg Prod.snd h
  ext
  · exact h2.symm
  · simp only; linarith

/-- The packaged smooth **quarter-turn and half-turn of the square `(-1,1)²`**
(paper, §Realization and cost).  For every `δ > 0` there are a smooth, compactly supported,
divergence-free field `v` supported in the open square, its flow `Φ` (unique, bijective and
area-preserving at every time), and a time `T ∈ (0, π]` such
that `Φ_T` is the exact counterclockwise quarter-turn, `Φ_{-T}` the exact clockwise quarter-turn
and `Φ_{2T}` the exact half-turn outside sets of area `< δ`, while the spatial cost `∫ |Dv| ≤ 64` is uniform in `δ`.
(The time-integrated action of the quarter-turn is `T ∫|Dv| ≤ 64π`, of the half-turn `≤ 128π`.) -/
theorem smooth_quarterTurn_square {δ : ℝ} (hδ : 0 < δ) :
    ∃ (v : ℝ × ℝ → ℝ × ℝ) (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) (T : ℝ),
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ rect (-1) 1 (-1) 1 ∧
      (∀ z, (fderiv ℝ v z (1, 0)).1 + (fderiv ℝ v z (0, 1)).2 = 0) ∧
      (∀ z, Φ 0 z = z) ∧ (∀ z t, HasDerivAt (fun t => Φ t z) (v (Φ t z)) t) ∧
      (∀ γ : ℝ → ℝ × ℝ, (∀ t, HasDerivAt γ (v (γ t)) t) → γ = fun t => Φ t (γ 0)) ∧
      (∀ t, Function.Bijective (Φ t)) ∧ (∀ t, MeasurePreserving (Φ t) volume volume) ∧
      (∀ t, ∀ z ∉ rect (-1) 1 (-1) 1, Φ t z = z) ∧
      0 < T ∧ T ≤ π ∧
      volume {z | z ∈ rect (-1) 1 (-1) 1 ∧ Φ T z ≠ rot90 z} < ENNReal.ofReal δ ∧
      volume {z | z ∈ rect (-1) 1 (-1) 1 ∧ Φ (2 * T) z ≠ -z} < ENNReal.ofReal δ ∧
      volume {z | z ∈ rect (-1) 1 (-1) 1 ∧ Φ (-T) z ≠ (z.2, -z.1)} < ENNReal.ofReal δ ∧
      ∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ v z)) ≤ ENNReal.ofReal 64 := by
  set δ₁ := min δ 1 with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ one_pos
  have hδ₁1 : δ₁ ≤ 1 := min_le_right _ _
  have hδ₁δ : δ₁ ≤ δ := min_le_left _ _
  set p : ℕ := ⌈12 / δ₁⌉₊ + 1 with hp_def
  have hp : 0 < p := Nat.succ_pos _
  have hp_gt : 12 / δ₁ < p := by
    rw [hp_def]; push_cast; linarith [Nat.le_ceil (12 / δ₁)]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have h4p : 4 / (p : ℝ) < δ₁ / 3 := by
    rw [div_lt_iff₀ hpR]; rw [div_lt_iff₀ hδ₁0] at hp_gt; nlinarith
  set a' := δ₁ / 48 with ha'_def
  set a := δ₁ / 96 with ha_def
  set b' := 1 / 2 - δ₁ / 48 with hb'_def
  set b := 1 / 2 - δ₁ / 96 with hb_def
  have ha : 0 < a := by rw [ha_def]; positivity
  have haa : a < a' := by rw [ha_def, ha'_def]; linarith
  have hab : a' < b' := by rw [ha'_def, hb'_def]; linarith
  have hbb : b' < b := by rw [hb'_def, hb_def]; linarith
  have hb : b < 1 / 2 := by rw [hb_def]; linarith
  have ha'0 : 0 ≤ a' := (ha.trans haa).le
  set P := bumpProfile ha haa hbb hb
  have hg1 : ∀ E, a' ≤ E → E ≤ b' → P.g E = 1 := fun E h1 h2 => bumpFun_eq_one haa hbb h1 h2
  have hcostP : ∫ E, |deriv P.g E| = 2 := integral_abs_deriv_bumpProfile ha haa hab hbb hb
  -- the exceptional sets
  have hbound : ∀ S : Set (ℝ × ℝ), S ⊆ rect (-1) 1 (-1) 1 →
      (∀ z ∈ S, a' ≤ Hp p z → Hp p z ≤ b' → z ∉ S) → volume S < ENNReal.ofReal δ := by
    intro S hSsub hS
    have hsub := bad_subset (p := p) S hS
    have hempty : S \ rect (-1) 1 (-1) 1 = ∅ :=
      Set.subset_empty_iff.1 (fun z hz => (hz.2 (hSsub hz.1)).elim)
    rw [hempty, union_empty] at hsub
    have hv1 := volume_square_diff_Kp_le hp
    have hv2 : volume {z : ℝ × ℝ | Hp p z < a'} ≤ ENNReal.ofReal (8 * a') := by
      rw [volume_Hp_lt hp (ha.trans haa)]
      calc ENNReal.ofReal (2 * a') * volume (Kp p) ≤ ENNReal.ofReal (2 * a') * 4 := by
            gcongr; exact volume_Kp_le hp
        _ = ENNReal.ofReal (8 * a') := by
            rw [show (8 : ℝ) * a' = 2 * a' * 4 by ring,
              ENNReal.ofReal_mul (p := 2 * a') (q := 4) (by linarith), ENNReal.ofReal_ofNat]
    have hv3 := volume_band_le hp (c := b') (by linarith) (by linarith)
    calc volume S ≤ volume ((rect (-1) 1 (-1) 1 \ Kp p) ∪ {z | Hp p z < a'} ∪
          {z | b' ≤ Hp p z ∧ Hp p z < 1 / 2}) := measure_mono hsub
      _ ≤ volume (rect (-1) 1 (-1) 1 \ Kp p) + volume {z : ℝ × ℝ | Hp p z < a'} +
          volume {z : ℝ × ℝ | b' ≤ Hp p z ∧ Hp p z < 1 / 2} :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ ENNReal.ofReal (4 / p) + ENNReal.ofReal (8 * a') + ENNReal.ofReal (4 * (1 - 2 * b')) := by
          gcongr
      _ = ENNReal.ofReal (4 / p + 8 * a' + 4 * (1 - 2 * b')) := by
          rw [ENNReal.ofReal_add (by positivity) (by linarith),
            ENNReal.ofReal_add (by positivity) (by linarith)]
      _ < ENNReal.ofReal δ := by
          rw [ENNReal.ofReal_lt_ofReal_iff hδ]
          rw [ha'_def, hb'_def]
          linarith
  refine ⟨rotField p P.g, flow p P.g, Tq p, contDiff_rotField hp P, hasCompactSupport_rotField hp P,
    (tsupport_rotField_subset P).trans (Kp_subset_square hp), divergence_rotField hp P,
    flow_zero hp P.g, fun z t => hasDerivAt_flow hp P z t, fun γ hγ => eq_flow_of_hasDerivAt hp P hγ,
    flow_bijective hp P, measurePreserving_flow hp P, fun t z hz => flow_of_not_mem_square hp P hz t,
    Tq_pos hp, Tq_le_pi hp,
    ?_, ?_, ?_, ?_⟩
  · apply hbound _ (fun z hz => hz.1)
    intro z hz h1 h2 hz'
    exact hz'.2 (flow_Tq_of_g_eq_one hp P.g (hg1 _ h1 h2))
  · apply hbound _ (fun z hz => hz.1)
    intro z hz h1 h2 hz'
    exact hz'.2 (flow_two_Tq_of_g_eq_one hp P.g (hg1 _ h1 h2))
  · apply hbound _ (fun z hz => hz.1)
    intro z hz h1 h2 hz'
    exact hz'.2 (flow_neg_Tq_of_g_eq_one hp P.g (hg1 _ h1 h2))
  · calc ∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ (rotField p P.g) z))
        ≤ ENNReal.ofReal (32 * ∫ E, |deriv P.g E|) := lintegral_entrySum_fderiv_rotField_le hp P
      _ = ENNReal.ofReal 64 := by rw [hcostP]; norm_num

end Square

/-! ## Part H. Affine conjugation: rectangles and general squares -/

section Rectangle

open scoped ContDiff
open Real

/-- `A(z) = (m₁ + s₁ z₁, m₂ + s₂ z₂)`, mapping `(-1,1)²` onto `(m₁-s₁,m₁+s₁) × (m₂-s₂,m₂+s₂)`. -/
def affA (s1 s2 m1 m2 : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (m1 + s1 * z.1, m2 + s2 * z.2)

/-- `A⁻¹(x) = ((x₁ - m₁)/s₁, (x₂ - m₂)/s₂)`. -/
def affInv (s1 s2 m1 m2 : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := ((x.1 - m1) / s1, (x.2 - m2) / s2)

variable {s1 s2 m1 m2 : ℝ}

lemma hasDerivAt_fst' {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).1) f'.1 t := by
  have := hasFDerivAt_fst.comp_hasDerivAt t h
  exact this

lemma hasDerivAt_snd' {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).2) f'.2 t := by
  have := hasFDerivAt_snd.comp_hasDerivAt t h
  exact this

lemma affA_affInv (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (x : ℝ × ℝ) :
    affA s1 s2 m1 m2 (affInv s1 s2 m1 m2 x) = x := by
  simp only [affA, affInv]
  ext <;> dsimp only <;> field_simp <;> ring

lemma affInv_affA (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (z : ℝ × ℝ) :
    affInv s1 s2 m1 m2 (affA s1 s2 m1 m2 z) = z := by
  simp only [affA, affInv]
  ext <;> dsimp only <;> field_simp <;> ring

lemma affInv_mem_square_iff (hs1 : 0 < s1) (hs2 : 0 < s2) (x : ℝ × ℝ) :
    affInv s1 s2 m1 m2 x ∈ rect (-1) 1 (-1) 1 ↔ x ∈ rect (m1 - s1) (m1 + s1) (m2 - s2) (m2 + s2) := by
  simp only [mem_rect, affInv]
  rw [lt_div_iff₀ hs1, div_lt_iff₀ hs1, lt_div_iff₀ hs2, div_lt_iff₀ hs2]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma continuous_affA : Continuous (affA s1 s2 m1 m2) := by unfold affA; fun_prop

lemma contDiff_affInv : ContDiff ℝ ∞ (affInv s1 s2 m1 m2) := by
  unfold affInv
  exact ((contDiff_fst.sub contDiff_const).div_const _).prodMk
    ((contDiff_snd.sub contDiff_const).div_const _)

/-- The conjugated field `u(x) = D v(A⁻¹ x)`, `D = diag(s₁, s₂)`. -/
def conjField (s1 s2 m1 m2 : ℝ) (v : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (s1 * (v (affInv s1 s2 m1 m2 x)).1, s2 * (v (affInv s1 s2 m1 m2 x)).2)

/-- The conjugated flow `Ψ_t = A ∘ Φ_t ∘ A⁻¹`. -/
def conjFlow (s1 s2 m1 m2 : ℝ) (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) (t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  affA s1 s2 m1 m2 (Φ t (affInv s1 s2 m1 m2 x))

lemma contDiff_conjField {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (conjField s1 s2 m1 m2 v) := by
  have h := hv.comp (contDiff_affInv (s1 := s1) (s2 := s2) (m1 := m1) (m2 := m2))
  exact (contDiff_const.mul (contDiff_fst.comp h)).prodMk (contDiff_const.mul (contDiff_snd.comp h))

lemma hasCompactSupport_conjField (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) {v : ℝ × ℝ → ℝ × ℝ}
    (hv : HasCompactSupport v) : HasCompactSupport (conjField s1 s2 m1 m2 v) := by
  apply HasCompactSupport.intro (hv.isCompact.image (continuous_affA (s1 := s1) (s2 := s2)
    (m1 := m1) (m2 := m2)))
  intro x hx
  have : affInv s1 s2 m1 m2 x ∉ tsupport v := fun h =>
    hx ⟨_, h, affA_affInv h1 h2 x⟩
  simp [conjField, image_eq_zero_of_notMem_tsupport this]

lemma tsupport_conjField_subset (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) {v : ℝ × ℝ → ℝ × ℝ}
    (hv : HasCompactSupport v) : tsupport (conjField s1 s2 m1 m2 v) ⊆ affA s1 s2 m1 m2 '' tsupport v := by
  have hK : IsCompact (affA s1 s2 m1 m2 '' tsupport v) := hv.isCompact.image continuous_affA
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra h
  apply hx
  have : affInv s1 s2 m1 m2 x ∉ tsupport v := fun h' => h ⟨_, h', affA_affInv h1 h2 x⟩
  simp [conjField, image_eq_zero_of_notMem_tsupport this]

lemma affA_image_square (hs1 : 0 < s1) (hs2 : 0 < s2) :
    affA s1 s2 m1 m2 '' rect (-1) 1 (-1) 1 ⊆ rect (m1 - s1) (m1 + s1) (m2 - s2) (m2 + s2) := by
  rintro x ⟨z, hz, rfl⟩
  rw [← affInv_mem_square_iff hs1 hs2, affInv_affA hs1.ne' hs2.ne']
  exact hz

lemma hasDerivAt_conjFlow (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) {v : ℝ × ℝ → ℝ × ℝ}
    {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hΦ : ∀ z t, HasDerivAt (fun t => Φ t z) (v (Φ t z)) t)
    (x : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun t => conjFlow s1 s2 m1 m2 Φ t x)
      (conjField s1 s2 m1 m2 v (conjFlow s1 s2 m1 m2 Φ t x)) t := by
  have h := hΦ (affInv s1 s2 m1 m2 x) t
  have hfst := ((hasDerivAt_fst' h).const_mul s1).const_add m1
  have hsnd := ((hasDerivAt_snd' h).const_mul s2).const_add m2
  have := hfst.prodMk hsnd
  simp only [conjField, conjFlow, affInv_affA h1 h2]
  exact this

/-- The entries of the Jacobian of the conjugated field. -/
lemma fderiv_conjField_e1 {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiff ℝ ∞ v) (x : ℝ × ℝ) :
    fderiv ℝ (conjField s1 s2 m1 m2 v) x (1, 0) =
      (s1 * (s1⁻¹ * (fderiv ℝ v (affInv s1 s2 m1 m2 x) (1, 0)).1),
        s2 * (s1⁻¹ * (fderiv ℝ v (affInv s1 s2 m1 m2 x) (1, 0)).2)) := by
  obtain ⟨x1, x2⟩ := x
  have hdu : DifferentiableAt ℝ (conjField s1 s2 m1 m2 v) (x1, x2) :=
    ((contDiff_conjField hv).differentiable (by simp)) _
  have hline : HasDerivAt (fun t : ℝ => ((t, x2) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) x1 :=
    (hasDerivAt_id x1).prodMk (hasDerivAt_const x1 x2)
  have hA := hdu.hasFDerivAt.comp_hasDerivAt x1 hline
  -- the same derivative through the explicit formula
  have hc : HasDerivAt (fun t : ℝ => affInv s1 s2 m1 m2 (t, x2)) ((s1⁻¹, 0) : ℝ × ℝ) x1 := by
    have := (((hasDerivAt_id x1).sub_const m1).div_const s1).prodMk
      (hasDerivAt_const x1 ((x2 - m2) / s2))
    simpa [affInv] using this
  have hdv : DifferentiableAt ℝ v (affInv s1 s2 m1 m2 (x1, x2)) := (hv.differentiable (by simp)) _
  have hB := hdv.hasFDerivAt.comp_hasDerivAt x1 hc
  have hB1 := ((hasDerivAt_fst' hB).const_mul s1).prodMk ((hasDerivAt_snd' hB).const_mul s2)
  have e : fderiv ℝ v (affInv s1 s2 m1 m2 (x1, x2)) ((s1⁻¹, 0) : ℝ × ℝ) =
      s1⁻¹ • fderiv ℝ v (affInv s1 s2 m1 m2 (x1, x2)) (1, 0) := by
    rw [← map_smul]; congr 1; ext <;> simp
  rw [e] at hB1
  exact hA.unique hB1

lemma fderiv_conjField_e2 {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiff ℝ ∞ v) (x : ℝ × ℝ) :
    fderiv ℝ (conjField s1 s2 m1 m2 v) x (0, 1) =
      (s1 * (s2⁻¹ * (fderiv ℝ v (affInv s1 s2 m1 m2 x) (0, 1)).1),
        s2 * (s2⁻¹ * (fderiv ℝ v (affInv s1 s2 m1 m2 x) (0, 1)).2)) := by
  obtain ⟨x1, x2⟩ := x
  have hdu : DifferentiableAt ℝ (conjField s1 s2 m1 m2 v) (x1, x2) :=
    ((contDiff_conjField hv).differentiable (by simp)) _
  have hline : HasDerivAt (fun t : ℝ => ((x1, t) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) x2 :=
    (hasDerivAt_const x2 x1).prodMk (hasDerivAt_id x2)
  have hA := hdu.hasFDerivAt.comp_hasDerivAt x2 hline
  have hc : HasDerivAt (fun t : ℝ => affInv s1 s2 m1 m2 (x1, t)) ((0, s2⁻¹) : ℝ × ℝ) x2 := by
    have := (hasDerivAt_const x2 ((x1 - m1) / s1)).prodMk
      (((hasDerivAt_id x2).sub_const m2).div_const s2)
    simpa [affInv] using this
  have hdv : DifferentiableAt ℝ v (affInv s1 s2 m1 m2 (x1, x2)) := (hv.differentiable (by simp)) _
  have hB := hdv.hasFDerivAt.comp_hasDerivAt x2 hc
  have hB1 := ((hasDerivAt_fst' hB).const_mul s1).prodMk ((hasDerivAt_snd' hB).const_mul s2)
  have e : fderiv ℝ v (affInv s1 s2 m1 m2 (x1, x2)) ((0, s2⁻¹) : ℝ × ℝ) =
      s2⁻¹ • fderiv ℝ v (affInv s1 s2 m1 m2 (x1, x2)) (0, 1) := by
    rw [← map_smul]; congr 1; ext <;> simp
  rw [e] at hB1
  exact hA.unique hB1

/-- The conjugated field is divergence free when `v` is. -/
lemma divergence_conjField (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiff ℝ ∞ v)
    (hdiv : ∀ z, (fderiv ℝ v z (1, 0)).1 + (fderiv ℝ v z (0, 1)).2 = 0) (x : ℝ × ℝ) :
    (fderiv ℝ (conjField s1 s2 m1 m2 v) x (1, 0)).1 +
      (fderiv ℝ (conjField s1 s2 m1 m2 v) x (0, 1)).2 = 0 := by
  rw [fderiv_conjField_e1 hv, fderiv_conjField_e2 hv]
  dsimp only
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, one_mul, one_mul]
  exact hdiv _

/-- Pointwise: conjugation multiplies `entrySum` by at most the condition number
`max(s₁,s₂)/min(s₁,s₂)`. -/
lemma entrySum_fderiv_conjField_le (hs1 : 0 < s1) (hs2 : 0 < s2) {v : ℝ × ℝ → ℝ × ℝ}
    (hv : ContDiff ℝ ∞ v) (x : ℝ × ℝ) :
    entrySum (fderiv ℝ (conjField s1 s2 m1 m2 v) x) ≤
      max s1 s2 / min s1 s2 * entrySum (fderiv ℝ v (affInv s1 s2 m1 m2 x)) := by
  set L := fderiv ℝ v (affInv s1 s2 m1 m2 x)
  have hmin : 0 < min s1 s2 := lt_min hs1 hs2
  have hk1 : 1 ≤ max s1 s2 / min s1 s2 := by
    rw [le_div_iff₀ hmin, one_mul]; exact min_le_max
  have hk2 : s2 / s1 ≤ max s1 s2 / min s1 s2 :=
    div_le_div₀ (by positivity) (le_max_right _ _) hmin (min_le_left _ _)
  have hk3 : s1 / s2 ≤ max s1 s2 / min s1 s2 :=
    div_le_div₀ (by positivity) (le_max_left _ _) hmin (min_le_right _ _)
  unfold entrySum
  rw [fderiv_conjField_e1 hv, fderiv_conjField_e2 hv]
  dsimp only
  have e1 : |s1 * (s1⁻¹ * (L (1, 0)).1)| = |(L (1, 0)).1| := by
    rw [← mul_assoc, mul_inv_cancel₀ hs1.ne', one_mul]
  have e2 : |s1 * (s2⁻¹ * (L (0, 1)).1)| = s1 / s2 * |(L (0, 1)).1| := by
    rw [← mul_assoc, abs_mul, abs_of_pos (by positivity : 0 < s1 * s2⁻¹), div_eq_mul_inv]
  have e3 : |s2 * (s1⁻¹ * (L (1, 0)).2)| = s2 / s1 * |(L (1, 0)).2| := by
    rw [← mul_assoc, abs_mul, abs_of_pos (by positivity : 0 < s2 * s1⁻¹), div_eq_mul_inv]
  have e4 : |s2 * (s2⁻¹ * (L (0, 1)).2)| = |(L (0, 1)).2| := by
    rw [← mul_assoc, mul_inv_cancel₀ hs2.ne', one_mul]
  rw [e1, e2, e3, e4]
  have A := abs_nonneg (L (1, 0)).1
  have B := abs_nonneg (L (0, 1)).1
  have C := abs_nonneg (L (1, 0)).2
  have D := abs_nonneg (L (0, 1)).2
  nlinarith [mul_le_mul_of_nonneg_right hk1 A, mul_le_mul_of_nonneg_right hk3 B,
    mul_le_mul_of_nonneg_right hk2 C, mul_le_mul_of_nonneg_right hk1 D]

/-- Areas scale by the determinant: `|A⁻¹⁻¹(B)| = s₁ s₂ |B|`. -/
lemma volume_preimage_affInv (hs1 : 0 < s1) (hs2 : 0 < s2) (B : Set (ℝ × ℝ)) :
    volume (affInv s1 s2 m1 m2 ⁻¹' B) = ENNReal.ofReal (s1 * s2) * volume B := by
  set L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    LinearMap.prodMap (s1⁻¹ • LinearMap.id) (s2⁻¹ • LinearMap.id) with hL
  have hLapp : ∀ y : ℝ × ℝ, L y = (s1⁻¹ * y.1, s2⁻¹ * y.2) := fun y => by
    simp [hL, LinearMap.prodMap_apply]
  have hdet : LinearMap.det L = s1⁻¹ * s2⁻¹ := by
    rw [hL, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul]
    simp
  have hdet0 : LinearMap.det L ≠ 0 := by rw [hdet]; positivity
  have hpre : affInv s1 s2 m1 m2 ⁻¹' B = (fun y => y + (-(m1, m2) : ℝ × ℝ)) ⁻¹' (L ⁻¹' B) := by
    ext x
    simp only [mem_preimage, hLapp]
    unfold affInv
    constructor <;> intro h <;> convert h using 2 <;> simp [div_eq_inv_mul, sub_eq_add_neg]
  rw [hpre, measure_preimage_add_right, Measure.addHaar_preimage_linearMap _ hdet0, hdet]
  congr 1
  rw [mul_inv, inv_inv, inv_inv, abs_of_pos (by positivity)]

/-- Change of variables for `A⁻¹`. -/
lemma lintegral_comp_affInv (hs1 : 0 < s1) (hs2 : 0 < s2) {F : ℝ × ℝ → ENNReal}
    (hF : Measurable F) :
    ∫⁻ x, F (affInv s1 s2 m1 m2 x) = ENNReal.ofReal (s1 * s2) * ∫⁻ z, F z := by
  have hmeas : Measurable (affInv s1 s2 m1 m2) := (contDiff_affInv.continuous).measurable
  have hmap : Measure.map (affInv s1 s2 m1 m2) volume = ENNReal.ofReal (s1 * s2) • volume := by
    ext B hB
    rw [Measure.map_apply hmeas hB, volume_preimage_affInv hs1 hs2, Measure.smul_apply, smul_eq_mul]
  rw [← lintegral_map hF hmeas, hmap, lintegral_smul_measure, smul_eq_mul]

lemma measurable_entrySum_fderiv {v : ℝ × ℝ → ℝ × ℝ} (hv : ContDiff ℝ ∞ v) :
    Measurable fun z => ENNReal.ofReal (entrySum (fderiv ℝ v z)) := by
  have hc : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by simp)
  have h1 : Continuous fun z => fderiv ℝ v z (1, 0) := hc.clm_apply continuous_const
  have h2 : Continuous fun z => fderiv ℝ v z (0, 1) := hc.clm_apply continuous_const
  have : Continuous fun z => entrySum (fderiv ℝ v z) := by
    unfold entrySum
    exact (((continuous_abs.comp (continuous_fst.comp h1)).add
      (continuous_abs.comp (continuous_fst.comp h2))).add
      (continuous_abs.comp (continuous_snd.comp h1))).add (continuous_abs.comp (continuous_snd.comp h2))
  exact ENNReal.measurable_ofReal.comp this.measurable

/-- **Cost of the conjugated field**: `∫ |Du| ≤ max(s₁,s₂)² ∫ |Dv|` (determinant `s₁s₂` times
condition number `max/min`). -/
theorem lintegral_entrySum_conjField_le (hs1 : 0 < s1) (hs2 : 0 < s2) {v : ℝ × ℝ → ℝ × ℝ}
    (hv : ContDiff ℝ ∞ v) :
    ∫⁻ x, ENNReal.ofReal (entrySum (fderiv ℝ (conjField s1 s2 m1 m2 v) x)) ≤
      ENNReal.ofReal (max s1 s2 ^ 2) * ∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ v z)) := by
  have hmin : 0 < min s1 s2 := lt_min hs1 hs2
  have hk : 0 ≤ max s1 s2 / min s1 s2 := by positivity
  calc ∫⁻ x, ENNReal.ofReal (entrySum (fderiv ℝ (conjField s1 s2 m1 m2 v) x))
      ≤ ∫⁻ x, ENNReal.ofReal (max s1 s2 / min s1 s2) *
          ENNReal.ofReal (entrySum (fderiv ℝ v (affInv s1 s2 m1 m2 x))) := by
        apply lintegral_mono
        intro x
        dsimp only
        rw [← ENNReal.ofReal_mul hk]
        exact ENNReal.ofReal_le_ofReal (entrySum_fderiv_conjField_le hs1 hs2 hv x)
    _ = ENNReal.ofReal (max s1 s2 / min s1 s2) *
          (ENNReal.ofReal (s1 * s2) * ∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ v z))) := by
        rw [lintegral_const_mul (f := fun x => ENNReal.ofReal (entrySum (fderiv ℝ v
          (affInv s1 s2 m1 m2 x)))) _ ((measurable_entrySum_fderiv hv).comp
          (contDiff_affInv.continuous).measurable)]
        congr 1
        exact lintegral_comp_affInv hs1 hs2 (measurable_entrySum_fderiv hv)
    _ = ENNReal.ofReal (max s1 s2 ^ 2) * ∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ v z)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hk]
        congr 2
        have hprod : s1 * s2 = max s1 s2 * min s1 s2 := by
          rcases le_total s1 s2 with h | h
          · rw [max_eq_right h, min_eq_left h, mul_comm]
          · rw [max_eq_left h, min_eq_right h]
        rw [hprod]; field_simp

lemma conjFlow_zero (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hΦ : ∀ z, Φ 0 z = z)
    (x : ℝ × ℝ) : conjFlow s1 s2 m1 m2 Φ 0 x = x := by
  simp only [conjFlow, hΦ, affA_affInv h1 h2]

lemma conjFlow_bijective (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {t : ℝ}
    (hΦ : Function.Bijective (Φ t)) : Function.Bijective (conjFlow s1 s2 m1 m2 Φ t) := by
  have hA : Function.Bijective (affA s1 s2 m1 m2) :=
    ⟨Function.LeftInverse.injective (affInv_affA (m1 := m1) (m2 := m2) h1 h2),
      Function.RightInverse.surjective (affA_affInv (m1 := m1) (m2 := m2) h1 h2)⟩
  have hI : Function.Bijective (affInv s1 s2 m1 m2) :=
    ⟨Function.LeftInverse.injective (affA_affInv (m1 := m1) (m2 := m2) h1 h2),
      Function.RightInverse.surjective (affInv_affA (m1 := m1) (m2 := m2) h1 h2)⟩
  exact hA.comp (hΦ.comp hI)

lemma conjFlow_of_not_mem (hs1 : 0 < s1) (hs2 : 0 < s2) {Φ : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hΦ : ∀ t, ∀ z ∉ rect (-1) 1 (-1) 1, Φ t z = z) (t : ℝ) {x : ℝ × ℝ}
    (hx : x ∉ rect (m1 - s1) (m1 + s1) (m2 - s2) (m2 + s2)) : conjFlow s1 s2 m1 m2 Φ t x = x := by
  have : affInv s1 s2 m1 m2 x ∉ rect (-1) 1 (-1) 1 := by rwa [affInv_mem_square_iff hs1 hs2]
  simp only [conjFlow, hΦ t _ this, affA_affInv hs1.ne' hs2.ne']

lemma measurePreserving_conjFlow (hs1 : 0 < s1) (hs2 : 0 < s2) {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {t : ℝ}
    (hΦ : MeasurePreserving (Φ t) volume volume) :
    MeasurePreserving (conjFlow s1 s2 m1 m2 Φ t) volume volume := by
  have hA : Measurable (affA s1 s2 m1 m2) := continuous_affA.measurable
  have hI : Measurable (affInv s1 s2 m1 m2) := contDiff_affInv.continuous.measurable
  have hm : Measurable (conjFlow s1 s2 m1 m2 Φ t) := hA.comp (hΦ.measurable.comp hI)
  refine ⟨hm, ?_⟩
  ext B hB
  have hB' : MeasurableSet (affA s1 s2 m1 m2 ⁻¹' B) := hA hB
  rw [Measure.map_apply hm hB]
  have e1 : conjFlow s1 s2 m1 m2 Φ t ⁻¹' B =
      affInv s1 s2 m1 m2 ⁻¹' (Φ t ⁻¹' (affA s1 s2 m1 m2 ⁻¹' B)) := rfl
  have e2 : affInv s1 s2 m1 m2 ⁻¹' (affA s1 s2 m1 m2 ⁻¹' B) = B := by
    ext x; simp only [mem_preimage, affA_affInv hs1.ne' hs2.ne']
  have e3 : volume (Φ t ⁻¹' (affA s1 s2 m1 m2 ⁻¹' B)) = volume (affA s1 s2 m1 m2 ⁻¹' B) := by
    rw [← Measure.map_apply hΦ.measurable hB', hΦ.map_eq]
  rw [e1, volume_preimage_affInv hs1 hs2, e3, ← volume_preimage_affInv hs1 hs2, e2]

lemma ofReal_mul_lt_of_lt_div {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) {B : ENNReal}
    (hB : B < ENNReal.ofReal (δ / c)) : ENNReal.ofReal c * B < ENNReal.ofReal δ := by
  have hBt : B ≠ ⊤ := ne_top_of_lt hB
  rw [← ENNReal.ofReal_toReal hBt, ← ENNReal.ofReal_mul hc.le, ENNReal.ofReal_lt_ofReal_iff hδ]
  have h := (ENNReal.toReal_lt_toReal hBt ENNReal.ofReal_ne_top).2 hB
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  calc c * B.toReal < c * (δ / c) := mul_lt_mul_of_pos_left h hc
    _ = δ := by field_simp

/-- The clockwise quarter-turn of the open square `(a,a+s)×(c,c+s)`, the inverse of
`quarterTurn a c s`. -/
def quarterTurnCW (a c s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if z ∈ rect a (a + s) c (c + s) then (a - c + z.2, a + c + s - z.1) else z

lemma quarterTurnCW_quarterTurn (a c s : ℝ) (z : ℝ × ℝ) :
    quarterTurnCW a c s (quarterTurn a c s z) = z := by
  by_cases h : z ∈ rect a (a + s) c (c + s)
  · have hm := quarterTurn_mem h
    rw [quarterTurn_of_mem h] at hm ⊢
    rw [quarterTurnCW, ite_pos' hm]
    ext <;> dsimp only <;> ring
  · rw [quarterTurn_of_not_mem h, quarterTurnCW, ite_neg' h]

/-- **Smooth half-turn of a rectangle** (paper, §Realization and cost): for the rectangle
`(a,b) × (c,d)` and every `δ > 0` there is a smooth, compactly supported, divergence-free field
supported in the rectangle whose flow (bijective and area-preserving) at a time `T ∈ (0, 2π]` is
the exact half-turn of the
rectangle outside a set of area `< δ`, and `∫|Du| ≤ 16 max(b-a, d-c)²` (so the action of the
half-turn is at most `32π max(b-a,d-c)²`), uniformly in `δ`. -/
theorem smooth_halfTurn_rect {a b c d δ : ℝ} (hab : a < b) (hcd : c < d) (hδ : 0 < δ) :
    ∃ (u : ℝ × ℝ → ℝ × ℝ) (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ) (T : ℝ),
      ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ rect a b c d ∧
      (∀ x, (fderiv ℝ u x (1, 0)).1 + (fderiv ℝ u x (0, 1)).2 = 0) ∧
      (∀ x, Ψ 0 x = x) ∧ (∀ x t, HasDerivAt (fun t => Ψ t x) (u (Ψ t x)) t) ∧
      (∀ t, Function.Bijective (Ψ t)) ∧ (∀ t, MeasurePreserving (Ψ t) volume volume) ∧
      (∀ t, ∀ x ∉ rect a b c d, Ψ t x = x) ∧
      0 < T ∧ T ≤ 2 * π ∧
      volume {x | x ∈ rect a b c d ∧ Ψ T x ≠ halfTurn a b c d x} < ENNReal.ofReal δ ∧
      ∫⁻ x, ENNReal.ofReal (entrySum (fderiv ℝ u x)) ≤
        ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) := by
  set s1 := (b - a) / 2 with hs1d
  set s2 := (d - c) / 2 with hs2d
  set m1 := (a + b) / 2 with hm1d
  set m2 := (c + d) / 2 with hm2d
  have hs1 : 0 < s1 := by rw [hs1d]; linarith
  have hs2 : 0 < s2 := by rw [hs2d]; linarith
  have hrect : rect (m1 - s1) (m1 + s1) (m2 - s2) (m2 + s2) = rect a b c d := by
    rw [show m1 - s1 = a by rw [hm1d, hs1d]; ring, show m1 + s1 = b by rw [hm1d, hs1d]; ring,
      show m2 - s2 = c by rw [hm2d, hs2d]; ring, show m2 + s2 = d by rw [hm2d, hs2d]; ring]
  obtain ⟨v, Φ, T, hv, hcs, hts, hdiv, h0, hode, -, hbij, hmp, hfix, hT0, hTpi, -, hh, -, hcost⟩ :=
    smooth_quarterTurn_square (δ := δ / (s1 * s2)) (by positivity)
  refine ⟨conjField s1 s2 m1 m2 v, conjFlow s1 s2 m1 m2 Φ, 2 * T, contDiff_conjField hv,
    hasCompactSupport_conjField hs1.ne' hs2.ne' hcs, ?_, divergence_conjField hs1.ne' hs2.ne' hv hdiv,
    conjFlow_zero hs1.ne' hs2.ne' h0, hasDerivAt_conjFlow hs1.ne' hs2.ne' hode,
    fun t => conjFlow_bijective hs1.ne' hs2.ne' (hbij t),
    fun t => measurePreserving_conjFlow hs1 hs2 (hmp t), ?_, by positivity, by linarith, ?_, ?_⟩
  · rw [← hrect]
    exact (tsupport_conjField_subset hs1.ne' hs2.ne' hcs).trans
      ((image_mono hts).trans (affA_image_square hs1 hs2))
  · intro t x hx
    exact conjFlow_of_not_mem hs1 hs2 hfix t (by rwa [hrect])
  · have hsub : {x | x ∈ rect a b c d ∧ conjFlow s1 s2 m1 m2 Φ (2 * T) x ≠ halfTurn a b c d x} ⊆
        affInv s1 s2 m1 m2 ⁻¹' {z | z ∈ rect (-1) 1 (-1) 1 ∧ Φ (2 * T) z ≠ -z} := by
      rintro x ⟨hx, hne⟩
      have hz : affInv s1 s2 m1 m2 x ∈ rect (-1) 1 (-1) 1 := by
        rw [affInv_mem_square_iff hs1 hs2, hrect]; exact hx
      refine ⟨hz, fun heq => hne ?_⟩
      rw [conjFlow, heq, halfTurn_of_mem hx]
      simp only [affA, affInv, Prod.fst_neg, Prod.snd_neg]
      ext <;> dsimp only <;> field_simp <;> linarith [hm1d, hm2d]
    calc volume {x | x ∈ rect a b c d ∧ conjFlow s1 s2 m1 m2 Φ (2 * T) x ≠ halfTurn a b c d x}
        ≤ volume (affInv s1 s2 m1 m2 ⁻¹' {z | z ∈ rect (-1) 1 (-1) 1 ∧ Φ (2 * T) z ≠ -z}) :=
          measure_mono hsub
      _ = ENNReal.ofReal (s1 * s2) * volume {z | z ∈ rect (-1) 1 (-1) 1 ∧ Φ (2 * T) z ≠ -z} :=
          volume_preimage_affInv hs1 hs2 _
      _ < ENNReal.ofReal δ := ofReal_mul_lt_of_lt_div (by positivity) hδ hh
  · calc ∫⁻ x, ENNReal.ofReal (entrySum (fderiv ℝ (conjField s1 s2 m1 m2 v) x))
        ≤ ENNReal.ofReal (max s1 s2 ^ 2) * ∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ v z)) :=
          lintegral_entrySum_conjField_le hs1 hs2 hv
      _ ≤ ENNReal.ofReal (max s1 s2 ^ 2) * ENNReal.ofReal 64 := by gcongr
      _ = ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), hs1d, hs2d, max_div_div_right (by norm_num)]
          congr 1; ring

/-- **Smooth quarter-turns of a square** (paper, §Realization and cost): for the square
`(a,a+s) × (c,c+s)` and every `δ > 0` there is a smooth, compactly supported, divergence-free field
supported in the square whose flow at a time `T ∈ (0, π]` is the exact counterclockwise
quarter-turn, and at time `-T` the exact clockwise quarter-turn, outside sets of area `< δ`, with
`∫|Du| ≤ 16 s²` (action at most `16π s²`), uniformly in `δ`. -/
theorem smooth_quarterTurn_square' {a c s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∃ (u : ℝ × ℝ → ℝ × ℝ) (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ) (T : ℝ),
      ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ rect a (a + s) c (c + s) ∧
      (∀ x, (fderiv ℝ u x (1, 0)).1 + (fderiv ℝ u x (0, 1)).2 = 0) ∧
      (∀ x, Ψ 0 x = x) ∧ (∀ x t, HasDerivAt (fun t => Ψ t x) (u (Ψ t x)) t) ∧
      (∀ t, Function.Bijective (Ψ t)) ∧ (∀ t, MeasurePreserving (Ψ t) volume volume) ∧
      (∀ t, ∀ x ∉ rect a (a + s) c (c + s), Ψ t x = x) ∧
      0 < T ∧ T ≤ π ∧
      volume {x | x ∈ rect a (a + s) c (c + s) ∧ Ψ T x ≠ quarterTurn a c s x} < ENNReal.ofReal δ ∧
      volume {x | x ∈ rect a (a + s) c (c + s) ∧ Ψ (-T) x ≠ quarterTurnCW a c s x} <
        ENNReal.ofReal δ ∧
      ∫⁻ x, ENNReal.ofReal (entrySum (fderiv ℝ u x)) ≤ ENNReal.ofReal (16 * s ^ 2) := by
  set r := s / 2 with hrd
  set m1 := a + s / 2 with hm1d
  set m2 := c + s / 2 with hm2d
  have hr : 0 < r := by rw [hrd]; linarith
  have hrect : rect (m1 - r) (m1 + r) (m2 - r) (m2 + r) = rect a (a + s) c (c + s) := by
    rw [show m1 - r = a by rw [hm1d, hrd]; ring, show m1 + r = a + s by rw [hm1d, hrd]; ring,
      show m2 - r = c by rw [hm2d, hrd]; ring, show m2 + r = c + s by rw [hm2d, hrd]; ring]
  obtain ⟨v, Φ, T, hv, hcs, hts, hdiv, h0, hode, -, hbij, hmp, hfix, hT0, hTpi, hq, -, hcw, hcost⟩ :=
    smooth_quarterTurn_square (δ := δ / (r * r)) (by positivity)
  have hmem : ∀ x, x ∈ rect a (a + s) c (c + s) → affInv r r m1 m2 x ∈ rect (-1) 1 (-1) 1 := by
    intro x hx; rw [affInv_mem_square_iff hr hr, hrect]; exact hx
  refine ⟨conjField r r m1 m2 v, conjFlow r r m1 m2 Φ, T, contDiff_conjField hv,
    hasCompactSupport_conjField hr.ne' hr.ne' hcs, ?_, divergence_conjField hr.ne' hr.ne' hv hdiv,
    conjFlow_zero hr.ne' hr.ne' h0, hasDerivAt_conjFlow hr.ne' hr.ne' hode,
    fun t => conjFlow_bijective hr.ne' hr.ne' (hbij t),
    fun t => measurePreserving_conjFlow hr hr (hmp t), ?_, hT0, hTpi, ?_, ?_, ?_⟩
  · rw [← hrect]
    exact (tsupport_conjField_subset hr.ne' hr.ne' hcs).trans
      ((image_mono hts).trans (affA_image_square hr hr))
  · intro t x hx
    exact conjFlow_of_not_mem hr hr hfix t (by rwa [hrect])
  · have hsub : {x | x ∈ rect a (a + s) c (c + s) ∧ conjFlow r r m1 m2 Φ T x ≠ quarterTurn a c s x} ⊆
        affInv r r m1 m2 ⁻¹' {z | z ∈ rect (-1) 1 (-1) 1 ∧ Φ T z ≠ rot90 z} := by
      rintro x ⟨hx, hne⟩
      refine ⟨hmem x hx, fun heq => hne ?_⟩
      rw [conjFlow, heq, quarterTurn_of_mem hx]
      simp only [affA, affInv, rot90]
      ext <;> dsimp only <;> field_simp <;> linarith [hm1d, hm2d, hrd]
    calc _ ≤ volume (affInv r r m1 m2 ⁻¹' {z | z ∈ rect (-1) 1 (-1) 1 ∧ Φ T z ≠ rot90 z}) :=
          measure_mono hsub
      _ = ENNReal.ofReal (r * r) * volume {z | z ∈ rect (-1) 1 (-1) 1 ∧ Φ T z ≠ rot90 z} :=
          volume_preimage_affInv hr hr _
      _ < ENNReal.ofReal δ := ofReal_mul_lt_of_lt_div (by positivity) hδ hq
  · have hsub : {x | x ∈ rect a (a + s) c (c + s) ∧
        conjFlow r r m1 m2 Φ (-T) x ≠ quarterTurnCW a c s x} ⊆
        affInv r r m1 m2 ⁻¹' {z | z ∈ rect (-1) 1 (-1) 1 ∧ Φ (-T) z ≠ (z.2, -z.1)} := by
      rintro x ⟨hx, hne⟩
      refine ⟨hmem x hx, fun heq => hne ?_⟩
      rw [conjFlow, heq, quarterTurnCW, ite_pos' hx]
      simp only [affA, affInv]
      ext <;> dsimp only <;> field_simp <;> linarith [hm1d, hm2d, hrd]
    calc _ ≤ volume (affInv r r m1 m2 ⁻¹' {z | z ∈ rect (-1) 1 (-1) 1 ∧ Φ (-T) z ≠ (z.2, -z.1)}) :=
          measure_mono hsub
      _ = ENNReal.ofReal (r * r) *
            volume {z | z ∈ rect (-1) 1 (-1) 1 ∧ Φ (-T) z ≠ (z.2, -z.1)} :=
          volume_preimage_affInv hr hr _
      _ < ENNReal.ofReal δ := ofReal_mul_lt_of_lt_div (by positivity) hδ hcw
  · calc ∫⁻ x, ENNReal.ofReal (entrySum (fderiv ℝ (conjField r r m1 m2 v) x))
        ≤ ENNReal.ofReal (max r r ^ 2) * ∫⁻ z, ENNReal.ofReal (entrySum (fderiv ℝ v z)) :=
          lintegral_entrySum_conjField_le hr hr hv
      _ ≤ ENNReal.ofReal (max r r ^ 2) * ENNReal.ofReal 64 := by gcongr
      _ = ENNReal.ofReal (16 * s ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), max_self, hrd]
          congr 1; ring

end Rectangle


/-! ## Part I. Smooth strip exchanges and cyclic shifts -/

section Composite

open scoped ContDiff
open Real

/-- `u` is a smooth, compactly supported, divergence-free field supported in `R`, and `Ψ` is its
flow, which is bijective, area-preserving, and fixes the complement of `R` at all times. -/
def SmoothFlowIn (R : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ × ℝ) (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ R ∧
    (∀ x, (fderiv ℝ u x (1, 0)).1 + (fderiv ℝ u x (0, 1)).2 = 0) ∧
    (∀ x, Ψ 0 x = x) ∧ (∀ x t, HasDerivAt (fun t => Ψ t x) (u (Ψ t x)) t) ∧
    (∀ t, Function.Bijective (Ψ t)) ∧ (∀ t, MeasurePreserving (Ψ t) volume volume) ∧
    (∀ t, ∀ x ∉ R, Ψ t x = x)

lemma SmoothFlowIn.mono {R R' : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ × ℝ} {Ψ : ℝ → ℝ × ℝ → ℝ × ℝ}
    (h : SmoothFlowIn R u Ψ) (hR : R ⊆ R') : SmoothFlowIn R' u Ψ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3.trans hR, h4, h5, h6, h7, h8, fun t x hx => h9 t x (fun h => hx (hR h))⟩

/-- The spatial cost `∫ |Du|` of a field (sum of the absolute values of the Jacobian entries). -/
def spatialCost (u : ℝ × ℝ → ℝ × ℝ) : ENNReal := ∫⁻ x, ENNReal.ofReal (entrySum (fderiv ℝ u x))

lemma rect_subset_rect {a b c d a' b' : ℝ} (h1 : a ≤ a') (h2 : b' ≤ b) :
    rect a' b' c d ⊆ rect a b c d := by
  intro z hz
  obtain ⟨z1, z2, z3, z4⟩ := mem_rect.1 hz
  exact mem_rect.2 ⟨by linarith, by linarith, z3, z4⟩

/-- Smooth half-turn of a rectangle, packaged with `SmoothFlowIn`. -/
lemma exists_smooth_halfTurn {a b c d δ : ℝ} (hab : a < b) (hcd : c < d) (hδ : 0 < δ) :
    ∃ (u : ℝ × ℝ → ℝ × ℝ) (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ) (T : ℝ),
      SmoothFlowIn (rect a b c d) u Ψ ∧ 0 < T ∧ T ≤ 2 * π ∧
      volume {x | Ψ T x ≠ halfTurn a b c d x} < ENNReal.ofReal δ ∧
      spatialCost u ≤ ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) := by
  obtain ⟨u, Ψ, T, h1, h2, h3, h4, h5, h6, h7, h8, h9, hT0, hT, hbad, hcost⟩ :=
    smooth_halfTurn_rect hab hcd hδ
  refine ⟨u, Ψ, T, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hT0, hT, ?_, hcost⟩
  calc volume {x | Ψ T x ≠ halfTurn a b c d x}
      ≤ volume {x | x ∈ rect a b c d ∧ Ψ T x ≠ halfTurn a b c d x} := by
        apply measure_mono
        intro x hx
        refine ⟨?_, hx⟩
        by_contra hR
        exact hx (by rw [h9 T x hR, halfTurn_of_not_mem hR])
    _ < ENNReal.ofReal δ := hbad

/-- The ideal half-turn of a rectangle preserves area. -/
theorem measurePreserving_halfTurn (a b c d : ℝ) :
    MeasurePreserving (halfTurn a b c d) volume volume := by
  set R := rect a b c d
  have hR : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  set σ : ℝ × ℝ → ℝ × ℝ := fun z => ((a + b, c + d) : ℝ × ℝ) + -z with hσ
  have hσm : Measurable σ := measurable_const.add measurable_neg
  have hσv : ∀ S : Set (ℝ × ℝ), volume (σ ⁻¹' S) = volume S := fun S => by
    have : σ ⁻¹' S = Neg.neg ⁻¹' ((fun h => ((a + b, c + d) : ℝ × ℝ) + h) ⁻¹' S) := rfl
    rw [this, Measure.measure_preimage_neg, measure_preimage_add]
  have hhalf : halfTurn a b c d = fun z => if z ∈ R then σ z else z := by
    funext z
    by_cases h : z ∈ R
    · rw [halfTurn_of_mem h, ite_pos' h]; ext <;> simp [hσ, sub_eq_add_neg]
    · rw [halfTurn_of_not_mem h, ite_neg' h]
  have hm : Measurable (halfTurn a b c d) := by
    rw [hhalf]; exact Measurable.ite hR hσm measurable_id
  refine ⟨hm, ?_⟩
  ext B hB
  rw [Measure.map_apply hm hB]
  have hσR : ∀ z, σ z ∈ R ↔ z ∈ R := by
    intro z
    simp only [hσ, R, mem_rect, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hpre : halfTurn a b c d ⁻¹' B = σ ⁻¹' (B ∩ R) ∪ (B \ R) := by
    ext z
    rw [hhalf]
    show (if z ∈ R then σ z else z) ∈ B ↔ (σ z ∈ B ∧ σ z ∈ R) ∨ (z ∈ B ∧ z ∉ R)
    rw [hσR]
    by_cases h : z ∈ R
    · rw [ite_pos' h]; tauto
    · rw [ite_neg' h]; tauto
  have hdisj : Disjoint (σ ⁻¹' (B ∩ R)) (B \ R) :=
    Set.disjoint_left.2 fun z h1 h2 => h2.2 ((hσR z).1 h1.2)
  have hdisj' : Disjoint (B ∩ R) (B \ R) := Set.disjoint_left.2 fun z h1 h2 => h2.2 h1.2
  have hBsplit : B ∩ R ∪ B \ R = B := by
    ext z
    exact ⟨fun h => h.elim (fun h => h.1) (fun h => h.1), fun h => by
      by_cases hz : z ∈ R
      · exact Or.inl ⟨h, hz⟩
      · exact Or.inr ⟨h, hz⟩⟩
  rw [hpre, measure_union hdisj (hB.diff hR), hσv, ← measure_union hdisj' (hB.diff hR), hBsplit]

lemma measure_preimage_le_of_mp {f : ℝ × ℝ → ℝ × ℝ}
    (hf : MeasurePreserving f volume volume) (S : Set (ℝ × ℝ)) : volume (f ⁻¹' S) ≤ volume S := by
  calc volume (f ⁻¹' S) ≤ volume (f ⁻¹' toMeasurable volume S) :=
        measure_mono (preimage_mono (subset_toMeasurable volume S))
    _ = volume (toMeasurable volume S) := by
        rw [← Measure.map_apply hf.measurable (measurableSet_toMeasurable volume S), hf.map_eq]
    _ = volume S := measure_toMeasurable S

/-- **Smooth strip exchange in one row** (paper, §Realization and cost): in the row `(c,d)`, the
strips `L = (a,a+w)` and `H = (b-w,b)` separated by a gap are exchanged by four successive smooth
incompressible flows (half-turns of the whole rectangle, then of `H`'s new position, of the gap and
of `L`'s new position), each supported in `(a,b) × (c,d)`; the composite endpoint equals the strip
exchange outside a set of area `< δ`, and the total spatial cost is `≤ 64 max(b-a, d-c)²`
(total action `≤ 128π max(b-a,d-c)²`), uniformly in `δ`. -/
theorem smooth_stripExchange_row {a b w c d δ : ℝ} (hw : 0 < w) (hgap : a + w < b - w)
    (hcd : c < d) (hδ : 0 < δ) :
    ∃ (u₀ u₁ u₂ u₃ : ℝ × ℝ → ℝ × ℝ) (Ψ₀ Ψ₁ Ψ₂ Ψ₃ : ℝ → ℝ × ℝ → ℝ × ℝ) (T₀ T₁ T₂ T₃ : ℝ),
      SmoothFlowIn (rect a b c d) u₀ Ψ₀ ∧ SmoothFlowIn (rect a b c d) u₁ Ψ₁ ∧
      SmoothFlowIn (rect a b c d) u₂ Ψ₂ ∧ SmoothFlowIn (rect a b c d) u₃ Ψ₃ ∧
      (0 < T₀ ∧ T₀ ≤ 2 * π) ∧ (0 < T₁ ∧ T₁ ≤ 2 * π) ∧ (0 < T₂ ∧ T₂ ≤ 2 * π) ∧
      (0 < T₃ ∧ T₃ ≤ 2 * π) ∧
      volume {x | Ψ₃ T₃ (Ψ₂ T₂ (Ψ₁ T₁ (Ψ₀ T₀ x))) ≠ stripExchange a b w c d x} < ENNReal.ofReal δ ∧
      spatialCost u₀ + spatialCost u₁ + spatialCost u₂ + spatialCost u₃ ≤
        ENNReal.ofReal (64 * max (b - a) (d - c) ^ 2) := by
  have hab : a < b := by linarith
  have hδ4 : 0 < δ / 4 := by positivity
  obtain ⟨u₀, Ψ₀, T₀, f₀, t₀, t₀', b₀, c₀⟩ := exists_smooth_halfTurn hab hcd hδ4
  obtain ⟨u₁, Ψ₁, T₁, f₁, t₁, t₁', b₁, c₁⟩ :=
    exists_smooth_halfTurn (a := b - w) (b := b) (by linarith) hcd hδ4
  obtain ⟨u₂, Ψ₂, T₂, f₂, t₂, t₂', b₂, c₂⟩ :=
    exists_smooth_halfTurn (a := a + w) (b := b - w) hgap hcd hδ4
  obtain ⟨u₃, Ψ₃, T₃, f₃, t₃, t₃', b₃, c₃⟩ :=
    exists_smooth_halfTurn (a := a) (b := a + w) (by linarith) hcd hδ4
  refine ⟨u₀, u₁, u₂, u₃, Ψ₀, Ψ₁, Ψ₂, Ψ₃, T₀, T₁, T₂, T₃, f₀,
    f₁.mono (rect_subset_rect (by linarith) le_rfl), f₂.mono (rect_subset_rect (by linarith) (by linarith)),
    f₃.mono (rect_subset_rect le_rfl (by linarith)), ⟨t₀, t₀'⟩, ⟨t₁, t₁'⟩, ⟨t₂, t₂'⟩, ⟨t₃, t₃'⟩, ?_, ?_⟩
  · set I₀ := halfTurn a b c d
    set I₁ := halfTurn (b - w) b c d
    set I₂ := halfTurn (a + w) (b - w) c d
    set I₃ := halfTurn a (a + w) c d
    set B₀ := {x | Ψ₀ T₀ x ≠ I₀ x}
    set B₁ := {x | Ψ₁ T₁ x ≠ I₁ x}
    set B₂ := {x | Ψ₂ T₂ x ≠ I₂ x}
    set B₃ := {x | Ψ₃ T₃ x ≠ I₃ x}
    set N := {z : ℝ × ℝ | z.1 = a + w} ∪ {z : ℝ × ℝ | z.1 = b - w}
    have hsub : {x | Ψ₃ T₃ (Ψ₂ T₂ (Ψ₁ T₁ (Ψ₀ T₀ x))) ≠ stripExchange a b w c d x} ⊆
        B₀ ∪ I₀ ⁻¹' B₁ ∪ (I₁ ∘ I₀) ⁻¹' B₂ ∪ (I₂ ∘ I₁ ∘ I₀) ⁻¹' B₃ ∪ N := by
      intro x hx
      by_contra hcon
      simp only [mem_union, mem_preimage, Function.comp, not_or] at hcon
      obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hN⟩ := hcon
      have h0' : Ψ₀ T₀ x = I₀ x := not_not.mp h0
      have h1' : Ψ₁ T₁ (I₀ x) = I₁ (I₀ x) := not_not.mp h1
      have h2' : Ψ₂ T₂ (I₁ (I₀ x)) = I₂ (I₁ (I₀ x)) := not_not.mp h2
      have h3' : Ψ₃ T₃ (I₂ (I₁ (I₀ x))) = I₃ (I₂ (I₁ (I₀ x))) := not_not.mp h3
      apply hx
      have hN1 : x.1 ≠ a + w := fun h => hN (Or.inl h)
      have hN2 : x.1 ≠ b - w := fun h => hN (Or.inr h)
      rw [h0', h1', h2', h3']
      exact halfTurns_eq_stripExchange hw.le hgap.le x hN1 hN2
    have mp₀ := measurePreserving_halfTurn a b c d
    have mp₁ := measurePreserving_halfTurn (b - w) b c d
    have mp₂ := measurePreserving_halfTurn (a + w) (b - w) c d
    have hN0 : volume N = 0 := measure_union_null (volume_vertical_line _) (volume_vertical_line _)
    calc volume {x | Ψ₃ T₃ (Ψ₂ T₂ (Ψ₁ T₁ (Ψ₀ T₀ x))) ≠ stripExchange a b w c d x}
        ≤ volume (B₀ ∪ I₀ ⁻¹' B₁ ∪ (I₁ ∘ I₀) ⁻¹' B₂ ∪ (I₂ ∘ I₁ ∘ I₀) ⁻¹' B₃ ∪ N) := measure_mono hsub
      _ ≤ volume B₀ + volume (I₀ ⁻¹' B₁) + volume ((I₁ ∘ I₀) ⁻¹' B₂) +
            volume ((I₂ ∘ I₁ ∘ I₀) ⁻¹' B₃) + volume N := by
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact measure_union_le _ _
      _ ≤ volume B₀ + volume B₁ + volume B₂ + volume B₃ + 0 := by
          rw [hN0]
          exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl
            (measure_preimage_le_of_mp mp₀ _)) (measure_preimage_le_of_mp (mp₁.comp mp₀) _))
            (measure_preimage_le_of_mp (mp₂.comp (mp₁.comp mp₀)) _)) le_rfl
      _ < ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) +
            ENNReal.ofReal (δ / 4) + 0 := by
          rw [add_zero, add_zero]
          exact ENNReal.add_lt_add (ENNReal.add_lt_add (ENNReal.add_lt_add b₀ b₁) b₂) b₃
      _ = ENNReal.ofReal δ := by
          rw [add_zero, ← ENNReal.ofReal_add hδ4.le hδ4.le, ← ENNReal.ofReal_add (by positivity) hδ4.le,
            ← ENNReal.ofReal_add (by positivity) hδ4.le]
          congr 1; ring
  · have hM1 : max (b - (b - w)) (d - c) ≤ max (b - a) (d - c) := max_le_max (by linarith) le_rfl
    have hM2 : max (b - w - (a + w)) (d - c) ≤ max (b - a) (d - c) := max_le_max (by linarith) le_rfl
    have hM3 : max (a + w - a) (d - c) ≤ max (b - a) (d - c) := max_le_max (by linarith) le_rfl
    have hM0 : 0 ≤ max (b - a) (d - c) := le_max_of_le_left (by linarith)
    have e1 : ENNReal.ofReal (16 * max (b - (b - w)) (d - c) ^ 2) ≤
        ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      have := pow_le_pow_left₀ (le_max_of_le_left (by linarith : (0:ℝ) ≤ b - (b - w))) hM1 2
      linarith
    have e2 : ENNReal.ofReal (16 * max (b - w - (a + w)) (d - c) ^ 2) ≤
        ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      have := pow_le_pow_left₀ (le_max_of_le_left (by linarith : (0:ℝ) ≤ b - w - (a + w))) hM2 2
      linarith
    have e3 : ENNReal.ofReal (16 * max (a + w - a) (d - c) ^ 2) ≤
        ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      have := pow_le_pow_left₀ (le_max_of_le_left (by linarith : (0:ℝ) ≤ a + w - a)) hM3 2
      linarith
    calc spatialCost u₀ + spatialCost u₁ + spatialCost u₂ + spatialCost u₃
        ≤ ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) + ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) +
          ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) + ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) := by
          gcongr
          · exact c₁.trans e1
          · exact c₂.trans e2
          · exact c₃.trans e3
      _ = ENNReal.ofReal (64 * max (b - a) (d - c) ^ 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

/-- **Smooth cyclic shift of a rectangle** (paper, §Realization and cost, balancing shifts): in the
row `(c,d)`, the cyclic shift of `(a,b)` moving `(a,m)` behind `(m,b)` is realized by three smooth
incompressible flows (half-turns of the whole rectangle and of the two subrectangles
`(a, a+b-m)`, `(a+b-m, b)`), each supported in `(a,b) × (c,d)`; the composite endpoint equals the
cyclic shift outside a set of area `< δ`, with total spatial cost `≤ 48 max(b-a, d-c)²`, uniformly
in `δ` and in the shift. -/
theorem smooth_cyclicShiftX {a b m c d δ : ℝ} (ham : a < m) (hmb : m < b) (hcd : c < d)
    (hδ : 0 < δ) :
    ∃ (u₀ u₁ u₂ : ℝ × ℝ → ℝ × ℝ) (Ψ₀ Ψ₁ Ψ₂ : ℝ → ℝ × ℝ → ℝ × ℝ) (T₀ T₁ T₂ : ℝ),
      SmoothFlowIn (rect a b c d) u₀ Ψ₀ ∧ SmoothFlowIn (rect a b c d) u₁ Ψ₁ ∧
      SmoothFlowIn (rect a b c d) u₂ Ψ₂ ∧
      (0 < T₀ ∧ T₀ ≤ 2 * π) ∧ (0 < T₁ ∧ T₁ ≤ 2 * π) ∧ (0 < T₂ ∧ T₂ ≤ 2 * π) ∧
      volume {x | Ψ₂ T₂ (Ψ₁ T₁ (Ψ₀ T₀ x)) ≠ cyclicShiftX a b m c d x} < ENNReal.ofReal δ ∧
      spatialCost u₀ + spatialCost u₁ + spatialCost u₂ ≤
        ENNReal.ofReal (48 * max (b - a) (d - c) ^ 2) := by
  have hab : a < b := by linarith
  have hδ3 : 0 < δ / 3 := by positivity
  obtain ⟨u₀, Ψ₀, T₀, f₀, t₀, t₀', b₀, c₀⟩ := exists_smooth_halfTurn hab hcd hδ3
  obtain ⟨u₁, Ψ₁, T₁, f₁, t₁, t₁', b₁, c₁⟩ :=
    exists_smooth_halfTurn (a := a + b - m) (b := b) (by linarith) hcd hδ3
  obtain ⟨u₂, Ψ₂, T₂, f₂, t₂, t₂', b₂, c₂⟩ :=
    exists_smooth_halfTurn (a := a) (b := a + b - m) (by linarith) hcd hδ3
  refine ⟨u₀, u₁, u₂, Ψ₀, Ψ₁, Ψ₂, T₀, T₁, T₂, f₀,
    f₁.mono (rect_subset_rect (by linarith) le_rfl), f₂.mono (rect_subset_rect le_rfl (by linarith)),
    ⟨t₀, t₀'⟩, ⟨t₁, t₁'⟩, ⟨t₂, t₂'⟩, ?_, ?_⟩
  · set I₀ := halfTurn a b c d
    set I₁ := halfTurn (a + b - m) b c d
    set I₂ := halfTurn a (a + b - m) c d
    set B₀ := {x | Ψ₀ T₀ x ≠ I₀ x}
    set B₁ := {x | Ψ₁ T₁ x ≠ I₁ x}
    set B₂ := {x | Ψ₂ T₂ x ≠ I₂ x}
    set N := {z : ℝ × ℝ | z.1 = m}
    have hsub : {x | Ψ₂ T₂ (Ψ₁ T₁ (Ψ₀ T₀ x)) ≠ cyclicShiftX a b m c d x} ⊆
        B₀ ∪ I₀ ⁻¹' B₁ ∪ (I₁ ∘ I₀) ⁻¹' B₂ ∪ N := by
      intro x hx
      by_contra hcon
      simp only [mem_union, mem_preimage, Function.comp, not_or] at hcon
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, hN⟩ := hcon
      have h0' : Ψ₀ T₀ x = I₀ x := not_not.mp h0
      have h1' : Ψ₁ T₁ (I₀ x) = I₁ (I₀ x) := not_not.mp h1
      have h2' : Ψ₂ T₂ (I₁ (I₀ x)) = I₂ (I₁ (I₀ x)) := not_not.mp h2
      apply hx
      rw [h0', h1', h2']
      exact halfTurns_eq_cyclicShiftX ham.le hmb.le x hN
    have mp₀ := measurePreserving_halfTurn a b c d
    have mp₁ := measurePreserving_halfTurn (a + b - m) b c d
    have hN0 : volume N = 0 := volume_vertical_line _
    calc volume {x | Ψ₂ T₂ (Ψ₁ T₁ (Ψ₀ T₀ x)) ≠ cyclicShiftX a b m c d x}
        ≤ volume (B₀ ∪ I₀ ⁻¹' B₁ ∪ (I₁ ∘ I₀) ⁻¹' B₂ ∪ N) := measure_mono hsub
      _ ≤ volume B₀ + volume (I₀ ⁻¹' B₁) + volume ((I₁ ∘ I₀) ⁻¹' B₂) + volume N := by
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact measure_union_le _ _
      _ ≤ volume B₀ + volume B₁ + volume B₂ + 0 := by
          rw [hN0]
          exact add_le_add (add_le_add (add_le_add le_rfl (measure_preimage_le_of_mp mp₀ _))
            (measure_preimage_le_of_mp (mp₁.comp mp₀) _)) le_rfl
      _ < ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) + 0 := by
          rw [add_zero, add_zero]
          exact ENNReal.add_lt_add (ENNReal.add_lt_add b₀ b₁) b₂
      _ = ENNReal.ofReal δ := by
          rw [add_zero, ← ENNReal.ofReal_add hδ3.le hδ3.le, ← ENNReal.ofReal_add (by positivity) hδ3.le]
          congr 1; ring
  · have hM1 : max (b - (a + b - m)) (d - c) ≤ max (b - a) (d - c) := max_le_max (by linarith) le_rfl
    have hM2 : max (a + b - m - a) (d - c) ≤ max (b - a) (d - c) := max_le_max (by linarith) le_rfl
    have e1 : ENNReal.ofReal (16 * max (b - (a + b - m)) (d - c) ^ 2) ≤
        ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      have := pow_le_pow_left₀ (le_max_of_le_left (by linarith : (0:ℝ) ≤ b - (a + b - m))) hM1 2
      linarith
    have e2 : ENNReal.ofReal (16 * max (a + b - m - a) (d - c) ^ 2) ≤
        ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      have := pow_le_pow_left₀ (le_max_of_le_left (by linarith : (0:ℝ) ≤ a + b - m - a)) hM2 2
      linarith
    calc spatialCost u₀ + spatialCost u₁ + spatialCost u₂
        ≤ ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) + ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) +
          ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) := by
          gcongr
          · exact c₁.trans e1
          · exact c₂.trans e2
      _ = ENNReal.ofReal (48 * max (b - a) (d - c) ^ 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

/-! ### Vertical cyclic shifts -/

/-- The cyclic shift of the column interval `(c,d)` (inside the column `(a,b)`) moving `(c,m)` to
the top and `(m,d)` to the bottom, i.e. `y ↦ y + (d - m)` taken cyclically mod `d - c`. -/
def cyclicShiftY (a b c d m : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if a < z.1 ∧ z.1 < b then
    if c < z.2 ∧ z.2 < m then (z.1, z.2 + (d - m))
    else if m < z.2 ∧ z.2 < d then (z.1, z.2 - (m - c))
    else z
  else z

/-- **Vertical cyclic shift by three half-turns**, valid off the line `y = m`. -/
theorem halfTurns_eq_cyclicShiftY {a b c d m : ℝ} (hcm : c ≤ m) (hmd : m ≤ d) (z : ℝ × ℝ)
    (hz : z.2 ≠ m) :
    halfTurn a b c (c + d - m) (halfTurn a b (c + d - m) d (halfTurn a b c d z)) =
      cyclicShiftY a b c d m z := by
  obtain ⟨x, y⟩ := z
  dsimp only at hz
  by_cases hx : a < x ∧ x < b
  swap
  · have hn' : ∀ p q : ℝ, ((x, y) : ℝ × ℝ) ∉ rect a b p q := fun p q hm =>
      hx ⟨(mem_rect.1 hm).1, (mem_rect.1 hm).2.1⟩
    rw [halfTurn_of_not_mem (hn' _ _), halfTurn_of_not_mem (hn' _ _), halfTurn_of_not_mem (hn' _ _)]
    simp [cyclicShiftY, hx]
  obtain ⟨hx1, hx2⟩ := hx
  have hxa : a < a + b - x := by linarith
  have hxb : a + b - x < b := by linarith
  unfold cyclicShiftY
  rw [ite_pos' ⟨hx1, hx2⟩]
  rcases le_or_gt y c with hyc | hyc
  · have n0 : ((x, y) : ℝ × ℝ) ∉ rect a b c d := fun hm => by
      have := (mem_rect.1 hm).2.2.1; dsimp only at this; linarith
    have n1 : ((x, y) : ℝ × ℝ) ∉ rect a b (c + d - m) d := fun hm => by
      have := (mem_rect.1 hm).2.2.1; dsimp only at this; linarith
    have n2 : ((x, y) : ℝ × ℝ) ∉ rect a b c (c + d - m) := fun hm => by
      have := (mem_rect.1 hm).2.2.1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n0, halfTurn_of_not_mem n1, halfTurn_of_not_mem n2,
      ite_neg' (by intro h; linarith [h.1]), ite_neg' (by intro h; linarith [h.1])]
  rcases le_or_gt d y with hyd | hyd
  · have n0 : ((x, y) : ℝ × ℝ) ∉ rect a b c d := fun hm => by
      have := (mem_rect.1 hm).2.2.2; dsimp only at this; linarith
    have n1 : ((x, y) : ℝ × ℝ) ∉ rect a b (c + d - m) d := fun hm => by
      have := (mem_rect.1 hm).2.2.2; dsimp only at this; linarith
    have n2 : ((x, y) : ℝ × ℝ) ∉ rect a b c (c + d - m) := fun hm => by
      have := (mem_rect.1 hm).2.2.2; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n0, halfTurn_of_not_mem n1, halfTurn_of_not_mem n2,
      ite_neg' (by intro h; linarith [h.2]), ite_neg' (by intro h; linarith [h.2])]
  have m0 : ((x, y) : ℝ × ℝ) ∈ rect a b c d := mem_rect.2 ⟨hx1, hx2, hyc, hyd⟩
  rw [halfTurn_of_mem m0]
  dsimp only
  rcases lt_or_gt_of_ne hz with hL | hL
  · have m1 : ((a + b - x, c + d - y) : ℝ × ℝ) ∈ rect a b (c + d - m) d :=
      mem_rect.2 ⟨hxa, hxb, by dsimp only; linarith, by dsimp only; linarith⟩
    rw [halfTurn_of_mem m1]
    dsimp only
    have n2 : ((a + b - (a + b - x), c + d - m + d - (c + d - y)) : ℝ × ℝ) ∉
        rect a b c (c + d - m) :=
      fun hm => by have := (mem_rect.1 hm).2.2.2; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n2, ite_pos' ⟨hyc, hL⟩]
    ext <;> dsimp only <;> ring
  · have n1 : ((a + b - x, c + d - y) : ℝ × ℝ) ∉ rect a b (c + d - m) d :=
      fun hm => by have := (mem_rect.1 hm).2.2.1; dsimp only at this; linarith
    rw [halfTurn_of_not_mem n1]
    have m2 : ((a + b - x, c + d - y) : ℝ × ℝ) ∈ rect a b c (c + d - m) :=
      mem_rect.2 ⟨hxa, hxb, by dsimp only; linarith, by dsimp only; linarith⟩
    rw [halfTurn_of_mem m2, ite_neg' (by intro h; linarith [h.2]), ite_pos' ⟨hL, hyd⟩]
    ext <;> dsimp only <;> ring

/-- Horizontal lines are Lebesgue-null in the plane. -/
lemma volume_horizontal_line (k : ℝ) : volume {z : ℝ × ℝ | z.2 = k} = 0 := by
  have : {z : ℝ × ℝ | z.2 = k} = (univ : Set ℝ) ×ˢ ({k} : Set ℝ) := by
    ext z; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

lemma rect_subset_rect_y {a b c d c' d' : ℝ} (h1 : c ≤ c') (h2 : d' ≤ d) :
    rect a b c' d' ⊆ rect a b c d := by
  intro z hz
  obtain ⟨z1, z2, z3, z4⟩ := mem_rect.1 hz
  exact mem_rect.2 ⟨z1, z2, by linarith, by linarith⟩

/-- **Smooth vertical cyclic shift of a rectangle**, by three smooth half-turns, with total spatial
cost `≤ 48 max(b-a, d-c)²`, uniformly in `δ` and in the shift. -/
theorem smooth_cyclicShiftY {a b c d m δ : ℝ} (hab : a < b) (hcm : c < m) (hmd : m < d)
    (hδ : 0 < δ) :
    ∃ (u₀ u₁ u₂ : ℝ × ℝ → ℝ × ℝ) (Ψ₀ Ψ₁ Ψ₂ : ℝ → ℝ × ℝ → ℝ × ℝ) (T₀ T₁ T₂ : ℝ),
      SmoothFlowIn (rect a b c d) u₀ Ψ₀ ∧ SmoothFlowIn (rect a b c d) u₁ Ψ₁ ∧
      SmoothFlowIn (rect a b c d) u₂ Ψ₂ ∧
      (0 < T₀ ∧ T₀ ≤ 2 * π) ∧ (0 < T₁ ∧ T₁ ≤ 2 * π) ∧ (0 < T₂ ∧ T₂ ≤ 2 * π) ∧
      volume {x | Ψ₂ T₂ (Ψ₁ T₁ (Ψ₀ T₀ x)) ≠ cyclicShiftY a b c d m x} < ENNReal.ofReal δ ∧
      spatialCost u₀ + spatialCost u₁ + spatialCost u₂ ≤
        ENNReal.ofReal (48 * max (b - a) (d - c) ^ 2) := by
  have hcd : c < d := by linarith
  have hδ3 : 0 < δ / 3 := by positivity
  obtain ⟨u₀, Ψ₀, T₀, f₀, t₀, t₀', b₀, c₀⟩ := exists_smooth_halfTurn hab hcd hδ3
  obtain ⟨u₁, Ψ₁, T₁, f₁, t₁, t₁', b₁, c₁⟩ :=
    exists_smooth_halfTurn (c := c + d - m) (d := d) hab (by linarith) hδ3
  obtain ⟨u₂, Ψ₂, T₂, f₂, t₂, t₂', b₂, c₂⟩ :=
    exists_smooth_halfTurn (c := c) (d := c + d - m) hab (by linarith) hδ3
  refine ⟨u₀, u₁, u₂, Ψ₀, Ψ₁, Ψ₂, T₀, T₁, T₂, f₀,
    f₁.mono (rect_subset_rect_y (by linarith) le_rfl),
    f₂.mono (rect_subset_rect_y le_rfl (by linarith)),
    ⟨t₀, t₀'⟩, ⟨t₁, t₁'⟩, ⟨t₂, t₂'⟩, ?_, ?_⟩
  · set I₀ := halfTurn a b c d
    set I₁ := halfTurn a b (c + d - m) d
    set I₂ := halfTurn a b c (c + d - m)
    set B₀ := {x | Ψ₀ T₀ x ≠ I₀ x}
    set B₁ := {x | Ψ₁ T₁ x ≠ I₁ x}
    set B₂ := {x | Ψ₂ T₂ x ≠ I₂ x}
    set N := {z : ℝ × ℝ | z.2 = m}
    have hsub : {x | Ψ₂ T₂ (Ψ₁ T₁ (Ψ₀ T₀ x)) ≠ cyclicShiftY a b c d m x} ⊆
        B₀ ∪ I₀ ⁻¹' B₁ ∪ (I₁ ∘ I₀) ⁻¹' B₂ ∪ N := by
      intro x hx
      by_contra hcon
      simp only [mem_union, mem_preimage, Function.comp, not_or] at hcon
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, hN⟩ := hcon
      have h0' : Ψ₀ T₀ x = I₀ x := not_not.mp h0
      have h1' : Ψ₁ T₁ (I₀ x) = I₁ (I₀ x) := not_not.mp h1
      have h2' : Ψ₂ T₂ (I₁ (I₀ x)) = I₂ (I₁ (I₀ x)) := not_not.mp h2
      apply hx
      rw [h0', h1', h2']
      exact halfTurns_eq_cyclicShiftY hcm.le hmd.le x hN
    have mp₀ := measurePreserving_halfTurn a b c d
    have mp₁ := measurePreserving_halfTurn a b (c + d - m) d
    have hN0 : volume N = 0 := volume_horizontal_line _
    calc volume {x | Ψ₂ T₂ (Ψ₁ T₁ (Ψ₀ T₀ x)) ≠ cyclicShiftY a b c d m x}
        ≤ volume (B₀ ∪ I₀ ⁻¹' B₁ ∪ (I₁ ∘ I₀) ⁻¹' B₂ ∪ N) := measure_mono hsub
      _ ≤ volume B₀ + volume (I₀ ⁻¹' B₁) + volume ((I₁ ∘ I₀) ⁻¹' B₂) + volume N := by
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact measure_union_le _ _
      _ ≤ volume B₀ + volume B₁ + volume B₂ + 0 := by
          rw [hN0]
          exact add_le_add (add_le_add (add_le_add le_rfl (measure_preimage_le_of_mp mp₀ _))
            (measure_preimage_le_of_mp (mp₁.comp mp₀) _)) le_rfl
      _ < ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) + 0 := by
          rw [add_zero, add_zero]
          exact ENNReal.add_lt_add (ENNReal.add_lt_add b₀ b₁) b₂
      _ = ENNReal.ofReal δ := by
          rw [add_zero, ← ENNReal.ofReal_add hδ3.le hδ3.le, ← ENNReal.ofReal_add (by positivity) hδ3.le]
          congr 1; ring
  · have hM1 : max (b - a) (d - (c + d - m)) ≤ max (b - a) (d - c) := max_le_max le_rfl (by linarith)
    have hM2 : max (b - a) (c + d - m - c) ≤ max (b - a) (d - c) := max_le_max le_rfl (by linarith)
    have e1 : ENNReal.ofReal (16 * max (b - a) (d - (c + d - m)) ^ 2) ≤
        ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      have := pow_le_pow_left₀ (le_max_of_le_left (by linarith : (0:ℝ) ≤ b - a)) hM1 2
      linarith
    have e2 : ENNReal.ofReal (16 * max (b - a) (c + d - m - c) ^ 2) ≤
        ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      have := pow_le_pow_left₀ (le_max_of_le_left (by linarith : (0:ℝ) ≤ b - a)) hM2 2
      linarith
    calc spatialCost u₀ + spatialCost u₁ + spatialCost u₂
        ≤ ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) + ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) +
          ENNReal.ofReal (16 * max (b - a) (d - c) ^ 2) := by
          gcongr
          · exact c₁.trans e1
          · exact c₂.trans e2
      _ = ENNReal.ofReal (48 * max (b - a) (d - c) ^ 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

end Composite

end BressanSmooth
