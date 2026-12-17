import TwoThirds.CompressPack

/-!
# Lemma 3.2: the first moves σ on the line (`.tex` lines 366, 368)

The first moves σ bring the columns of `compressTarget` next to the columns `Y`: they exchange
`(l - d, l + d)` with the slot `(p₀, p₀ + 2d)` left of `Y`, and `(A', A' + d)`, `(A, A + d)` with
the two halves of the slot `(p₁, p₁ + 2d)` left of `Y'`. On `ℛ` they act on the first coordinate
by exchanges of intervals of the line (`Compress_swapR`, `Compress_sigR`). Conjugated by σ, the
exchange of the two slots is the exchange of `compressTarget` (`Compress_sigma_real`), off the ends
of the intervals.
-/

noncomputable section

namespace TwoThirds

/-- The exchange of the intervals `(a, a + d)` and `(b, b + d)` of the line. -/
def Compress_swapR (a b d x : ℝ) : ℝ :=
  if a < x ∧ x < a + d then x + (b - a) else if b < x ∧ x < b + d then x - (b - a) else x

theorem Compress_swapR_in1 {a b d x : ℝ} (h₁ : a < x) (h₂ : x < a + d) :
    Compress_swapR a b d x = x + (b - a) := by
  unfold Compress_swapR
  rw [if_pos ⟨h₁, h₂⟩]

theorem Compress_swapR_in2 {a b d x : ℝ} (h₀ : x ≤ a ∨ a + d ≤ x) (h₁ : b < x) (h₂ : x < b + d) :
    Compress_swapR a b d x = x - (b - a) := by
  unfold Compress_swapR
  rw [if_neg (fun h => by rcases h₀ with h₀ | h₀ <;> linarith [h.1, h.2]), if_pos ⟨h₁, h₂⟩]

theorem Compress_swapR_o {a b d x : ℝ} (h₁ : x ≤ a ∨ a + d ≤ x) (h₂ : x ≤ b ∨ b + d ≤ x) :
    Compress_swapR a b d x = x := by
  unfold Compress_swapR
  rw [if_neg (fun h => by rcases h₁ with h₁ | h₁ <;> linarith [h.1, h.2]),
    if_neg (fun h => by rcases h₂ with h₂ | h₂ <;> linarith [h.1, h.2])]

theorem Compress_swapR_mem {a b d x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (had : a + d ≤ 1)
    (hbd : b + d ≤ 1) (h0 : 0 ≤ x) (h1 : x < 1) :
    0 ≤ Compress_swapR a b d x ∧ Compress_swapR a b d x < 1 := by
  unfold Compress_swapR
  split_ifs with c₁ c₂
  · exact ⟨by linarith [c₁.1], by linarith [c₁.2]⟩
  · exact ⟨by linarith [c₂.1], by linarith [c₂.2]⟩
  · exact ⟨h0, h1⟩

/-- A disjunction of two linear facts, one of which `linarith` proves. -/
macro "compress_or" : tactic =>
  `(tactic| first | exact Or.inl (by linarith) | exact Or.inr (by linarith))

/-- The first moves on the line. -/
def Compress_sigR (l d p₀ A A' p₁ x : ℝ) : ℝ :=
  Compress_swapR (l - d) p₀ (2 * d) (Compress_swapR A' p₁ d (Compress_swapR A (p₁ + d) d x))

section Regions

variable {l d p₀ A A' p₁ x : ℝ} (hd : 0 < d) (o1 : l + d ≤ p₀) (o2 : p₀ + 2 * d ≤ A)
  (o3 : A + d ≤ A') (o4 : A' + d ≤ p₁)
include hd o1 o2 o3 o4

omit hd o1 o2 o3 o4 in
theorem Compress_sig0 (h₁ : x ≤ l - d ∨ l - d + 2 * d ≤ x) (h₂ : x ≤ p₀ ∨ p₀ + 2 * d ≤ x)
    (h₃ : x ≤ A ∨ A + d ≤ x) (h₄ : x ≤ p₁ + d ∨ p₁ + d + d ≤ x) (h₅ : x ≤ A' ∨ A' + d ≤ x)
    (h₆ : x ≤ p₁ ∨ p₁ + d ≤ x) : Compress_sigR l d p₀ A A' p₁ x = x := by
  unfold Compress_sigR
  rw [Compress_swapR_o h₃ h₄, Compress_swapR_o h₅ h₆, Compress_swapR_o h₁ h₂]

theorem Compress_sig1 (h₁ : l - d < x) (h₂ : x < l + d) :
    Compress_sigR l d p₀ A A' p₁ x = x + (p₀ - (l - d)) := by
  unfold Compress_sigR
  rw [Compress_swapR_o (a := A) (b := p₁ + d) (d := d) (x := x) (by compress_or) (by compress_or),
    Compress_swapR_o (a := A') (b := p₁) (d := d) (x := x) (by compress_or) (by compress_or),
    Compress_swapR_in1 (a := l - d) (b := p₀) (d := 2 * d) (x := x) h₁ (by linarith)]

theorem Compress_sig2 (h₁ : p₀ < x) (h₂ : x < p₀ + 2 * d) :
    Compress_sigR l d p₀ A A' p₁ x = x - (p₀ - (l - d)) := by
  unfold Compress_sigR
  rw [Compress_swapR_o (a := A) (b := p₁ + d) (d := d) (x := x) (by compress_or) (by compress_or),
    Compress_swapR_o (a := A') (b := p₁) (d := d) (x := x) (by compress_or) (by compress_or),
    Compress_swapR_in2 (a := l - d) (b := p₀) (d := 2 * d) (x := x) (by compress_or) h₁ h₂]

omit hd in
theorem Compress_sig3 (h₁ : A < x) (h₂ : x < A + d) :
    Compress_sigR l d p₀ A A' p₁ x = x + (p₁ + d - A) := by
  unfold Compress_sigR
  rw [Compress_swapR_in1 (a := A) (b := p₁ + d) (d := d) (x := x) h₁ h₂,
    Compress_swapR_o (a := A') (b := p₁) (d := d) (x := x + (p₁ + d - A)) (by compress_or)
      (by compress_or),
    Compress_swapR_o (a := l - d) (b := p₀) (d := 2 * d) (x := x + (p₁ + d - A)) (by compress_or)
      (by compress_or)]

omit hd in
theorem Compress_sig4 (h₁ : p₁ + d < x) (h₂ : x < p₁ + d + d) :
    Compress_sigR l d p₀ A A' p₁ x = x - (p₁ + d - A) := by
  unfold Compress_sigR
  rw [Compress_swapR_in2 (a := A) (b := p₁ + d) (d := d) (x := x) (by compress_or) h₁ h₂,
    Compress_swapR_o (a := A') (b := p₁) (d := d) (x := x - (p₁ + d - A)) (by compress_or)
      (by compress_or),
    Compress_swapR_o (a := l - d) (b := p₀) (d := 2 * d) (x := x - (p₁ + d - A)) (by compress_or)
      (by compress_or)]

omit hd in
theorem Compress_sig5 (h₁ : A' < x) (h₂ : x < A' + d) :
    Compress_sigR l d p₀ A A' p₁ x = x + (p₁ - A') := by
  unfold Compress_sigR
  rw [Compress_swapR_o (a := A) (b := p₁ + d) (d := d) (x := x) (by compress_or) (by compress_or),
    Compress_swapR_in1 (a := A') (b := p₁) (d := d) (x := x) h₁ h₂,
    Compress_swapR_o (a := l - d) (b := p₀) (d := 2 * d) (x := x + (p₁ - A')) (by compress_or)
      (by compress_or)]

omit hd in
theorem Compress_sig6 (h₁ : p₁ < x) (h₂ : x < p₁ + d) :
    Compress_sigR l d p₀ A A' p₁ x = x - (p₁ - A') := by
  unfold Compress_sigR
  rw [Compress_swapR_o (a := A) (b := p₁ + d) (d := d) (x := x) (by compress_or) (by compress_or),
    Compress_swapR_in2 (a := A') (b := p₁) (d := d) (x := x) (by compress_or) h₁ h₂,
    Compress_swapR_o (a := l - d) (b := p₀) (d := 2 * d) (x := x - (p₁ - A')) (by compress_or)
      (by compress_or)]

end Regions

/-- The identity of the first moves on the line: conjugated by σ, the exchange of the two slots
is the exchange of `compressTarget`, off the ends of the intervals. -/
theorem Compress_sigma_real {l d p₀ A A' p₁ x : ℝ} (hd : 0 < d) (o1 : l + d ≤ p₀)
    (o2 : p₀ + 2 * d ≤ A) (o3 : A + d ≤ A') (o4 : A' + d ≤ p₁)
    (h1 : x ≠ l - d) (h2 : x ≠ l) (h3 : x ≠ l + d) (h4 : x ≠ p₀) (_h5 : x ≠ p₀ + d)
    (h6 : x ≠ p₀ + 2 * d) (h7 : x ≠ A) (h8 : x ≠ A + d) (h9 : x ≠ A') (h10 : x ≠ A' + d)
    (h11 : x ≠ p₁) (h12 : x ≠ p₁ + d) (h13 : x ≠ p₁ + 2 * d) :
    Compress_sigR l d p₀ A A' p₁ (Compress_swapR p₀ p₁ (2 * d) (Compress_sigR l d p₀ A A' p₁ x)) =
      Compress_swapR A l d (Compress_swapR A' (l - d) d x) := by
  have S0 := fun {y : ℝ} => @Compress_sig0 l d p₀ A A' p₁ y
  have S1 := fun {y : ℝ} => @Compress_sig1 l d p₀ A A' p₁ y hd o1 o2 o3 o4
  have S2 := fun {y : ℝ} => @Compress_sig2 l d p₀ A A' p₁ y hd o1 o2 o3 o4
  have S3 := fun {y : ℝ} => @Compress_sig3 l d p₀ A A' p₁ y o1 o2 o3 o4
  have S4 := fun {y : ℝ} => @Compress_sig4 l d p₀ A A' p₁ y o1 o2 o3 o4
  have S5 := fun {y : ℝ} => @Compress_sig5 l d p₀ A A' p₁ y o1 o2 o3 o4
  have S6 := fun {y : ℝ} => @Compress_sig6 l d p₀ A A' p₁ y o1 o2 o3 o4
  -- the right side off its intervals
  have T0 : ∀ y : ℝ, (y ≤ A' ∨ A' + d ≤ y) → (y ≤ l - d ∨ l - d + d ≤ y) → (y ≤ A ∨ A + d ≤ y) →
      (y ≤ l ∨ l + d ≤ y) → Compress_swapR A l d (Compress_swapR A' (l - d) d y) = y :=
    fun y a b c e => by rw [Compress_swapR_o a b, Compress_swapR_o c e]
  -- the exchange of the slots off them
  have X0 : ∀ y : ℝ, (y ≤ p₀ ∨ p₀ + 2 * d ≤ y) → (y ≤ p₁ ∨ p₁ + 2 * d ≤ y) →
      Compress_swapR p₀ p₁ (2 * d) y = y := fun y a b => Compress_swapR_o a b
  rcases lt_or_gt_of_ne h1 with c1 | c1
  · have e : Compress_sigR l d p₀ A A' p₁ x = x := S0 (by compress_or) (by compress_or)
      (by compress_or) (by compress_or) (by compress_or) (by compress_or)
    rw [e, X0 x (by compress_or) (by compress_or), e,
      T0 x (by compress_or) (by compress_or) (by compress_or) (by compress_or)]
  rcases lt_or_gt_of_ne h2 with c2 | c2
  · rw [S1 c1 (by linarith),
      Compress_swapR_in1 (a := p₀) (b := p₁) (d := 2 * d) (x := x + (p₀ - (l - d)))
        (by linarith) (by linarith),
      @S6 (x + (p₀ - (l - d)) + (p₁ - p₀)) (by linarith) (by linarith),
      Compress_swapR_in2 (a := A') (b := l - d) (d := d) (x := x) (by compress_or) c1
        (by linarith),
      Compress_swapR_o (a := A) (b := l) (d := d) (x := x - (l - d - A')) (by compress_or)
        (by compress_or)]
    ring
  rcases lt_or_gt_of_ne h3 with c3 | c3
  · rw [S1 c1 c3,
      Compress_swapR_in1 (a := p₀) (b := p₁) (d := 2 * d) (x := x + (p₀ - (l - d)))
        (by linarith) (by linarith),
      @S4 (x + (p₀ - (l - d)) + (p₁ - p₀)) (by linarith) (by linarith),
      Compress_swapR_o (a := A') (b := l - d) (d := d) (x := x) (by compress_or)
        (by compress_or),
      Compress_swapR_in2 (a := A) (b := l) (d := d) (x := x) (by compress_or) c2 c3]
    ring
  rcases lt_or_gt_of_ne h4 with c4 | c4
  · have e : Compress_sigR l d p₀ A A' p₁ x = x := S0 (by compress_or) (by compress_or)
      (by compress_or) (by compress_or) (by compress_or) (by compress_or)
    rw [e, X0 x (by compress_or) (by compress_or), e,
      T0 x (by compress_or) (by compress_or) (by compress_or) (by compress_or)]
  rcases lt_or_gt_of_ne h6 with c6 | c6
  · rw [S2 c4 c6,
      X0 (x - (p₀ - (l - d))) (by compress_or) (by compress_or),
      @S1 (x - (p₀ - (l - d))) (by linarith) (by linarith),
      T0 x (by compress_or) (by compress_or) (by compress_or) (by compress_or)]
    ring
  rcases lt_or_gt_of_ne h7 with c7 | c7
  · have e : Compress_sigR l d p₀ A A' p₁ x = x := S0 (by compress_or) (by compress_or)
      (by compress_or) (by compress_or) (by compress_or) (by compress_or)
    rw [e, X0 x (by compress_or) (by compress_or), e,
      T0 x (by compress_or) (by compress_or) (by compress_or) (by compress_or)]
  rcases lt_or_gt_of_ne h8 with c8 | c8
  · rw [S3 c7 c8,
      Compress_swapR_in2 (a := p₀) (b := p₁) (d := 2 * d) (x := x + (p₁ + d - A))
        (by compress_or) (by linarith) (by linarith),
      @S2 (x + (p₁ + d - A) - (p₁ - p₀)) (by linarith) (by linarith),
      Compress_swapR_o (a := A') (b := l - d) (d := d) (x := x) (by compress_or)
        (by compress_or),
      Compress_swapR_in1 (a := A) (b := l) (d := d) (x := x) c7 c8]
    ring
  rcases lt_or_gt_of_ne h9 with c9 | c9
  · have e : Compress_sigR l d p₀ A A' p₁ x = x := S0 (by compress_or) (by compress_or)
      (by compress_or) (by compress_or) (by compress_or) (by compress_or)
    rw [e, X0 x (by compress_or) (by compress_or), e,
      T0 x (by compress_or) (by compress_or) (by compress_or) (by compress_or)]
  rcases lt_or_gt_of_ne h10 with c10 | c10
  · rw [S5 c9 c10,
      Compress_swapR_in2 (a := p₀) (b := p₁) (d := 2 * d) (x := x + (p₁ - A'))
        (by compress_or) (by linarith) (by linarith),
      @S2 (x + (p₁ - A') - (p₁ - p₀)) (by linarith) (by linarith),
      Compress_swapR_in1 (a := A') (b := l - d) (d := d) (x := x) c9 c10,
      Compress_swapR_o (a := A) (b := l) (d := d) (x := x + (l - d - A')) (by compress_or)
        (by compress_or)]
    ring
  rcases lt_or_gt_of_ne h11 with c11 | c11
  · have e : Compress_sigR l d p₀ A A' p₁ x = x := S0 (by compress_or) (by compress_or)
      (by compress_or) (by compress_or) (by compress_or) (by compress_or)
    rw [e, X0 x (by compress_or) (by compress_or), e,
      T0 x (by compress_or) (by compress_or) (by compress_or) (by compress_or)]
  rcases lt_or_gt_of_ne h12 with c12 | c12
  · rw [S6 c11 c12,
      X0 (x - (p₁ - A')) (by compress_or) (by compress_or),
      @S5 (x - (p₁ - A')) (by linarith) (by linarith),
      T0 x (by compress_or) (by compress_or) (by compress_or) (by compress_or)]
    ring
  rcases lt_or_gt_of_ne h13 with c13 | c13
  · rw [S4 c12 (by linarith),
      X0 (x - (p₁ + d - A)) (by compress_or) (by compress_or),
      @S3 (x - (p₁ + d - A)) (by linarith) (by linarith),
      T0 x (by compress_or) (by compress_or) (by compress_or) (by compress_or)]
    ring
  · have e : Compress_sigR l d p₀ A A' p₁ x = x := S0 (by compress_or) (by compress_or)
      (by compress_or) (by compress_or) (by compress_or) (by compress_or)
    rw [e, X0 x (by compress_or) (by compress_or), e,
      T0 x (by compress_or) (by compress_or) (by compress_or) (by compress_or)]

end TwoThirds
