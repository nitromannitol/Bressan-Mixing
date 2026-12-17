import TwoThirds.Sec4_Arith

/-!
# Section 4, file 3: aligned inputs, the strong form of Lemma 3.1, the inverse slide

* `Sec4_Aligned k t S`: every segment of `S` starts at a multiple of `ρ_t`. Every input that occurs in
  `refine_0(𝒮₀)` is aligned (card 09, issue A); `𝒮₀` is (`Sec4_S0_aligned`), and alignment passes to
  higher indices (`Sec4_Aligned.mono`).
* `Sec4_IsRefineAl k J t R`: `IsRefine` restricted to aligned inputs.
* `Sec4_lemma_3_1_strong`: `lemma_3_1_statement` with `Sec4_IsRefineAl` in place of `IsRefine`, and with
  every call `S` aligned, a single segment, and of active width at least `e_t` (issues A and B). The
  frozen statement follows (`Sec4_lemma_3_1_of_strong`).
* `Sec4_lemma_2_4_ccw`: the statement of `lemma_2_4_ccw` (SlideCcw.lean, the director's tree), with
  `Sec4_slideImageS` for `slideImageS`; it is taken as a hypothesis `h24ccw`.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-! ### Aligned inputs -/

/-- Every segment of `S` starts at a multiple of `ρ_t`. -/
def Sec4_Aligned (k t : ℕ) (S : Input) : Prop :=
  ∀ D ∈ S, ∃ i : ℤ, D.left = i * Par.rho k t

/-- `IsRefine` restricted to aligned inputs. -/
def Sec4_IsRefineAl (k J t : ℕ) (R : Input → Set TwoTorus → List Move) : Prop :=
  ∀ S X, IsInput k t S → Sec4_Aligned k t S → Agrees k J t S X →
    (∀ μ ∈ R S X, μ.Valid) ∧ PropA k J t S X (R S X) ∧ PropB k t S (R S X)

theorem Sec4_IsRefine_al {k J t : ℕ} {R : Input → Set TwoTorus → List Move}
    (hR : IsRefine k J t R) : Sec4_IsRefineAl k J t R :=
  fun S X hS _ hX => hR S X hS hX

/-- `ρ_t` is a multiple of `ρ_{t+n}`. -/
theorem Sec4_rho_mul (k t n : ℕ) : Sec4_Mul (Par.rho k (t + n)) (Par.rho k t) := by
  rw [Sec4_rho_pow, Sec4_rho_pow]
  exact Sec4_Mul_pow2 (by omega)

theorem Sec4_Aligned.mono {k t : ℕ} {S : Input} (hS : Sec4_Aligned k t S) (n : ℕ) :
    Sec4_Aligned k (t + n) S := by
  intro D hD
  obtain ⟨i, hi⟩ := hS D hD
  obtain ⟨j, hj⟩ := Sec4_rho_mul k t n
  exact ⟨i * j, by rw [hi, hj]; push_cast; ring⟩

/-- `𝒮₀` is aligned. -/
theorem Sec4_S0_aligned (k : ℕ) : Sec4_Aligned k 0 (S0 k) := by
  intro D hD
  simp only [S0, List.mem_singleton] at hD
  subst hD
  exact ⟨0, by simp⟩

/-- The right edge of `𝒮₀` is `1`. -/
theorem Sec4_S0_right (k : ℕ) :
    Segment.right k 0 (⟨0, 2 ^ (2 * k), fun _ => 0⟩ : Segment) = 1 := by
  simp only [Segment.right, Sec4_rho_pow, zero_add, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- `𝒮₀` is an input of index `0`. -/
theorem Sec4_S0_input (k : ℕ) : IsInput k 0 (S0 k) := by
  refine ⟨by simp [S0], ?_, by simp [S0]⟩
  intro D hD
  simp only [S0, List.mem_singleton] at hD
  subst hD
  refine ⟨Nat.one_le_two_pow, le_refl _, (Sec4_S0_right k).le, fun j _ => ⟨⟨0, by simp⟩, le_refl _,
    ?_⟩⟩
  show (0 : ℝ) ≤ Par.rho k 0 / 16
  exact div_nonneg (Sec4_rho_pos k 0).le (by norm_num)

/-! ### The strong form of Lemma 3.1 (issues A and B of card 09) -/

/-- `lemma_3_1_statement` with two changes: the family `R` needs the properties (a) and (b) only on
aligned inputs (`Sec4_IsRefineAl`), and every call `S` is, besides an input, aligned, a single segment,
and of active width at least `e_t`. Every other clause is verbatim. -/
def Sec4_lemma_3_1_strong : Prop :=
  ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ k J t : ℕ, k₀ ≤ k → t < J → ∀ c : ℝ,
    (∃ i : ℤ, c = i * (Par.w k t / 2)) →
    0 ≤ c - Par.rho k t / 4 → c + Par.rho k t + Par.rho k t / 4 ≤ 1 →
    ∀ X : Set TwoTorus,
      (AgreeOn X (stripes (Par.H k t)) (column (c - Par.rho k t / 4) (c + Par.rho k t / 4)) ∧
        AgreeOn X (stripes (Par.H k t))ᶜ
          (column (c + Par.rho k t - Par.rho k t / 4) (c + Par.rho k t + Par.rho k t / 4)) ∨
       AgreeOn X (stripes (Par.H k t))ᶜ (column (c - Par.rho k t / 4) (c + Par.rho k t / 4)) ∧
        AgreeOn X (stripes (Par.H k t))
          (column (c + Par.rho k t - Par.rho k t / 4) (c + Par.rho k t + Par.rho k t / 4))) →
    ∃ ss : List Step,
      (∀ μ, Step.move μ ∈ ss → μ.Valid) ∧
      (∀ S, Step.call S ∈ ss → IsInput k (t + Par.Q k) S ∧ Sec4_Aligned k (t + Par.Q k) S ∧
        S.length = 1 ∧ Par.e k t ≤ activeWidth k (t + Par.Q k) S) ∧
      (ss.map Step.cost).sum ≤ C * Par.w k t * (Par.Lambda k : ℝ) ^ 3 ∧
      (ss.map (Step.width k (t + Par.Q k))).sum = 6 * Par.w k t ∧
      ∀ R, Sec4_IsRefineAl k J (t + Par.Q k) R →
        AgreeOn (compose (run R ss X) '' X) (Par.F k J)
          (column (c - 3 * Par.w k t / 2) (c + 3 * Par.w k t / 2) ∪
            column (c + Par.rho k t - 3 * Par.w k t / 2) (c + Par.rho k t + 3 * Par.w k t / 2)) ∧
        AgreeOn (compose (run R ss X) '' X) (edgeTarget c (c + Par.rho k t) (Par.w k t) (Par.H k t) X)
          (column (c - 3 * Par.w k t / 2) (c + 3 * Par.w k t / 2) ∪
            column (c + Par.rho k t - 3 * Par.w k t / 2) (c + Par.rho k t + 3 * Par.w k t / 2))ᶜ ∧
        (∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < c - Par.rho k t / 4 →
          compose (run R ss X) z = z) ∧
        (∀ z : TwoTorus, c + Par.rho k t + Par.rho k t / 4 < rep z.1 →
          compose (run R ss X) z = down (3 * Par.H k t) z)

/-- The strong form implies the frozen statement. -/
theorem Sec4_lemma_3_1_of_strong (h : Sec4_lemma_3_1_strong) : lemma_3_1_statement := by
  obtain ⟨C, hC, k₀, h⟩ := h
  refine ⟨C, hC, k₀, fun k J t hk ht c hc h1 h2 X hX => ?_⟩
  obtain ⟨ss, a1, a2, a3, a4, a5⟩ := h k J t hk ht c hc h1 h2 X hX
  exact ⟨ss, a1, fun S hS => (a2 S hS).1, a3, a4, fun R hR => a5 R (Sec4_IsRefine_al hR)⟩

/-! ### The inverse slide (issue C of card 09) -/

/-- The set of the slide by `s`: `X` outside `R`, the extension read at `u + s` on the lower half of `R`
and at `u - s` on its upper half. For `s = a` it is `slideImage`; for `s = -a` it is the image of the
inverse slide. -/
def Sec4_slideImageS (α β W h a s : ℝ) (X : Set TwoTorus) : Set TwoTorus :=
  {z | (z ∉ rect α β W h ∧ z ∈ X) ∨
    (z ∈ rect α β W h ∧ rep (z.2 - (β : UnitAddCircle)) < h / 2 ∧
      slideExt α β W h a X (rep (z.1 - (α : UnitAddCircle)) + s) (rep (z.2 - (β : UnitAddCircle)))) ∨
    (z ∈ rect α β W h ∧ h / 2 < rep (z.2 - (β : UnitAddCircle)) ∧
      slideExt α β W h a X (rep (z.1 - (α : UnitAddCircle)) - s) (rep (z.2 - (β : UnitAddCircle))))}

theorem Sec4_slideImageS_a (α β W h a : ℝ) (X : Set TwoTorus) :
    Sec4_slideImageS α β W h a a X = slideImage α β W h a X := rfl

/-- The statement of `lemma_2_4_ccw` (SlideCcw.lean, the director's tree), taken as a hypothesis. -/
def Sec4_lemma_2_4_ccw : Prop :=
  ∀ (α β W h a : ℝ) (X : Set TwoTorus), 0 < a → a ≤ h → 3 * a < W → W ≤ 1 → h ≤ 1 →
    (volume (rect α β (3 * a / 2) h \ X) = 0 ∨ volume (rect α β (3 * a / 2) h ∩ X) = 0) →
    (volume (rect (α + W - 3 * a / 2) β (3 * a / 2) h \ X) = 0 ∨
      volume (rect (α + W - 3 * a / 2) β (3 * a / 2) h ∩ X) = 0) →
    AgreeOn (compose [Move.slide α β W h a false] '' X) (Sec4_slideImageS α β W h a (-a) X) univ

end TwoThirds
