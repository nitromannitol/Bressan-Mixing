import TwoThirds.Path

/-! ## Locality and reserve preservation at vertical exchange checkpoints -/

noncomputable section
open Set MeasureTheory
namespace TwoThirds
open Superexponential (TwoTorus column)

/-- The completed sequence fixes every point outside the indicated closed column. -/
def Compress_Local (a b : ℝ) (ms : List Move) : Prop :=
  ∀ z ∉ column a b, compose ms z = z

theorem Compress_Local.mono {a b c d : ℝ} {ms : List Move} (h : Compress_Local a b ms)
    (ha : c ≤ a) (hb : b ≤ d) : Compress_Local c d ms := by
  intro z hz
  apply h
  rintro ⟨x, ⟨hx, hy⟩, e⟩
  exact hz ⟨x, ⟨ha.trans hx, hy.trans hb⟩, e⟩

theorem Compress_Local.append {a b : ℝ} {ms ns : List Move} (h : Compress_Local a b ms)
    (h' : Compress_Local a b ns) : Compress_Local a b (ms ++ ns) := by
  intro z hz
  rw [compose_append, h z hz, h' z hz]

/-- Blocks finish before each shift. The two shifts in a vertical exchange therefore
see the prepared or finished reserve columns unchanged by ordinary moves. -/
inductive Compress_Blocks (lo hi : ℝ) (avoid : Set ℝ) : List VStep → Prop
  | moves {ms : List Move} (locality : Compress_Local lo hi ms)
      (safe : ∀ᵐ z, rep z.1 ∈ avoid → compose ms z = z) :
      Compress_Blocks lo hi avoid (ms.map VStep.move)
  | vexch {ms : List Move} (i : Fin 2) (θ : ℝ) (locality : Compress_Local lo hi ms)
      (safe : ∀ᵐ z, rep z.1 ∈ avoid → compose ms z = z) :
      Compress_Blocks lo hi avoid [.vexch i θ ms]
  | append {vs ws : List VStep} (h : Compress_Blocks lo hi avoid vs)
      (h' : Compress_Blocks lo hi avoid ws) : Compress_Blocks lo hi avoid (vs ++ ws)

def Compress_reserves (a c g : ℝ) : Set ℝ := Ioo (a - g) a ∪ Ioo (a + c - g) (a + c)

def Compress_Checkpoints (k t : ℕ) (l d₀ d d' : ℝ) :=
  Compress_Blocks (l - Par.rho k t / 4) (l + Par.rho k t / 2 + Par.rho k t / 4)
    (Ioo (l + 4 * (d₀ + d + Par.g k t)) (l + 4 * (d₀ + d + Par.g k t) + Par.g k t) ∪
      Ioo (l + Par.rho k t / 2 + 4 * (d + d' + Par.g k t))
        (l + Par.rho k t / 2 + 4 * (d + d' + Par.g k t) + Par.g k t))

def Compress_strong : Prop :=
  ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ k J t : ℕ, k₀ ≤ k → t < J →
    ∀ l d₀ d d' : ℝ, IsHalfWidth k t d₀ → IsHalfWidth k t d → IsHalfWidth k t d' → 0 < d →
      0 ≤ l - Par.rho k t / 4 → l + Par.rho k t / 2 + Par.rho k t / 4 ≤ 1 →
      ∃ vs : List VStep, (∀ s ∈ vs, s.Valid) ∧
        (∀ s ∈ vs, s.OffsetOk (Par.H k t) (Par.V k) (Par.e k t)) ∧
        (vs.map VStep.cost).sum ≤
          C * (4 * (d₀ + d + Par.g k t) + 4 * (d + d' + Par.g k t)) * (Par.Lambda k : ℝ) ∧
        vs.countP (VStep.across 0) ≤ 2 * Par.Lambda k ∧
        vs.countP (VStep.across 1) ≤ 2 * Par.Lambda k ∧
        Compress_Checkpoints k t l d₀ d d' vs ∧
        ∀ᵐ z,
          ∃ i : ℤ, compose (vs.flatMap (VStep.moves (Par.H k t)
              ![l + 4 * (d₀ + d + Par.g k t) + Par.g k t,
                l + Par.rho k t / 2 + 4 * (d + d' + Par.g k t) + Par.g k t])) z =
            up (i * Par.H k t) (compressTarget (Par.H k t) l (Par.rho k t / 2) d d' z)

end TwoThirds
