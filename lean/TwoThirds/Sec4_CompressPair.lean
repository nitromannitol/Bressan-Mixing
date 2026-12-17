import TwoThirds.ReserveRun
import TwoThirds.Sec4_GatherGeometry

/-!
# One compression on consecutive recut cells

Both reserves have enough unspent material for the actual child calls. The
program transports points outside the reserves as the two opposite-side
exchanges in Lemma 3.2, up to whole periods.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus)

def Sec4_pairEdge (k t : ℕ) (l d₀ d d' : ℝ) : Fin 2 → ℝ :=
  ![l + 4 * (d₀ + d + Par.g k t) + Par.g k t,
    l + Par.rho k t / 2 + 4 * (d + d' + Par.g k t) + Par.g k t]

def Sec4_pairDistance (k t : ℕ) (d₀ d d' : ℝ) : ℝ :=
  4 * (d₀ + d + Par.g k t) + 4 * (d + d' + Par.g k t)

private theorem Sec4_pairLayout {k t : ℕ} (hk : 5 ≤ k) {l d₀ d d' : ℝ}
    (h₀ : IsHalfWidth k t d₀) (hd : IsHalfWidth k t d) (h' : IsHalfWidth k t d')
    (hl : 0 ≤ l - Par.rho k t / 4) (hr : l + Par.rho k t / 2 + Par.rho k t / 4 ≤ 1) :
    ReserveLayout (Par.g k t) (l - Par.rho k t / 4) (l + Par.rho k t / 2 + Par.rho k t / 4)
      (Sec4_pairEdge k t l d₀ d d') := by
  have hρ := Sec4_rho_pos k t
  have hg := Sec4_g_pos k t
  have hg' := Sec4_g_upper hk t
  refine ⟨hl, hr, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change l - Par.rho k t / 4 ≤ l + 4 * (d₀ + d + Par.g k t) + Par.g k t - Par.g k t
      linarith [h₀.2.1, hd.2.1]
    · change l - Par.rho k t / 4 ≤
        l + Par.rho k t / 2 + 4 * (d + d' + Par.g k t) + Par.g k t - Par.g k t
      linarith [hd.2.1, h'.2.1]
  · intro i
    fin_cases i
    · change l + 4 * (d₀ + d + Par.g k t) + Par.g k t ≤ l + Par.rho k t / 2 + Par.rho k t / 4
      linarith [h₀.2.2, hd.2.2]
    · change l + Par.rho k t / 2 + 4 * (d + d' + Par.g k t) + Par.g k t ≤
        l + Par.rho k t / 2 + Par.rho k t / 4
      linarith [hd.2.2, h'.2.2]
  · simp only [Sec4_pairEdge, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [h₀.2.2, h'.2.1]

private theorem Sec4_pairBlocks {k t : ℕ} {l d₀ d d' : ℝ} {vs : List VStep}
    (h : Compress_Checkpoints k t l d₀ d d' vs) :
    Compress_Blocks (l - Par.rho k t / 4) (l + Par.rho k t / 2 + Par.rho k t / 4)
      (ReserveOpen (Sec4_pairEdge k t l d₀ d d') (Par.g k t)) vs := by
  have he (x : ℝ) : x + Par.g k t - Par.g k t = x := add_sub_cancel_right _ _
  simpa only [ReserveOpen, Sec4_pairEdge, Matrix.cons_val_zero, Matrix.cons_val_one, he,
    Compress_Checkpoints] using h

theorem Sec4_pair_program (hCompress : Compress_strong) (hReserve : ReserveSubstitution) :
    ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ {k J t : ℕ} {l d₀ d d' : ℝ},
      k₀ ≤ k → t < J → IsHalfWidth k t d₀ → IsHalfWidth k t d → IsHalfWidth k t d' → 0 < d →
      0 ≤ l - Par.rho k t / 4 → l + Par.rho k t / 2 + Par.rho k t / 4 ≤ 1 →
      let edge := Sec4_pairEdge k t l d₀ d d'
      ∀ p, ReserveCursor k t edge p →
        (∀ i, p i ≤ edge i - Par.g k t + 4 * Par.Lambda k * Par.w k t) →
        ∃ (n : Fin 2 → ℕ) (ss : List RStep),
          (∀ i, n i ≤ 2 * Par.Lambda k) ∧
          (∀ μ, RStep.move μ ∈ ss → μ.Valid) ∧
          (∀ u T, RStep.call u T ∈ ss → u = t + Par.Q k ∧ IsInput k u T ∧
            Sec4_Aligned k u T ∧ T.length = 1 ∧ Par.e k t ≤ activeWidth k u T) ∧
          (ss.map Sec4_stepCost).sum ≤ C * (Par.Lambda k : ℝ) * Sec4_pairDistance k t d₀ d d' ∧
          let q := fun i => p i + n i * (2 * Par.w k t)
          let B := (n 0 + n 1 : ℕ) * (2 * Par.w k t)
          (ss.map (RStep.width k)).sum = B ∧ ReserveCursor k t edge q ∧
          ∀ R X, Sec4_IsRefineAl k J (t + Par.Q k) (R (t + Par.Q k)) →
            ReserveReady k J t edge p X →
            Sec4_callsAgree k J R ss X ∧ (∀ μ ∈ runR R ss X, μ.Valid) ∧
            ReserveReady k J t edge q (compose (runR R ss X) '' X) ∧
            Sec4_Exterior (l - Par.rho k t / 4) (l + Par.rho k t / 2 + Par.rho k t / 4)
              (Par.V k * B / 2) (runR R ss X) ∧
            ∀ᵐ z, z ∉ ReserveZone edge (Par.g k t) →
              (∃ j : ℤ, compose (runR R ss X) z =
                up (j * Par.H k t) (compressTarget (Par.H k t) l (Par.rho k t / 2) d d' z)) ∧
              compose (runR R ss X) z ∉ ReserveZone edge (Par.g k t) := by
  obtain ⟨C₀, hC₀, k₀, hcomp⟩ := hCompress
  obtain ⟨C₁, hC₁, hres⟩ := hReserve
  refine ⟨C₀ + C₁, by positivity, max 5 k₀, ?_⟩
  intro k J t l d₀ d d' hk ht h₀ hd h' hp hl hr edge p hpc hcap
  have hk' : 5 ≤ k := by omega
  obtain ⟨vs, hv, ho, hc, hcount₀, hcount₁, hcheck, hmodel⟩ :=
    hcomp k J t (by omega) ht l d₀ d d' h₀ hd h' hp hl hr
  let n := fun i => vs.countP (VStep.across i)
  have hn (i : Fin 2) : n i ≤ 2 * Par.Lambda k := by fin_cases i <;> assumption
  have hw := (Sec4_w_pos k t).le
  have hΛ := Cost_one_le_Lambda k
  have hΛw := mul_le_mul_of_nonneg_right hΛ hw
  have hg := Sec4_g_lower k t
  have hused (i : Fin 2) : ReserveUsed k t vs i ≤ 4 * Par.Lambda k * Par.w k t := by
    have hi : (n i : ℝ) ≤ 2 * Par.Lambda k := by exact_mod_cast hn i
    exact (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 2 * Par.w k t)).trans_eq (by ring)
  have huse₀ (i : Fin 2) : 0 ≤ ReserveUsed k t vs i := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hroom (i : Fin 2) : p i + ReserveUsed k t vs i ≤ edge i := by
    nlinarith only [hcap i, hused i, hg, hΛw, hw]
  have hx : ReserveLayout (Par.g k t) (l - Par.rho k t / 4)
      (l + Par.rho k t / 2 + Par.rho k t / 4) edge := Sec4_pairLayout hk' h₀ hd h' hl hr
  have hcheck' := Sec4_pairBlocks hcheck
  obtain ⟨ss, hsV, hsC, hsOwn, hsW, hs⟩ := hres (by omega) ht hx hcheck' hv ho p hpc hroom
  let q := fun i => p i + n i * (2 * Par.w k t)
  have hq (i : Fin 2) : q i = p i + ReserveUsed k t vs i := rfl
  have hB : ((n 0 + n 1 : ℕ) : ℝ) * (2 * Par.w k t) = ReserveTotal k t vs := by
    push_cast
    exact add_mul _ _ _
  refine ⟨n, ss, hn, hsV, hsC, ?_, ?_, ?_, ?_⟩
  · have htotal : ReserveTotal k t vs ≤ Sec4_pairDistance k t d₀ d d' := by
      unfold ReserveTotal Sec4_pairDistance
      nlinarith only [hused 0, hused 1, h₀.2.1, hd.2.1, h'.2.1, hΛw, hg, hw]
    have he := mul_le_mul_of_nonneg_left htotal (mul_nonneg hC₁.le (Nat.cast_nonneg (Par.Lambda k)))
    change (vs.map VStep.cost).sum ≤ C₀ * Sec4_pairDistance k t d₀ d d' * (Par.Lambda k : ℝ) at hc
    nlinarith only [hc, he, hsOwn]
  · rw [hB]
    exact hsW
  · intro i
    change edge i - Par.g k t ≤ q i ∧ q i ≤ edge i ∧
      Sec4_Mul (Par.rho k (t + Par.Q k)) (q i)
    rw [hq]
    refine ⟨le_add_of_le_of_nonneg (hpc i).1 (huse₀ i), hroom i, (hpc i).2.2.add ?_⟩
    have he : Sec4_Mul (Par.rho k (t + Par.Q k)) (Par.e k t) :=
      (show Sec4_Mul (Par.rho k (t + Par.Q k)) (2 * Par.rho k (t + Par.Q k)) from ⟨2, by simp⟩).trans
        (Sec4_rhoQ_e k t)
    exact he.trans (Sec4_compression_use_grid k t (n i)).1
  · intro R X hR hX
    obtain ⟨hcalls, hvalid, hready, hext, heffect⟩ := hs R X hR hX
    rw [hB]
    refine ⟨hcalls, hvalid, hready, hext, ?_⟩
    unfold ReserveEffect at heffect
    filter_upwards [heffect, hmodel] with z he ⟨j, hj⟩ hz
    obtain ⟨he, hz'⟩ := he hz
    exact ⟨⟨j, he.trans hj⟩, hz'⟩

end TwoThirds
