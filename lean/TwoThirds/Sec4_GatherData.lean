import TwoThirds.Sec4_GroupPattern

/-!
# Geometry and consumption of the reassembly reserves

Every recut cell has two reserves at the distances of (3.7). They lie in its ordinary
material on opposite sides of its center. The right reserve supplies the exchanges
from at most two neighboring compression programs.
-/

noncomputable section

namespace TwoThirds

/-- Distance to the nearer edge of either reserve. -/
def Sec4_reserveDistance (k t : ℕ) (D : Segment) (j : ℕ) : ℝ :=
  4 * (dHalf (Par.w k t) D.n D.b j + dHalf (Par.w k t) D.n D.b (j + 1) + Par.g k t)

/-- The left edge of the left reserve. -/
def Sec4_reserveLeft (k t : ℕ) (D : Segment) (j : ℕ) : ℝ :=
  Sec4_recutCenter k t D j - Sec4_reserveDistance k t D j - Par.g k t

/-- The left edge of the right reserve. -/
def Sec4_reserveRight (k t : ℕ) (D : Segment) (j : ℕ) : ℝ :=
  Sec4_recutCenter k t D j + Sec4_reserveDistance k t D j

theorem Sec4_reserve_distance_bounds {k t : ℕ} (hk : 5 ≤ k) {D : Segment}
    (hD : ∀ j < D.n,
      Sec4_Mul (Par.w k t) (D.b j) ∧ 0 ≤ D.b j ∧ D.b j ≤ Par.rho k t / 1024)
    {j : ℕ} (hj : j < 2 * D.n) :
    dHalf (Par.w k t) D.n D.b j < Sec4_reserveDistance k t D j ∧
    dHalf (Par.w k t) D.n D.b (j + 1) < Sec4_reserveDistance k t D j ∧
    Sec4_reserveDistance k t D j + Par.g k t < Par.rho k t / 2 / 32 := by
  have h₁ := Sec4_dHalf_bounds hD hj.le
  have h₂ := Sec4_dHalf_bounds hD (by omega : j + 1 ≤ 2 * D.n)
  simp only [Sec4_reserveDistance]
  exact ⟨by linarith [h₁.2.1, h₂.2.1, Sec4_g_pos k t],
    by linarith [h₁.2.1, h₂.2.1, Sec4_g_pos k t],
    by linarith [h₁.2.2, h₂.2.2, Sec4_g_upper hk t, Sec4_rho_pos k t]⟩

theorem Sec4_reserve_centers_aligned {k t : ℕ} {D : Segment}
    (hx : Sec4_Mul (Par.rho k t) D.left)
    (hD : ∀ i < D.n,
      Sec4_Mul (Par.w k t) (D.b i) ∧ 0 ≤ D.b i ∧ D.b i ≤ Par.rho k t / 1024)
    {j : ℕ} (hj : j < 2 * D.n) :
    Sec4_Mul (Par.w k t / 2) (Sec4_reserveLeft k t D j) ∧
      Sec4_Mul (Par.w k t / 2) (Sec4_reserveRight k t D j) := by
  have hq : Sec4_Mul (Par.w k t / 2) (Par.rho k t / 4) := by
    rw [show Par.rho k t / 4 = Par.rho k t / 2 / 2 by ring,
      Sec4_w_pow, Sec4_rho_pow, Sec4_half_pow, Sec4_half_pow, Sec4_half_pow]
    exact Sec4_Mul_pow2 (by omega)
  have hρ : Sec4_Mul (Par.w k t / 2) (Par.rho k t) := by
    convert hq.zmul 4 using 1; push_cast; ring
  have hr : Sec4_Mul (Par.w k t / 2) (Sec4_recutCenter k t D j) := by
    rw [Sec4_recutCenter]
    apply (hρ.trans hx).add
    convert hq.zmul (2 * (j : ℤ) + 1) using 1; push_cast; ring
  have hd₁ := Sec4_dHalf_bounds hD hj.le
  have hd₂ := Sec4_dHalf_bounds hD (by omega : j + 1 ≤ 2 * D.n)
  have hg := Sec4_g_mul_half_w k t
  have hd : Sec4_Mul (Par.w k t / 2) (Sec4_reserveDistance k t D j) := by
    apply Sec4_Mul.zmul (z := 4) (Sec4_Mul.add (Sec4_Mul.add hd₁.1 hd₂.1) hg)
  exact ⟨(hr.sub hd).sub hg, hr.add hd⟩

/-- Offsets of the steps that use the indicated right reserve. -/
def Sec4_vOffsets (i : Fin 2) : List VStep → List ℝ :=
  List.filterMap fun
    | .vexch j θ _ => if i = j then some θ else none
    | .move _ => none

theorem Sec4_vOffsets_length (i : Fin 2) (vs : List VStep) :
    (Sec4_vOffsets i vs).length = vs.countP (VStep.across i) := by
  induction vs with
  | nil => rfl
  | cons s vs ih =>
    cases s with
    | move μ => simpa [Sec4_vOffsets, VStep.across] using ih
    | vexch j θ ms =>
      by_cases he : i = j
      · subst j; simp [Sec4_vOffsets, VStep.across, ← ih]
      · have hn : j ≠ i := Ne.symm he
        simpa [Sec4_vOffsets, VStep.across, he, hn] using ih

theorem Sec4_vOffsets_valid (k t : ℕ) (i : Fin 2) {vs : List VStep}
    (h : ∀ s ∈ vs, s.OffsetOk (Par.H k t) (Par.V k) (Par.e k t)) :
    ∀ θ ∈ Sec4_vOffsets i vs, 0 < θ ∧ θ < Par.H k t ∧
      Sec4_Mul (Par.e k t) (2 * θ / Par.V k) ∧
      Sec4_Mul (Par.e k t) (2 * (Par.H k t - θ) / Par.V k) := by
  intro θ hθ
  obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp hθ
  cases s with
  | move μ => simp at he
  | vexch j φ ms =>
    by_cases hi : i = j
    · simp [hi] at he
      subst θ
      exact h _ hs
    · simp [hi] at he

/-- A right reserve shared by two neighboring compressions has enough material for
all their calls and for the final remainder. -/
theorem Sec4_adjacent_reserve (k t : ℕ) (vs ws : List VStep)
    (hc₁ : vs.countP (VStep.across 1) ≤ 2 * Par.Lambda k)
    (hc₂ : ws.countP (VStep.across 0) ≤ 2 * Par.Lambda k)
    (hv₁ : ∀ s ∈ vs, s.OffsetOk (Par.H k t) (Par.V k) (Par.e k t))
    (hv₂ : ∀ s ∈ ws, s.OffsetOk (Par.H k t) (Par.V k) (Par.e k t)) :
    let offsets := Sec4_vOffsets 1 vs ++ Sec4_vOffsets 0 ws
    (Sec4_reserveWidths k t offsets).sum = Par.g k t ∧
      ∀ B ∈ Sec4_reserveWidths k t offsets, Par.e k t ≤ B ∧ Sec4_Mul (Par.e k t) B := by
  intro offsets
  refine ⟨Sec4_reserveWidths_sum k t offsets, Sec4_reserveWidths_valid k t offsets ?_ ?_⟩
  · dsimp [offsets]
    rw [List.length_append, Sec4_vOffsets_length, Sec4_vOffsets_length]
    omega
  · intro θ hθ
    rcases List.mem_append.mp hθ with h | h
    · exact Sec4_vOffsets_valid k t 1 hv₁ θ h
    · exact Sec4_vOffsets_valid k t 0 hv₂ θ h

end TwoThirds
