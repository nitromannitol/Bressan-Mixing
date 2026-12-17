import TwoThirds.EdgeTraceColors
import TwoThirds.EdgePeriods

/-! # Color-pair conservation hypotheses for the halving trace -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus)

/-- Two columns of squares at the same selected heights define a globally
area-preserving exchange. Their colors can be transported at any period of
the height selection. -/
theorem Edge_square_colorSafe {k t : ℕ} {x X u s : ℝ} {ys : List ℝ}
    (hu : 0 < u) (hX : u ≤ X) (hx : 0 ≤ x) (hx₁ : x + X + u ≤ 1)
    (hg : ∀ y ∈ ys, 0 ≤ y ∧ y + u ≤ 1)
    (hp₁ : ∀ z, up s z ∈ (⋃ y ∈ ys, rect x y u u) ↔ z ∈ (⋃ y ∈ ys, rect x y u u))
    (hp₂ : ∀ z, up s z ∈ (⋃ y ∈ ys, rect (x + X) y u u) ↔
      z ∈ (⋃ y ∈ ys, rect (x + X) y u u)) :
    (Edge_square_action x X u ys).ColorSafe k t s univ := by
  refine ⟨(isOpen_iUnion fun y => isOpen_iUnion fun _ => isOpen_rect x y u u).measurableSet,
    (isOpen_iUnion fun y => isOpen_iUnion fun _ => isOpen_rect (x + X) y u u).measurableSet,
    ?_, ?_, ?_, hp₁, hp₂, fun _ => Iff.rfl⟩
  · refine Set.disjoint_left.2 fun z hz hw => ?_
    obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨y', hy', hw⟩ := mem_iUnion₂.1 hw
    exact Edge_rect_sep hx (by linarith) (by linarith) hx₁ (hg y hy).1 (hg y hy).2
      (hg y' hy').1 (hg y' hy').2 (Or.inl (by linarith)) hz hw
  · intro z hz
    obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨y, hy, Edge_tr_right hz⟩
  · intro z hz
    obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨y, hy, Edge_tr_left hz⟩

/-- The selected lower and upper rows of a halving repeat under any multiple
of the current spacing `M u`. -/
theorem Edge_halving_trace_colorSafe {k t n N M m r : ℕ} {a b x u s : ℝ}
    (hu : 0 < u) (hua : u ≤ a) (hax : a ≤ x) (hxb : x + Par.e k t * n ≤ b)
    (hb : b + u / 2 ≤ 1) (hN : (N : ℝ) * (u / 2) = 1) (hMN : 2 * M ∣ N)
    (hs : s = (r : ℝ) * ((M : ℝ) * u)) :
    ∀ op ∈ Edge_halving_trace a b x u n
      (Edge_grid N (fun q => decide (q % (2 * M) < m)) (u / 2))
      (Edge_grid N (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m)) (u / 2)),
      op.ColorSafe k t s univ := by
  have hsp : s = ((2 * M * r : ℕ) : ℝ) * (u / 2) := by rw [hs]; push_cast; ring
  have hphase (q : ℕ) : ((q + 2 * M * r) % N) % (2 * M) = q % (2 * M) := by
    rw [Nat.mod_mod_of_dvd _ hMN, Nat.add_mul_mod_self_left]
  have hg₁ := (Edge_grid_ok (fun q => decide (q % (2 * M) < m)) (half_pos hu) hN.le).1
  have hg₂ :=
    (Edge_grid_ok (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m)) (half_pos hu) hN.le).1
  have hperiod₁ (x : ℝ) := Edge_grid_band_periodic (x := x) (w := u / 2)
    (M := 2 * M * r) hN (fun q => decide (q % (2 * M) < m)) (fun q _ => by rw [hphase])
  have hperiod₂ (x : ℝ) := Edge_grid_band_periodic (x := x) (w := u / 2)
    (M := 2 * M * r) hN (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m))
    (fun q _ => by rw [hphase])
  have he : 0 ≤ Par.e k t * n := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]
    positivity
  intro op hop
  simp only [Edge_halving_trace, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl
  · exact Edge_square_colorSafe (half_pos hu) (by linarith) (by linarith) (by linarith) hg₁
      (by rw [hsp]; exact hperiod₁ _) (by rw [hsp]; exact hperiod₁ _)
  · exact ⟨by linarith, by linarith⟩
  · exact Edge_square_colorSafe (half_pos hu) (by linarith) (by linarith) (by linarith) hg₂
      (by rw [hsp]; exact hperiod₂ _) (by rw [hsp]; exact hperiod₂ _)

end TwoThirds
