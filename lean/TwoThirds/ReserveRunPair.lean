import TwoThirds.ReserveRunProgram

/-! ## The two calls at one vertical exchange -/

noncomputable section
open Set MeasureTheory
namespace TwoThirds
open Superexponential (TwoTorus column stripes)

def ReserveSingle (C : ℝ) : Prop :=
  ∀ {k J t : ℕ} {lo hi : ℝ} {edge p : Fin 2 → ℝ} {θ : ℝ},
    2 ≤ k → t < J → ReserveLayout (Par.g k t) lo hi edge → ReserveCursor k t edge p →
    ∀ i, 0 < θ → Sec4_Mul (Par.e k t) (2 * θ / Par.V k) → p i + 2 * θ / Par.V k ≤ edge i →
    ReserveProgram k J t lo hi edge p (ReserveAdvance p i (2 * θ / Par.V k)) (2 * θ / Par.V k)
      (C * (Par.Lambda k : ℝ) * (2 * θ / Par.V k)) [.shift (edge i) 1 θ]

theorem reserve_single : ∃ C > (0 : ℝ), ReserveSingle C := by
  obtain ⟨C, hC, h⟩ := Sec4_finishPrepared
  refine ⟨C, hC, ?_⟩
  intro k J t lo hi edge p θ hk ht layout hp i hθ hm hmax
  have hV := Sec4_V_pos k
  have hB : 0 < 2 * θ / Par.V k := by positivity
  have hl := (layout.left i).trans (hp i).1
  have hr := hmax.trans (layout.right i)
  obtain ⟨ms, S, hv, hc, hS, ha, hlen, _, hw, hmin, _, _, _, run⟩ :=
    h (J := J) hk hB (layout.nonneg.trans hl) (hr.trans layout.top) hm (hp i).2.2
  refine ⟨Sec4_movesProgram ms ++ [.call (t + Par.Q k) S], ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Sec4_movesProgram] using hv
  · intro u T hT
    simp [Sec4_movesProgram] at hT
    obtain ⟨rfl, rfl⟩ := hT
    exact ⟨rfl, hS, ha, hlen, hw.symm ▸ hmin⟩
  · simpa only [List.map_append, List.sum_append, Sec4_movesProgram_cost,
      List.map_cons, List.map_nil, Sec4_stepCost, List.sum_cons, List.sum_nil, add_zero] using hc
  · simp only [List.map_append, List.sum_append, Sec4_movesProgram_width, List.map_cons,
      List.map_nil, RStep.width, List.sum_cons, List.sum_nil, add_zero, zero_add, hw]
  · intro R X hR hX
    obtain ⟨hag, hv', hfin, he⟩ := run R X hR
      (Edge_agree_mono (hX i).2 (Edge_column_sub le_rfl hmax))
    refine ⟨hag, hv', hX.advance layout ht hp i hB hm hmax hv' hfin he,
      he.enlarge hl hr, ?_⟩
    have e : Par.V k * (2 * θ / Par.V k) / 2 = θ := by field_simp
    rw [e] at he
    exact ReserveEffect.finish layout (Sec4_g_pos k t).le i (hp i).1 hmax he

theorem reserve_pair {k J t : ℕ} {lo hi C : ℝ} {edge p : Fin 2 → ℝ}
    (single : ReserveSingle C) (hk : 2 ≤ k) (ht : t < J)
    (layout : ReserveLayout (Par.g k t) lo hi edge) (hp : ReserveCursor k t edge p)
    (i : Fin 2) {θ : ℝ} {ms : List Move} (hv : ∀ μ ∈ ms, μ.Valid)
    (ho : (VStep.vexch i θ ms).OffsetOk (Par.H k t) (Par.V k) (Par.e k t))
    (loc : Compress_Local lo hi ms)
    (safe : ∀ᵐ z, rep z.1 ∈ ReserveOpen edge (Par.g k t) → compose ms z = z)
    (hmax : p i + 2 * Par.w k t ≤ edge i) :
    ReserveProgram k J t lo hi edge p (ReserveAdvance p i (2 * Par.w k t)) (2 * Par.w k t)
      (totalCost ms + C * (Par.Lambda k : ℝ) * (2 * Par.w k t))
      (VStep.moves (Par.H k t) edge (.vexch i θ ms)) := by
  let B := 2 * θ / Par.V k
  let D := 2 * (Par.H k t - θ) / Par.V k
  obtain ⟨hθ, hθ', hm, hn⟩ := ho
  have hV := Sec4_V_pos k
  have hB : 0 < B := by dsimp [B]; positivity
  have hd := sub_pos.mpr hθ'
  have hD : 0 < D := by dsimp [D]; positivity
  have e : B + D = 2 * Par.w k t := by
    simpa [Sec4_exchangeWidths, B, D] using Sec4_exchangeWidths_sum k t θ
  have hmax₁ : p i + B ≤ edge i := by linarith
  let q := ReserveAdvance p i B
  have hq : ReserveCursor k t edge q := hp.advance i hB hm hmax₁
  have hmax₂ : q i + D ≤ edge i := by simp only [q, ReserveAdvance, if_true]; linarith
  have first := single hk ht layout hp i hθ hm hmax₁
  have mid := ReserveProgram.ordinary (J := J) layout hq hv loc safe
  have last := single hk ht layout hq i hd hn hmax₂
  have h := (first.append mid).append last
  have eq : ReserveAdvance q i D = ReserveAdvance p i (2 * Par.w k t) := by
    funext j
    by_cases hj : j = i
    · simp only [q, ReserveAdvance, if_pos hj, add_assoc, e]
    · simp only [q, ReserveAdvance, if_neg hj]
  have ec : C * (Par.Lambda k : ℝ) * B + totalCost ms + C * (Par.Lambda k : ℝ) * D =
      totalCost ms + C * (Par.Lambda k : ℝ) * (2 * Par.w k t) := by rw [← e]; ring
  rw [eq, add_zero, e, ec] at h
  exact h

end TwoThirds
