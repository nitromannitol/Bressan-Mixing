import TwoThirds.CompressSigma2
import TwoThirds.Sec4_GatherGeometry
import TwoThirds.Sec4_SwapModel

/-!
# Displacing the old finished halves

Only the selected rows move. Each exchange stays on its own side of the cell
center and fits strictly between the two reserves.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

def Sec4_displaceHalves (H l d d' : ℝ) (z : TwoTorus) : TwoTorus :=
  swapColumns (rowsR H) l (Sec4_movedHalfRight l d d') d
    (swapColumns (rowsR H) (Sec4_movedHalfLeft l d d') (l - d) d z)

theorem Sec4_displaceHalves_program {k t : ℕ} (hk : 5 ≤ k) {D : Segment}
    (h₀ : 0 ≤ D.left) (h₁ : D.right k t ≤ 1)
    (hD : ∀ i < D.n,
      Sec4_Mul (Par.w k t) (D.b i) ∧ 0 ≤ D.b i ∧ D.b i ≤ Par.rho k t / 1024)
    {j : ℕ} (hj : j < 2 * D.n) :
    let l := Sec4_recutCenter k t D j
    let d := dHalf (Par.w k t) D.n D.b j
    let d' := dHalf (Par.w k t) D.n D.b (j + 1)
    ∃ ms : List Move, (∀ μ ∈ ms, μ.Valid) ∧ totalCost ms ≤ 80 * Sec4_reserveDistance k t D j ∧
      Compress_Local (Sec4_reserveLeft k t D j + Par.g k t) (Sec4_reserveRight k t D j) ms ∧
      ∀ᵐ z, compose ms z = Sec4_displaceHalves (Par.H k t) l d d' z := by
  intro l d d'
  have hq := Sec4_reserve_distance_bounds hk hD hj
  obtain ⟨hD₀, hD₁⟩ := Sec4_recutLeft_bounds hj
  obtain ⟨hx, hxl, hla, hld, hlb, hry, hy, _, _, hsum⟩ := Sec4_movedHalves_bounds hk hD hj
  have ha : 0 ≤ Sec4_movedHalfLeft l d d' := by linarith [Sec4_g_pos k t]
  have hb : Sec4_movedHalfRight l d d' + d ≤ 1 := by linarith [Sec4_g_pos k t]
  obtain ⟨⟨i, hi⟩, hd, hdρ⟩ := Sec4_dHalf_bounds hD hj.le
  change d = i * (Par.w k t / 2) at hi
  change 0 ≤ d at hd
  change d ≤ Par.rho k t / 2 / 512 at hdρ
  have hd' := (Sec4_dHalf_bounds hD (by omega : j + 1 ≤ 2 * D.n)).2.1
  change 0 ≤ d' at hd'
  by_cases hdz : d = 0
  · refine ⟨[], by simp, by simp [totalCost_nil, hq.1.le.trans' hd], fun _ _ => rfl, ?_⟩
    have hzero (a b : ℝ) (z : TwoTorus) : swapColumns (rowsR (Par.H k t)) a b 0 z = z := by
      simp only [swapColumns, add_zero]
      split_ifs with h h
      · linarith only [h.2.1, h.2.2]
      · linarith only [h.2.1, h.2.2]
      · rfl
    apply Filter.Eventually.of_forall
    intro z
    rw [Sec4_displaceHalves, hdz]
    simp [hzero, compose_nil]
  have hw : 0 < Par.w k t / 2 := div_pos (Sec4_w_pos k t) (by norm_num)
  have hi0 : (0 : ℝ) ≤ i := nonneg_of_mul_nonneg_left (hi ▸ hd) hw
  have hi' : 0 ≤ i := by exact_mod_cast hi0
  lift i to ℕ using hi' with n
  have hn : 0 < n := by
    by_contra! hn
    have hz : n = 0 := by omega
    exact hdz (by simpa [hz] using hi)
  have hdcap : d ≤ (2 : ℝ) ^ (2 * k + 24) * (Par.w k t / 2) := by
    rw [← Sec4_V_pow]
    have h := Sec4_Vw k t
    have hm := Sec4_H_mrho k t
    have hmk := Cost_one_le_m k
    nlinarith only [hdρ, h, hm, mul_le_mul_of_nonneg_right hmk (Sec4_rho_pos k t).le,
      Sec4_rho_pos k t]
  have hnk : n ≤ 2 ^ (2 * k + 24) := by
    rw [hi, Int.cast_natCast] at hdcap
    exact_mod_cast (le_of_mul_le_mul_right hdcap hw)
  have hdl : d ≤ (l - d) - Sec4_movedHalfLeft l d d' := by linarith
  have hdr : d ≤ Sec4_movedHalfRight l d d' - l := by linarith
  have hl0 : 0 ≤ l := by linarith
  have hl1 : l - d + d ≤ 1 := by linarith
  obtain ⟨a, hav, hac, hae, ham⟩ :=
    Compress_swapcol_k k t hn (by simpa using hi) hnk hdl ha hl1
  obtain ⟨b, hbv, hbc, hbe, hbm⟩ :=
    Compress_swapcol_k k t hn (by simpa using hi) hnk hdr hl0 hb
  refine ⟨a ++ b, ?_, ?_, ?_, ?_⟩
  · intro μ hμ
    exact (List.mem_append.mp hμ).elim (fun h => (hav μ h).2) (fun h => (hbv μ h).2)
  · rw [totalCost_append]
    unfold Sec4_movedHalfLeft at hac
    unfold Sec4_movedHalfRight at hbc
    linarith only [hac, hbc, hsum]
  · exact (hae.mono hxl.le (by linarith)).append (hbe.mono (by linarith) hry.le)
  · have hm := (compose_aeBij' a (fun μ hμ => (hav μ hμ).2)).1
    filter_upwards [ham, hm.quasiMeasurePreserving.ae hbm] with z hz hz'
    rw [compose_append, hz', hz]
    rfl

end TwoThirds
