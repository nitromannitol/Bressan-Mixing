import TwoThirds.ReserveRunEffect
import TwoThirds.Sec4_Finish
import TwoThirds.Sec4_TrimData
import TwoThirds.Edge17

/-! ## Concatenating reserve programs and executing ordinary blocks -/

noncomputable section
open Set MeasureTheory
namespace TwoThirds
open Superexponential (TwoTorus column stripes)

variable {k J t : ℕ} {lo hi : ℝ} {edge p q r : Fin 2 → ℝ}

theorem ReserveProgram.append {B D c d : ℝ} {a b : List Move}
    (h : ReserveProgram k J t lo hi edge p q B c a)
    (h' : ReserveProgram k J t lo hi edge q r D d b) :
    ReserveProgram k J t lo hi edge p r (B + D) (c + d) (a ++ b) := by
  obtain ⟨ss, v, u, hc, hB, run⟩ := h
  obtain ⟨ts, v', u', hd, hD, run'⟩ := h'
  refine ⟨ss ++ ts, fun μ hμ => (List.mem_append.mp hμ).elim (v μ) (v' μ),
    fun i S hS => (List.mem_append.mp hS).elim (u i S) (u' i S), ?_, ?_, ?_⟩
  · rw [List.map_append, List.sum_append]
    exact add_le_add hc hd
  · rw [List.map_append, List.sum_append, hB, hD]
  · intro R X hR hX
    obtain ⟨agree, hv, ready, ext, eff⟩ := run R X hR hX
    obtain ⟨agree', hv', ready', ext', eff'⟩ := run' R _ hR ready
    rw [Sec4_callsAgree_append, Sec4_runR_append, Sec4_compose_append_image, mul_add, add_div]
    exact ⟨⟨agree, agree'⟩, fun μ hμ => (List.mem_append.mp hμ).elim (hv μ) (hv' μ),
      ready', ext.append ext', eff.append eff' hv⟩

theorem ReserveProgram.ordinary {ms : List Move} (layout : ReserveLayout (Par.g k t) lo hi edge)
    (hp : ReserveCursor k t edge p) (hv : ∀ μ ∈ ms, μ.Valid)
    (loc : Compress_Local lo hi ms)
    (safe : ∀ᵐ z, rep z.1 ∈ ReserveOpen edge (Par.g k t) → compose ms z = z) :
    ReserveProgram k J t lo hi edge p p 0 (totalCost ms) ms := by
  refine ⟨Sec4_movesProgram ms, ?_, ?_, (Sec4_movesProgram_cost ms).le,
    Sec4_movesProgram_width k ms, ?_⟩
  · simpa [Sec4_movesProgram] using hv
  · simp [Sec4_movesProgram]
  · intro R X _ hX
    have er : runR R (Sec4_movesProgram ms) X = ms := by
      simpa [runR] using Sec4_runR_prepend R [] ms X
    have ea : Sec4_callsAgree k J R (Sec4_movesProgram ms) X := by
      simpa [Sec4_callsAgree] using Sec4_callsAgree_prepend k J R [] ms X
    obtain ⟨hout, himg⟩ := reserve_fixed (compose_aeBij' ms hv)
      (ReserveZone.measurable edge (Par.g k t)) (by
        filter_upwards [layout.interior, safe] with z hint hsafe hz
        exact hsafe (hint hz))
    rw [er, mul_zero, zero_div]
    refine ⟨ea, hv, ?_, Sec4_Exterior.of_fix layout.nonneg layout.top loc,
      hout.mono fun _ h hz => ⟨rfl, h hz⟩⟩
    intro i
    have hi' := Edge_agree_mono (himg X) (ReserveZone.sub _ _ i)
    exact ⟨Edge_agree_trans (Edge_agree_mono hi' (Edge_column_sub le_rfl (hp i).2.1)) (hX i).1,
      Edge_agree_trans (Edge_agree_mono hi' (Edge_column_sub (hp i).1 le_rfl)) (hX i).2⟩

/-- Advance just one of the two cursors. -/
def ReserveAdvance (p : Fin 2 → ℝ) (i : Fin 2) (B : ℝ) : Fin 2 → ℝ :=
  fun j => if j = i then p j + B else p j

theorem reserve_grid {B : ℝ} (hB : Sec4_Mul (Par.e k t) B) :
    Sec4_Mul (Par.rho k (t + Par.Q k)) B := by
  apply Sec4_Mul.trans _ ((Sec4_rhoQ_e k t).trans hB)
  exact ⟨2, by norm_num⟩

theorem ReserveCursor.advance (hp : ReserveCursor k t edge p) (i : Fin 2) {B : ℝ}
    (hB : 0 < B) (hm : Sec4_Mul (Par.e k t) B) (hmax : p i + B ≤ edge i) :
    ReserveCursor k t edge (ReserveAdvance p i B) := by
  intro j
  by_cases hj : j = i
  · subst j
    simp only [ReserveAdvance, if_true]
    exact ⟨by linarith [(hp i).1], hmax, (hp i).2.2.add (reserve_grid hm)⟩
  · simpa only [ReserveAdvance, if_neg hj] using hp j

theorem ReserveReady.advance {X : Set TwoTorus} {ms : List Move} {B : ℝ}
    (layout : ReserveLayout (Par.g k t) lo hi edge) (ht : t < J)
    (hp : ReserveCursor k t edge p) (hX : ReserveReady k J t edge p X)
    (i : Fin 2) (hB : 0 < B) (hm : Sec4_Mul (Par.e k t) B) (hmax : p i + B ≤ edge i)
    (hv : ∀ μ ∈ ms, μ.Valid)
    (hfin : AgreeOn (compose ms '' X) (Par.F k J) (column (p i) (p i + B)))
    (he : Sec4_Exterior (p i) (p i + B) (Par.V k * B / 2) ms) :
    ReserveReady k J t edge (ReserveAdvance p i B) (compose ms '' X) := by
  have hl : ∀ j, 0 ≤ edge j - Par.g k t := fun j => layout.nonneg.trans (layout.left j)
  have hr : ∀ j, edge j ≤ 1 := fun j => (layout.right j).trans layout.top
  have h0 : ∀ j, 0 ≤ p j := fun j => (hl j).trans (hp j).1
  have h1 : ∀ j, p j ≤ 1 := fun j => (hp j).2.1.trans (hr j)
  have right := fun {a b : ℝ} {P : Set TwoTorus} (ha : p i + B ≤ a) (hb : b ≤ 1)
      (h : AgreeOn X P (column a b)) (hP : ∀ z, up (Par.V k * B / 2) z ∈ P ↔ z ∈ P) =>
    he.agreeRight_of_period hv (by linarith [h0 i]) ha hb hP h
  have es := Sec4_preserve_e (Sec4_prepared_shift_e hm)
  have ef := Sec4_preserve_F (Sec4_prepared_shift_tau ht.le hm)
  intro j
  by_cases hj : j = i
  · subst j
    simp only [ReserveAdvance, if_true]
    exact ⟨Edge_column_cat (he.agreeLeft hv (hl i) le_rfl (h1 i) (hX i).1) hfin,
      right le_rfl (hr i) (Edge_agree_mono (hX i).2 (Edge_column_sub (by linarith) le_rfl)) es⟩
  · simp only [ReserveAdvance, if_neg hj]
    have hsep : edge j ≤ edge i - Par.g k t ∨ edge i ≤ edge j - Par.g k t := by
      fin_cases j <;> fin_cases i <;> first | exact .inl layout.sep | exact .inr layout.sep | contradiction
    rcases hsep with h | h
    · have he' := h.trans (hp i).1
      exact ⟨he.agreeLeft hv (hl j) ((hp j).2.1.trans he') (h1 i) (hX j).1,
        he.agreeLeft hv (h0 j) he' (h1 i) (hX j).2⟩
    · exact ⟨right (hmax.trans h) (h1 j) (hX j).1 ef,
        right ((hmax.trans h).trans (hp j).1) (hr j) (hX j).2 es⟩

end TwoThirds
