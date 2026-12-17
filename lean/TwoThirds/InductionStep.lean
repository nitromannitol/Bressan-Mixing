import TwoThirds.LocalStrips

/-!
# The unrestricted induction step of Section 3.6

The input here can have arbitrary left edges and gaps. Finish every ordinary
half-cell using local moves and single-segment children of index t+Q. This
proves the frozen existential and the exact sum of widths for this program.
The specific costed tree in Section 4 needs its own width proof.
-/

noncomputable section
open Set MeasureTheory

namespace TwoThirds
open Superexponential (TwoTorus column)
namespace LocalProgram
open Last

variable {k J t : ℕ} {D : Segment} {X : Set TwoTorus}

theorem cell_program (ht : t ≤ J) (g : Good k t D) (h : Colors k t D X)
    {j : ℕ} (hj : j < D.n) (hf : AgreeOn X (Par.F k J) (finishedColumn k t D j)) :
    Program k J t (D.left + j * Par.rho k t) (D.left + (j + 1 : ℝ) * Par.rho k t)
      ((Par.rho k t - 2 * D.b j)) X := by
  let a := D.left + j * Par.rho k t
  let b := a + Par.rho k t / 2 - D.b j
  let c := a + Par.rho k t / 2 + D.b j
  let d := D.left + (j + 1 : ℝ) * Par.rho k t
  have hp := Cost_rho_pos k t
  obtain ⟨_,h₀,h₁⟩ := g.2.2.2 j hj
  have ha : 0 ≤ a := add_nonneg g.2.1 (by positivity)
  have hd : d ≤ 1 := by simpa [d] using cell_bound g hj
  have he : d = a + Par.rho k t := by unfold d a; ring
  have hab : a ≤ b := by unfold b; linarith
  have hbc : b ≤ c := by unfold b c; linarith
  have hcd : c ≤ d := by unfold c; linarith
  have hb := hbc.trans (hcd.trans hd)
  have hc := ha.trans (hab.trans hbc)
  have hmul := (Sec4_w_rho k t).sub ((g.2.2.2 j hj).1 : Sec4_Mul (Par.w k t) (D.b j))
  have L := strip ht ha hb (by unfold b; linarith)
    (by rw [show b-a = Par.rho k t / 2 - D.b j by unfold b; ring]; exact hmul) (stripe_color h ha hb j (by
    intro z hl hr
    refine ⟨ordinary g hj hl (hr.trans_le (hbc.trans hcd)) (.inl hr), Int.floor_eq_iff.mpr ?_⟩
    push_cast
    rw [← sub_le_iff_le_add, le_div_iff₀ hp, ← lt_sub_iff_add_lt, div_lt_iff₀ hp]
    unfold b a at hr
    unfold a at hl
    constructor <;> linarith))
  have R := strip ht hc hd (by unfold c; linarith)
    (by rw [show d-c = Par.rho k t / 2 - D.b j by rw [he]; unfold c; ring]; exact hmul) (stripe_color h hc hd (j+1) (by
    intro z hl hr
    refine ⟨ordinary g hj ((hab.trans hbc).trans_lt hl) hr (.inr hl), Int.floor_eq_iff.mpr ?_⟩
    push_cast
    rw [← sub_le_iff_le_add, le_div_iff₀ hp, ← lt_sub_iff_add_lt, div_lt_iff₀ hp]
    unfold c a at hl
    unfold d at hr
    constructor <;> linarith))
  have M : Program k J t b c 0 X := empty hf
  have H := join ha (hab.trans hbc) hcd hd (join ha hab hbc (hcd.trans hd) L M) R
  rw [show (b-a) + 0 + (d-c) =
       (Par.rho k t - 2 * D.b j) by rw [he]; unfold b c; ring] at H
  exact H

theorem segment_program (ht : t ≤ J) (g : Good k t D) (h : Colors k t D X)
    (hf : ∀ j < D.n, AgreeOn X (Par.F k J) (finishedColumn k t D j)) :
    Program k J t D.left (D.right k t)
      (∑ j ∈ Finset.range D.n, (Par.rho k t - 2 * D.b j)) X := by
  suffices ∀ m ≤ D.n, Program k J t D.left (D.left + m * Par.rho k t)
      (∑ j ∈ Finset.range m, (Par.rho k t - 2 * D.b j)) X from this D.n le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_mul, add_zero, Finset.range_zero, Finset.sum_empty]
    exact empty (measure_mono_null inter_subset_right (volume_column_of_le le_rfl))
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hp := Cost_rho_pos k t
    exact join g.2.1 (le_add_of_nonneg_right (by positivity)) (by linarith)
      (by simpa using cell_bound g hm) (ih (by omega)) (cell_program ht g h hm (hf _ hm))

theorem span_program (ht : t ≤ J) {S : Input} (hS : IsInput k t S)
    (hX : Agrees k J t S X) :
    0 ≤ spanLeft S ∧ spanLeft S ≤ spanRight k t S ∧ spanRight k t S ≤ 1 ∧
    Program k J t (spanLeft S) (spanRight k t S) (activeWidth k t S) X := by
  induction S with
  | nil => exact absurd rfl hS.1
  | cons D S ih =>
    have g : Good k t D := hS.2.1 D List.mem_cons_self
    have h : Colors k t D X := hX.2.2.imp (fun p => p D List.mem_cons_self)
      (fun p => p D List.mem_cons_self)
    have hd := segment_program ht g h (hX.1 D List.mem_cons_self)
    cases S with
    | nil =>
      refine ⟨g.2.1, ?_, ?_, ?_⟩
      · simpa [spanLeft,spanRight] using seg_pos g
      · simpa [spanRight] using g.2.2.1
      · simpa [spanLeft,spanRight,activeWidth] using hd
    | cons E T =>
      obtain ⟨hs,htail⟩ := List.pairwise_cons.mp hS.2.2
      have hs' : IsInput k t (E :: T) :=
        ⟨List.cons_ne_nil _ _, fun d hd => hS.2.1 d (List.mem_cons_of_mem D hd), htail⟩
      have hx' : Agrees k J t (E :: T) X := by
        refine ⟨fun d hd => hX.1 d (List.mem_cons_of_mem D hd), fun p hp => hX.2.1 p ?_,
          hX.2.2.imp (fun f d hd => f d (List.mem_cons_of_mem D hd))
            (fun f d hd => f d (List.mem_cons_of_mem D hd))⟩
        exact List.mem_cons_of_mem (D,E) hp
      obtain ⟨_,he,he',htl⟩ := ih hs' hx'
      have hgap : Program k J t (D.right k t) E.left 0 X :=
        empty (hX.2.1 (D,E) List.mem_cons_self)
      have hde := (hs E List.mem_cons_self).le
      change E.left ≤ spanRight k t (E :: T) at he
      have hleft := join g.2.1 (seg_pos g) hde (he.trans he') hd hgap
      have hall := join g.2.1 ((seg_pos g).trans hde) he he' hleft htl
      have er : spanRight k t (D :: E :: T) = spanRight k t (E :: T) := by
        simp [spanRight]
      rw [er]
      refine ⟨g.2.1, ((seg_pos g).trans hde).trans he, he', ?_⟩
      simpa only [activeWidth,List.map_cons,List.sum_cons,add_zero,spanLeft,List.headD_cons]
        using hall

end LocalProgram

/-- Unrestricted existence of a program satisfying the frozen child-width identity. -/
theorem identity_3_9_tree : identity_3_9_tree_statement := by
  refine ⟨0,fun k J _ t ht S hS X hX => ?_⟩
  obtain ⟨ha,_,hb,_,ss,hm,hc,hw,hp⟩ := LocalProgram.span_program ht.le hS hX
  refine ⟨ss,fun μ hμ => (hm μ hμ).1,fun u T hu => ⟨.inr (hc u T hu).1,(hc u T hu).2⟩,hw,
    fun μ hμ z hz => (hm μ hμ).2 z (Last.outside ha hb hz),fun R hR => ?_⟩
  have hq : 0 < Par.Q k := by rw [Sec4_Q_eq]; omega
  exact hp R (hR _ (by omega) (by omega)) X (by simp [AgreeOn])

end TwoThirds
