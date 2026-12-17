import TwoThirds.LastCells

/-! ## Every input admits an agreeing set

This permits a total choice of a balanced tree on every valid input, even off
the domain of a refinement callback. -/

noncomputable section
open Set MeasureTheory
namespace TwoThirds
open Superexponential (TwoTorus column)

variable {k J t : ℕ} {S : Input}

private theorem charge_separate {D E : Segment} (h : S.Pairwise
    (fun A B => A.right k t < B.left)) (hd : D ∈ S) (he : E ∈ S) :
    D = E ∨ D.right k t < E.left ∨ E.right k t < D.left := by
  induction S with
  | nil => contradiction
  | cons A S ih =>
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hd with rfl | hd₁ <;> rcases List.mem_cons.mp he with rfl | he₁
    · exact .inl rfl
    · exact .inr (.inl (ha _ he₁))
    · exact .inr (.inr (ha _ hd₁))
    · exact ih hs hd₁ he₁

private theorem charge_gap (h : S.Pairwise (fun A B => A.right k t < B.left))
    {p : Segment × Segment} (hp : p ∈ S.zip S.tail) :
    p.1 ∈ S ∧ p.2 ∈ S ∧ ∀ D ∈ S, D.right k t ≤ p.1.right k t ∨ p.2.left ≤ D.left := by
  induction S with
  | nil => contradiction
  | cons A S ih =>
    cases S with
    | nil => simp at hp
    | cons B S =>
      obtain ⟨ha, hs⟩ := List.pairwise_cons.mp h
      change p ∈ (A,B) :: (B :: S).zip S at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨List.mem_cons_self, by simp, ?_⟩
        intro D hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | rfl | hd
        · exact .inl le_rfl
        · exact .inr le_rfl
        · exact .inr (le_trans (show B.left ≤ B.right k t from
            le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Cost_rho_pos k t).le))
            ((List.pairwise_cons.mp hs).1 _ hd).le)
      · obtain ⟨h₁,h₂,h₃⟩ := ih hs hp
        refine ⟨List.mem_cons_of_mem _ h₁, List.mem_cons_of_mem _ h₂, ?_⟩
        intro D hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact .inl ((ha _ h₁).le.trans
            (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Cost_rho_pos k t).le)))
        · exact h₃ _ hd

theorem ChargeInput.exists (J : ℕ) (h : IsInput k t S) :
    ∃ X, Agrees k J t S X := by
  classical
  let P := fun (z : TwoTorus) (D : Segment) =>
    D ∈ S ∧ D.left < rep z.1 ∧ rep z.1 < D.right k t ∧ z ∈ ordinaryPart k t D
  let X := {z | if ∃ D, P z D then ∃ D, P z D ∧ z ∈ checker (Par.H k t) (Par.rho k t) D.left
    else z ∈ Par.F k J}
  have uniq (z : TwoTorus) (D : Segment) (hd : D ∈ S) (hl : D.left < rep z.1)
      (hr : rep z.1 < D.right k t) (E : Segment) (he : P z E) : D = E := by
    rcases charge_separate h.2.2 hd he.1 with e | e | e
    · exact e
    · linarith [he.2.1]
    · linarith [he.2.2.1]
  refine ⟨X, ?_, ?_, .inl ?_⟩
  · intro D hd j hj
    obtain ⟨_, h0, _, hb⟩ := h.2.1 D hd
    have hr := Cost_rho_pos k t
    have hb' := (hb j hj).2.2
    have hj' : (j : ℝ) + 1 ≤ D.n := by exact_mod_cast hj
    have ha : D.left < D.left + j * Par.rho k t + Par.rho k t / 2 - D.b j := by
      linarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) hr.le]
    have hc : D.left + j * Par.rho k t + Par.rho k t / 2 + D.b j < D.right k t := by
      unfold Segment.right
      linarith [mul_le_mul_of_nonneg_right hj' hr.le]
    apply Last.ae_iff_agree.mp
    filter_upwards [Last.interior (h0.trans ha.le) (hc.le.trans (h.2.1 D hd).2.2.1)] with z hz
    intro hmem
    have hp : ¬ ∃ E, P z E := by
      rintro ⟨E, he⟩
      have e := uniq z D hd (ha.trans (hz hmem).1) ((hz hmem).2.trans hc) E he
      subst E
      exact he.2.2.2.2 (mem_iUnion₂.mpr ⟨j, hj, hmem⟩)
    simp [X, hp]
  · intro p hp
    obtain ⟨hd, he, sep⟩ := charge_gap h.2.2 hp
    have h0 := (h.2.1 p.1 hd).2.1.trans (show p.1.left ≤ p.1.right k t from
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Cost_rho_pos k t).le))
    have h1 := (show p.2.left ≤ p.2.right k t from
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Cost_rho_pos k t).le)).trans
      (h.2.1 p.2 he).2.2.1
    apply Last.ae_iff_agree.mp
    filter_upwards [Last.interior h0 h1] with z hz
    intro hmem
    have hp' : ¬ ∃ E, P z E := by
      rintro ⟨E, hE, hl, hr, _⟩
      rcases sep E hE with e | e <;> linarith [(hz hmem).1, (hz hmem).2]
    simp [X, hp']
  · intro D hd
    apply Last.ae_iff_agree.mp
    filter_upwards [Last.interior (h.2.1 D hd).2.1 (h.2.1 D hd).2.2.1] with z hz
    intro hmem
    obtain ⟨hl, hr⟩ := hz hmem.1
    have hp : P z D := ⟨hd, hl, hr, hmem⟩
    simp only [X, mem_setOf_eq, if_pos (show ∃ E, P z E from ⟨_, hp⟩)]
    constructor
    · rintro ⟨E, he, hcol⟩
      rwa [uniq z D hd hl hr E he]
    · exact fun hc => ⟨D, hp, hc⟩

end TwoThirds
