import TwoThirds.TrimChecker

/-! ## Finished columns in the complement of the retained runs -/

noncomputable section
open Set MeasureTheory
namespace TwoThirds
open Superexponential (TwoTorus column)

variable {k J t : ℕ} {X : Set TwoTorus} {S : Input} {D : Segment}

def TrimOff (k J t : ℕ) (T : Input) (a b : ℝ) (X : Set TwoTorus) : Prop :=
  ∀ u v, a ≤ u → v ≤ b → (∀ D ∈ T, D.right k t ≤ u ∨ v ≤ D.left) →
    AgreeOn X (Par.F k J) (column u v)

theorem Trim_span_cover (hS : S ≠ []) {x : ℝ} (hl : spanLeft S ≤ x)
    (hr : x < spanRight k t S) :
    (∃ D ∈ S, D.left ≤ x ∧ x < D.right k t) ∨
      ∃ p ∈ S.zip S.tail, p.1.right k t ≤ x ∧ x < p.2.left := by
  induction S with
  | nil => contradiction
  | cons D S ih =>
    change D.left ≤ x at hl
    rcases lt_or_ge x (D.right k t) with hx | hx
    · exact .inl ⟨D, List.mem_cons_self, hl, hx⟩
    cases S with
    | nil => exact (not_lt_of_ge hx (by simpa [spanRight] using hr)).elim
    | cons E S =>
      rcases lt_or_ge x E.left with he | he
      · exact .inr ⟨(D,E), List.mem_cons_self, hx, he⟩
      have hr' : x < spanRight k t (E :: S) := by simpa [spanRight] using hr
      rcases ih (by simp) he hr' with ⟨F,hf,h⟩ | ⟨p,hp,h⟩
      · exact .inl ⟨F, List.mem_cons_of_mem _ hf, h⟩
      · exact .inr ⟨p, List.mem_cons_of_mem _ hp, h⟩

theorem Trim_cell_retired {x : ℝ} (hD : D ∈ S)
    (hout : ∀ E ∈ Sec4_trimInput k t S, E.right k t ≤ x ∨ x < E.left)
    {j : ℕ} (hj : j < D.n) (hl : Sec4_cellLeft k t D j ≤ x)
    (hr : x < Sec4_cellLeft k t D j + Par.rho k t) :
    j ∈ (Sec4_trimPieces k t D).filterMap Sec4_TrimPiece.retired := by
  have hm : j ∈ (Sec4_trimPieces k t D).flatMap Sec4_TrimPiece.cells := by
    rw [Sec4_trimPieces_cells]; exact List.mem_range.mpr hj
  obtain ⟨p,hp,hj'⟩ := List.mem_flatMap.mp hm
  cases p with
  | large i | first i | last i =>
    simp only [Sec4_TrimPiece.cells, List.mem_singleton] at hj'
    exact List.mem_filterMap.mpr ⟨_, hp, by rw [hj']; rfl⟩
  | keep i n =>
    have he : Sec4_subsegment k t D i n ∈ Sec4_trimInput k t S :=
      List.mem_flatMap.mpr ⟨D,hD,List.mem_filterMap.mpr ⟨_,hp,rfl⟩⟩
    rw [Sec4_TrimPiece.cells, List.mem_range'_1] at hj'
    have h₁ := mul_le_mul_of_nonneg_right
      (show (i : ℝ) ≤ j by exact_mod_cast hj'.1) (Sec4_rho_pos k t).le
    have h₂ := mul_le_mul_of_nonneg_right
      (show (j : ℝ) + 1 ≤ (i : ℝ) + n by exact_mod_cast hj'.2) (Sec4_rho_pos k t).le
    unfold Sec4_cellLeft at hl hr
    rcases hout _ he with h | h <;> simp only [Sec4_subsegment, Segment.right] at h <;> linarith

private theorem trim_ae_list {α : Type*} (L : List α) {P : α → TwoTorus → Prop}
    (h : ∀ i ∈ L, ∀ᵐ z : TwoTorus, P i z) :
    ∀ᵐ z : TwoTorus, ∀ i ∈ L, P i z := by
  induction L with
  | nil => simp
  | cons a L ih =>
    filter_upwards [h _ List.mem_cons_self, ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]
      with z ha hl i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ha
    · exact hl i hi

theorem TrimOff.of_retired (hS : IsInput k t S)
    (hl : 0 ≤ spanLeft S) (hr : spanRight k t S ≤ 1)
    (hg : Sec4_finishedGaps k J t S X)
    (hf : ∀ D ∈ S, ∀ j < D.n, j ∈ (Sec4_trimPieces k t D).filterMap Sec4_TrimPiece.retired →
      AgreeOn X (Par.F k J) (column (Sec4_cellLeft k t D j) (Sec4_cellLeft k t D j + Par.rho k t))) :
    TrimOff k J t (Sec4_trimInput k t S) (spanLeft S) (spanRight k t S) X := by
  have hgap : ∀ᵐ z : TwoTorus, ∀ p ∈ S.zip S.tail, z ∈ column (p.1.right k t) p.2.left →
      (z ∈ X ↔ z ∈ Par.F k J) := trim_ae_list _ fun p hp => Last.ae_iff_agree.mpr (hg p hp)
  have hdone : ∀ᵐ z : TwoTorus, ∀ D ∈ S, ∀ j : Fin D.n,
      j.val ∈ (Sec4_trimPieces k t D).filterMap Sec4_TrimPiece.retired →
      z ∈ column (Sec4_cellLeft k t D j) (Sec4_cellLeft k t D j + Par.rho k t) →
      (z ∈ X ↔ z ∈ Par.F k J) := by
    refine trim_ae_list _ fun D hd => ae_all_iff.mpr fun j => ?_
    by_cases hm : j.val ∈ (Sec4_trimPieces k t D).filterMap Sec4_TrimPiece.retired
    · exact (Last.ae_iff_agree.mpr (hf D hd j j.isLt hm)).mono fun _ hz _ => hz
    · exact Filter.Eventually.of_forall fun _ h => (hm h).elim
  intro a b ha hb hout
  apply Last.ae_iff_agree.mp
  filter_upwards [hgap, hdone, Last.interior (hl.trans ha) (hb.trans hr)] with z hg' hf' hz hm
  obtain ⟨h₁,h₂⟩ := hz hm
  rcases Trim_span_cover hS.1 (ha.trans h₁.le) (h₂.trans_le hb) with
    ⟨D,hD,hL,hR⟩ | ⟨p,hp,hL,hR⟩
  · obtain ⟨j,hj,hu,hv⟩ := Trim_cell_cover hL hR
    have he := Trim_cell_retired hD (fun E hE =>
      (hout E hE).imp (·.trans h₁.le) (h₂.trans_le ·)) hj hu hv
    exact hf' D hD ⟨j,hj⟩ he (Last.inside hu hv.le)
  · exact hg' p hp (Last.inside hL hR.le)

end TwoThirds
