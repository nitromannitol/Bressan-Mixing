import Mathlib

/-! # Crossings of finitely many rows and columns

In equation (9) of *Mixing by turns and shears in two directions*, assigning a crossing
subtracts a ramp from its row and adds a ramp to its column. The ramp vanishes at and below
its center. Choosing crossings by height, then by first coordinate, preserves earlier crossings. -/

noncomputable section
open Finset
namespace Bressan.FiniteCrossings
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private def row (p : ι → ℝ) (C : ι → κ → ℝ) (R : ℝ → ℝ) (s : Finset (ι × κ))
    (X : ι × κ → ℝ × ℝ) (i : ι) (v : ℝ) : ℝ :=
  p i - ∑ a ∈ s, if a.1 = i then C i a.2 * R (v - (X a).2) else 0

private def col (q : κ → ℝ) (D : κ → ι → ℝ) (R : ℝ → ℝ) (s : Finset (ι × κ))
    (X : ι × κ → ℝ × ℝ) (j : κ) (u : ℝ) : ℝ :=
  q j + ∑ a ∈ s, if a.2 = j then D j a.1 * R (u - (X a).1) else 0

private def IsCrossing (f g : ℝ → ℝ) (x : ℝ × ℝ) : Prop :=
  x.1 = f x.2 ∧ x.2 = g x.1

omit [Fintype ι] [Fintype κ] in
private theorem row_col_properties (p : ι → ℝ) (q : κ → ℝ)
    (C : ι → κ → ℝ) (D : κ → ι → ℝ) (R : ℝ → ℝ) (s : Finset (ι × κ))
    (X : ι × κ → ℝ × ℝ) (hC : ∀ i j, 0 ≤ C i j) (hD : ∀ j i, 0 ≤ D j i)
    (hRc : Continuous R) (hRm : Monotone R) (hR : ∀ x, R x ∈ Set.Icc 0 1) (i : ι) (j : κ) :
    let f := row p C R s X i
    let g := col q D R s X j
    Antitone f ∧ Monotone g ∧ Continuous f ∧ Continuous g ∧ ∀ v,
      q j ≤ g v ∧ g v ≤ q j + ∑ a ∈ s, D j a.1 := by
  dsimp only
  refine ⟨fun x y h => ?_, fun x y h => ?_, ?_, ?_, fun v => ⟨?_, ?_⟩⟩
  · apply sub_le_sub_left
    apply sum_le_sum
    intro a ha
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hRm (by linarith)) (hC _ _)
    · rfl
  · apply add_le_add_right
    apply sum_le_sum
    intro a ha
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hRm (by linarith)) (hD _ _)
    · rfl
  · apply continuous_const.sub
    apply continuous_finsetSum
    intro a ha
    split_ifs <;> fun_prop
  · apply continuous_const.add
    apply continuous_finsetSum
    intro a ha
    split_ifs <;> fun_prop
  · unfold col
    apply le_add_of_nonneg_right
    apply sum_nonneg
    intro a ha
    split_ifs
    · exact mul_nonneg (hD _ _) (hR _).1
    · rfl
  · apply add_le_add_right
    apply sum_le_sum
    intro a ha
    split_ifs
    · exact mul_le_of_le_one_right (hD _ _) (hR _).2
    · apply hD

private theorem exists_crossing {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {l h : ℝ} (hb : ∀ t, l ≤ g t ∧ g t ≤ h) : ∃ x, IsCrossing f g x := by
  obtain ⟨v, hv⟩ := intermediate_value_univ₂ continuous_id (hg.comp hf) (hb (f l)).1 (hb (f h)).2
  exact ⟨(f v, v), rfl, hv⟩

private theorem crossing_unique {f g : ℝ → ℝ} (hf : Antitone f) (hg : Monotone g)
    {x y : ℝ × ℝ} (hx : IsCrossing f g x) (hy : IsCrossing f g y) : x = y := by
  have aux {p q : ℝ × ℝ} (hp : IsCrossing f g p) (hq : IsCrossing f g q) : p.2 ≤ q.2 := by
    by_contra! h
    have := hg (hf h.le)
    rw [← hp.1, ← hq.1, ← hp.2, ← hq.2] at this
    linarith
  have eqv := le_antisymm (aux hx hy) (aux hy hx)
  exact Prod.ext (by rw [hx.1, hy.1, eqv]) eqv

/-- Height orders the crossings. Equal heights are ordered by first coordinate. -/
private def Before (x y : ℝ × ℝ) : Prop := x.2 < y.2 ∨ (x.2 = y.2 ∧ x.1 ≤ y.1)

private theorem Before.le {x y : ℝ × ℝ} (h : Before x y) : x.2 ≤ y.2 :=
  h.elim (fun h => h.le) (fun h => h.1.le)

private theorem Before.trans {x y z : ℝ × ℝ} (h : Before x y) (k : Before y z) : Before x z := by
  rcases h with h | ⟨h1,h2⟩
  · exact Or.inl (h.trans_le k.le)
  · rcases k with k | ⟨k1,k2⟩
    · exact Or.inl (h1.trans_lt k)
    · exact Or.inr ⟨h1.trans k1, h2.trans k2⟩

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private theorem exists_first {s : Finset (ι × κ)} (hs : s.Nonempty) (X : ι × κ → ℝ × ℝ) :
    ∃ a ∈ s, ∀ b ∈ s, Before (X a) (X b) := by
  classical
  obtain ⟨b, hb, hbmin⟩ := exists_min_image s (fun i => (X i).2) hs
  let t := s.filter (fun a => (X a).2 = (X b).2)
  have hbt : b ∈ t := mem_filter.mpr ⟨hb, rfl⟩
  obtain ⟨a, ha, hamin⟩ := exists_min_image t (fun i => (X i).1) ⟨b, hbt⟩
  obtain ⟨has, hab⟩ := mem_filter.mp ha
  refine ⟨a, has, fun e he => ?_⟩
  rcases lt_or_eq_of_le (hbmin e he) with h | h
  · exact Or.inl (hab.trans_lt h)
  · exact Or.inr ⟨hab.trans h, hamin e (mem_filter.mpr ⟨he,h.symm⟩)⟩

private theorem complete (p : ι → ℝ) (q : κ → ℝ) (C : ι → κ → ℝ) (D : κ → ι → ℝ)
    (hC : ∀ i j, 0 ≤ C i j) (hD : ∀ j i, 0 ≤ D j i) (R : ℝ → ℝ)
    (hRc : Continuous R) (hRm : Monotone R) (hR : ∀ x, R x ∈ Set.Icc 0 1)
    (hzero : ∀ t ≤ 0, R t = 0)
    (s : Finset (ι × κ)) (X : ι × κ → ℝ × ℝ)
    (hX : ∀ a : ι × κ, IsCrossing (row p C R s X a.1) (col q D R s X a.2) (X a))
    (ho : ∀ a ∈ s, ∀ b ∉ s, Before (X a) (X b)) :
    ∃ Y : ι × κ → ℝ × ℝ,
      ∀ a : ι × κ, IsCrossing (row p C R univ Y a.1) (col q D R univ Y a.2) (Y a) := by
  classical
  by_cases hall : s = univ
  · exact ⟨X, hall ▸ hX⟩
  have hsc : sᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hall ((Finset.compl_eq_empty_iff s).mp h))
  obtain ⟨a, ha, hmin⟩ := exists_first hsc X
  have has : a ∉ s := mem_compl.mp ha
  let t := insert a s
  have hprop := row_col_properties p q C D R t X hC hD hRc hRm hR
  choose Y hY using fun b : ι × κ =>
    exists_crossing (hprop b.1 b.2).2.2.1 (hprop b.1 b.2).2.2.2.1 (hprop b.1 b.2).2.2.2.2
  have row_eq (i : ι) (v : ℝ) (hv : v ≤ (X a).2) :
      row p C R t X i v = row p C R s X i v := by
    dsimp only [row, t]
    rw [sum_insert has, hzero _ (sub_nonpos.mpr hv)]
    simp
  have col_eq (j : κ) (u : ℝ) (hu : a.2 = j → u ≤ (X a).1) :
      col q D R t X j u = col q D R s X j u := by
    dsimp only [col, t]
    rw [sum_insert has]
    by_cases e : a.2 = j
    · rw [hzero _ (sub_nonpos.mpr (hu e))]
      simp
    · simp [e]
  have col_le (j : κ) (u : ℝ) : col q D R s X j u ≤ col q D R t X j u := by
    unfold col t
    rw [sum_insert has]
    apply add_le_add_right
    apply le_add_of_nonneg_left
    split_ifs
    · exact mul_nonneg (hD _ _) (hR _).1
    · rfl
  have fixed_on (b : ι × κ) (hb : b ∈ t) : Y b = X b := by
    rcases mem_insert.mp hb with e | hbs
    · subst b
      apply crossing_unique (hprop a.1 a.2).1 (hprop a.1 a.2).2.1 (hY a)
      exact ⟨(hX a).1.trans (row_eq _ _ le_rfl).symm, (hX a).2.trans (col_eq _ _ (fun _ => le_rfl)).symm⟩
    · have hba := ho b hbs a has
      have hbaU (he : a.2 = b.2) : (X b).1 ≤ (X a).1 := by
        rcases hba with ht | heq
        · have hg := (row_col_properties p q C D R s X hC hD hRc hRm hR b.1 b.2).2.1
          by_contra! hu
          have hz := hg hu.le
          rw [← he, ← (hX a).2, he, ← (hX b).2] at hz
          linarith
        · exact heq.2
      apply crossing_unique (hprop b.1 b.2).1 (hprop b.1 b.2).2.1 (hY b)
      exact ⟨(hX b).1.trans (row_eq _ _ hba.le).symm, (hX b).2.trans (col_eq _ _ hbaU).symm⟩
  have later (b : ι × κ) (hb : b ∉ t) : Before (X a) (Y b) := by
    have hbs : b ∉ s := fun h => hb (mem_insert_of_mem h)
    have h := hmin b (mem_compl.mpr hbs)
    have hv : (X b).2 ≤ col q D R t X b.2 (row p C R t X b.1 (X a).2) := by
      rw [row_eq _ _ le_rfl]
      have old := row_col_properties p q C D R s X hC hD hRc hRm hR b.1 b.2
      calc (X b).2 = col q D R s X b.2 (row p C R s X b.1 (X b).2) := by
             conv_lhs => rw [(hX b).2, (hX b).1]
           _ ≤ col q D R s X b.2 (row p C R s X b.1 (X a).2) := old.2.1 (old.1 h.le)
           _ ≤ _ := col_le _ _
    by_cases hy : (X a).2 < (Y b).2
    · exact Or.inl hy
    · have hy' := (hprop b.1 b.2).2.1 ((hprop b.1 b.2).1 (le_of_not_gt hy))
      rw [← (hY b).1, ← (hY b).2] at hy'
      have hvba : (X b).2 = (X a).2 := le_antisymm (by linarith) h.le
      have hvya : (Y b).2 = (X a).2 := by linarith [h.le]
      refine Or.inr ⟨hvya.symm, ?_⟩
      have hueq : (Y b).1 = (X b).1 := by
        rw [(hY b).1, hvya, row_eq _ _ le_rfl, ← hvba, (hX b).1.symm]
      rw [hueq]
      exact h.resolve_left (by linarith)
        |>.2
  have htX (b : ι × κ) : IsCrossing (row p C R t Y b.1) (col q D R t Y b.2) (Y b) := by
    have rr (v) : row p C R t Y b.1 v = row p C R t X b.1 v := by
      unfold row
      congr 1
      exact sum_congr rfl (fun j hj => by rw [fixed_on _ hj])
    have cc (u) : col q D R t Y b.2 u = col q D R t X b.2 u := by
      unfold col
      congr 1
      exact sum_congr rfl (fun j hj => by rw [fixed_on _ hj])
    exact ⟨(hY b).1.trans (rr _).symm, (hY b).2.trans (cc _).symm⟩
  apply complete p q C D hC hD R hRc hRm hR hzero t Y htX
  intro b hb e he
  rw [fixed_on b hb]
  rcases mem_insert.mp hb with rfl | hbs
  · exact later e he
  · exact (ho b hbs a has).trans (later e he)
termination_by Fintype.card (ι × κ) - s.card
decreasing_by
  have hc := card_lt_card (ssubset_insert has)
  have ht := card_le_univ (insert a s)
  change Fintype.card (ι × κ) - (insert a s).card < Fintype.card (ι × κ) - s.card
  omega

/-- A finite family of decreasing rows and increasing columns admits centers at its crossings
when each ramp starts at its center. -/
theorem exists_centers (p : ι → ℝ) (q : κ → ℝ) (C : ι → κ → ℝ) (D : κ → ι → ℝ)
    (hC : ∀ i j, 0 ≤ C i j) (hD : ∀ j i, 0 ≤ D j i) (R : ℝ → ℝ)
    (hRc : Continuous R) (hRm : Monotone R) (hR : ∀ x, R x ∈ Set.Icc 0 1)
    (hzero : ∀ t ≤ 0, R t = 0) :
    ∃ U W : ι → κ → ℝ, ∀ i j,
      U i j = p i - ∑ l, C i l * R (W i j - W i l) ∧
      W i j = q j + ∑ k, D j k * R (U i j - U k j) := by
  classical
  let X (a : ι × κ) : ℝ × ℝ := (p a.1, q a.2)
  obtain ⟨Y, hY⟩ := complete p q C D hC hD R hRc hRm hR hzero ∅ X
    (by intro a; simp [IsCrossing, X, row, col]) (by simp)
  refine ⟨fun i j => (Y (i,j)).1, fun i j => (Y (i,j)).2, ?_⟩
  intro i j
  simpa [IsCrossing, row, col, Fintype.sum_prod_type, Finset.sum_ite_irrel] using hY (i,j)

end Bressan.FiniteCrossings
