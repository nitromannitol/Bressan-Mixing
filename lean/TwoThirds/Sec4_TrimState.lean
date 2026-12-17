import TwoThirds.Sec4_Span

/-!
# Running the actual trim tasks

The two finish calls in each task are applied to the current set. The whole
retired cell is finished, and the vertical exterior map preserves the colors of
all other cells and gaps, including those already processed.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column)

theorem Sec4_cell_inside (k t : ℕ) (D : Segment) {j : ℕ} (hj : j < D.n) :
    D.left ≤ Sec4_cellLeft k t D j ∧ Sec4_cellLeft k t D j + Par.rho k t ≤ D.right k t := by
  have hρ := (Sec4_rho_pos k t).le
  have hjN : (j : ℝ) + 1 ≤ D.n := by exact_mod_cast hj
  unfold Sec4_cellLeft Segment.right
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hρ),
    by linarith [mul_le_mul_of_nonneg_right hjN hρ]⟩

theorem Sec4_segment_separated {k t : ℕ} {S : Input}
    (hS : S.Pairwise (fun D E => D.right k t < E.left)) {D E : Segment}
    (hD : D ∈ S) (hE : E ∈ S) (hne : D ≠ E) :
    D.right k t < E.left ∨ E.right k t < D.left := by
  induction S with
  | nil => simp at hD
  | cons A S ih =>
    obtain ⟨hA, hS⟩ := List.pairwise_cons.mp hS
    rcases List.mem_cons.mp hD with hDA | hDS
    · subst D
      rcases List.mem_cons.mp hE with hEA | hES
      · exact (hne hEA.symm).elim
      · exact Or.inl (hA _ hES)
    · rcases List.mem_cons.mp hE with hEA | hES
      · subst E
        exact Or.inr (hA _ hDS)
      · exact ih hS hDS hES

theorem Sec4_cell_separated {k t : ℕ} {S : Input}
    (hS : S.Pairwise (fun D E => D.right k t < E.left)) {D E : Segment}
    {j i : ℕ} (hD : D ∈ S) (hE : E ∈ S) (hj : j < D.n) (hi : i < E.n)
    (hne : (D, j) ≠ (E, i)) :
    Sec4_cellLeft k t D j + Par.rho k t ≤ Sec4_cellLeft k t E i ∨
      Sec4_cellLeft k t E i + Par.rho k t ≤ Sec4_cellLeft k t D j := by
  by_cases h : D = E
  · subst E
    have hji : j ≠ i := fun he => hne (by rw [he])
    rcases lt_or_gt_of_ne hji with hji | hji
    · left
      have hc : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
      unfold Sec4_cellLeft
      linarith [mul_le_mul_of_nonneg_right hc (Sec4_rho_pos k t).le]
    · right
      have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast hji
      unfold Sec4_cellLeft
      linarith [mul_le_mul_of_nonneg_right hc (Sec4_rho_pos k t).le]
  · obtain ho | ho := Sec4_segment_separated hS hD hE h
    · exact Or.inl ((Sec4_cell_inside k t D hj).2.trans (ho.le.trans (Sec4_cell_inside k t E hi).1))
    · exact Or.inr ((Sec4_cell_inside k t E hi).2.trans (ho.le.trans (Sec4_cell_inside k t D hj).1))

theorem Sec4_gap_separated {k t : ℕ} {S : Input}
    (hS : S.Pairwise (fun D E => D.right k t < E.left)) {D : Segment}
    (hD : D ∈ S) {p : Segment × Segment} (hp : p ∈ S.zip S.tail) :
    D.right k t ≤ p.1.right k t ∨ p.2.left ≤ D.left := by
  induction S with
  | nil => simp at hD
  | cons A S ih =>
    cases S with
    | nil => simp at hp
    | cons B S =>
      obtain ⟨hA, hS⟩ := List.pairwise_cons.mp hS
      change p ∈ (A, B) :: (B :: S).zip S at hp
      rcases List.mem_cons.mp hp with rfl | hpt
      · rcases List.mem_cons.mp hD with rfl | hD
        · exact Or.inl le_rfl
        · rcases List.mem_cons.mp hD with rfl | hD
          · exact Or.inr le_rfl
          · exact Or.inr ((Sec4_segment_left_le_right k t B).trans
              (((List.pairwise_cons.mp hS).1 D hD).le))
      · rcases List.mem_cons.mp hD with rfl | hD
        · exact Or.inl ((hA _ (List.of_mem_zip hpt).1).le.trans
            (Sec4_segment_left_le_right _ _ _))
        · exact ih hS hD hpt

/-- State of the original cells and gaps after the completed trim tasks. -/
structure Sec4_TrimState (k J t : ℕ) (S : Input) (flip : Bool)
    (done : List (Segment × ℕ)) (X : Set TwoTorus) : Prop where
  gaps : Sec4_finishedGaps k J t S X
  finished : ∀ D ∈ S, ∀ j < D.n, (D, j) ∈ done →
    AgreeOn X (Par.F k J) (column (Sec4_cellLeft k t D j) (Sec4_cellLeft k t D j + Par.rho k t))
  cells : ∀ D ∈ S, ∀ j < D.n, (D, j) ∉ done → Sec4_CellPattern k J t D j flip X

theorem Sec4_trimState_init {k J t : ℕ} {S : Input} {X : Set TwoTorus}
    (hS : IsInput k t S) (hX : Agrees k J t S X) :
    ∃ flip, Sec4_TrimState k J t S flip [] X := by
  obtain ⟨flip, h⟩ := Sec4_cellPatterns_of_agrees hS hX
  exact ⟨flip, hX.2.1, fun _ _ _ _ hem => by simp at hem,
    fun D hD j hj _ => h D hD j hj⟩

theorem Sec4_trimState_step {k J t : ℕ} {S : Input} {X : Set TwoTorus}
    {flip : Bool} {done : List (Segment × ℕ)} {D : Segment} {j : ℕ} {ms : List Move}
    (ht : t ≤ J + Par.Q k) (hS : IsInput k t S) (hD : D ∈ S) (hj : j < D.n)
    (hX : Sec4_TrimState k J t S flip done X)
    (hv : ∀ μ ∈ ms, μ.Valid)
    (he : Sec4_Exterior (Sec4_cellLeft k t D j) (Sec4_cellLeft k t D j + Par.rho k t)
      (Par.V k * (Par.rho k t - 2 * D.b j) / 2) ms)
    (hF : AgreeOn (compose ms '' X) (Par.F k J)
      (column (Sec4_cellLeft k t D j) (Sec4_cellLeft k t D j + Par.rho k t))) :
    Sec4_TrimState k J t S flip ((D, j) :: done) (compose ms '' X) := by
  obtain ⟨_, hx, hR, hb⟩ := hS.2.1 D hD
  have ⟨hx₀, hx₁⟩ := Sec4_cellLeft_bounds hx hR hj
  have hge := (Sec4_rho_pos k t).le
  have hx' : Sec4_cellLeft k t D j ≤ 1 := by linarith
  have hy : 0 ≤ Sec4_cellLeft k t D j + Par.rho k t := by linarith
  have hp := Sec4_trimmed_shift_H (hb j hj).1
  have hFp := Sec4_preserve_F (Sec4_H_shift_tau ht hp)
  refine ⟨?_, ?_, ?_⟩
  · intro p hpm
    obtain ⟨ha, hb⟩ := List.of_mem_zip hpm
    have h₀ := ((hS.2.1 p.1 ha).2.1).trans (Sec4_segment_left_le_right k t p.1)
    have h₁ := (Sec4_segment_left_le_right k t p.2).trans
      ((hS.2.1 p.2 (List.mem_of_mem_tail hb)).2.2.1)
    have hc := Sec4_cell_inside k t D hj
    exact he.keepColumn hv h₀ h₁ hx' hy
      ((Sec4_gap_separated hS.2.2 hD hpm).elim (fun h => Or.inr (hc.2.trans h))
        (fun h => Or.inl (h.trans hc.1))) (hX.gaps p hpm) hFp
  · intro E hE i hi hem
    rcases List.mem_cons.mp hem with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact hF
    by_cases e : (E, i) = (D, j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact hF
    obtain ⟨_, hℓ, hr, _⟩ := hS.2.1 E hE
    obtain ⟨h₀, h₁⟩ := Sec4_cellLeft_bounds hℓ hr hi
    exact he.keepColumn hv h₀ h₁ hx' hy (Sec4_cell_separated hS.2.2 hE hD hi hj e)
      (hX.finished E hE i hi h) hFp
  · intro E hE i hi hem
    have e : (E, i) ≠ (D, j) := fun he' => hem (List.mem_cons.mpr (Or.inl he'))
    obtain ⟨_, hℓ, hr, hb⟩ := hS.2.1 E hE
    obtain ⟨h₀, h₁⟩ := Sec4_cellLeft_bounds hℓ hr hi
    exact he.keepCell hv hx' hy ht hp h₀ h₁ (hb i hi).2
      (Sec4_cell_separated hS.2.2 hE hD hi hj e)
      (hX.cells E hE i hi (fun h => hem (List.mem_cons_of_mem _ h)))

end TwoThirds
