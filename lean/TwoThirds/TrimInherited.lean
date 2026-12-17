import TwoThirds.TrimCover

/-! ## Periods, inherited cells and neighboring segments -/

noncomputable section
namespace TwoThirds
open Superexponential (TwoTorus)

variable {k t J : ℕ} {D : Segment} {S : Input}

theorem Trim_shift (hS : IsInput k t S) :
    Sec4_Mul (Par.H k t) (Par.V k * activeWidth k t S / 2) := by
  have h : ∀ D ∈ S, ∀ j < D.n, Sec4_Mul (Par.w k t) (D.b j) :=
    fun D hd j hj => ((hS.2.1 D hd).2.2.2 j hj).1
  clear hS
  induction S with
  | nil => simpa [activeWidth] using Sec4_Mul.zero (Par.H k t)
  | cons D S ih =>
    have he : ∀ n ≤ D.n, Sec4_Mul (Par.H k t) (Par.V k *
        (∑ j ∈ Finset.range n, (Par.rho k t - 2 * D.b j)) / 2) := by
      intro n
      induction n with
      | zero => intro _; simpa using Sec4_Mul.zero (Par.H k t)
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, mul_add, add_div]
        exact (ih (by omega)).add (Sec4_trimmed_shift_H (h D List.mem_cons_self n hn))
    rw [activeWidth, List.map_cons, List.sum_cons, mul_add, add_div]
    exact (he _ le_rfl).add (ih (fun E he => h E (List.mem_cons_of_mem _ he)))

private theorem Trim_unique {ps : List Sec4_TrimPiece}
    (h : (ps.flatMap Sec4_TrimPiece.cells).Nodup) {p q : Sec4_TrimPiece} {j : ℕ}
    (hp : p ∈ ps) (hq : q ∈ ps) (hj : j ∈ p.cells) (hj' : j ∈ q.cells) : p = q := by
  induction ps with
  | nil => contradiction
  | cons a ps ih =>
    rw [List.flatMap_cons, List.nodup_append] at h
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exact (h.2.2 j hj j (List.mem_flatMap.mpr ⟨q,hq',hj'⟩) rfl).elim
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact (h.2.2 j hj' j (List.mem_flatMap.mpr ⟨p,hp',hj⟩) rfl).elim
      · exact ih h.2.1 hp' hq'

theorem Trim_kept {i n j : ℕ} (hp : .keep i n ∈ Sec4_trimPieces k t D) (hj : j < n) :
    i + j ∉ (Sec4_trimPieces k t D).filterMap Sec4_TrimPiece.retired := by
  intro hm
  obtain ⟨p,hq,he⟩ := List.mem_filterMap.mp hm
  have hmem : i + j ∈ p.cells := by
    cases p <;> simp_all [Sec4_TrimPiece.retired, Sec4_TrimPiece.cells]
  have h := Trim_unique (by rw [Sec4_trimPieces_cells]; exact List.nodup_range)
    hp hq (List.mem_range'_1.mpr (by omega)) hmem
  subst p
  contradiction

theorem Trim_inherit {flip : Bool} {X : Set TwoTorus}
    (hc : ∀ D ∈ S, ∀ j < D.n,
      j ∉ (Sec4_trimPieces k t D).filterMap Sec4_TrimPiece.retired →
      Sec4_CellPattern k J t D j flip X) :
    ∀ E ∈ Sec4_trimInput k t S, ∀ j < E.n, Sec4_CellPattern k J t E j flip X := by
  intro E hE
  obtain ⟨D, hd, he⟩ := List.mem_flatMap.mp hE
  obtain ⟨p, hp, h⟩ := List.mem_filterMap.mp he
  cases p with
  | first | large | last => contradiction
  | keep i n =>
    change some (Sec4_subsegment k t D i n) = some E at h
    cases h
    obtain ⟨hi,_,hn⟩ := Sec4_trimPieces_keep hp
    intro j hj
    change j < n at hj
    exact (hc D hd (i+j) (by omega) (Trim_kept hp hj)).subsegment hi

theorem Trim_zip_left {p : Segment × Segment} {A : Input} (B : Input) (h : p ∈ A.zip A.tail) :
    p ∈ (A ++ B).zip (A ++ B).tail := by
  induction A with
  | nil => contradiction
  | cons D A ih =>
    cases A with
    | nil => simp at h
    | cons E A =>
      change p ∈ (D,E) :: (E :: A).zip A at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

theorem Trim_zip_right {p : Segment × Segment} (A : Input) {B : Input} (h : p ∈ B.zip B.tail) :
    p ∈ (A ++ B).zip (A ++ B).tail := by
  induction A with
  | nil => exact h
  | cons D A ih =>
    change p ∈ (D :: (A ++ B)).zip (A ++ B)
    generalize A ++ B = T at *
    cases T with
    | nil => contradiction
    | cons E T => exact List.mem_cons_of_mem _ ih

theorem Trim_zip_group {p : Segment × Segment} {G : Input} {Gs : List Input}
    (hG : G ∈ Gs) (h : p ∈ G.zip G.tail) : p ∈ Gs.flatten.zip Gs.flatten.tail := by
  induction Gs with
  | nil => contradiction
  | cons T Gs ih =>
    rw [List.flatten_cons]
    rcases List.mem_cons.mp hG with rfl | hG
    · exact Trim_zip_left _ h
    · exact Trim_zip_right _ (ih hG)

end TwoThirds
