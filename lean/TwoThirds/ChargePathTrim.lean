import TwoThirds.ChargePath

/-! ## Charging newly adjacent gaps to the widths of retired cells -/

noncomputable section
namespace TwoThirds

def ChargeKeep (k t : ℕ) (D : Segment) (ps : List Sec4_TrimPiece) : Input :=
  ps.filterMap fun
    | .keep i n => some (Sec4_subsegment k t D i n)
    | _ => none

def ChargeDropped (ps : List Sec4_TrimPiece) : ℝ :=
  ((ps.filterMap Sec4_TrimPiece.retired).length : ℝ)

theorem ChargeDropped.order (k t : ℕ) (D : Segment) :
    ChargeDropped (Sec4_trimPieces k t D) = ((Sec4_trimRetireOrder k t D).length : ℝ) := by
  unfold Sec4_trimRetireOrder ChargeDropped
  generalize Sec4_trimPieces k t D = ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
    cases p <;> simp only [List.filterMap_cons, Sec4_TrimPiece.retired, List.length_append,
      List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢ <;> linarith

private theorem charge_range_tail (j m : ℕ) {n : ℕ} {L : List ℕ}
    (h : List.range' j m ++ L = List.range' j n) :
    ∃ p, n = m + p ∧ L = List.range' (j + m) p := by
  induction m generalizing j n with
  | zero => exact ⟨n, by simp, by simpa using h⟩
  | succ m ih =>
    cases n with
    | zero => simp [List.range'_succ] at h
    | succ n =>
      simp only [List.range'_succ, List.cons_append, List.cons.injEq] at h
      obtain ⟨p, hp, hl⟩ := ih (j+1) h.2
      exact ⟨p, by omega, by rwa [show j + (m + 1) = j + 1 + m by omega]⟩

def ChargeAt (k t : ℕ) (D : Segment) (i : ℕ) := D.left + i * Par.rho k t

theorem ChargePath.pieces (k t : ℕ) (D : Segment) (ps : List Sec4_TrimPiece)
    (hkeep : ∀ i m, .keep i m ∈ ps → 0 < m) (j n : ℕ)
    (h : ps.flatMap Sec4_TrimPiece.cells = List.range' j n) :
    ChargePath k t (ChargeAt k t D (j+n)) (ChargeAt k t D j) (ChargeKeep k t D ps) ≤
      k * Par.rho k t * ChargeDropped ps := by
  induction ps generalizing j n with
  | nil =>
    have hn := congrArg List.length h
    simp at hn
    simp [← hn, ChargeKeep, ChargeDropped, ChargePath, ChargeDistance.self]
  | cons p ps ih =>
    have ht : ∀ i m, .keep i m ∈ ps → 0 < m :=
      fun i m hm => hkeep i m (List.mem_cons_of_mem _ hm)
    cases p with
    | large i | first i | last i =>
      cases n with
      | zero => simp [Sec4_TrimPiece.cells] at h
      | succ n =>
        simp only [List.flatMap_cons, Sec4_TrimPiece.cells, List.cons_append, List.nil_append,
          List.range'_succ, List.cons.injEq] at h
        have he := ih ht (j+1) n h.2
        have step : ChargeDistance k t (ChargeAt k t D j) (ChargeAt k t D (j+1)) ≤
            k * Par.rho k t := by
          have hx : ChargeAt k t D (j+1) - ChargeAt k t D j = Par.rho k t := by
            simp [ChargeAt]; ring
          rw [ChargeDistance, hx, max_eq_right (Sec4_rho_pos k t).le]
          exact ChargeCap.upper _ _ _ _
        have tri := ChargePath.append k t (ChargeAt k t D j) (ChargeAt k t D (j+1))
          (ChargeAt k t D (j+1+n)) [] (ChargeKeep k t D ps)
        rw [List.nil_append, ChargePath] at tri
        rw [show j + (n+1) = j+1+n by omega]
        simp only [ChargeKeep, ChargeDropped, List.filterMap_cons, Sec4_TrimPiece.retired,
          List.length_cons, Nat.cast_add, Nat.cast_one] at he tri ⊢
        linarith only [tri, he, step]
    | keep i m =>
      have hm := hkeep i m List.mem_cons_self
      simp only [List.flatMap_cons, Sec4_TrimPiece.cells] at h
      have hi : i = j := by
        cases m with
        | zero => omega
        | succ m =>
          cases n with
          | zero => simp [List.range'_succ] at h
          | succ n => simp [List.range'_succ] at h; exact h.1
      subst i
      obtain ⟨p, rfl, e⟩ := charge_range_tail j m h
      have he := ih ht (j+m) p e
      have er : (Sec4_subsegment k t D j m).right k t = ChargeAt k t D (j+m) := by
        simp [Sec4_subsegment, Segment.right, ChargeAt]; ring
      rw [← Nat.add_assoc]
      change ChargeDistance k t (ChargeAt k t D j) (ChargeAt k t D j) +
        ChargePath k t _ ((Sec4_subsegment k t D j m).right k t) (ChargeKeep k t D ps) ≤ _
      rw [ChargeDistance.self, zero_add, er]
      simpa [ChargeDropped, Sec4_TrimPiece.retired] using he

theorem ChargePath.segment (k t : ℕ) (D : Segment) :
    ChargePath k t (D.right k t) D.left (Sec4_trimSegments k t D) ≤
      k * Par.rho k t * ((Sec4_trimRetireOrder k t D).length : ℝ) := by
  have h := ChargePath.pieces k t D (Sec4_trimPieces k t D) (fun i m hm => by
    obtain ⟨u, hu⟩ := (Sec4_trimPieces_keep hm).2.1
    omega) 0 D.n (by rw [Sec4_trimPieces_cells, List.range_eq_range'])
  rw [ChargeDropped.order] at h
  simp only [ChargeAt, Nat.zero_add, Nat.cast_zero, zero_mul, add_zero] at h
  exact h

theorem ChargePath.trim (k t : ℕ) (a b : ℝ) (S : Input) :
    ChargePath k t b a (Sec4_trimInput k t S) ≤
      ChargePath k t b a S + k * Par.rho k t * ChargeRetired k t S := by
  induction S generalizing a with
  | nil => simp [Sec4_trimInput, ChargeRetired]
  | cons D S ih =>
    change ChargePath k t b a (Sec4_trimSegments k t D ++ Sec4_trimInput k t S) ≤ _
    refine (ChargePath.append k t a (D.right k t) b _ _).trans ?_
    have e := ChargePath.append k t a D.left (D.right k t) [] (Sec4_trimSegments k t D)
    rw [List.nil_append, ChargePath] at e
    rw [ChargePath]
    have h' := ih (D.right k t)
    simp only [ChargeRetired, List.map_cons, List.sum_cons] at h' ⊢
    linarith only [e, ChargePath.segment k t D, h']

theorem ChargeGaps.trim {k t : ℕ} {S : Input} (hS : IsInput k t S) :
    ChargeGaps k t (Sec4_trimInput k t S) ≤
      ChargeGaps k t S + k * Par.rho k t * ChargeRetired k t S := by
  obtain ⟨a,b,e⟩ := ChargePath.of_input hS
  exact (ChargePath.covers k t a b _).trans (by rw [← e]; exact ChargePath.trim k t a b S)

end TwoThirds
