import TwoThirds.ChargePathTrim

/-! ## A large column pays for both parity corrections and the next run -/

noncomputable section
namespace TwoThirds

def ChargeUnit (k t : ℕ) := (Par.Lambda k : ℝ)^2 * Par.rho k t

theorem ChargeUnit.nonneg (k t : ℕ) : 0 ≤ ChargeUnit k t :=
  mul_nonneg (sq_nonneg _) (Sec4_rho_pos k t).le

def ChargeDelta (k t : ℕ) (D : Segment) : Sec4_TrimPiece → ℝ
  | .keep _ _ => 55 * ChargeUnit k t
  | .large i | .first i | .last i => 5 * ChargeUnit k t - ChargeHole k t (D.b i)

def ChargeRuns (k t : ℕ) (D : Segment) (rs : List Sec4_RawRun) : ℝ :=
  ((rs.flatMap Sec4_trimRun).map (ChargeDelta k t D)).sum

variable {k t : ℕ} {D : Segment}

theorem ChargeDelta.end_le (hb : ∀ i < D.n, 0 ≤ D.b i) (j n : ℕ) (hn : j+n ≤ D.n) :
    ((Sec4_trimEnd j n).map (ChargeDelta k t D)).sum ≤ 60 * ChargeUnit k t := by
  have h := ChargeUnit.nonneg k t
  cases n with
  | zero => simp [Sec4_trimEnd]; positivity
  | succ n =>
    have hp := ChargeHole.nonneg (k := k) (t := t) (hb (j+n) (by omega))
    by_cases he : n % 2 = 0 <;> simp [Sec4_trimEnd, he, ChargeDelta] <;> linarith

theorem ChargeDelta.run_le (hb : ∀ i < D.n, 0 ≤ D.b i) (j n : ℕ) (hn : j+n ≤ D.n) :
    ((Sec4_trimRun (.run j n)).map (ChargeDelta k t D)).sum ≤ 65 * ChargeUnit k t := by
  have h := ChargeUnit.nonneg k t
  cases n with
  | zero => simp [Sec4_trimRun]; positivity
  | succ n =>
    rw [Sec4_trimRun]
    split
    · linarith only [ChargeDelta.end_le (k := k) (t := t) hb _ _ hn, h]
    · rw [List.map_cons, List.sum_cons, ChargeDelta]
      linarith only [ChargeDelta.end_le (k := k) (t := t) hb (j+1) n (by omega),
        ChargeHole.nonneg (k := k) (t := t) (hb j (by omega))]

theorem ChargeRuns.cons (k t : ℕ) (D : Segment) (r : Sec4_RawRun) (rs : List Sec4_RawRun) :
    ChargeRuns k t D (r :: rs) =
      ((Sec4_trimRun r).map (ChargeDelta k t D)).sum + ChargeRuns k t D rs := by
  simp [ChargeRuns]

def ChargeRest : List Sec4_RawRun → List Sec4_RawRun
  | .run _ _ :: tail => tail
  | L => L

theorem ChargeRuns.le (hb : ∀ i < D.n, 0 ≤ D.b i) (j n : ℕ) (hn : j+n ≤ D.n) :
    let rs := Sec4_rawRuns (fun i => decide (Par.rho k t / 1024 < D.b i)) j n
    ChargeRuns k t D rs ≤ 65 * ChargeUnit k t ∧ ChargeRuns k t D (ChargeRest rs) ≤ 0 := by
  have hu := ChargeUnit.nonneg k t
  induction n generalizing j with
  | zero => simp [Sec4_rawRuns, ChargeRuns, ChargeRest]; positivity
  | succ n ih =>
    have hi := ih (j+1) (by omega)
    let large := fun i => decide (Par.rho k t / 1024 < D.b i)
    have he := Sec4_rawRuns_cells large (j+1) n
    change ChargeRuns k t D (Sec4_rawRuns large j (n+1)) ≤ _ ∧
      ChargeRuns k t D (ChargeRest (Sec4_rawRuns large j (n+1))) ≤ _
    change ChargeRuns k t D (Sec4_rawRuns large (j+1) n) ≤ _ ∧
      ChargeRuns k t D (ChargeRest (Sec4_rawRuns large (j+1) n)) ≤ _ at hi
    simp only [Sec4_rawRuns]
    split
    · rename_i hj
      have hj' : Par.rho k t / 1024 < D.b j := of_decide_eq_true hj
      have hbig : ChargeRuns k t D (.large j :: Sec4_rawRuns large (j+1) n) ≤ 0 := by
        rw [ChargeRuns.cons]
        simp only [Sec4_trimRun, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, ChargeDelta]
        have hp := ChargeHole.lower (k := k) (t := t) (hb j (by omega))
        have hm := mul_le_mul_of_nonneg_left hj'.le (sq_nonneg (Par.Lambda k : ℝ))
        unfold ChargeUnit at *
        linarith only [hi.1, hp, hm, hu]
      exact ⟨hbig.trans (by positivity), hbig⟩
    · cases hr : Sec4_rawRuns large (j+1) n with
      | nil =>
        rw [hr] at hi
        exact ⟨by rw [ChargeRuns.cons]; exact (add_le_of_le_of_nonpos
          (ChargeDelta.run_le hb j 1 (by omega)) hi.2), hi.2⟩
      | cons r tail =>
        rw [hr] at hi he
        cases r with
        | large i =>
          exact ⟨by rw [ChargeRuns.cons]; exact (add_le_of_le_of_nonpos
            (ChargeDelta.run_le hb j 1 (by omega)) hi.2), hi.2⟩
        | run i m =>
          have hlen := congrArg List.length he
          simp [Sec4_RawRun.cells] at hlen
          exact ⟨by rw [ChargeRuns.cons]; exact (add_le_of_le_of_nonpos
            (ChargeDelta.run_le hb j (m+1) (by omega)) hi.2), hi.2⟩

end TwoThirds
