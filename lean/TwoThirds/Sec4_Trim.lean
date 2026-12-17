import TwoThirds.Sec4_Width

/-!
# Trimming cells and forming groups

First mark the cells whose finished half-width exceeds the threshold. Turn every maximal
remaining run into a run starting at an even index and containing an odd number of cells.
The marked cells and the surviving runs still partition the original cells. Keeping the
reasons for retirement distinguishes the splits charged to large finished columns from
the two possible parity corrections at the ends of a run.
-/

noncomputable section

namespace TwoThirds

/-- A maximal run before the parity corrections, or a single cell above the threshold. -/
inductive Sec4_RawRun
  | large (j : ℕ)
  | run (first length : ℕ)

/-- The indices represented by a run. -/
def Sec4_RawRun.cells : Sec4_RawRun → List ℕ
  | .large j => [j]
  | .run j n => List.range' j n

/-- Scan the cells from the left, extending a run until the next large cell. -/
def Sec4_rawRuns (large : ℕ → Bool) : ℕ → ℕ → List Sec4_RawRun
  | _, 0 => []
  | j, n + 1 =>
    let rest := Sec4_rawRuns large (j + 1) n
    if large j then .large j :: rest
    else
      match rest with
      | .run _ m :: tail => .run j (m + 1) :: tail
      | _ => .run j 1 :: rest

theorem Sec4_rawRuns_head (large : ℕ → Bool) (j n : ℕ) :
    ∀ r ∈ (Sec4_rawRuns large j n).head?,
      match r with
      | .large i => i = j
      | .run i m => i = j ∧ 0 < m := by
  cases n with
  | zero => simp [Sec4_rawRuns]
  | succ n =>
    simp only [Sec4_rawRuns]
    split
    · simp
    · cases hrest : Sec4_rawRuns large (j + 1) n with
      | nil => simp
      | cons r tail => cases r <;> simp

theorem Sec4_rawRuns_cells (large : ℕ → Bool) (j n : ℕ) :
    (Sec4_rawRuns large j n).flatMap Sec4_RawRun.cells = List.range' j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ]
    simp only [Sec4_rawRuns]
    by_cases h : large j
    · simp [h, Sec4_RawRun.cells, ih]
    · simp only [h, Bool.false_eq_true, if_false]
      have he := ih (j + 1)
      cases hrem : Sec4_rawRuns large (j + 1) n with
      | nil => simpa [Sec4_RawRun.cells, hrem] using congrArg (j :: ·) he
      | cons r tail =>
        cases r with
        | large i => simpa [Sec4_RawRun.cells, hrem] using congrArg (j :: ·) he
        | run i m =>
          have hi := Sec4_rawRuns_head large (j + 1) n (.run i m) (by simp [hrem])
          simp only at hi
          obtain ⟨rfl, _⟩ := hi
          simpa [Sec4_RawRun.cells, List.range'_succ, hrem] using congrArg (j :: ·) he

/-- The pieces of a segment after trimming. The two parity corrections are ordered separately
from the cells retired because of their large finished columns. -/
inductive Sec4_TrimPiece
  | large (j : ℕ)
  | first (j : ℕ)
  | last (j : ℕ)
  | keep (j length : ℕ)

def Sec4_TrimPiece.cells : Sec4_TrimPiece → List ℕ
  | .large j | .first j | .last j => [j]
  | .keep j n => List.range' j n

/-- Correct the right endpoint of a run that already starts at an even index. -/
def Sec4_trimEnd (j : ℕ) : ℕ → List Sec4_TrimPiece
  | 0 => []
  | n + 1 =>
    if n % 2 = 0 then [.keep j (n + 1)] else [.keep j n, .last (j + n)]

/-- Correct the left endpoint and then the length. -/
def Sec4_trimRun : Sec4_RawRun → List Sec4_TrimPiece
  | .large j => [.large j]
  | .run _ 0 => []
  | .run j (n + 1) =>
    if j % 2 = 0 then Sec4_trimEnd j (n + 1)
    else .first j :: Sec4_trimEnd (j + 1) n

private theorem Sec4_trimEnd_cells (j n : ℕ) :
    (Sec4_trimEnd j n).flatMap Sec4_TrimPiece.cells = List.range' j n := by
  cases n with
  | zero => rfl
  | succ n =>
    by_cases hn : n % 2 = 0
    · simp [Sec4_trimEnd, hn, Sec4_TrimPiece.cells]
    · simpa [Sec4_trimEnd, hn, Sec4_TrimPiece.cells] using
        (List.range'_1_concat (s := j) (n := n)).symm

theorem Sec4_trimRun_cells (r : Sec4_RawRun) :
    (Sec4_trimRun r).flatMap Sec4_TrimPiece.cells = r.cells := by
  cases r with
  | large j => rfl
  | run j n =>
    cases n with
    | zero => rfl
    | succ n =>
      by_cases hj : j % 2 = 0
      · simp [Sec4_trimRun, hj, Sec4_RawRun.cells, Sec4_trimEnd_cells]
      · simp [Sec4_trimRun, hj, Sec4_TrimPiece.cells, Sec4_RawRun.cells, Sec4_trimEnd_cells,
          List.range'_succ]

theorem Sec4_trimEnd_keep {j n i m : ℕ} (hj : j % 2 = 0)
    (h : .keep i m ∈ Sec4_trimEnd j n) : i % 2 = 0 ∧ Odd m := by
  cases n with
  | zero => simp [Sec4_trimEnd] at h
  | succ n =>
    by_cases hn : n % 2 = 0
    · simp [Sec4_trimEnd, hn] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hj, ⟨n / 2, by omega⟩⟩
    · simp [Sec4_trimEnd, hn] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hj, ⟨m / 2, by omega⟩⟩

theorem Sec4_trimRun_keep {r : Sec4_RawRun} {i m : ℕ}
    (h : .keep i m ∈ Sec4_trimRun r) : i % 2 = 0 ∧ Odd m := by
  cases r with
  | large j => simp [Sec4_trimRun] at h
  | run j n =>
    cases n with
    | zero => simp [Sec4_trimRun] at h
    | succ n =>
      by_cases hpar : j % 2 = 0
      · exact Sec4_trimEnd_keep hpar (by simpa [Sec4_trimRun, hpar] using h)
      · exact Sec4_trimEnd_keep (j := j + 1) (by omega) (by simpa [Sec4_trimRun, hpar] using h)

/-- The trimmed pieces of an input segment in order of their horizontal coordinates. -/
def Sec4_trimPieces (k t : ℕ) (D : Segment) : List Sec4_TrimPiece :=
  (Sec4_rawRuns (fun j => decide (Par.rho k t / 1024 < D.b j)) 0 D.n).flatMap Sec4_trimRun

theorem Sec4_trimPieces_cells (k t : ℕ) (D : Segment) :
    (Sec4_trimPieces k t D).flatMap Sec4_TrimPiece.cells = List.range D.n := by
  simp only [Sec4_trimPieces, List.flatMap_assoc, Sec4_trimRun_cells, Sec4_rawRuns_cells]
  exact List.range_eq_range'.symm

/-- Read the kept piece in the horizontal coordinates of its parent segment. -/
def Sec4_subsegment (k t : ℕ) (D : Segment) (j n : ℕ) : Segment :=
  ⟨D.left + j * Par.rho k t, n, fun i => D.b (j + i)⟩

theorem Sec4_trimPieces_keep {k t : ℕ} {D : Segment} {i m : ℕ}
    (h : .keep i m ∈ Sec4_trimPieces k t D) :
    i % 2 = 0 ∧ Odd m ∧ i + m ≤ D.n := by
  obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp h
  obtain ⟨hpar, hm⟩ := Sec4_trimRun_keep hr
  refine ⟨hpar, hm, ?_⟩
  have hmpos : 0 < m := by obtain ⟨v, hv⟩ := hm; omega
  have hlast : i + m - 1 ∈ (Sec4_TrimPiece.keep i m).cells := by
    rw [Sec4_TrimPiece.cells, List.mem_range'_1]
    omega
  have hmem := List.mem_flatMap.mpr ⟨Sec4_TrimPiece.keep i m, h, hlast⟩
  rw [Sec4_trimPieces_cells, List.mem_range] at hmem
  omega

end TwoThirds
