import TwoThirds.CompressFine

/-!
# Lemma 3.2: one round of the gathering (`.tex` line 368)

The parts of a square are followed by their horizontal positions. Before a round, the square
`[x₀, x₀ + 2 N U]` has `2N` columns of width `U`, each with its part at its right side, of width
`v ≤ U/2` (`Compress_gS x₀ U v s (2N) ks`). The round exchanges the part of each even column with
the material just to the left of the part of the next column (`Compress_gΓ`), by `X = U - v`;
after it, the `N` columns of width `2U` have their parts, of width `2v`, at their right side
(`Compress_gS x₀ (2U) (2v) s N ks`). The rows `ks` (of height `s`) do not change.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- The height of the point is in one of the rows `ks` of height `s`. -/
def Compress_Y (s : ℝ) (ks : List ℕ) (z : TwoTorus) : Prop :=
  ∃ k ∈ ks, (k : ℝ) * s < rep z.2 ∧ rep z.2 < k * s + s

theorem Compress_cols_iff {f : ℕ → ℝ} {N : ℕ} {w s : ℝ} {ks : List ℕ}
    (hf : ∀ m < N, 0 ≤ f m ∧ f m + w ≤ 1) (hs : 0 ≤ s) (htop : ∀ k ∈ ks, (k : ℝ) * s + s ≤ 1)
    {z : TwoTorus} :
    z ∈ Compress_cols ((List.range N).map f) w 0 s ks ↔
      (∃ m < N, f m < rep z.1 ∧ rep z.1 < f m + w) ∧ Compress_Y s ks z := by
  constructor
  · rintro ⟨b, hb, k, hk, h⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
    rw [List.mem_range] at hm
    have hk0 : (0 : ℝ) ≤ k * s := mul_nonneg (Nat.cast_nonneg k) hs
    obtain ⟨⟨x₁, x₂⟩, y₁, y₂⟩ :=
      (Compress_mem_rect (hf m hm).1 (hf m hm).2 (by linarith) (by linarith [htop k hk])).1 h
    exact ⟨⟨m, hm, x₁, x₂⟩, k, hk, by linarith, by linarith⟩
  · rintro ⟨⟨m, hm, x₁, x₂⟩, k, hk, y₁, y₂⟩
    have hk0 : (0 : ℝ) ≤ k * s := mul_nonneg (Nat.cast_nonneg k) hs
    refine ⟨f m, List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩, k, hk, ?_⟩
    rw [Compress_mem_rect (hf m hm).1 (hf m hm).2 (by linarith) (by linarith [htop k hk])]
    exact ⟨⟨x₁, x₂⟩, by linarith, by linarith⟩

theorem Compress_Y_add {s X : ℝ} {ks : List ℕ} {z : TwoTorus} :
    Compress_Y s ks (z + pt X 0) ↔ Compress_Y s ks z := by
  have : (z + pt X 0).2 = z.2 := by simp [pt]
  simp only [Compress_Y, this]

theorem Compress_Y_sub {s X : ℝ} {ks : List ℕ} {z : TwoTorus} :
    Compress_Y s ks (z - pt X 0) ↔ Compress_Y s ks z := by
  have : (z - pt X 0).2 = z.2 := by simp [pt]
  simp only [Compress_Y, this]

theorem Compress_rep_add {X : ℝ} {z : TwoTorus} (h₀ : 0 ≤ rep z.1 + X) (h₁ : rep z.1 + X < 1) :
    rep (z + pt X 0).1 = rep z.1 + X := by
  have : (z + pt X 0).1 = ((rep z.1 + X : ℝ) : UnitAddCircle) := by
    simp only [Prod.fst_add, pt, AddCircle.coe_add, coe_rep]
  rw [this, rep_coe_of_mem ⟨h₀, h₁⟩]

theorem Compress_rep_sub {X : ℝ} {z : TwoTorus} (h₀ : 0 ≤ rep z.1 - X) (h₁ : rep z.1 - X < 1) :
    rep (z - pt X 0).1 = rep z.1 - X := by
  have : (z - pt X 0).1 = ((rep z.1 - X : ℝ) : UnitAddCircle) := by
    simp only [Prod.fst_sub, pt, AddCircle.coe_sub, coe_rep]
  rw [this, rep_coe_of_mem ⟨h₀, h₁⟩]

theorem Compress_nat_lt {U : ℝ} (hU : 0 < U) {a b : ℕ} (h : (a : ℝ) * U < b * U) : a < b := by
  have : (a : ℝ) < b := lt_of_mul_lt_mul_right h hU.le
  exact_mod_cast this

/-- The parts before (`M` columns of width `U`) or after a round. -/
def Compress_gS (x₀ U v s : ℝ) (M : ℕ) (ks : List ℕ) : Set TwoTorus :=
  Compress_cols ((List.range M).map fun m : ℕ => x₀ + m * U + (U - v)) v 0 s ks

/-- The parts of the even columns. -/
def Compress_gA (x₀ U v s : ℝ) (N : ℕ) (ks : List ℕ) : Set TwoTorus :=
  Compress_cols ((List.range N).map fun m : ℕ => x₀ + 2 * m * U + (U - v)) v 0 s ks

/-- The material just to the left of the parts of the odd columns. -/
def Compress_gA' (x₀ U v s : ℝ) (N : ℕ) (ks : List ℕ) : Set TwoTorus :=
  Compress_cols ((List.range N).map fun m : ℕ => x₀ + 2 * m * U + (U - v) + (U - v)) v 0 s ks

/-- One round of the gathering. -/
def Compress_gΓ (x₀ U v s : ℝ) (N : ℕ) (ks : List ℕ) : TwoTorus → TwoTorus :=
  exchange (Compress_gA x₀ U v s N ks) (Compress_gA' x₀ U v s N ks) (pt (U - v) 0)

/-- One round of the gathering: the parts before the round go to the parts after it, and back off
the middle lines; the round is an involution. -/
theorem Compress_gather_round {x₀ U v s : ℝ} {N : ℕ} {ks : List ℕ} (hv : 0 < v)
    (h2v : 2 * v ≤ U) (hx₀ : 0 ≤ x₀) (hx₁ : x₀ + 2 * N * U ≤ 1) (hs : 0 ≤ s)
    (htop : ∀ k ∈ ks, (k : ℝ) * s + s ≤ 1) :
    (∀ z ∈ Compress_gS x₀ U v s (2 * N) ks,
        Compress_gΓ x₀ U v s N ks z ∈ Compress_gS x₀ (2 * U) (2 * v) s N ks) ∧
      (∀ z ∈ Compress_gS x₀ (2 * U) (2 * v) s N ks,
        (∀ m : ℕ, rep z.1 ≠ x₀ + m * (2 * U) + (2 * U - v)) →
          Compress_gΓ x₀ U v s N ks z ∈ Compress_gS x₀ U v s (2 * N) ks) ∧
      ∀ z, Compress_gΓ x₀ U v s N ks (Compress_gΓ x₀ U v s N ks z) = z := by
  have hU : 0 < U := by linarith
  have hNU : ∀ m < N, (m : ℝ) * U + U ≤ N * U := fun m hm => by
    have : ((m + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hm
    push_cast at this
    nlinarith
  have hm0 : ∀ m : ℕ, (0 : ℝ) ≤ m * U := fun m => mul_nonneg (Nat.cast_nonneg m) hU.le
  -- membership in the four families, by the horizontal position
  have iA : ∀ z, z ∈ Compress_gA x₀ U v s N ks ↔ (∃ m < N, x₀ + 2 * m * U + (U - v) < rep z.1 ∧
      rep z.1 < x₀ + 2 * m * U + (U - v) + v) ∧ Compress_Y s ks z := fun z =>
    Compress_cols_iff (fun m hm => ⟨by nlinarith [hm0 m], by nlinarith [hNU m hm, hm0 m]⟩) hs htop
  have iA' : ∀ z, z ∈ Compress_gA' x₀ U v s N ks ↔ (∃ m < N, x₀ + 2 * m * U + (U - v) + (U - v) <
      rep z.1 ∧ rep z.1 < x₀ + 2 * m * U + (U - v) + (U - v) + v) ∧ Compress_Y s ks z := fun z =>
    Compress_cols_iff (fun m hm => ⟨by nlinarith [hm0 m], by nlinarith [hNU m hm, hm0 m]⟩) hs htop
  have iS : ∀ z, z ∈ Compress_gS x₀ U v s (2 * N) ks ↔ (∃ m < 2 * N, x₀ + m * U + (U - v) <
      rep z.1 ∧ rep z.1 < x₀ + m * U + (U - v) + v) ∧ Compress_Y s ks z := fun z =>
    Compress_cols_iff (fun m hm => ⟨by nlinarith [hm0 m], by
      have : ((m + 1 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hm
      push_cast at this
      nlinarith⟩) hs htop
  have iS' : ∀ z, z ∈ Compress_gS x₀ (2 * U) (2 * v) s N ks ↔ (∃ m < N, x₀ + m * (2 * U) +
      (2 * U - 2 * v) < rep z.1 ∧ rep z.1 < x₀ + m * (2 * U) + (2 * U - 2 * v) + 2 * v) ∧
      Compress_Y s ks z := fun z =>
    Compress_cols_iff (fun m hm => ⟨by nlinarith [hm0 m], by nlinarith [hNU m hm, hm0 m]⟩) hs htop
  -- the even parts and the material to the left of the odd parts are disjoint
  have hd : ∀ z ∈ Compress_gA x₀ U v s N ks, z ∉ Compress_gA' x₀ U v s N ks := by
    intro z h h'
    obtain ⟨⟨m, -, a₁, a₂⟩, -⟩ := (iA z).1 h
    obtain ⟨⟨m', -, b₁, b₂⟩, -⟩ := (iA' z).1 h'
    have c₁ := Compress_nat_lt hU (a := 2 * m' + 1) (b := 2 * m + 1) (by push_cast; linarith)
    have c₂ := Compress_nat_lt hU (a := 2 * m) (b := 2 * m' + 2) (by push_cast; linarith)
    omega
  have hvA : ∀ z ∈ Compress_gA x₀ U v s N ks, z + pt (U - v) 0 ∈ Compress_gA' x₀ U v s N ks := by
    intro z h
    obtain ⟨⟨m, hm, a₁, a₂⟩, hY⟩ := (iA z).1 h
    have hx := rep_mem z.1
    have e := Compress_rep_add (X := U - v) (z := z) (by linarith [hx.1])
      (by nlinarith [hNU m hm, hm0 m])
    exact (iA' _).2 ⟨⟨m, hm, by rw [e]; linarith, by rw [e]; linarith⟩, Compress_Y_add.2 hY⟩
  have hvA' : ∀ z ∈ Compress_gA' x₀ U v s N ks, z - pt (U - v) 0 ∈ Compress_gA x₀ U v s N ks := by
    intro z h
    obtain ⟨⟨m, hm, a₁, a₂⟩, hY⟩ := (iA' z).1 h
    have hx := rep_mem z.1
    have e := Compress_rep_sub (X := U - v) (z := z) (by nlinarith [hm0 m]) (by linarith [hx.2])
    exact (iA _).2 ⟨⟨m, hm, by rw [e]; linarith, by rw [e]; linarith⟩, Compress_Y_sub.2 hY⟩
  refine ⟨fun z hz => ?_, fun z hz hl => ?_, Compress_ex_invol hvA hvA' hd⟩
  · obtain ⟨⟨m, hm, x₁, x₂⟩, hY⟩ := (iS z).1 hz
    obtain ⟨m', rfl | rfl⟩ : ∃ m', m = 2 * m' ∨ m = 2 * m' + 1 := ⟨m / 2, by omega⟩
    · -- an even part moves right by `U - v`
      have hA : z ∈ Compress_gA x₀ U v s N ks :=
        (iA z).2 ⟨⟨m', by omega, by push_cast at x₁; linarith, by push_cast at x₂; linarith⟩, hY⟩
      unfold Compress_gΓ
      rw [ex_left hA]
      obtain ⟨⟨m'', hm'', b₁, b₂⟩, hY'⟩ := (iA' _).1 (hvA z hA)
      refine (iS' _).2 ⟨⟨m'', hm'', by linarith, by linarith⟩, hY'⟩
    · -- an odd part stays
      have nA : z ∉ Compress_gA x₀ U v s N ks := fun h => by
        obtain ⟨⟨m'', -, a₁, a₂⟩, -⟩ := (iA z).1 h
        push_cast at x₁ x₂
        have c₁ := Compress_nat_lt hU (a := 2 * m' + 1) (b := 2 * m'' + 1) (by push_cast; linarith)
        have c₂ := Compress_nat_lt hU (a := 2 * m'') (b := 2 * m' + 2) (by push_cast; linarith)
        omega
      have nA' : z ∉ Compress_gA' x₀ U v s N ks := fun h => by
        obtain ⟨⟨m'', -, a₁, a₂⟩, -⟩ := (iA' z).1 h
        push_cast at x₁ x₂
        have c₁ := Compress_nat_lt hU (a := 2 * m') (b := 2 * m'') (by push_cast; linarith)
        have c₂ := Compress_nat_lt hU (a := 2 * m'' + 1) (b := 2 * m' + 2) (by push_cast; linarith)
        omega
      unfold Compress_gΓ
      rw [ex_none nA nA']
      push_cast at x₁ x₂
      exact (iS' z).2 ⟨⟨m', by omega, by linarith, by linarith⟩, hY⟩
  · obtain ⟨⟨m', hm', x₁, x₂⟩, hY⟩ := (iS' z).1 hz
    have hne := hl m'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- the left half goes back to the even part
      have hA' : z ∈ Compress_gA' x₀ U v s N ks :=
        (iA' z).2 ⟨⟨m', hm', by linarith, by linarith⟩, hY⟩
      have nA : z ∉ Compress_gA x₀ U v s N ks := fun h => hd z h hA'
      unfold Compress_gΓ
      rw [ex_right nA hA']
      obtain ⟨⟨m'', hm'', b₁, b₂⟩, hY'⟩ := (iA _).1 (hvA' z hA')
      exact (iS _).2 ⟨⟨2 * m'', by omega, by push_cast; linarith, by push_cast; linarith⟩, hY'⟩
    · -- the right half is the odd part
      have nA : z ∉ Compress_gA x₀ U v s N ks := fun h => by
        obtain ⟨⟨m'', -, a₁, a₂⟩, -⟩ := (iA z).1 h
        have c₁ := Compress_nat_lt hU (a := 2 * m' + 1) (b := 2 * m'' + 1) (by push_cast; linarith)
        have c₂ := Compress_nat_lt hU (a := 2 * m'') (b := 2 * m' + 2) (by push_cast; linarith)
        omega
      have nA' : z ∉ Compress_gA' x₀ U v s N ks := fun h => by
        obtain ⟨⟨m'', -, a₁, a₂⟩, -⟩ := (iA' z).1 h
        have c₁ := Compress_nat_lt hU (a := 2 * m') (b := 2 * m'') (by push_cast; linarith)
        have c₂ := Compress_nat_lt hU (a := 2 * m'' + 1) (b := 2 * m' + 2) (by push_cast; linarith)
        omega
      unfold Compress_gΓ
      rw [ex_none nA nA']
      exact (iS z).2 ⟨⟨2 * m' + 1, by omega, by push_cast; linarith, by push_cast; linarith⟩, hY⟩

end TwoThirds
