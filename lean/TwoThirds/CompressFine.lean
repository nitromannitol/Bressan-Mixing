import TwoThirds.CompressChase5

/-!
# Lemma 3.2: fine and coarse pieces (`.tex` line 368)

The gathering exchanges rectangles of height `t ≤ v` by Lemma 2.1; the parts it gathers are
followed as rectangles of height `s`, one per square. Off the horizontal lines at the multiples of
`t`, the two are the same (`Compress_rows_fine`, `Compress_cols_fine`), and so are the exchanges
(`Compress_ex_congr`). The vertical lines at `x₀ + n τ` are null too (`Compress_offX_ae`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- An exchange depends only on the membership of the point in its two sets. -/
theorem Compress_ex_congr {P Q P' Q' : Set TwoTorus} {v z : TwoTorus} (hP : z ∈ P ↔ z ∈ P')
    (hQ : z ∈ Q ↔ z ∈ Q') : exchange P Q v z = exchange P' Q' v z := by
  by_cases h1 : z ∈ P
  · rw [ex_left h1, ex_left (hP.1 h1)]
  by_cases h2 : z ∈ Q
  · rw [ex_right h1 h2, ex_right (mt hP.2 h1) (hQ.1 h2)]
  · rw [ex_none h1 h2, ex_none (mt hP.2 h1) (mt hQ.2 h2)]

/-- A multiple of `τ`, with `1 = 2^κ τ`, is one of the first `2^κ` modulo `1`. -/
theorem Compress_grid {τ : ℝ} {κ : ℕ} (hK : (2 : ℝ) ^ κ * τ = 1) (n : ℤ) :
    ∃ m : ℕ, m < 2 ^ κ ∧ ((n * τ : ℝ) : UnitAddCircle) = ((m * τ : ℝ) : UnitAddCircle) := by
  have hp : (0 : ℝ) < 2 ^ κ := by positivity
  have hB : 0 < τ := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_left h hp.le]
  obtain ⟨m', hm'⟩ : ∃ m' : ℤ, (m' : ℝ) * τ = Int.fract ((n : ℝ) * τ) :=
    ⟨n - ⌊(n : ℝ) * τ⌋ * 2 ^ κ, by
      rw [Int.fract]
      push_cast
      linear_combination (-(⌊(n : ℝ) * τ⌋ : ℝ)) * hK⟩
  have f0 := Int.fract_nonneg ((n : ℝ) * τ)
  have f1 := Int.fract_lt_one ((n : ℝ) * τ)
  have r0 : (0 : ℝ) ≤ m' := by
    by_contra h
    push Not at h
    nlinarith [mul_lt_mul_of_pos_right h hB]
  have r1 : (m' : ℝ) < 2 ^ κ := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_right h hB.le]
  have z0 : 0 ≤ m' := by exact_mod_cast r0
  have z1 : m' < 2 ^ κ := by exact_mod_cast r1
  refine ⟨m'.toNat, ?_, ?_⟩
  · have : ((2 ^ κ : ℕ) : ℤ) = 2 ^ κ := by push_cast; rfl
    omega
  · have hmR : ((m'.toNat : ℕ) : ℝ) = (m' : ℝ) := by exact_mod_cast Int.toNat_of_nonneg z0
    rw [hmR, hm', Int.fract, sub_eq_add_neg, ← Int.cast_neg, Compress_coe_add_int]

/-- The point `z` is off the vertical lines at `x₀ + n τ`. -/
def Compress_offX (x₀ τ : ℝ) (z : TwoTorus) : Prop :=
  ∀ n : ℤ, z.1 ≠ ((x₀ + n * τ : ℝ) : UnitAddCircle)

theorem Compress_offX_ae {x₀ τ : ℝ} {κ : ℕ} (hK : (2 : ℝ) ^ κ * τ = 1) :
    ∀ᵐ z : TwoTorus, Compress_offX x₀ τ z := by
  refine ae_iff.2 (measure_mono_null ?_ (volume_lines
    ((Set.finite_Iio (2 ^ κ)).image fun m : ℕ => ((x₀ + m * τ : ℝ) : UnitAddCircle))
    Set.finite_empty))
  intro z hz
  simp only [mem_setOf_eq, Compress_offX, not_forall, not_not] at hz
  obtain ⟨n, hn⟩ := hz
  obtain ⟨m, hm, e⟩ := Compress_grid hK n
  refine Or.inl ⟨m, hm, ?_⟩
  show ((x₀ + m * τ : ℝ) : UnitAddCircle) = z.1
  rw [hn, AddCircle.coe_add, AddCircle.coe_add, e]

/-- Moves by multiples of `τ` keep the points off the lines. -/
theorem Compress_offX_add {x₀ τ : ℝ} {z v : TwoTorus} {m : ℤ}
    (hv : v.1 = ((m * τ : ℝ) : UnitAddCircle)) (hz : Compress_offX x₀ τ z) :
    Compress_offX x₀ τ (z + v) ∧ Compress_offX x₀ τ (z - v) := by
  constructor
  · intro n h
    rw [Prod.fst_add, hv] at h
    apply hz (n - m)
    rw [eq_sub_of_add_eq h, ← AddCircle.coe_sub]
    congr 1
    push_cast
    ring
  · intro n h
    rw [Prod.fst_sub, hv] at h
    apply hz (n + m)
    rw [eq_add_of_sub_eq h, ← AddCircle.coe_add]
    congr 1
    push_cast
    ring

theorem Compress_offX_ex {x₀ τ : ℝ} {P Q : Set TwoTorus} {v z : TwoTorus} {m : ℤ}
    (hv : v.1 = ((m * τ : ℝ) : UnitAddCircle)) (hz : Compress_offX x₀ τ z) :
    Compress_offX x₀ τ (exchange P Q v z) := by
  by_cases h1 : z ∈ P
  · rw [ex_left h1]
    exact (Compress_offX_add hv hz).1
  by_cases h2 : z ∈ Q
  · rw [ex_right h1 h2]
    exact (Compress_offX_add hv hz).2
  · rw [ex_none h1 h2]
    exact hz

theorem Compress_offB_ex' {B : ℝ} {P Q : Set TwoTorus} {v z : TwoTorus} (hv : v.2 = 0)
    (hz : Compress_offB B z) : Compress_offB B (exchange P Q v z) := by
  intro n h
  rw [Compress_ex_snd hv] at h
  exact hz n h

/-- Off the vertical lines, `rep z.1` is not `x₀ + n τ`. -/
theorem Compress_offX_rep {x₀ τ : ℝ} {z : TwoTorus} (hz : Compress_offX x₀ τ z) (n : ℕ) :
    rep z.1 ≠ x₀ + n * τ := by
  intro h
  apply hz n
  rw [← coe_rep z.1, h]
  all_goals norm_cast

/-! ## Fine pieces -/

/-- The indices of the pieces of height `t = s/N` of the rows `ks` of height `s`. -/
def Compress_fine (N K : ℕ) (ks : List ℕ) : List ℕ :=
  (List.range (K * N)).filter fun k => k / N ∈ ks

theorem Compress_fine_nodup (N K : ℕ) (ks : List ℕ) : (Compress_fine N K ks).Nodup :=
  (List.nodup_range (n := K * N)).filter _

theorem Compress_mem_fine {N K k : ℕ} {ks : List ℕ} :
    k ∈ Compress_fine N K ks ↔ k < K * N ∧ k / N ∈ ks := by
  simp [Compress_fine]

theorem Compress_fine_top {t : ℝ} {N K : ℕ} {ks : List ℕ} (ht : 0 < t)
    (hK : (K : ℝ) * (N * t) = 1) : ∀ k ∈ Compress_fine N K ks, (0 : ℝ) + k * t + t ≤ 1 := by
  intro k hk
  have h := (Compress_mem_fine.1 hk).1
  have : ((k + 1 : ℕ) : ℝ) ≤ ((K * N : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  nlinarith

/-- Off the lines at the multiples of `t`, the rows of height `s = N t` are their pieces of
height `t`. -/
theorem Compress_rows_fine {b w s t : ℝ} {N K : ℕ} {ks : List ℕ} (ht : 0 < t) (hN : 0 < N)
    (hs : s = N * t) (hb : 0 ≤ b) (hbw : b + w ≤ 1) (hK : (K : ℝ) * s = 1)
    (hlt : ∀ k ∈ ks, k < K) {z : TwoTorus} (hz : Compress_offB t z) :
    z ∈ Compress_rows b w 0 t (Compress_fine N K ks) ↔ z ∈ Compress_rows b w 0 s ks := by
  have hs0 : 0 < s := by rw [hs]; exact mul_pos (by exact_mod_cast hN) ht
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨-, hk2⟩ := Compress_mem_fine.1 hk
    refine ⟨k / N, hk2, Compress_rect_mono le_rfl le_rfl ?_ ?_ h⟩
    · have c : (((k / N) * N : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.div_mul_le_self k N
      push_cast at c
      rw [hs]
      nlinarith
    · have h1 := Nat.lt_mul_div_succ k hN
      have c : ((k + 1 : ℕ) : ℝ) ≤ ((N * (k / N + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at c
      rw [hs]
      nlinarith
  · rintro ⟨k', hk', h⟩
    have hk'K := hlt k' hk'
    have top : (0 : ℝ) + k' * s + s ≤ 1 := by
      have : ((k' + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hk'K
      push_cast at this
      nlinarith
    have hk0 : (0 : ℝ) ≤ k' * s := mul_nonneg (Nat.cast_nonneg k') hs0.le
    obtain ⟨⟨x₁, x₂⟩, y₁, y₂⟩ := (Compress_mem_rect hb hbw (by linarith) top).1 h
    have hq : 0 ≤ (rep z.2 - k' * s) / t := div_nonneg (by linarith) ht.le
    obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ⌊(rep z.2 - k' * s) / t⌋₊ := ⟨_, rfl⟩
    have i₁ : (i : ℝ) ≤ (rep z.2 - k' * s) / t := by rw [hi]; exact Nat.floor_le hq
    have i₂ : (rep z.2 - k' * s) / t < i + 1 := by rw [hi]; exact Nat.lt_floor_add_one _
    rw [le_div_iff₀ ht] at i₁
    rw [div_lt_iff₀ ht] at i₂
    have hne : (i : ℝ) * t ≠ rep z.2 - k' * s := by
      intro e
      apply hz ((k' * N + i : ℕ) : ℤ)
      rw [← coe_rep z.2]
      congr 1
      push_cast
      rw [hs] at e
      linarith
    have i₃ : (i : ℝ) * t < rep z.2 - k' * s := lt_of_le_of_ne i₁ hne
    have hiN : i < N := by
      have : (i : ℝ) < N := by
        have : (i : ℝ) * t < N * t := by rw [← hs]; linarith
        exact lt_of_mul_lt_mul_right this ht.le
      exact_mod_cast this
    have hkK : k' * N + i < K * N := by
      have := Nat.mul_le_mul_right N (show k' + 1 ≤ K by omega)
      rw [add_one_mul] at this
      omega
    have hdiv : (k' * N + i) / N = k' := by
      rw [add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hiN, zero_add]
    refine ⟨k' * N + i, Compress_mem_fine.2 ⟨hkK, by rw [hdiv]; exact hk'⟩, ?_⟩
    have hkt : (0 : ℝ) ≤ 0 + ((k' * N + i : ℕ) : ℝ) * t := by positivity
    have hiN' : (i : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hiN
    have htop' : (0 : ℝ) + ((k' * N + i : ℕ) : ℝ) * t + t ≤ 1 := by
      push_cast
      rw [hs] at top
      nlinarith [mul_le_mul_of_nonneg_right hiN' ht.le]
    rw [Compress_mem_rect hb hbw hkt htop']
    push_cast
    rw [hs] at i₂ i₃
    exact ⟨⟨x₁, x₂⟩, by nlinarith, by nlinarith⟩

theorem Compress_cols_fine {bs : List ℝ} {w s t : ℝ} {N K : ℕ} {ks : List ℕ} (ht : 0 < t)
    (hN : 0 < N) (hs : s = N * t) (hbs : ∀ b ∈ bs, 0 ≤ b ∧ b + w ≤ 1) (hK : (K : ℝ) * s = 1)
    (hlt : ∀ k ∈ ks, k < K) {z : TwoTorus} (hz : Compress_offB t z) :
    z ∈ Compress_cols bs w 0 t (Compress_fine N K ks) ↔ z ∈ Compress_cols bs w 0 s ks := by
  unfold Compress_cols
  simp only [mem_setOf_eq]
  exact exists_congr fun b => ⟨fun ⟨hb, h⟩ => ⟨hb, (Compress_rows_fine ht hN hs (hbs b hb).1
    (hbs b hb).2 hK hlt hz).1 h⟩, fun ⟨hb, h⟩ => ⟨hb, (Compress_rows_fine ht hN hs (hbs b hb).1
    (hbs b hb).2 hK hlt hz).2 h⟩⟩

end TwoThirds
