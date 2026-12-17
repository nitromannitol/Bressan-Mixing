import TwoThirds.CollectParts

/-!
# Lemma 2.2(b), part 3: the collection and `lemma_2_2_b_of_a`

The proof of the paper (`.tex` line 183): the tiles of `T` are collected into the lower left
dyadic square of side `2^{clog 4 |T|}` (`Collect_col`), permuted there by (a), and the collection
is undone (`lemma_2_2_b_of_a`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus)

/-- Cauchy–Schwarz for four terms. -/
theorem Collect_sqrt4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √a + √b + √c + √d ≤ 2 * √(a + b + c + d) := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 := Real.sq_sqrt hc
  have h4 := Real.sq_sqrt hd
  have hs : 0 ≤ √a + √b + √c + √d := by positivity
  calc √a + √b + √c + √d = √((√a + √b + √c + √d) ^ 2) := (Real.sqrt_sq hs).symm
    _ ≤ √(4 * (a + b + c + d)) := Real.sqrt_le_sqrt (by
        nlinarith [sq_nonneg (√a - √b), sq_nonneg (√a - √c), sq_nonneg (√a - √d),
          sq_nonneg (√b - √c), sq_nonneg (√b - √d), sq_nonneg (√c - √d)])
    _ = 2 * √(a + b + c + d) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]

/-- `t ≤ 4^{clog 4 t} < 4 t` for `t ≥ 1`. -/
theorem Collect_clog {t : ℕ} (ht : 1 ≤ t) : t ≤ 4 ^ Nat.clog 4 t ∧ 4 ^ Nat.clog 4 t < 4 * t := by
  have hle := Nat.le_pow_clog (b := 4) (by norm_num) t
  refine ⟨hle, ?_⟩
  rcases Nat.lt_or_ge 1 t with h | h
  · have hlt := Nat.pow_pred_clog_lt_self (b := 4) (by norm_num) h
    have hc : 0 < Nat.clog 4 t := by
      by_contra h0
      rw [Nat.le_zero.1 (not_lt.1 h0), pow_zero] at hle
      omega
    obtain ⟨c', hc'⟩ : ∃ c', Nat.clog 4 t = c' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc).symm⟩
    have h4 : 4 ^ c' < t := by simpa [hc'] using hlt
    rw [hc', pow_succ]
    omega
  · have : t = 1 := by omega
    subst this
    simp

variable {x y S : ℝ} {n : ℕ}

/-- The values of the exchange of two squares of tiles. -/
theorem Collect_bsw_spec {a₁ a₂ δ₁ δ₂ d : ℕ} (hb₁ : a₁ + δ₁ + d ≤ 2 ^ n)
    (hb₂ : a₂ + δ₂ + d ≤ 2 ^ n) (hd : d ≤ δ₁ ∨ d ≤ δ₂) (ι : Collect_Idx n) :
    (Collect_inSq a₁ a₂ d ι ∧ ((Collect_bsw hb₁ hb₂ hd ι).1 : ℕ) = ι.1 + δ₁ ∧
        ((Collect_bsw hb₁ hb₂ hd ι).2 : ℕ) = ι.2 + δ₂) ∨
      (¬ Collect_inSq a₁ a₂ d ι ∧ Collect_inSq (a₁ + δ₁) (a₂ + δ₂) d ι ∧
        ((Collect_bsw hb₁ hb₂ hd ι).1 : ℕ) + δ₁ = ι.1 ∧
        ((Collect_bsw hb₁ hb₂ hd ι).2 : ℕ) + δ₂ = ι.2) ∨
      (¬ Collect_inSq a₁ a₂ d ι ∧ ¬ Collect_inSq (a₁ + δ₁) (a₂ + δ₂) d ι ∧
        ((Collect_bsw hb₁ hb₂ hd ι).1 : ℕ) = ι.1 ∧ ((Collect_bsw hb₁ hb₂ hd ι).2 : ℕ) = ι.2) := by
  rw [Collect_bsw, Function.Involutive.coe_toPerm]
  by_cases hA : Collect_inSq a₁ a₂ d ι
  · exact Or.inl ⟨hA, Collect_bswF_A hb₁ hb₂ hA⟩
  by_cases hB : Collect_inSq (a₁ + δ₁) (a₂ + δ₂) d ι
  · exact Or.inr (Or.inl ⟨hA, hB, Collect_bswF_B hA hB⟩)
  · rw [Collect_bswF_N hA hB]
    exact Or.inr (Or.inr ⟨hA, hB, rfl, rfl⟩)

/-- `|s| = |s ∩ P| + |s \ P|`. -/
theorem Collect_card_split {α : Type*} (P : α → Prop) [DecidablePred P] (s : Finset α) :
    (s.filter P).card + (s.filter fun a => ¬ P a).card = s.card :=
  Finset.filter_card_add_filter_neg_card_eq_card P

/-- The conclusion of `Collect_Good_sub` (Lemma 2.2(a) on dyadic sub-squares) with constant `Ca`. -/
def Collect_SubP (Ca : ℝ) : Prop :=
  ∀ {x y S : ℝ} {n p₁ p₂ j : ℕ} (σ : Equiv.Perm (Collect_Idx n)), 0 < S → S ≤ 1 →
    p₁ + 2 ^ j ≤ 2 ^ n → p₂ + 2 ^ j ≤ 2 ^ n → (∀ ι, ¬ Collect_inSq p₁ p₂ (2 ^ j) ι → σ ι = ι) →
    Collect_Good x y S n p₁ p₂ (2 ^ j) (Ca * (j : ℝ) ^ 2 * (((2 ^ j : ℕ) : ℝ) * (S / 2 ^ n)) ^ 2) σ

/-- The tiles of `T`, in the square `(p, 2^m)`, are moved into its lower left square of side `A`
by (a), when `|T| ≤ A²`. -/
theorem Collect_into (hS : 0 < S) (hS1 : S ≤ 1) {Ca : ℝ} (hsub : Collect_SubP Ca)
    {p₁ p₂ m A : ℕ} (T : Finset (Collect_Idx n)) (hp₁ : p₁ + 2 ^ m ≤ 2 ^ n)
    (hp₂ : p₂ + 2 ^ m ≤ 2 ^ n) (hA : A ≤ 2 ^ m) (hT : ∀ ι ∈ T, Collect_inSq p₁ p₂ (2 ^ m) ι)
    (hcard : T.card ≤ A ^ 2) :
    ∃ π, Collect_Good x y S n p₁ p₂ (2 ^ m)
        (Ca * (m : ℝ) ^ 2 * (((2 ^ m : ℕ) : ℝ) * (S / 2 ^ n)) ^ 2) π ∧
      ∀ ι ∈ T, Collect_inSq p₁ p₂ A (π ι) := by
  obtain ⟨σ, h1, h2⟩ := Collect_exists_perm_into
    (Finset.univ.filter fun ι : Collect_Idx n => Collect_inSq p₁ p₂ (2 ^ m) ι) _ T
    (Finset.univ.filter fun ι : Collect_Idx n => Collect_inSq p₁ p₂ A ι) rfl
    (fun ι h => Finset.mem_filter.2 ⟨Finset.mem_univ _, hT ι h⟩)
    (fun ι h => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.1 h).2
      unfold Collect_inSq at this ⊢
      omega⟩)
    (by rw [Collect_card_square (by omega) (by omega)]; exact hcard)
  exact ⟨σ, hsub σ hS hS1 hp₁ hp₂ fun ι hι => h1 ι fun h => hι (Finset.mem_filter.1 h).2,
    fun ι h => (Finset.mem_filter.1 (h2 ι h)).2⟩

/-- The cost in the case `c ≥ k` of the collection. -/
theorem Collect_cost_big {Ca C N P u s : ℝ} (hCa : 0 ≤ Ca) (hC : 0 ≤ C) (hCN : C ≤ N)
    (hN : 1 ≤ N) (hP : 0 ≤ P) (hPs : P ≤ 4 * s) :
    Ca * C ^ 2 * (P * u) ^ 2 ≤ (80 + 16 * Ca) * C * N ^ 2 * P * u ^ 2 * s := by
  have hCN2 : C ≤ N ^ 2 := by nlinarith
  have hs : 0 ≤ s := by linarith
  have h1 : C * P ≤ N ^ 2 * (4 * s) := mul_le_mul hCN2 hPs hP (sq_nonneg N)
  have hX : 0 ≤ Ca * C * P * u ^ 2 := mul_nonneg (mul_nonneg (mul_nonneg hCa hC) hP) (sq_nonneg u)
  have h2 := mul_le_mul_of_nonneg_left h1 hX
  have hY : 0 ≤ C * N ^ 2 * P * u ^ 2 * s :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC (sq_nonneg N)) hP) (sq_nonneg u)) hs
  nlinarith [mul_nonneg hCa hY]

/-- The cost in the case `c < k` of the collection: the four quarters, the four exchanges and (a)
on the square of side `2d`. -/
theorem Collect_cost_step {Ca k N L u D δ C s₁ s₂ s₃ s₄ s : ℝ} (hCa : 0 ≤ Ca) (hk : 0 ≤ k)
    (hN : 1 ≤ N) (hC : 0 ≤ C) (hCN : C ≤ N) (hu : 0 ≤ u) (hD : 0 ≤ D) (h2D : 2 * D ≤ L)
    (hDs : D ≤ 2 * s) (hδ : 0 ≤ δ) (hδL : δ ≤ L) (hsum : s₁ + s₂ + s₃ + s₄ ≤ 2 * s) :
    (80 + 16 * Ca) * k * N ^ 2 * L * u ^ 2 * s₁ + (80 + 16 * Ca) * k * N ^ 2 * L * u ^ 2 * s₂ +
      (80 + 16 * Ca) * k * N ^ 2 * L * u ^ 2 * s₃ + (80 + 16 * Ca) * k * N ^ 2 * L * u ^ 2 * s₄ +
      4 * (20 * (D * u) * (δ * u)) + Ca * C ^ 2 * (2 * D * u) ^ 2 ≤
      (80 + 16 * Ca) * (k + 1) * N ^ 2 * (2 * L) * u ^ 2 * s := by
  have hs : 0 ≤ s := by linarith
  have hL : 0 ≤ L := by linarith
  have hK : 0 ≤ 80 + 16 * Ca := by linarith
  have hA : 0 ≤ (80 + 16 * Ca) * k * N ^ 2 * L * u ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK hk) (sq_nonneg N)) hL) (sq_nonneg u)
  have e1 := mul_le_mul_of_nonneg_left hsum hA
  have e2 : D * δ ≤ 2 * s * L := mul_le_mul hDs hδL hδ (by linarith)
  have e2' := mul_le_mul_of_nonneg_left e2 (sq_nonneg u)
  have e3 : (2 * D) * (2 * D) ≤ L * (4 * s) := mul_le_mul h2D (by linarith) (by linarith) hL
  have hC2 : C ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hC hCN 2
  have e4 : C ^ 2 * ((2 * D) * (2 * D)) ≤ N ^ 2 * (L * (4 * s)) :=
    mul_le_mul hC2 e3 (mul_nonneg (by linarith) (by linarith)) (sq_nonneg N)
  have e4' := mul_le_mul_of_nonneg_left e4 (mul_nonneg hCa (sq_nonneg u))
  have hY : 0 ≤ L * u ^ 2 * s := mul_nonneg (mul_nonneg hL (sq_nonneg u)) hs
  have hN2 : 1 ≤ N ^ 2 := by nlinarith
  nlinarith [mul_nonneg hCa hY, mul_le_mul_of_nonneg_left hN2 hY,
    mul_le_mul_of_nonneg_left hN2 (mul_nonneg hCa hY)]

/-- `d = 2^{clog 4 t}`: `t ≤ d² ≤ 4t` and `d ≤ 2 √t`. -/
theorem Collect_D {t : ℕ} (ht : 1 ≤ t) :
    ((2 ^ Nat.clog 4 t : ℕ) : ℝ) ≤ 2 * √(t : ℝ) ∧ ((2 ^ Nat.clog 4 t : ℕ) : ℝ) ^ 2 ≤ 4 * t ∧
      (t : ℝ) ≤ ((2 ^ Nat.clog 4 t : ℕ) : ℝ) ^ 2 := by
  obtain ⟨h1, h2⟩ := Collect_clog ht
  have h4 : (2 ^ Nat.clog 4 t) ^ 2 = 4 ^ Nat.clog 4 t := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [← h4] at h1 h2
  have e1 : (t : ℝ) ≤ ((2 ^ Nat.clog 4 t : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
  have e2 : ((2 ^ Nat.clog 4 t : ℕ) : ℝ) ^ 2 ≤ 4 * t := by exact_mod_cast h2.le
  refine ⟨?_, e2, e1⟩
  have := Real.sqrt_le_sqrt e2
  rw [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_mul (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  exact this

/-- The statement of the collection at level `k`. -/
def Collect_ColP (x y S : ℝ) (n : ℕ) (Ca : ℝ) (k : ℕ) : Prop :=
  ∀ (p₁ p₂ : ℕ) (T : Finset (Collect_Idx n)), p₁ + 2 ^ k ≤ 2 ^ n → p₂ + 2 ^ k ≤ 2 ^ n →
    (∀ ι ∈ T, Collect_inSq p₁ p₂ (2 ^ k) ι) →
    ∃ π, Collect_Good x y S n p₁ p₂ (2 ^ k)
        ((80 + 16 * Ca) * (k : ℝ) * (n : ℝ) ^ 2 * ((2 ^ k : ℕ) : ℝ) * (S / 2 ^ n) ^ 2 *
          √(T.card : ℝ)) π ∧
      ∀ ι ∈ T, Collect_inSq p₁ p₂ (2 ^ Nat.clog 4 T.card) (π ι)

/-- A quarter of the square `(p, 2^{k+1})`, collected by the induction hypothesis. -/
theorem Collect_quarter (hS : 0 < S) {Ca : ℝ} {k : ℕ} (ih : Collect_ColP x y S n Ca k)
    {p₁ p₂ o₁ o₂ c : ℕ} (T : Finset (Collect_Idx n)) (ho₁ : o₁ ≤ 2 ^ k) (ho₂ : o₂ ≤ 2 ^ k)
    (hp₁ : p₁ + 2 ^ (k + 1) ≤ 2 ^ n) (hp₂ : p₂ + 2 ^ (k + 1) ≤ 2 ^ n)
    (hT : ∀ ι ∈ T, Collect_inSq (p₁ + o₁) (p₂ + o₂) (2 ^ k) ι) (hc : Nat.clog 4 T.card ≤ c) :
    ∃ π, Collect_Good x y S n p₁ p₂ (2 ^ (k + 1))
        ((80 + 16 * Ca) * (k : ℝ) * (n : ℝ) ^ 2 * ((2 ^ k : ℕ) : ℝ) * (S / 2 ^ n) ^ 2 *
          √(T.card : ℝ)) π ∧
      (∀ ι ∈ T, Collect_inSq (p₁ + o₁) (p₂ + o₂) (2 ^ c) (π ι)) ∧
      ∀ ι, ¬ Collect_inSq (p₁ + o₁) (p₂ + o₂) (2 ^ k) ι → π ι = ι := by
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  obtain ⟨π, hg, hm⟩ := ih (p₁ + o₁) (p₂ + o₂) T (by omega) (by omega) hT
  have hcc : 2 ^ Nat.clog 4 T.card ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc
  refine ⟨π, Collect_Good_mono hS hg (by omega) (by omega) (by omega) (by omega) le_rfl,
    fun ι h => ?_, hg.1⟩
  have := hm ι h
  unfold Collect_inSq at this ⊢
  omega

/-- Proves a four-way disjunction of linear facts by trying each disjunct with `omega`. -/
macro "collect_pick" : tactic =>
  `(tactic| first | (left; omega) | (right; left; omega) | (right; right; left; omega) |
    (right; right; right; omega))

/-- The step `c < k` of the collection, as in the paper (`.tex` line 183): the four quarters are
collected by the induction hypothesis into squares of side `d = 2^c`, these are moved into the
square `(p, 2d)` by four exchanges of Lemma 2.1, and (a) moves the tiles into the square `(p, d)`. -/
theorem Collect_col_step (hS : 0 < S) (hS1 : S ≤ 1) {Ca : ℝ} (hCa : 0 ≤ Ca)
    (hsub : Collect_SubP Ca) {k : ℕ} (ih : Collect_ColP x y S n Ca k) {p₁ p₂ : ℕ}
    (T : Finset (Collect_Idx n)) (hp₁ : p₁ + 2 ^ (k + 1) ≤ 2 ^ n) (hp₂ : p₂ + 2 ^ (k + 1) ≤ 2 ^ n)
    (hT : ∀ ι ∈ T, Collect_inSq p₁ p₂ (2 ^ (k + 1)) ι) (ht : 1 ≤ T.card)
    (hck : Nat.clog 4 T.card < k) :
    ∃ π, Collect_Good x y S n p₁ p₂ (2 ^ (k + 1))
        ((80 + 16 * Ca) * ((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * ((2 ^ (k + 1) : ℕ) : ℝ) *
          (S / 2 ^ n) ^ 2 * √(T.card : ℝ)) π ∧
      ∀ ι ∈ T, Collect_inSq p₁ p₂ (2 ^ Nat.clog 4 T.card) (π ι) := by
  obtain ⟨c, hc⟩ : ∃ c, Nat.clog 4 T.card = c := ⟨_, rfl⟩
  rw [hc] at hck ⊢
  have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have h2c : 2 ^ (c + 1) = 2 * 2 ^ c := by ring
  have hd2 : 2 * 2 ^ c ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show c + 1 ≤ k by omega)
    omega
  have hd1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  have hkn : k + 1 ≤ n := by
    by_contra h
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show n ≤ k by omega)
    have := Nat.one_le_two_pow (n := k)
    omega
  -- the four quarters
  have k1 := Collect_card_split (Collect_inSq p₁ p₂ (2 ^ k)) T
  set T₁ := T.filter (Collect_inSq p₁ p₂ (2 ^ k)) with eT₁
  set R₁ := T.filter (fun ι => ¬ Collect_inSq p₁ p₂ (2 ^ k) ι) with eR₁
  have k2 := Collect_card_split (Collect_inSq (p₁ + 2 ^ k) p₂ (2 ^ k)) R₁
  set T₂ := R₁.filter (Collect_inSq (p₁ + 2 ^ k) p₂ (2 ^ k)) with eT₂
  set R₂ := R₁.filter (fun ι => ¬ Collect_inSq (p₁ + 2 ^ k) p₂ (2 ^ k) ι) with eR₂
  have k3 := Collect_card_split (Collect_inSq p₁ (p₂ + 2 ^ k) (2 ^ k)) R₂
  set T₃ := R₂.filter (Collect_inSq p₁ (p₂ + 2 ^ k) (2 ^ k)) with eT₃
  set T₄ := R₂.filter (fun ι => ¬ Collect_inSq p₁ (p₂ + 2 ^ k) (2 ^ k) ι) with eT₄
  have m1 : ∀ ι ∈ T₁, Collect_inSq (p₁ + 0) (p₂ + 0) (2 ^ k) ι := fun ι h => by
    simpa using (Finset.mem_filter.1 h).2
  have m2 : ∀ ι ∈ T₂, Collect_inSq (p₁ + 2 ^ k) (p₂ + 0) (2 ^ k) ι := fun ι h => by
    simpa using (Finset.mem_filter.1 h).2
  have m3 : ∀ ι ∈ T₃, Collect_inSq (p₁ + 0) (p₂ + 2 ^ k) (2 ^ k) ι := fun ι h => by
    simpa using (Finset.mem_filter.1 h).2
  have m4 : ∀ ι ∈ T₄, Collect_inSq (p₁ + 2 ^ k) (p₂ + 2 ^ k) (2 ^ k) ι := fun ι h => by
    obtain ⟨h, a3⟩ := Finset.mem_filter.1 h
    obtain ⟨h, a2⟩ := Finset.mem_filter.1 h
    obtain ⟨h, a1⟩ := Finset.mem_filter.1 h
    have := hT ι h
    unfold Collect_inSq at this a1 a2 a3 ⊢
    omega
  have hcq : ∀ s : Finset (Collect_Idx n), s.card ≤ T.card → Nat.clog 4 s.card ≤ c :=
    fun s h => (Nat.clog_mono_right 4 h).trans hc.le
  obtain ⟨π₁, g₁, i₁, f₁⟩ := Collect_quarter hS ih T₁ (o₁ := 0) (o₂ := 0) (by omega) (by omega)
    hp₁ hp₂ m1 (hcq _ (by omega))
  obtain ⟨π₂, g₂, i₂, f₂⟩ := Collect_quarter hS ih T₂ (o₁ := 2 ^ k) (o₂ := 0) le_rfl
    (by omega) hp₁ hp₂ m2 (hcq _ (by omega))
  obtain ⟨π₃, g₃, i₃, f₃⟩ := Collect_quarter hS ih T₃ (o₁ := 0) (o₂ := 2 ^ k) (by omega)
    le_rfl hp₁ hp₂ m3 (hcq _ (by omega))
  obtain ⟨π₄, g₄, i₄, f₄⟩ := Collect_quarter hS ih T₄ (o₁ := 2 ^ k) (o₂ := 2 ^ k) le_rfl
    le_rfl hp₁ hp₂ m4 (hcq _ (by omega))
  -- the four exchanges
  have hdδ : 2 ^ c ≤ 2 ^ k - 2 ^ c := by omega
  have hb₁ : p₁ + 2 ^ c + (2 ^ k - 2 ^ c) + 2 ^ c ≤ 2 ^ n := by omega
  have hb₂ : p₂ + 0 + 2 ^ c ≤ 2 ^ n := by omega
  have hb₃ : p₂ + 2 ^ k + 0 + 2 ^ c ≤ 2 ^ n := by omega
  have hb₄ : p₁ + 0 + 2 ^ c ≤ 2 ^ n := by omega
  have hb₅ : p₂ + 2 ^ c + (2 ^ k - 2 ^ c) + 2 ^ c ≤ 2 ^ n := by omega
  have hb₆ : p₁ + 2 ^ c + 0 + 2 ^ c ≤ 2 ^ n := by omega
  have g₅ := Collect_Good_h (x := x) (y := y) hS hS1 (p₁ := p₁) (p₂ := p₂) (L := 2 ^ (k + 1))
    hd1 hdδ hb₁ hb₂ (by omega) (by omega) (by omega) (by omega)
  have g₆ := Collect_Good_h (x := x) (y := y) hS hS1 (p₁ := p₁) (p₂ := p₂) (L := 2 ^ (k + 1))
    hd1 hdδ hb₁ hb₃ (by omega) (by omega) (by omega) (by omega)
  have g₇ := Collect_Good_v (x := x) (y := y) hS hS1 (p₁ := p₁) (p₂ := p₂) (L := 2 ^ (k + 1))
    hd1 hdδ hb₄ hb₅ (by omega) (by omega) (by omega) (by omega)
  have g₈ := Collect_Good_v (x := x) (y := y) hS hS1 (p₁ := p₁) (p₂ := p₂) (L := 2 ^ (k + 1))
    hd1 hdδ hb₆ hb₅ (by omega) (by omega) (by omega) (by omega)
  have G := Collect_Good_mul hS hS1 (Collect_Good_mul hS hS1 (Collect_Good_mul hS hS1
    (Collect_Good_mul hS hS1 (Collect_Good_mul hS hS1 (Collect_Good_mul hS hS1
    (Collect_Good_mul hS hS1 g₁ g₂) g₃) g₄) g₅) g₆) g₇) g₈
  -- after the exchanges, the tiles of `T` lie in the square `(p, 2d)`
  obtain ⟨πm, Gm, hm⟩ : ∃ πm, Collect_Good x y S n p₁ p₂ (2 ^ (k + 1)) _ πm ∧
      ∀ ι ∈ T, Collect_inSq p₁ p₂ (2 ^ (c + 1)) (πm ι) := ⟨_, G, fun ι hι => by
    simp only [Equiv.Perm.mul_apply]
    have P0 : Collect_inSq p₁ p₂ (2 ^ c) (π₄ (π₃ (π₂ (π₁ ι)))) ∨
        Collect_inSq (p₁ + 2 ^ k) p₂ (2 ^ c) (π₄ (π₃ (π₂ (π₁ ι)))) ∨
        Collect_inSq p₁ (p₂ + 2 ^ k) (2 ^ c) (π₄ (π₃ (π₂ (π₁ ι)))) ∨
        Collect_inSq (p₁ + 2 ^ k) (p₂ + 2 ^ k) (2 ^ c) (π₄ (π₃ (π₂ (π₁ ι)))) := by
      by_cases q1 : Collect_inSq p₁ p₂ (2 ^ k) ι
      · have a := i₁ ι (Finset.mem_filter.2 ⟨hι, q1⟩)
        rw [f₂ (π₁ ι) (by unfold Collect_inSq at a ⊢; omega),
          f₃ (π₁ ι) (by unfold Collect_inSq at a ⊢; omega),
          f₄ (π₁ ι) (by unfold Collect_inSq at a ⊢; omega)]
        unfold Collect_inSq at a ⊢
        collect_pick
      by_cases q2 : Collect_inSq (p₁ + 2 ^ k) p₂ (2 ^ k) ι
      · have a := i₂ ι (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hι, q1⟩, q2⟩)
        rw [f₁ ι (by unfold Collect_inSq at q1 ⊢; omega),
          f₃ (π₂ ι) (by unfold Collect_inSq at a ⊢; omega),
          f₄ (π₂ ι) (by unfold Collect_inSq at a ⊢; omega)]
        unfold Collect_inSq at a ⊢
        collect_pick
      by_cases q3 : Collect_inSq p₁ (p₂ + 2 ^ k) (2 ^ k) ι
      · have a := i₃ ι
          (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hι, q1⟩, q2⟩, q3⟩)
        rw [f₁ ι (by unfold Collect_inSq at q1 ⊢; omega),
          f₂ ι (by unfold Collect_inSq at q2 ⊢; omega),
          f₄ (π₃ ι) (by unfold Collect_inSq at a ⊢; omega)]
        unfold Collect_inSq at a ⊢
        collect_pick
      · have a := i₄ ι
          (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hι, q1⟩, q2⟩, q3⟩)
        rw [f₁ ι (by unfold Collect_inSq at q1 ⊢; omega),
          f₂ ι (by unfold Collect_inSq at q2 ⊢; omega),
          f₃ ι (by unfold Collect_inSq at q3 ⊢; omega)]
        unfold Collect_inSq at a ⊢
        collect_pick
    generalize π₄ (π₃ (π₂ (π₁ ι))) = κ₀ at P0 ⊢
    have s₁ := Collect_bsw_spec hb₁ hb₂ (Or.inl hdδ) κ₀
    generalize (Collect_bsw hb₁ hb₂ (Or.inl hdδ)) κ₀ = κ₁ at s₁ ⊢
    have P1 : Collect_inSq p₁ p₂ (2 ^ c) κ₁ ∨ Collect_inSq (p₁ + 2 ^ c) p₂ (2 ^ c) κ₁ ∨
        Collect_inSq p₁ (p₂ + 2 ^ k) (2 ^ c) κ₁ ∨
        Collect_inSq (p₁ + 2 ^ k) (p₂ + 2 ^ k) (2 ^ c) κ₁ := by
      rcases P0 with h | h | h | h <;>
        rcases s₁ with ⟨hA, e1, e2⟩ | ⟨hA, hB, e1, e2⟩ | ⟨hA, hB, e1, e2⟩ <;>
        unfold Collect_inSq at * <;> collect_pick
    clear P0 s₁
    have s₂ := Collect_bsw_spec hb₁ hb₃ (Or.inl hdδ) κ₁
    generalize (Collect_bsw hb₁ hb₃ (Or.inl hdδ)) κ₁ = κ₂ at s₂ ⊢
    have P2 : Collect_inSq p₁ p₂ (2 ^ c) κ₂ ∨ Collect_inSq (p₁ + 2 ^ c) p₂ (2 ^ c) κ₂ ∨
        Collect_inSq p₁ (p₂ + 2 ^ k) (2 ^ c) κ₂ ∨
        Collect_inSq (p₁ + 2 ^ c) (p₂ + 2 ^ k) (2 ^ c) κ₂ := by
      rcases P1 with h | h | h | h <;>
        rcases s₂ with ⟨hA, e1, e2⟩ | ⟨hA, hB, e1, e2⟩ | ⟨hA, hB, e1, e2⟩ <;>
        unfold Collect_inSq at * <;> collect_pick
    clear P1 s₂
    have s₃ := Collect_bsw_spec hb₄ hb₅ (Or.inr hdδ) κ₂
    generalize (Collect_bsw hb₄ hb₅ (Or.inr hdδ)) κ₂ = κ₃ at s₃ ⊢
    have P3 : Collect_inSq p₁ p₂ (2 ^ c) κ₃ ∨ Collect_inSq (p₁ + 2 ^ c) p₂ (2 ^ c) κ₃ ∨
        Collect_inSq p₁ (p₂ + 2 ^ c) (2 ^ c) κ₃ ∨
        Collect_inSq (p₁ + 2 ^ c) (p₂ + 2 ^ k) (2 ^ c) κ₃ := by
      rcases P2 with h | h | h | h <;>
        rcases s₃ with ⟨hA, e1, e2⟩ | ⟨hA, hB, e1, e2⟩ | ⟨hA, hB, e1, e2⟩ <;>
        unfold Collect_inSq at * <;> collect_pick
    clear P2 s₃
    have s₄ := Collect_bsw_spec hb₆ hb₅ (Or.inr hdδ) κ₃
    generalize (Collect_bsw hb₆ hb₅ (Or.inr hdδ)) κ₃ = κ₄ at s₄ ⊢
    rcases P3 with h | h | h | h <;>
      rcases s₄ with ⟨hA, e1, e2⟩ | ⟨hA, hB, e1, e2⟩ | ⟨hA, hB, e1, e2⟩ <;>
      unfold Collect_inSq at * <;> omega⟩
  -- (a) on the square `(p, 2d)`
  have h4 : (2 ^ c) ^ 2 = 4 ^ c := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  obtain ⟨hle, -⟩ := Collect_clog ht
  rw [hc] at hle
  obtain ⟨σ, Gσ, hσ⟩ := Collect_into (x := x) (y := y) hS hS1 hsub (T.image πm) (m := c + 1)
    (A := 2 ^ c) (p₁ := p₁) (p₂ := p₂) (by omega) (by omega) (by omega)
    (fun ι' h => by
      obtain ⟨ι, hι, rfl⟩ := Finset.mem_image.1 h
      exact hm ι hι)
    (Finset.card_image_le.trans (by rw [h4]; exact hle))
  refine ⟨σ * πm, Collect_Good_mono hS (Collect_Good_mul hS hS1 Gm
    (Collect_Good_mono hS Gσ le_rfl (by omega) le_rfl (by omega) le_rfl)) le_rfl le_rfl le_rfl
    le_rfl ?_, fun ι hι => hσ _ (Finset.mem_image_of_mem _ hι)⟩
  -- the cost
  obtain ⟨hD, -, -⟩ := Collect_D ht
  rw [hc] at hD
  have hsum := Collect_sqrt4 (Nat.cast_nonneg (α := ℝ) T₁.card) (Nat.cast_nonneg (α := ℝ) T₂.card)
    (Nat.cast_nonneg (α := ℝ) T₃.card) (Nat.cast_nonneg (α := ℝ) T₄.card)
  have hsumt : (T₁.card : ℝ) + T₂.card + T₃.card + T₄.card = T.card := by
    exact_mod_cast (by omega : T₁.card + T₂.card + T₃.card + T₄.card = T.card)
  rw [hsumt] at hsum
  have key := Collect_cost_step (Ca := Ca) (k := (k : ℝ)) (N := (n : ℝ))
    (L := ((2 ^ k : ℕ) : ℝ)) (u := S / 2 ^ n) (D := ((2 ^ c : ℕ) : ℝ))
    (δ := ((2 ^ k - 2 ^ c : ℕ) : ℝ)) (C := ((c + 1 : ℕ) : ℝ)) hCa (Nat.cast_nonneg k)
    (by exact_mod_cast (by omega : 1 ≤ n)) (Nat.cast_nonneg _)
    (by exact_mod_cast (by omega : c + 1 ≤ n)) (by positivity) (Nat.cast_nonneg _)
    (by exact_mod_cast hd2) hD (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le _ _) hsum
  have hk1 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by rw [h2k]; norm_num
  have hc1 : ((2 ^ (c + 1) : ℕ) : ℝ) = 2 * ((2 ^ c : ℕ) : ℝ) := by rw [h2c]; norm_num
  rw [hk1, hc1, Nat.cast_add_one k]
  linarith [key]

end TwoThirds
