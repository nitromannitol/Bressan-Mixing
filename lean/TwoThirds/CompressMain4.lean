import TwoThirds.CompressMain3

/-!
# Lemma 3.2 (`l.compress`, `.tex` lines 359-369)

`lemma_3_2`: if `s ≤ 4 (q + q')` (`.tex` line 364), the direct case `lemma_3_2_direct`; otherwise
the construction `Compress_route` with `w' = w/2`, `B = 2^β w'` the least power of two with
`B ≥ 2 max(q, q')` (so `B < 4 (q + q') < s`), `s = 2^σ B`, `H = 2^η B`, `1 = 2^κ B`, and the gathering
pieces of height `2^γ w' ∈ (d, 2d]`. Its cost is at most `160 (q + q') + 280 σ B + 1320 B`, and it
crosses each column `2σ ≤ 2Λ` times.

The packing also acts on ℛᶜ, where it is undone; the construction of tex 366
restricted to ℛ is unchanged.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- The thirteen ends of the intervals of σ are on the grid `x₀ + τ ℤ`. -/
theorem Compress_grid13 {l d₀ d d' g ρ τ α₀ c : ℝ} {n₀ n n' cg k : ℕ}
    (f₀ : d₀ = n₀ * τ) (f : d = n * τ) (f' : d' = n' * τ) (eg : g = 2 ^ cg * τ)
    (eρ : ρ = 2 ^ (k + 25) * τ) (hα₀def : α₀ = l + 4 * (d₀ + d + g) + g)
    (hcdef : c = l + ρ / 2 + 4 * (d + d' + g) + g - α₀) :
    ∀ b ∈ [l - d, l, l + d, α₀ - g - 2 * d, α₀ - g - 2 * d + d, α₀ - g - 2 * d + 2 * d,
      l + ρ / 2 - 2 * d - d', l + ρ / 2 - 2 * d - d' + d, l + ρ / 2 + d + d',
      l + ρ / 2 + d + d' + d, α₀ - g - 2 * d + c, α₀ - g - 2 * d + c + d,
      α₀ - g - 2 * d + c + 2 * d], ∃ m : ℤ, b = α₀ - g - ρ / 2 / 32 + m * τ := by
  subst hcdef
  subst hα₀def
  subst f₀ f f' eg eρ
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2 ^ (k + 19) - 4 * ((n₀ : ℤ) + n + 2 ^ cg) - n, by push_cast; ring⟩
  · exact ⟨2 ^ (k + 19) - 4 * ((n₀ : ℤ) + n + 2 ^ cg), by push_cast; ring⟩
  · exact ⟨2 ^ (k + 19) - 4 * ((n₀ : ℤ) + n + 2 ^ cg) + n, by push_cast; ring⟩
  · exact ⟨2 ^ (k + 19) - 2 * n, by push_cast; ring⟩
  · exact ⟨2 ^ (k + 19) - n, by push_cast; ring⟩
  · exact ⟨2 ^ (k + 19), by push_cast; ring⟩
  · exact ⟨2 ^ (k + 19) - 4 * ((n₀ : ℤ) + n + 2 ^ cg) + 2 ^ (k + 24) - 2 * n - n', by
      push_cast; ring⟩
  · exact ⟨2 ^ (k + 19) - 4 * ((n₀ : ℤ) + n + 2 ^ cg) + 2 ^ (k + 24) - n - n', by
      push_cast; ring⟩
  · exact ⟨2 ^ (k + 19) - 4 * ((n₀ : ℤ) + n + 2 ^ cg) + 2 ^ (k + 24) + n + n', by
      push_cast; ring⟩
  · exact ⟨2 ^ (k + 19) - 4 * ((n₀ : ℤ) + n + 2 ^ cg) + 2 ^ (k + 24) + 2 * n + n', by
      push_cast; ring⟩
  · exact ⟨2 ^ (k + 19) - 2 * n + 2 ^ (k + 24) + 4 * ((n : ℤ) + n' + 2 ^ cg) -
      4 * ((n₀ : ℤ) + n + 2 ^ cg), by push_cast; ring⟩
  · exact ⟨2 ^ (k + 19) - n + 2 ^ (k + 24) + 4 * ((n : ℤ) + n' + 2 ^ cg) -
      4 * ((n₀ : ℤ) + n + 2 ^ cg), by push_cast; ring⟩
  · exact ⟨2 ^ (k + 19) + 2 ^ (k + 24) + 4 * ((n : ℤ) + n' + 2 ^ cg) -
      4 * ((n₀ : ℤ) + n + 2 ^ cg), by push_cast; ring⟩

set_option maxHeartbeats 400000 in
/-- The construction in the case `4 (q + q') < s`, at cost at most `6560 (q + q') Λ`. -/
theorem Compress_nondirect (k t : ℕ) (hk : 2 ≤ k) {l d₀ d d' : ℝ} (h₀ : IsHalfWidth k t d₀)
    (h₁ : IsHalfWidth k t d) (h₂ : IsHalfWidth k t d') (hd : 0 < d)
    (hl₀ : 0 ≤ l - Par.rho k t / 4) (hl₁ : l + Par.rho k t / 2 + Par.rho k t / 4 ≤ 1)
    (hnd : 4 * (4 * (d₀ + d + Par.g k t) + 4 * (d + d' + Par.g k t)) < Par.rho k t / 2 / 32) :
    ∃ vs : List VStep, (∀ s ∈ vs, s.Valid) ∧
      (∀ s ∈ vs, s.OffsetOk (Par.H k t) (Par.V k) (Par.e k t)) ∧
      (vs.map VStep.cost).sum ≤
        6560 * (4 * (d₀ + d + Par.g k t) + 4 * (d + d' + Par.g k t)) * (Par.Lambda k : ℝ) ∧
      vs.countP (VStep.across 0) ≤ 2 * Par.Lambda k ∧
      vs.countP (VStep.across 1) ≤ 2 * Par.Lambda k ∧
      Compress_Checkpoints k t l d₀ d d' vs ∧
      ∀ᵐ z, ∃ i : ℤ, compose (vs.flatMap (VStep.moves (Par.H k t)
          ![l + 4 * (d₀ + d + Par.g k t) + Par.g k t,
            l + Par.rho k t / 2 + 4 * (d + d' + Par.g k t) + Par.g k t])) z =
        up (i * Par.H k t) (compressTarget (Par.H k t) l (Par.rho k t / 2) d d' z) := by
  -- the unit `w'` and the integers
  obtain ⟨τ, hτdef⟩ : ∃ τ, τ = Par.w k t / 2 := ⟨_, rfl⟩
  have hτ : 0 < τ := by rw [hτdef]; exact Compress_w_pos k t
  have hpow : ∀ p q : ℕ, q ≤ p → (2 : ℝ) ^ p = 2 ^ (p - q) * 2 ^ q := fun p q h => by
    rw [← pow_add, Nat.sub_add_cancel h]
  have eρ : Par.rho k t = 2 ^ (k + 25) * τ := by rw [hτdef]; exact Compress_rho k t
  have eH : Par.H k t = 2 ^ (2 * k + 25) * τ := by rw [hτdef]; exact Compress_H k t
  obtain ⟨cg, hcg⟩ : ∃ cg, cg = Nat.clog 2 (400 * Par.Lambda k) := ⟨_, rfl⟩
  have eg : Par.g k t = 2 ^ cg * τ := by rw [hτdef, hcg]; rfl
  have hcg13 : 13 ≤ cg := by
    rw [hcg]
    by_contra h
    have := (Nat.clog_le_iff_le_pow (b := 2) (by norm_num)).1
      (by omega : Nat.clog 2 (400 * Par.Lambda k) ≤ 12)
    simp only [Par.Lambda] at this
    omega
  have hgR := Compress_g_le t hk
  obtain ⟨⟨i₀, e₀⟩, hd₀0, hd₀R⟩ := h₀
  obtain ⟨⟨i, e⟩, -, hdR⟩ := h₁
  obtain ⟨⟨i', e'⟩, hd'0, hd'R⟩ := h₂
  rw [← hτdef] at e₀ e e'
  have toN : ∀ (j : ℤ) (x : ℝ), x = j * τ → 0 ≤ x → ∃ m : ℕ, x = m * τ ∧ (m : ℤ) = j := by
    intro j x hx h0
    have hj : (0 : ℝ) ≤ j := by
      by_contra h
      have := mul_neg_of_neg_of_pos (not_le.1 h) hτ
      linarith
    have hj' : 0 ≤ j := by exact_mod_cast hj
    refine ⟨j.toNat, ?_, Int.toNat_of_nonneg hj'⟩
    rw [hx]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hj').symm
  obtain ⟨n₀, f₀, -⟩ := toN i₀ d₀ e₀ hd₀0
  obtain ⟨n, f, -⟩ := toN i d e hd.le
  obtain ⟨n', f', -⟩ := toN i' d' e' hd'0
  have hn : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    rw [this, Nat.cast_zero, zero_mul] at f
    linarith
  -- q, q' and B
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = 4 * (n₀ + n + 2 ^ cg) := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q' : ℕ, Q' = 4 * (n + n' + 2 ^ cg) := ⟨_, rfl⟩
  have rq : (Q : ℝ) * τ = 4 * (d₀ + d + Par.g k t) := by
    rw [hQ, f₀, f, eg]; push_cast; ring
  have rq' : (Q' : ℝ) * τ = 4 * (d + d' + Par.g k t) := by
    rw [hQ', f, f', eg]; push_cast; ring
  obtain ⟨β, hβ⟩ : ∃ β, β = Nat.clog 2 (2 * max Q Q') := ⟨_, rfl⟩
  have hβ1 : 2 * max Q Q' ≤ 2 ^ β := by
    rw [hβ]
    exact (Nat.clog_le_iff_le_pow (by norm_num)).1 le_rfl
  have hQ15 : 32768 ≤ Q := by
    have : 8192 ≤ 2 ^ cg :=
      calc (8192 : ℕ) = 2 ^ 13 := by norm_num
        _ ≤ 2 ^ cg := Nat.pow_le_pow_right (by norm_num) hcg13
    omega
  have hβ16 : 16 ≤ β := by
    by_contra h
    have : 2 ^ β ≤ 32768 :=
      calc 2 ^ β ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 32768 := by norm_num
    have := le_max_left Q Q'
    omega
  have hβ2 : 2 ^ β < 4 * (Q + Q') := by
    have h3 : ¬ (2 * max Q Q' ≤ 2 ^ (β - 1)) := fun h =>
      absurd ((Nat.clog_le_iff_le_pow (b := 2) (by norm_num)).2 h) (by omega)
    have h4 : 2 ^ β = 2 * 2 ^ (β - 1) := by
      rw [← pow_succ']; congr 1; omega
    have := max_le_add_of_nonneg (Nat.zero_le Q) (Nat.zero_le Q')
    omega
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 2 ^ β * τ := ⟨_, rfl⟩
  have hBq : 2 * (4 * (d₀ + d + Par.g k t)) ≤ B ∧ 2 * (4 * (d + d' + Par.g k t)) ≤ B := by
    have n1 : 2 * Q ≤ 2 ^ β := (Nat.mul_le_mul_left 2 (le_max_left Q Q')).trans hβ1
    have n2 : 2 * Q' ≤ 2 ^ β := (Nat.mul_le_mul_left 2 (le_max_right Q Q')).trans hβ1
    have a1 : ((2 * Q : ℕ) : ℝ) ≤ ((2 ^ β : ℕ) : ℝ) := by exact_mod_cast n1
    have a2 : ((2 * Q' : ℕ) : ℝ) ≤ ((2 ^ β : ℕ) : ℝ) := by exact_mod_cast n2
    push_cast at a1 a2
    have b1 := mul_le_mul_of_nonneg_right a1 hτ.le
    have b2 := mul_le_mul_of_nonneg_right a2 hτ.le
    rw [hBdef, ← rq, ← rq']
    constructor <;> linarith
  have hB4 : B < 4 * (4 * (d₀ + d + Par.g k t) + 4 * (d + d' + Par.g k t)) := by
    have a1 : ((2 ^ β : ℕ) : ℝ) < ((4 * (Q + Q') : ℕ) : ℝ) := by exact_mod_cast hβ2
    push_cast at a1
    have b1 := mul_lt_mul_of_pos_right a1 hτ
    rw [hBdef, ← rq, ← rq']
    linarith
  have hβk : β ≤ k + 19 := by
    have a1 : (2 : ℝ) ^ β * τ < 2 ^ (k + 19) * τ := by
      have : Par.rho k t / 2 / 32 = 2 ^ (k + 19) * τ := by
        rw [eρ]; ring
      linarith
    have a2 : (2 : ℝ) ^ β < 2 ^ (k + 19) := lt_of_mul_lt_mul_right a1 hτ.le
    by_contra h
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k + 19 ≤ β)
    linarith
  -- the pieces of the gathering
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = Nat.log 2 (2 * n) := ⟨_, rfl⟩
  have hγ1 : 2 ^ γ ≤ 2 * n := by rw [hγ]; exact Nat.pow_log_le_self 2 (by omega)
  have hγ2 : 2 * n < 2 ^ (γ + 1) := by rw [hγ]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hg0 : 0 ≤ Par.g k t := by rw [eg]; positivity
  have hnβ : 2 * n ≤ 2 ^ β := by
    have : (2 * (2 * d) : ℝ) ≤ B := by linarith [hBq.1, hd₀0, hg0]
    have h' : ((4 * n : ℕ) : ℝ) ≤ ((2 ^ β : ℕ) : ℝ) := by
      push_cast
      rw [hBdef, f] at this
      exact le_of_mul_le_mul_right (by linarith : (4 * (n : ℝ)) * τ ≤ 2 ^ β * τ) hτ
    have := (Nat.cast_le.1 h')
    omega
  have hγβ : γ ≤ β := by
    rw [hγ]
    exact (Nat.log_mono_right hnβ).trans (Nat.log_pow (by norm_num) _).le
  have hnk : 2 * n ≤ 2 ^ (2 * k + 24) :=
    hnβ.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- the facts on the line
  have hl : 0 ≤ l - d := by linarith
  obtain ⟨α₀, hα₀def⟩ : ∃ α₀, α₀ = l + 4 * (d₀ + d + Par.g k t) + Par.g k t := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = l + Par.rho k t / 2 + 4 * (d + d' + Par.g k t) + Par.g k t - α₀ :=
    ⟨_, rfl⟩
  have hedge : (![α₀, α₀ + c] : Fin 2 → ℝ) =
      ![l + 4 * (d₀ + d + Par.g k t) + Par.g k t,
        l + Par.rho k t / 2 + 4 * (d + d' + Par.g k t) + Par.g k t] := by
    rw [hα₀def, show l + 4 * (d₀ + d + Par.g k t) + Par.g k t + c =
      l + Par.rho k t / 2 + 4 * (d + d' + Par.g k t) + Par.g k t by rw [hcdef, hα₀def]; ring]
  have hρ0 : 0 < Par.rho k t := by rw [eρ]; positivity
  have hτ1 : (2 : ℝ) ^ (t + 3 * k + 25) * τ = 1 := by
    have h := Compress_N k t
    rw [eH] at h
    push_cast at h
    rw [← h]
    ring
  have hB0 : 0 < B := by rw [hBdef]; positivity
  have hbr : ∀ b ∈ [l - d, l, l + d, α₀ - Par.g k t - 2 * d, α₀ - Par.g k t - 2 * d + d,
      α₀ - Par.g k t - 2 * d + 2 * d, l + Par.rho k t / 2 - 2 * d - d',
      l + Par.rho k t / 2 - 2 * d - d' + d, l + Par.rho k t / 2 + d + d',
      l + Par.rho k t / 2 + d + d' + d, α₀ - Par.g k t - 2 * d + c,
      α₀ - Par.g k t - 2 * d + c + d, α₀ - Par.g k t - 2 * d + c + 2 * d],
      ∃ m : ℤ, b = α₀ - Par.g k t - Par.rho k t / 2 / 32 + m * τ :=
    Compress_grid13 f₀ f f' eg eρ hα₀def hcdef
  have hγ1r : (2 : ℝ) ^ γ ≤ 2 * n := by exact_mod_cast hγ1
  have hγ2r : (2 * n : ℝ) < 2 * 2 ^ γ := by
    have : ((2 * n : ℕ) : ℝ) < ((2 ^ (γ + 1) : ℕ) : ℝ) := by exact_mod_cast hγ2
    push_cast at this
    rw [pow_succ] at this
    linarith
  obtain ⟨vs, hv, ho, hc, a0, a1, blocks, hae⟩ := Compress_route k t (l := l) (d := d) (d' := d')
    (r := Par.rho k t / 2) (g := Par.g k t) (B := B) (s := Par.rho k t / 2 / 32) (τ := τ)
    (tp := 2 ^ γ * τ) (α₀ := α₀) (c := c) (κ := t + 3 * k + 25 - β) (η := 2 * k + 25 - β)
    (σ := k + 19 - β) (NB := 2 ^ β) (Na := 2 * n) (κτ := t + 3 * k + 25)
    (κp := t + 3 * k + 25 - γ) (Nb := 2 ^ (β - γ)) (n := n) (ng := 2 ^ cg)
    hτ hB0 (by rw [hBdef]; push_cast; ring) (by rw [f]; push_cast; ring)
    (by omega) (by rw [eg]; push_cast; ring) (by linarith [hBq.1, hd₀0, hg0]) hg0
    (by linarith [hBq.1, hd₀0, hd])
    (by rw [hBdef, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]; exact hτ1)
    (by rw [eH, hBdef, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)])
    (by
      rw [eρ, hBdef, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega),
        show k + 25 = (k + 19) + 6 by omega, pow_add]
      ring)
    (by omega) (by omega) hτ1
    hn (by rw [f, hτdef]) hnk hd hl
    (by rw [hα₀def]; linarith)
    (by rw [hα₀def]; linarith [hd₀R, hdR, hd'R, hgR])
    (by linarith)
    (by rw [hcdef]; linarith)
    (by rw [hcdef]; linarith [hdR, hd'R, hgR])
    (by rw [hα₀def]; linarith [hd₀0, hgR])
    (by rw [hcdef, hα₀def]; linarith [hdR, hd'R, hgR])
    (by rw [hcdef, hα₀def]; linarith [hd₀R, hdR, hd'R, hgR])
    (by rw [hcdef, hα₀def]; linarith [hd₀0, hdR, hd'R, hgR])
    hbr (by positivity)
    (by rw [f]; have := mul_le_mul_of_nonneg_right hγ1r hτ.le; linarith)
    (by rw [f]; have := mul_le_mul_of_nonneg_right hγ2r.le hτ.le; linarith)
    (by rw [hBdef]; push_cast; rw [hpow β γ hγβ]; ring)
    (Nat.two_pow_pos _)
    (by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]; exact hτ1)
    (by omega)
    (fun r' _ => ⟨2 ^ (5 * k + 139 + r'), by
      rw [eρ, hτdef]
      simp only [Par.V, Par.e, Par.K, Par.m]
      push_cast
      field_simp
      ring⟩)
    ⟨2 ^ (6 * k + 145), by
      rw [eH, hτdef]
      simp only [Par.V, Par.e, Par.K, Par.m]
      push_cast
      field_simp
      ring⟩
    (lo := l - Par.rho k t / 4) (hi := l + Par.rho k t / 2 + Par.rho k t / 4)
    (by rw [hα₀def]; linarith)
    (by rw [hcdef]; linarith)
    (by linarith)
    (by rw [hα₀def]; linarith)
  rw [hedge] at hae
  have hblocks : Compress_Checkpoints k t l d₀ d d' vs := by
    unfold Compress_Checkpoints
    unfold Compress_reserves at blocks
    rw [show α₀ + c = l + Par.rho k t / 2 + 4 * (d + d' + Par.g k t) + Par.g k t by
      rw [hcdef]; ring, hα₀def, add_sub_cancel_right, add_sub_cancel_right] at blocks
    exact blocks
  have hΛ : (1 : ℝ) ≤ Par.Lambda k := by
    simp only [Par.Lambda]
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hσΛ : ((k + 19 - β : ℕ) : ℝ) ≤ Par.Lambda k := by
    exact_mod_cast (show k + 19 - β ≤ Par.Lambda k by simp only [Par.Lambda]; omega)
  refine ⟨vs, hv, ho, hc.trans ?_, a0.trans (by simp only [Par.Lambda]; omega),
    a1.trans (by simp only [Par.Lambda]; omega), hblocks, hae⟩
  have hQs0 : 0 ≤ 4 * (d₀ + d + Par.g k t) + 4 * (d + d' + Par.g k t) := by linarith
  have e1 : ((k + 19 - β : ℕ) : ℝ) * (280 * B) ≤ Par.Lambda k *
      (280 * (4 * (4 * (d₀ + d + Par.g k t) + 4 * (d + d' + Par.g k t)))) :=
    mul_le_mul hσΛ (by linarith) (by linarith) (Nat.cast_nonneg _)
  have e2 : 4 * (d₀ + d + Par.g k t) + 4 * (d + d' + Par.g k t) ≤
      (4 * (d₀ + d + Par.g k t) + 4 * (d + d' + Par.g k t)) * Par.Lambda k :=
    le_mul_of_one_le_right hQs0 hΛ
  have hσd : (α₀ - Par.g k t - 2 * d + c + d - (l + Par.rho k t / 2 - 2 * d - d')) +
      (α₀ - Par.g k t - 2 * d + c - (l + Par.rho k t / 2 + d + d')) +
      (α₀ - Par.g k t - 2 * d - (l - d)) ≤
      2 * (4 * (d₀ + d + Par.g k t) + 4 * (d + d' + Par.g k t)) := by
    rw [hcdef, hα₀def]
    linarith only [hd, hd₀0, hg0]
  linarith only [e1, e2, hσd, hB4]

/-- Compression preserves the reserve interiors at each exchange checkpoint. -/
theorem lemma_3_2_strong : Compress_strong := by
  refine ⟨10240, by norm_num, 2, ?_⟩
  intro k J t hk _ l d₀ d d' h₀ h₁ h₂ hd hl₀ hl₁
  have hg0 : 0 ≤ Par.g k t := by
    rw [Par.g]
    exact mul_nonneg (by positivity) (Compress_w_pos k t).le
  by_cases hB : Par.rho k t / 2 / 32 ≤
      4 * (4 * (d₀ + d + Par.g k t) + 4 * (d + d' + Par.g k t))
  · obtain ⟨ms, hv, hc, hf, hae⟩ := Compress_direct_ms k t h₀ h₁ h₂ hd hl₀ hl₁
    have hc0 : ∀ i : Fin 2, (ms.map VStep.move).countP (VStep.across i) = 0 := fun i =>
      List.countP_eq_zero.2 fun s hs => by
        obtain ⟨μ, -, rfl⟩ := List.mem_map.1 hs
        simp [VStep.across]
    refine ⟨ms.map VStep.move, ?_, ?_, ?_, by rw [hc0]; exact Nat.zero_le _,
      by rw [hc0]; exact Nat.zero_le _, .moves hf ?_, ?_⟩
    · intro s hs
      obtain ⟨μ, hμ, rfl⟩ := List.mem_map.1 hs
      exact (hv μ hμ).2
    · intro s hs
      obtain ⟨μ, -, rfl⟩ := List.mem_map.1 hs
      trivial
    · rw [List.map_map, show VStep.cost ∘ VStep.move = Move.cost from rfl]
      change totalCost ms ≤ _
      have hg0 : 0 ≤ Par.g k t := by
        rw [Par.g]
        exact mul_nonneg (by positivity) (Compress_w_pos k t).le
      have hΛ : (1 : ℝ) ≤ Par.Lambda k := by
        simp only [Par.Lambda]
        push_cast
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hQ : 0 ≤ 4 * (d₀ + d + Par.g k t) + 4 * (d + d' + Par.g k t) := by
        linarith [h₀.2.1, h₂.2.1]
      nlinarith [mul_le_mul_of_nonneg_left hΛ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10240) hQ)]
    · filter_upwards [hae] with z hz hav
      have hgR := Compress_g_le t hk
      have h0 := h₀.2.1
      have h0' := h₀.2.2
      have h1 := h₁.2.2
      have h2 := h₂.2.1
      have h2' := h₂.2.2
      rw [hz, compressTarget]
      rcases hav with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        rw [Compress_swap_fix (z := z), Compress_swap_fix (z := z)] <;>
          first | left; linarith | right; linarith
    · filter_upwards [hae] with z hz
      refine ⟨0, ?_⟩
      rw [Compress_flatMap_move, hz]
      simp [up]
  · obtain ⟨vs, a, b, c, d1, d2, blocks, e⟩ := Compress_nondirect k t hk h₀ h₁ h₂ hd hl₀ hl₁
      (not_le.1 hB)
    refine ⟨vs, a, b, c.trans ?_, d1, d2, blocks, e⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (by linarith [h₀.2.1, h₂.2.1])) (Nat.cast_nonneg _)

/-- Lemma 3.2 (`l.compress`). -/
theorem lemma_3_2 : lemma_3_2_statement := by
  obtain ⟨C, hC, k₀, h⟩ := lemma_3_2_strong
  refine ⟨C, hC, k₀, ?_⟩
  intro k J t hk ht l d₀ d d' h₀ h₁ h₂ hd hl₀ hl₁
  obtain ⟨vs, a, b, c, d1, d2, _, e⟩ := h k J t hk ht l d₀ d d' h₀ h₁ h₂ hd hl₀ hl₁
  exact ⟨vs, a, b, c, d1, d2, e.mono fun _ hz _ => hz⟩

end TwoThirds
