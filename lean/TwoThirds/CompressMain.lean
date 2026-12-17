import TwoThirds.CompressCross
import TwoThirds.CompressSigma2

/-!
# Lemma 3.2: the moves of the gathering, of χ and of σ (`.tex` lines 366, 368)

* Lists of moves compose almost everywhere (`Compress_ae_append`).
* The number of rows of `Compress_ksAll` (`Compress_ksAll_length`).
* All rounds of the gathering and their undo by Lemma 2.1, round `j` on pieces of height
  `2^j t ∈ (v/2, v]`, at cost at most `20 B` a round (`Compress_gather_moves`).
* The cross exchange χ of `G ∩ ℛ` with its translate by `c` (`Compress_chiG`), and its
  commutation with the moves by multiples of `H` (`Compress_chiG_up`).
* The first moves σ by Lemma 2.1 (`Compress_sig_moves`), and their commutation with the moves by
  multiples of `H` (`Compress_sig_up`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

theorem Compress_valid_append {ms ms' : List Move} (h : ∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid)
    (h' : ∀ μ ∈ ms', μ.IsHalf ∧ μ.Valid) : ∀ μ ∈ ms ++ ms', μ.IsHalf ∧ μ.Valid := fun μ hμ =>
  (List.mem_append.1 hμ).elim (h μ) (h' μ)

theorem Compress_ae_append {ms ms' : List Move} {f f' : TwoTorus → TwoTorus}
    (hm : ∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) (h : ∀ᵐ z, compose ms z = f z)
    (h' : ∀ᵐ z, compose ms' z = f' z) : ∀ᵐ z, compose (ms ++ ms') z = f' (f z) := by
  filter_upwards [h, (measurePreserving_compose fun μ hμ => (hm μ hμ).1).quasiMeasurePreserving.ae
    h'] with z hz hz'
  rw [compose_append, hz', hz]

theorem Compress_ksAll_length {K P Q : ℕ} (hPK : P ∣ K) :
    (Compress_ksAll K P Q).length ≤ K / P * Q := by
  have hl : ∀ n : ℕ,
      ((List.range n).flatMap fun m => (List.range Q).map (m * P + ·)).length = n * Q := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map,
        List.length_range]
      ring
  have hs : Compress_ksAll K P Q ⊆
      (List.range (K / P)).flatMap fun m => (List.range Q).map (m * P + ·) := by
    intro k hk
    obtain ⟨hkK, hkQ⟩ := Compress_mem_ksAll.1 hk
    rw [List.mem_flatMap]
    refine ⟨k / P, List.mem_range.2 (Nat.div_lt_div_of_lt_of_dvd hPK hkK),
      List.mem_map.2 ⟨k % P, List.mem_range.2 hkQ, ?_⟩⟩
    show k / P * P + k % P = k
    rw [Nat.mul_comm]
    exact Nat.div_add_mod k P
  have hnd : (Compress_ksAll K P Q).Nodup := (List.nodup_range (n := K)).filter _
  exact (hnd.subperm hs).length_le.trans (hl _).le

/-! ## The gathering -/

/-- Round `j` of the gathering by Lemma 2.1, on pieces of height `2^j t`, at cost at most
`20 B`. -/
theorem Compress_gR_moves {x₀ B a s t : ℝ} {σ κt Nb K : ℕ} {ks : List ℕ} (ha : 0 < a)
    (h2a : 2 * a ≤ B) (hx₀ : 0 ≤ x₀) (hx₁ : x₀ + s ≤ 1) (hs : (2 : ℝ) ^ σ * B = s)
    (ht : 0 < t) (hta : t ≤ a) (hat : a ≤ 2 * t) (hBt : B = Nb * t) (hNb : 0 < Nb)
    (hK : (K : ℝ) * s = 1) (hlt : ∀ k ∈ ks, k < K) (hκt : (2 : ℝ) ^ κt * t = 1)
    (hσκ : σ ≤ κt) (hL : (ks.length : ℝ) * s * 2 ^ σ ≤ 1) (j : ℕ) (hj : j < σ) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ 20 * B ∧
      Compress_Local x₀ (x₀ + s) ms ∧
      ∀ᵐ z, compose ms z = Compress_gR x₀ B a s σ ks j z := by
  have hpow : ∀ p q : ℕ, q ≤ p → (2 : ℝ) ^ p = 2 ^ (p - q) * 2 ^ q := fun p q h => by
    rw [← pow_add, Nat.sub_add_cancel h]
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have e1 : (2 : ℝ) * 2 ^ (σ - (j + 1)) = 2 ^ (σ - j) := by
    rw [← pow_succ']
    congr 1
    omega
  have e2 : (2 : ℝ) ^ (σ - j) * 2 ^ j = 2 ^ σ := by rw [← pow_add, Nat.sub_add_cancel hj.le]
  obtain ⟨ms, hv, hc, hf, ha'⟩ := Compress_gΓ_moves (x₀ := x₀) (U := B * 2 ^ j) (v := a * 2 ^ j)
    (s := s) (t := t * 2 ^ j) (N := 2 ^ (σ - (j + 1))) (Nt := 2 ^ (σ - j) * Nb) (K := K)
    (κt := κt - j) (ks := ks) (mul_pos ha h2j) (by nlinarith) hx₀
    (by
      have : (2 : ℝ) * ((2 ^ (σ - (j + 1)) : ℕ) : ℝ) * (B * 2 ^ j) = s := by
        push_cast
        rw [← hs, ← e2, ← e1]
        ring
      linarith)
    (mul_pos ht h2j) (by nlinarith)
    (Nat.mul_pos (Nat.two_pow_pos _) hNb)
    (by
      push_cast
      rw [← hs, ← e2, hBt]
      ring)
    hK hlt
    (by
      rw [← hκt, hpow κt j (by omega)]
      ring)
  have he : (2 : ℝ) * ((2 ^ (σ - (j + 1)) : ℕ) : ℝ) * (B * 2 ^ j) = s := by
    push_cast
    rw [← hs, ← e2, ← e1]
    ring
  rw [he] at hf
  refine ⟨ms, hv, hc.trans ?_, hf, ha'⟩
  push_cast
  have hL0 : (0 : ℝ) ≤ ks.length := Nat.cast_nonneg _
  have hNb0 : (0 : ℝ) ≤ Nb := Nat.cast_nonneg _
  have hX0 : (0 : ℝ) ≤ 2 ^ (σ - (j + 1)) := by positivity
  have hY0 : (0 : ℝ) ≤ 2 ^ (σ - j) := by positivity
  have hfac : (0 : ℝ) ≤ 2 ^ (σ - (j + 1)) * (ks.length * (2 ^ (σ - j) * Nb)) :=
    mul_nonneg hX0 (mul_nonneg hL0 (mul_nonneg hY0 hNb0))
  have hB0 : 0 ≤ B := by linarith
  calc (2 : ℝ) ^ (σ - (j + 1)) * (ks.length * (2 ^ (σ - j) * Nb) *
        (20 * (a * 2 ^ j) * (B * 2 ^ j - a * 2 ^ j)))
      ≤ 2 ^ (σ - (j + 1)) * (ks.length * (2 ^ (σ - j) * Nb)) *
        (20 * (2 * t * 2 ^ j) * (B * 2 ^ j)) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hfac
        have i1 : a * 2 ^ j ≤ 2 * t * 2 ^ j := by nlinarith
        have i2 : B * 2 ^ j - a * 2 ^ j ≤ B * 2 ^ j := by nlinarith
        have i3 : 0 ≤ B * 2 ^ j - a * 2 ^ j := by nlinarith
        have i4 : 0 ≤ a * 2 ^ j := by positivity
        nlinarith [mul_le_mul i1 i2 i3 (by positivity)]
    _ = 20 * B * (ks.length * s * 2 ^ σ) := by
        rw [← hs, ← e2, ← e1, hBt]
        ring
    _ ≤ 20 * B * 1 := mul_le_mul_of_nonneg_left hL (by linarith)
    _ = 20 * B := mul_one _

/-- The first `R` rounds of the gathering and their undo, by Lemma 2.1, at cost at most `20 B` a
round. -/
theorem Compress_gather_moves {x₀ B a s t : ℝ} {σ κt Nb K : ℕ} {ks : List ℕ} (ha : 0 < a)
    (h2a : 2 * a ≤ B) (hx₀ : 0 ≤ x₀) (hx₁ : x₀ + s ≤ 1) (hs : (2 : ℝ) ^ σ * B = s)
    (ht : 0 < t) (hta : t ≤ a) (hat : a ≤ 2 * t) (hBt : B = Nb * t) (hNb : 0 < Nb)
    (hK : (K : ℝ) * s = 1) (hlt : ∀ k ∈ ks, k < K) (hκt : (2 : ℝ) ^ κt * t = 1)
    (hσκ : σ ≤ κt) (hL : (ks.length : ℝ) * s * 2 ^ σ ≤ 1) (R : ℕ) (hR : R ≤ σ) :
    ∃ ms ms' : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ (∀ μ ∈ ms', μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ R * (20 * B) ∧ totalCost ms' ≤ R * (20 * B) ∧
      Compress_Local x₀ (x₀ + s) ms ∧ Compress_Local x₀ (x₀ + s) ms' ∧
      (∀ᵐ z, compose ms z = Compress_gAll x₀ B a s σ ks R z) ∧
      ∀ᵐ z, compose ms' z = Compress_gInvAll x₀ B a s σ ks R z := by
  induction R with
  | zero =>
    refine ⟨[], [], by simp, by simp, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl, ae_of_all _ fun z => rfl,
      ae_of_all _ fun z => rfl⟩
    · simp [totalCost]
    · simp [totalCost]
  | succ r ih =>
    obtain ⟨ms, ms', v, v', c, c', f, f', a₁, a₁'⟩ := ih (by omega)
    obtain ⟨mr, vr, cr, fr, ar⟩ := Compress_gR_moves ha h2a hx₀ hx₁ hs ht hta hat hBt hNb hK hlt hκt
      hσκ hL r (by omega)
    refine ⟨ms ++ mr, mr ++ ms', Compress_valid_append v vr, Compress_valid_append vr v', ?_, ?_,
      f.append fr, fr.append f',
      Compress_ae_append (f := Compress_gAll x₀ B a s σ ks r) (f' := Compress_gR x₀ B a s σ ks r)
        v a₁ ar,
      Compress_ae_append (f := Compress_gR x₀ B a s σ ks r)
        (f' := Compress_gInvAll x₀ B a s σ ks r) vr ar a₁'⟩
    · rw [totalCost_append]
      push_cast
      linarith
    · rw [totalCost_append]
      push_cast
      linarith

/-! ## The cross exchange χ -/

theorem Compress_up_subpt (a c : ℝ) (w : TwoTorus) : up a w - pt c 0 = up a (w - pt c 0) :=
  Prod.ext (by simp [up, pt]) (by simp [up, pt])

/-- The gathered parts are one column of rows. -/
theorem Compress_G_eq (α g B a s : ℝ) (κ σ : ℕ) :
    Compress_G α g B a s κ σ = Compress_cols ((List.range 1).map fun _ : ℕ =>
      α - g - s + ((0 : ℕ) : ℝ) * (B * 2 ^ σ) + (B * 2 ^ σ - a * 2 ^ σ)) (a * 2 ^ σ) 0 s
      (Compress_ksC κ σ) := by
  simp only [Compress_G, Compress_gSj, Compress_gS, Nat.sub_self, pow_zero]
  rfl

/-- The cross exchange χ of `G ∩ ℛ` with its translate by `c`, by Lemma 2.1 on pieces of height
`t' ≤ 2^σ a`. -/
theorem Compress_chiG {α g B a s c t' H : ℝ} {κ σ Nt K κt Mq : ℕ} (ha : 0 < a) (hg : 0 ≤ g)
    (hp : 0 ≤ α - g - s) (hpc : α + c ≤ 1) (hvc : a * 2 ^ σ ≤ c) (hav : a * 2 ^ σ ≤ B * 2 ^ σ)
    (ht : 0 < t') (htv : t' ≤ a * 2 ^ σ) (hNt : 0 < Nt) (hst : s = Nt * t')
    (hK : (K : ℝ) * s = 1) (hlt : ∀ k ∈ Compress_ksC κ σ, k < K) (hκt : (2 : ℝ) ^ κt * t' = 1)
    (hMq : 0 < Mq) (hH : H = 4 * Mq * s) (htop : ∀ k ∈ Compress_ksC κ σ, (k : ℝ) * s + s ≤ 1)
    (hBs : B * 2 ^ σ = s) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ (((Compress_ksC κ σ).length * Nt : ℕ) : ℝ) * (20 * (a * 2 ^ σ) * c) ∧
      Compress_Local (α - g - s) (α + c - g) ms ∧
      ∀ᵐ z, compose ms z = exchange (Compress_G α g B a s κ σ ∩ rowsR H)
        {w | w - pt c 0 ∈ Compress_G α g B a s κ σ ∩ rowsR H} (pt c 0) z := by
  obtain ⟨p, hp_def⟩ : ∃ p : ℝ,
      p = α - g - s + ((0 : ℕ) : ℝ) * (B * 2 ^ σ) + (B * 2 ^ σ - a * 2 ^ σ) := ⟨_, rfl⟩
  have hv : 0 < a * 2 ^ σ := by positivity
  have hp1 : p = α - g - s + (B * 2 ^ σ - a * 2 ^ σ) := by
    rw [hp_def, Nat.cast_zero, zero_mul, add_zero]
  have hp0 : 0 ≤ p := by rw [hp1]; linarith
  have hpc' : p + c + a * 2 ^ σ ≤ 1 := by rw [hp1]; linarith
  obtain ⟨ms, hv', hc, hf, hae⟩ := Compress_chi (p := p) (c := c) (ks := Compress_ksC κ σ) hv hp0
    hpc' hvc ht htv hNt hst hK hlt hκt hMq hH htop
  refine ⟨ms, hv', hc, hf.mono (by linarith) (by linarith), ?_⟩
  filter_upwards [hae] with z hz
  rw [hz]
  rw [Compress_G_eq, ← hp_def]
  refine Compress_ex_congr Iff.rfl ?_
  show z ∈ Compress_cols [p + c] (a * 2 ^ σ) 0 s (Compress_ksC κ σ) ∩ rowsR H ↔
    z - pt c 0 ∈ Compress_cols ((List.range 1).map fun _ : ℕ => p) (a * 2 ^ σ) 0 s
      (Compress_ksC κ σ) ∩ rowsR H
  have e1 := Compress_cols_trans (f := fun _ : ℕ => p) (f' := fun _ : ℕ => p + c) (N := 1)
    (w := a * 2 ^ σ) (y₀ := 0) (t := s) (c := c) (ks := Compress_ksC κ σ)
    (fun _ => rfl) (z := z - pt c 0)
  rw [sub_add_cancel] at e1
  have e2 : z - pt c 0 ∈ rowsR H ↔ z ∈ rowsR H := Compress_rowsR_snd (by simp [pt])
  rw [Set.mem_inter_iff, Set.mem_inter_iff, e2]
  exact and_congr_left fun _ => e1

/-- χ commutes with the moves by multiples of `H`. -/
theorem Compress_chiG_up {α g B a s H c : ℝ} {κ σ Hu N : ℕ} (hH0 : 0 < H) (hN : (N : ℝ) * H = 1)
    (hK : ((2 ^ (κ - σ) : ℕ) : ℝ) * s = 1) (hHu : (Hu : ℝ) * s = H) (hPHu : 2 ^ σ ∣ Hu)
    (hHK : Hu ∣ 2 ^ (κ - σ)) (j : ℤ) (w : TwoTorus) :
    exchange (Compress_G α g B a s κ σ ∩ rowsR H)
        {w | w - pt c 0 ∈ Compress_G α g B a s κ σ ∩ rowsR H} (pt c 0) (up (j * H) w) =
      up (j * H) (exchange (Compress_G α g B a s κ σ ∩ rowsR H)
        {w | w - pt c 0 ∈ Compress_G α g B a s κ σ ∩ rowsR H} (pt c 0) w) := by
  have hG : ∀ w, up (j * H) w ∈ Compress_G α g B a s κ σ ∩ rowsR H ↔
      w ∈ Compress_G α g B a s κ σ ∩ rowsR H := fun w => by
    rw [Set.mem_inter_iff, Set.mem_inter_iff, Compress_rowsR_up hH0 hN j w]
    refine and_congr_left fun _ => ?_
    exact Compress_cols_per hK hHu hPHu hHK j w
  refine Compress_ex_up hG (fun w => ?_) _ w
  show up (j * H) w - pt c 0 ∈ Compress_G α g B a s κ σ ∩ rowsR H ↔
    w - pt c 0 ∈ Compress_G α g B a s κ σ ∩ rowsR H
  rw [Compress_up_subpt]
  exact hG _

/-! ## The first moves σ -/

/-- The first moves σ by Lemma 2.1, three exchanges of columns on `ℛ`. -/
theorem Compress_sig_moves (k t : ℕ) {l d p₀ A A' p₁ : ℝ} {n : ℕ} (hn : 0 < n)
    (hd : d = n * (Par.w k t / 2)) (hnk : 2 * n ≤ 2 ^ (2 * k + 24)) (hl : 0 ≤ l - d)
    (o1 : l + d ≤ p₀) (o2 : p₀ + 2 * d ≤ A) (o3 : A + d ≤ A') (o4 : A' + d ≤ p₁)
    (o5 : p₁ + 2 * d ≤ 1) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ 40 * ((p₁ + d - A) + (p₁ - A') + (p₀ - (l - d))) ∧
      Compress_Local (l - d) (p₁ + 2 * d) ms ∧
      ∀ᵐ z, compose ms z = Compress_sig (rowsR (Par.H k t)) l d p₀ A A' p₁ z := by
  have hd0 : 0 < d := by rw [hd]; exact mul_pos (by exact_mod_cast hn) (by
    have := Compress_w_pos k t; linarith)
  obtain ⟨m3, v3, c3, f3, a3⟩ := Compress_swapcol_k k t hn hd (by omega) (b := A) (a := p₁ + d)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨m2, v2, c2, f2, a2⟩ := Compress_swapcol_k k t hn hd (by omega) (b := A') (a := p₁)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨m1, v1, c1, f1, a1⟩ := Compress_swapcol_k k t (n := 2 * n) (d := 2 * d) (by omega)
    (by rw [hd]; push_cast; ring) hnk (b := l - d) (a := p₀) (by linarith) hl (by linarith)
  refine ⟨m3 ++ m2 ++ m1, Compress_valid_append (Compress_valid_append v3 v2) v1, ?_,
    ((f3.mono (by linarith) (by linarith)).append (f2.mono (by linarith) (by linarith))).append
      (f1.mono le_rfl (by linarith)),
    Compress_ae_append (f := fun z => swapColumns (rowsR (Par.H k t)) A' p₁ d
        (swapColumns (rowsR (Par.H k t)) A (p₁ + d) d z))
      (f' := swapColumns (rowsR (Par.H k t)) (l - d) p₀ (2 * d)) (Compress_valid_append v3 v2)
      (Compress_ae_append (f := swapColumns (rowsR (Par.H k t)) A (p₁ + d) d)
        (f' := swapColumns (rowsR (Par.H k t)) A' p₁ d) v3 a3 a2) a1⟩
  rw [totalCost_append, totalCost_append]
  linarith

/-- σ commutes with the moves by multiples of `H`. -/
theorem Compress_sig_up {H : ℝ} {N : ℕ} (hH : 0 < H) (hN : (N : ℝ) * H = 1)
    (l d p₀ A A' p₁ : ℝ) (i : ℤ) (z : TwoTorus) :
    Compress_sig (rowsR H) l d p₀ A A' p₁ (up (i * H) z) =
      up (i * H) (Compress_sig (rowsR H) l d p₀ A A' p₁ z) := by
  unfold Compress_sig
  rw [Compress_swap_up (Compress_rowsR_up hH hN i), Compress_swap_up (Compress_rowsR_up hH hN i),
    Compress_swap_up (Compress_rowsR_up hH hN i)]

end TwoThirds
