import TwoThirds.CompressGather2

/-!
# Lemma 3.2: where the moved halves are during the packing (`.tex` line 366)

* Index lists of the packed rectangles (`Compress_ksAll`), their periodicity, and the periodicity
  of the rows of `Compress_ks` (`Compress_ks_per`, `Compress_ksAll_per`).
* Pieces of a common row index (`Compress_rect_idx`).
* The slot strips after `r` rounds (`Compress_slots`): in each of the `2^r` columns of width `B`
  of the packed rectangles of width `u = 2^r B`, the rightmost part of width `a`, in the pieces of
  height `u` of the rectangles of height `s` at the multiples of `d = 2^r s`.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- The indices `k < K` with `k mod P < Q`. -/
def Compress_ksAll (K P Q : ℕ) : List ℕ := (List.range K).filter fun k => k % P < Q

theorem Compress_mem_ksAll {K P Q k : ℕ} : k ∈ Compress_ksAll K P Q ↔ k < K ∧ k % P < Q := by
  simp [Compress_ksAll]

theorem Compress_mem_ks {K P Q k : ℕ} : k ∈ Compress_ks K P Q ↔ k < K ∧ k % (2 * P) < Q := by
  simp [Compress_ks]

theorem Compress_ksAll_cl {K P Q a : ℕ} (hK : 0 < K) (hPa : P ∣ a) (hPK : P ∣ K) {k : ℕ}
    (hk : k ∈ Compress_ksAll K P Q) : (k + a) % K ∈ Compress_ksAll K P Q := by
  rw [Compress_mem_ksAll] at hk ⊢
  refine ⟨Nat.mod_lt _ hK, ?_⟩
  obtain ⟨c, rfl⟩ := hPa
  rw [Nat.mod_mod_of_dvd _ hPK, Nat.add_mul_mod_self_left]
  exact hk.2

theorem Compress_K_pos {K : ℕ} {u : ℝ} (hK : (K : ℝ) * u = 1) : 0 < K := by
  rcases Nat.eq_zero_or_pos K with h | h
  · rw [h, Nat.cast_zero, zero_mul] at hK
    norm_num at hK
  · exact h

/-- Rows of the pieces `Compress_ks K P Q` are invariant under the moves by multiples of `H`. -/
theorem Compress_ks_per {u H : ℝ} {K Hu P Q : ℕ} (hK : (K : ℝ) * u = 1) (hHu : (Hu : ℝ) * u = H)
    (hPHu : 2 * P ∣ Hu) (hHK : Hu ∣ K) (b y₀ : ℝ) (j : ℤ) (w : TwoTorus) :
    up (j * H) w ∈ Compress_rows b u y₀ u (Compress_ks K P Q) ↔
      w ∈ Compress_rows b u y₀ u (Compress_ks K P Q) := by
  have hK0 := Compress_K_pos hK
  have hHuK : Hu ≤ K := Nat.le_of_dvd hK0 hHK
  have hPK : 2 * P ∣ K := dvd_trans hPHu hHK
  exact Compress_rows_up hHu hK hHuK (fun k hk => (Compress_mem_ks.1 hk).1)
    (fun k hk => Compress_ks_cl hK0 hPHu hPK hk)
    (fun k hk => Compress_ks_cl hK0
      ((Nat.dvd_add_left hPHu).1 (by rw [Nat.sub_add_cancel hHuK]; exact hPK)) hPK hk) j w

/-- Rows of the pieces `Compress_ksAll K P Q` are invariant under the moves by multiples of
`H`. -/
theorem Compress_ksAll_per {u H : ℝ} {K Hu P Q : ℕ} (hK : (K : ℝ) * u = 1)
    (hHu : (Hu : ℝ) * u = H) (hPHu : P ∣ Hu) (hHK : Hu ∣ K) (b w' y₀ : ℝ) (j : ℤ)
    (w : TwoTorus) :
    up (j * H) w ∈ Compress_rows b w' y₀ u (Compress_ksAll K P Q) ↔
      w ∈ Compress_rows b w' y₀ u (Compress_ksAll K P Q) := by
  have hK0 := Compress_K_pos hK
  have hHuK : Hu ≤ K := Nat.le_of_dvd hK0 hHK
  have hPK : P ∣ K := dvd_trans hPHu hHK
  -- the proof of `Compress_rows_up`, for rows of width `w'`
  set R := Compress_rows b w' y₀ u (Compress_ksAll K P Q)
  have sh : ∀ a : ℕ, a ≤ K → P ∣ a → ∀ z ∈ R, up (a * u) z ∈ R := by
    intro a haK hPa z ⟨k, hk, hz⟩
    have hlt := (Compress_mem_ksAll.1 hk).1
    refine ⟨(k + a) % K, Compress_ksAll_cl hK0 hPa hPK hk, ?_⟩
    have h1 : up (a * u) z ∈ rect b (y₀ + k * u + a * u) w' u := Compress_up_mem.2 hz
    rcases Compress_modK hlt haK with ⟨e, -⟩ | ⟨e, hle⟩
    · have : rect b (y₀ + ((k + a : ℕ) : ℝ) * u) w' u = rect b (y₀ + k * u + a * u) w' u := by
        congr 1
        push_cast
        ring
      rw [e, this]
      exact h1
    · have : rect b (y₀ + ((k + a - K : ℕ) : ℝ) * u) w' u = rect b (y₀ + k * u + a * u) w' u := by
        rw [← Compress_rect_sub_one b (y₀ + k * u + a * u)]
        congr 1
        rw [Nat.cast_sub hle]
        push_cast
        linear_combination (-1 : ℝ) * hK
      rw [e, this]
      exact h1
  have hd : ∀ z, up (((K - Hu : ℕ) : ℝ) * u) z = up (-H) z := fun z => by
    refine Prod.ext rfl ?_
    simp only [up]
    congr 1
    rw [Nat.cast_sub hHuK, sub_mul, hK, hHu, AddCircle.coe_sub, AddCircle.coe_period,
      AddCircle.coe_neg, zero_sub]
  have hup : ∀ z ∈ R, up H z ∈ R := fun z hz => by
    have := sh Hu hHuK hPHu z hz
    rwa [hHu] at this
  have hdn : ∀ z ∈ R, up (-H) z ∈ R := fun z hz => by
    rw [← hd]
    exact sh _ (Nat.sub_le K Hu)
      ((Nat.dvd_add_left hPHu).1 (by rw [Nat.sub_add_cancel hHuK]; exact hPK)) z hz
  have h1 : ∀ z, up H z ∈ R ↔ z ∈ R := fun z => ⟨fun h => by
    have := hdn _ h
    rwa [Compress_up_up, neg_add_cancel, Compress_up_zero] at this, hup z⟩
  have h2 : ∀ z, up (-H) z ∈ R ↔ z ∈ R := fun z => ⟨fun h => by
    have := hup _ h
    rwa [Compress_up_up, add_neg_cancel, Compress_up_zero] at this, hdn z⟩
  revert w
  refine Int.induction_on j (fun w => by simp [up]) (fun n ih w => ?_) (fun n ih w => ?_)
  · have e : ((((n : ℤ) + 1 : ℤ)) : ℝ) * H = H + ((n : ℤ) : ℝ) * H := by push_cast; ring
    rw [e, ← Compress_up_up]
    exact (h1 _).trans (ih w)
  · have e : (((-(n : ℤ) - 1 : ℤ)) : ℝ) * H = -H + ((-(n : ℤ) : ℤ) : ℝ) * H := by
      push_cast; ring
    rw [e, ← Compress_up_up]
    exact (h2 _).trans (ih w)

/-- Two pieces of a common row structure that meet have the same index. -/
theorem Compress_rect_idx {x x' w w' y₀ t : ℝ} {k m : ℕ} (ht : 0 < t) (hy₀ : 0 ≤ y₀)
    (hk : y₀ + k * t + t ≤ 1) (hm : y₀ + m * t + t ≤ 1) {z : TwoTorus}
    (h1 : z ∈ rect x (y₀ + k * t) w t) (h2 : z ∈ rect x' (y₀ + m * t) w' t) : k = m := by
  obtain ⟨p, q, -, ⟨q₁, q₂⟩, rfl⟩ := exists_of_mem_rect h1
  obtain ⟨p', q', -, ⟨q₁', q₂'⟩, he⟩ := exists_of_mem_rect h2
  obtain ⟨-, ⟨n, hn⟩⟩ := pt_eq_iff.1 he
  have hk0 : (0 : ℝ) ≤ k * t := mul_nonneg (Nat.cast_nonneg k) ht.le
  have hm0 : (0 : ℝ) ≤ m * t := mul_nonneg (Nat.cast_nonneg m) ht.le
  have h0 : (n : ℝ) < 1 := by rw [← hn]; linarith
  have h1' : (-1 : ℝ) < n := by rw [← hn]; linarith
  have : n < 1 := by exact_mod_cast h0
  have : -1 < n := by exact_mod_cast h1'
  have hn0 : n = 0 := by omega
  rw [hn0, Int.cast_zero, sub_eq_zero] at hn
  subst hn
  have c₁ : (k : ℝ) < m + 1 := lt_of_mul_lt_mul_right (by linarith : (k : ℝ) * t < (m + 1) * t) ht.le
  have c₂ : (m : ℝ) < k + 1 := lt_of_mul_lt_mul_right (by linarith : (m : ℝ) * t < (k + 1) * t) ht.le
  have : k < m + 1 := by exact_mod_cast c₁
  have : m < k + 1 := by exact_mod_cast c₂
  omega

/-- The slot strips next to `Y = [α - g, α]`: in each of the `N` columns of width `B` of the
packed rectangles of width `u` (`N B = u`), the rightmost part of width `a`, in the pieces
`(k u, (k + 1) u)`, `k ∈ ks`. -/
def Compress_slots (α g B a : ℝ) (N : ℕ) (u : ℝ) (ks : List ℕ) : Set TwoTorus :=
  Compress_cols ((List.range N).map fun j : ℕ => α - g - u + j * B + (B - a)) a 0 u ks

theorem Compress_slots_per {α g B a u H : ℝ} {N K Hv P Q : ℕ} (hK : (K : ℝ) * u = 1)
    (hHv : (Hv : ℝ) * u = H) (hPHv : P ∣ Hv) (hHvK : Hv ∣ K) (j : ℤ) (w : TwoTorus) :
    up (j * H) w ∈ Compress_slots α g B a N u (Compress_ksAll K P Q) ↔
      w ∈ Compress_slots α g B a N u (Compress_ksAll K P Q) := by
  unfold Compress_slots Compress_cols
  simp only [mem_setOf_eq]
  exact exists_congr fun b => and_congr_right fun _ =>
    Compress_ksAll_per hK hHv hPHv hHvK b a 0 j w

theorem Compress_up_eq (c : ℝ) (w : TwoTorus) : up c w = w + pt 0 c := by
  refine Prod.ext ?_ rfl
  simp [up, pt]

/-- The index facts of the forward step: a lower index halves into the next list, an upper index
moves down by `P` into the list of the round and halves into the next list. -/
theorem Compress_idx_lower {K P Q k : ℕ} (hk : k < 2 * K) (hkP : k % (2 * P) < P)
    (hkQ : k % P < 2 * Q) : k / 2 ∈ Compress_ksAll K P Q := by
  rw [Compress_mem_ksAll]
  have h1 : k % (2 * P) % P = k % P := Nat.mod_mod_of_dvd _ (Dvd.intro_left 2 rfl)
  rw [Nat.mod_eq_of_lt hkP] at h1
  have h2 : k % (2 * P) / 2 = k / 2 % P := Nat.mod_mul_right_div_self k 2 P
  omega

theorem Compress_idx_upper {K P Q k : ℕ} (hk : k < 2 * K) (hkP : P ≤ k % (2 * P))
    (hkQ : k % P < 2 * Q) (hP : 0 < P) :
    P ≤ k ∧ k - P ∈ Compress_ks (2 * K) P (2 * Q) ∧ (k - P) / 2 ∈ Compress_ksAll K P Q := by
  have hk2 : k % (2 * P) < 2 * P := Nat.mod_lt _ (by omega)
  have hle : k % (2 * P) ≤ k := Nat.mod_le _ _
  have h1 : k % (2 * P) % P = k % P := Nat.mod_mod_of_dvd _ (Dvd.intro_left 2 rfl)
  rw [Nat.mod_eq_sub_mod hkP, Nat.mod_eq_of_lt (by omega)] at h1
  have e : k - P = 2 * P * (k / (2 * P)) + (k % (2 * P) - P) := by
    have := Nat.div_add_mod k (2 * P)
    omega
  have hm : (k - P) % (2 * P) = k % (2 * P) - P := by
    rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, Compress_mem_ks.2 ⟨by omega, by omega⟩, ?_⟩
  rw [Compress_mem_ksAll]
  have h2 : (k - P) % (2 * P) / 2 = (k - P) / 2 % P := Nat.mod_mul_right_div_self _ 2 P
  omega

end TwoThirds
