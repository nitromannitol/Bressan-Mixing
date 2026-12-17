import TwoThirds.CompressWindow

/-!
# Lemma 3.2: the material fact (`.tex` lines 366, 368)

Off the horizontal lines at the multiples of `B` and the vertical lines at `x₀ + n τ`, a point
is in the slot `(α - g - a, α - g)` and in `ℛ` exactly when the packing followed by the gathering
takes it into the gathered part `G` (the rightmost `2^σ a` of the squares of side `s`, at the
bottoms of the blocks of height `2^σ s`) and into `ℛ` (`Compress_material`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- Off the lines at the multiples of `B`, a point is in the rows of all the pieces of height `B`
exactly when it is in their horizontal span. -/
theorem Compress_rows_full {b w B : ℝ} {K : ℕ} {ks : List ℕ} (hB : 0 < B) (hK : (K : ℝ) * B = 1)
    (hks : ∀ k < K, k ∈ ks) (hb : 0 ≤ b) (hbw : b + w ≤ 1) {z : TwoTorus}
    (hz : Compress_offB B z) (x₁ : b < rep z.1) (x₂ : rep z.1 < b + w) :
    z ∈ Compress_rows b w 0 B ks := by
  have hy := rep_mem z.2
  have hq : 0 ≤ rep z.2 / B := div_nonneg hy.1 hB.le
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊rep z.2 / B⌋₊ := ⟨_, rfl⟩
  have i₁ : (k : ℝ) ≤ rep z.2 / B := by rw [hk]; exact Nat.floor_le hq
  have i₂ : rep z.2 / B < k + 1 := by rw [hk]; exact Nat.lt_floor_add_one _
  rw [le_div_iff₀ hB] at i₁
  rw [div_lt_iff₀ hB] at i₂
  have hne : (k : ℝ) * B ≠ rep z.2 := fun e => by
    apply hz k
    rw [← coe_rep z.2, ← e, Int.cast_natCast]
  have i₃ : (k : ℝ) * B < rep z.2 := lt_of_le_of_ne i₁ hne
  have hkK : k < K := by
    have : (k : ℝ) < K := lt_of_mul_lt_mul_right (by linarith [hy.2] : (k : ℝ) * B < K * B) hB.le
    exact_mod_cast this
  have top : (0 : ℝ) + k * B + B ≤ 1 := by
    have : ((k + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hkK
    push_cast at this
    nlinarith
  have hk0 : (0 : ℝ) ≤ 0 + k * B := by have := mul_nonneg (Nat.cast_nonneg k) hB.le; linarith
  exact ⟨k, hks k hkK, (Compress_mem_rect hb hbw hk0 top).2 ⟨⟨x₁, x₂⟩, by linarith, by linarith⟩⟩

/-- Off the lines at the multiples of `B`, the slot strip before the packing is the strip
`(α - g - a, α - g)`. -/
theorem Compress_slots0 {α g B a : ℝ} {κ σ : ℕ} (hB : 0 < B) (hK : (2 : ℝ) ^ κ * B = 1)
    (ha0 : 0 ≤ α - g - a) (hα : α - g ≤ 1) {z : TwoTorus} (hz : Compress_offB B z) :
    z ∈ Compress_slotsR α g B a κ σ 0 ↔ α - g - a < rep z.1 ∧ rep z.1 < α - g := by
  have e0 : ∀ j ∈ List.range (2 ^ 0), α - g - B * 2 ^ 0 + (j : ℝ) * B + (B - a) = α - g - a :=
    fun j hj => by
      have : j = 0 := by simpa using hj
      subst this
      push_cast
      ring
  constructor
  · rintro ⟨b, hb, hz'⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
    rw [e0 j hj] at hz'
    have := Compress_rows_x' ha0 (by linarith) hz'
    exact ⟨this.1, by linarith [this.2]⟩
  · rintro ⟨x₁, x₂⟩
    refine ⟨α - g - B * 2 ^ 0 + ((0 : ℕ) : ℝ) * B + (B - a),
      List.mem_map.2 ⟨0, by simp, rfl⟩, ?_⟩
    rw [e0 0 (by simp)]
    have hK' : ((2 ^ (κ - 0) : ℕ) : ℝ) * (B * 2 ^ 0) = 1 := by push_cast; simpa using hK
    exact Compress_rows_full (mul_pos hB (by positivity)) hK'
      (fun k hk => Compress_mem_ksAll.2 ⟨hk, Nat.mod_lt _ (by positivity) |>.trans_le le_rfl⟩)
      ha0 (by linarith) (by simpa using hz) x₁ (by linarith)

/-- The slot strips after all `σ` rounds are the parts before the gathering. -/
theorem Compress_slots_gS {α g B a s : ℝ} {κ σ : ℕ} (hs : (2 : ℝ) ^ σ * B = s) :
    Compress_slotsR α g B a κ σ σ =
      Compress_gSj (α - g - s) B a s σ (Compress_ksAll (2 ^ (κ - σ)) (2 ^ σ) (2 ^ (σ - σ))) 0 := by
  have hBs : B * 2 ^ σ = s := by rw [← hs]; ring
  simp only [Compress_slotsR, Compress_slots, Compress_gSj, Compress_gS, pow_zero, mul_one,
    Nat.sub_zero, hBs]

/-- The rows of the gathered parts. -/
abbrev Compress_ksC (κ σ : ℕ) : List ℕ := Compress_ksAll (2 ^ (κ - σ)) (2 ^ σ) (2 ^ (σ - σ))

/-- The packing at `α` followed by the gathering. -/
def Compress_Φ (α g B a s H : ℝ) (κ σ : ℕ) : TwoTorus → TwoTorus :=
  Compress_gAll (α - g - s) B a s σ (Compress_ksC κ σ) σ ∘ Compress_packAll α g B s H κ σ σ

/-- Its inverse: the gathering undone, then the packing undone. -/
def Compress_Ψ (α g B a s H : ℝ) (κ σ : ℕ) : TwoTorus → TwoTorus :=
  Compress_packInvAll α g B s H κ σ σ ∘ Compress_gInvAll (α - g - s) B a s σ (Compress_ksC κ σ) σ

/-- The gathered parts. -/
def Compress_G (α g B a s : ℝ) (κ σ : ℕ) : Set TwoTorus :=
  Compress_gSj (α - g - s) B a s σ (Compress_ksC κ σ) σ

/-- The material fact. -/
theorem Compress_material {α g B a s H τ : ℝ} {κ η σ NB Na : ℕ} {ng : ℤ} (hB : 0 < B)
    (hτ : 0 < τ) (hBτ : B = NB * τ) (haτ : a = Na * τ) (hNa : 0 < Na) (hgτ : g = ng * τ)
    (h2a : 2 * a ≤ B) (hg : 0 ≤ g) (hK : (2 : ℝ) ^ κ * B = 1) (hH : (2 : ℝ) ^ η * B = H)
    (hs : (2 : ℝ) ^ σ * B = s) (hση : 2 * σ + 2 ≤ η) (hηκ : η ≤ κ) (hα₀ : 0 ≤ α - g - s)
    (hα₁ : α + s ≤ 1) {z : TwoTorus} (hzB : Compress_offB B z)
    (hzX : Compress_offX (α - g - s) τ z) :
    Compress_Φ α g B a s H κ σ z ∈ Compress_G α g B a s κ σ ∩ rowsR H ↔
      (α - g - a < rep z.1 ∧ rep z.1 < α - g) ∧ z ∈ rowsR H := by
  have hσκ : σ ≤ κ := by omega
  have ha0 : 0 < a := by rw [haτ]; exact mul_pos (by exact_mod_cast hNa) hτ
  have haB : a ≤ B := by linarith
  have hs0 : 0 < s := by rw [← hs]; positivity
  have hsa : a ≤ s := by
    have : B ≤ s := by
      rw [← hs]
      have : (1 : ℝ) ≤ 2 ^ σ := one_le_pow₀ (by norm_num)
      nlinarith
    linarith
  have e0 := Compress_slots0 (σ := σ) (a := a) (g := g) (α := α) hB hK (by linarith)
    (by linarith) hzB
  have ec := Compress_chase_iff (a := a) hB haB hg hK hH hs (by omega) hηκ hα₀ hα₁ hzB
  have htop : ∀ k ∈ Compress_ksC κ σ, (k : ℝ) * s + s ≤ 1 := fun k hk => by
    have h1 := (Compress_mem_ksAll.1 hk).1
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ (κ - σ) : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((2 ^ (κ - σ) : ℕ) : ℝ) * s = 1 := by
      push_cast
      rw [← hs, ← hK, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hσκ]
    push_cast at h2 h3
    nlinarith
  obtain ⟨f, b, j1, -, o⟩ := Compress_gather_all (x₀ := α - g - s) (ks := Compress_ksC κ σ)
    hτ hBτ haτ hNa h2a hα₀ hs (by linarith) hs0.le htop σ le_rfl
  have hwX := (Compress_packAll_offX (α := α) (s := s) (H := H) (κ := κ) (σ := σ) hBτ hgτ σ
    hzX).1
  have eg : Compress_packAll α g B s H κ σ σ z ∈ Compress_gSj (α - g - s) B a s σ
        (Compress_ksC κ σ) 0 ↔
      Compress_Φ α g B a s H κ σ z ∈ Compress_G α g B a s κ σ :=
    ⟨f _, fun h => by
      have := b (Compress_gAll (α - g - s) B a s σ (Compress_ksC κ σ) σ
        (Compress_packAll α g B s H κ σ σ z)) h (o _ hwX).1
      rwa [j1] at this⟩
  have eR : Compress_Φ α g B a s H κ σ z ∈ rowsR H ↔ z ∈ rowsR H :=
    (Compress_rowsR_snd (Compress_gAll_snd _ _ _ _ _ _ _ _).1).trans
      (Compress_packAll_rowsR hB hg hK hH hs hση hηκ σ le_rfl z)
  rw [Set.mem_inter_iff, ← eg, ← Compress_slots_gS hs, ← ec, e0, eR]

/-- The translates and the window facts of `Φ`, `Ψ`. -/
theorem Compress_Φ_facts {α g B a s H τ : ℝ} {κ σ NB Na : ℕ} (hB : 0 < B) (hτ : 0 < τ)
    (hBτ : B = NB * τ) (haτ : a = Na * τ) (hNa : 0 < Na) (h2a : 2 * a ≤ B) (hg : 0 ≤ g)
    (hs : (2 : ℝ) ^ σ * B = s) (hα₀ : 0 ≤ α - g - s) (hα₁ : α + s ≤ 1) {η : ℕ}
    (hK : (2 : ℝ) ^ κ * B = 1) (hH : (2 : ℝ) ^ η * B = H) (hση : 2 * σ + 1 ≤ η)
    (hηκ : η ≤ κ) :
    (∀ z ∉ Compress_W (α - g - s) (α + s), Compress_Φ α g B a s H κ σ z = z) ∧
      (∀ z ∉ Compress_W (α - g - s) (α + s), Compress_Ψ α g B a s H κ σ z = z) ∧
      (∀ z ∈ Compress_W (α - g - s) (α + s),
        Compress_Φ α g B a s H κ σ z ∈ Compress_W (α - g - s) (α + s)) ∧
      (∀ z, Compress_Ψ α g B a s H κ σ (Compress_Φ α g B a s H κ σ z) = z) ∧
      ∀ c z, Compress_Φ (α + c) g B a s H κ σ (z + pt c 0) =
          Compress_Φ α g B a s H κ σ z + pt c 0 ∧
        Compress_Ψ (α + c) g B a s H κ σ (z + pt c 0) = Compress_Ψ α g B a s H κ σ z + pt c 0 := by
  have hσκ : σ ≤ κ := by omega
  have ha0 : 0 < a := by rw [haτ]; exact mul_pos (by exact_mod_cast hNa) hτ
  have hs0 : 0 < s := by rw [← hs]; positivity
  have htop : ∀ k ∈ Compress_ksC κ σ, (k : ℝ) * s + s ≤ 1 := fun k hk => by
    have h1 := (Compress_mem_ksAll.1 hk).1
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ (κ - σ) : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((2 ^ (κ - σ) : ℕ) : ℝ) * s = 1 := by
      push_cast
      rw [← hs, ← hK, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hσκ]
    push_cast at h2 h3
    nlinarith
  obtain ⟨p1, p2, p3, -⟩ := Compress_packAll_win (H := H) (κ := κ) hB hg hs hα₀ hα₁ σ le_rfl
  obtain ⟨g1, g2, g3, -⟩ := Compress_gAll_win (x₀ := α - g - s) (ks := Compress_ksC κ σ) ha0 h2a
    hs hα₀ (b' := α + s) hα₁ le_rfl (by linarith) σ le_rfl
  obtain ⟨-, -, j1, -, -⟩ := Compress_gather_all (x₀ := α - g - s) (ks := Compress_ksC κ σ)
    hτ hBτ haτ hNa h2a hα₀ hs (by linarith) hs0.le htop σ le_rfl
  obtain ⟨-, -, i1, -, -⟩ := Compress_chase (a := a) hB (by linarith) hg hK hH hs hση hηκ hα₀
    hα₁ σ le_rfl
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z => ?_, fun c z => ⟨?_, ?_⟩⟩
  · show Compress_gAll (α - g - s) B a s σ (Compress_ksC κ σ) σ
      (Compress_packAll α g B s H κ σ σ z) = z
    rw [p1 z hz]
    exact g1 z hz
  · show Compress_packInvAll α g B s H κ σ σ
      (Compress_gInvAll (α - g - s) B a s σ (Compress_ksC κ σ) σ z) = z
    rw [g3 z hz]
    exact p3 z hz
  · exact g2 _ (p2 z hz)
  · show Compress_packInvAll α g B s H κ σ σ
      (Compress_gInvAll (α - g - s) B a s σ (Compress_ksC κ σ) σ
        (Compress_gAll (α - g - s) B a s σ (Compress_ksC κ σ) σ
          (Compress_packAll α g B s H κ σ σ z))) = z
    rw [j1, i1]
  · show Compress_gAll (α + c - g - s) B a s σ (Compress_ksC κ σ) σ
      (Compress_packAll (α + c) g B s H κ σ σ (z + pt c 0)) = _
    rw [Compress_packAll_trans, show α + c - g - s = α - g - s + c by ring, Compress_gAll_trans]
    rfl
  · show Compress_packInvAll (α + c) g B s H κ σ σ
      (Compress_gInvAll (α + c - g - s) B a s σ (Compress_ksC κ σ) σ (z + pt c 0)) = _
    rw [show α + c - g - s = α - g - s + c by ring, Compress_gInvAll_trans,
      Compress_packInvAll_trans]
    rfl

end TwoThirds
