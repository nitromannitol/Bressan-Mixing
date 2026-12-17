import TwoThirds.Basic

/-!
# Proposition 1.3 from the cost bound of Section 4 and Lemma 2.3

Section 4 of the paper (`.tex` line 399): Lemma 2.3 carries `A` to `A_{H₀}`, shifts of the columns
of odd parity by `H₀/2` make the checkerboard `C_{H₀,ρ₀}` of the input `𝒮₀`, and `refine_0(𝒮₀)`
carries it to `F = A_τ`. Here the shifts cost `m/2`, which the term `m²` of the bound absorbs.
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-! ## Columns -/

theorem mem_column_iff {α β : ℝ} (h0 : 0 ≤ α) (h1 : β < 1) (z : TwoTorus) :
    z ∈ column α β ↔ rep z.1 ∈ Icc α β := by
  constructor
  · rintro ⟨t, ht, e⟩
    rw [← e, rep_coe_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    exact ht
  · intro h
    exact ⟨rep z.1, h, coe_rep z.1⟩

theorem column_zero_one : column 0 1 = univ := by
  ext z
  simp only [mem_univ, iff_true]
  exact ⟨rep z.1, ⟨(rep_mem z.1).1, (rep_mem z.1).2.le⟩, coe_rep z.1⟩

theorem volume_column_of_le {a b : ℝ} (h : b ≤ a) : volume (column a b) = 0 := by
  refine measure_mono_null ?_
    (volume_lines (F := {(a : UnitAddCircle)}) (G := ∅) (finite_singleton _) finite_empty)
  rintro z ⟨t, ⟨h1, h2⟩, e⟩
  left
  show z.1 ∈ ({(a : UnitAddCircle)} : Set UnitAddCircle)
  rw [← e, show t = a by linarith]
  exact mem_singleton _

/-! ## Parities -/

theorem fract_lt_half_iff (u : ℝ) : Int.fract u < 1 / 2 ↔ Even ⌊2 * u⌋ := by
  have e : 2 * u = 2 * Int.fract u + ((2 * ⌊u⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [e, Int.floor_add_intCast]
  have h0 := Int.fract_nonneg u
  have h1 := Int.fract_lt_one u
  by_cases h : Int.fract u < 1 / 2
  · have : ⌊2 * Int.fract u⌋ = 0 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [this]; simp only [h, true_iff, Int.even_iff]; omega
  · have : ⌊2 * Int.fract u⌋ = 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [this]; simp only [h, false_iff, Int.even_iff]; omega

theorem mem_stripes_iff (H : ℝ) (z : TwoTorus) :
    z ∈ stripes H ↔ Even ⌊2 * rep z.2 / H⌋ := by
  show Int.fract (rep z.2 / H) < 1 / 2 ↔ _
  rw [fract_lt_half_iff, mul_div_assoc]

/-- A move up by `H/2` exchanges `A_H` and its complement, for `1/H` an integer. -/
theorem up_mem_stripes {H : ℝ} {M : ℕ} (hH : H * M = 1) (w : TwoTorus) :
    up (H / 2) w ∈ stripes H ↔ w ∉ stripes H := by
  have hH0 : H ≠ 0 := by rintro rfl; simp at hH
  have hM : (M : ℝ) = 1 / H := by rw [eq_div_iff hH0, mul_comm]; exact hH
  rw [mem_stripes_iff, mem_stripes_iff]
  have e1 : (up (H / 2) w).2 = ((rep w.2 + H / 2 : ℝ) : UnitAddCircle) := by
    simp only [up, AddCircle.coe_add, coe_rep]
  have e2 : 2 * rep (up (H / 2) w).2 / H =
      2 * rep w.2 / H + ((1 - 2 * (⌊rep w.2 + H / 2⌋ * (M : ℤ)) : ℤ) : ℝ) := by
    rw [e1, rep_coe, Int.fract]
    push_cast
    rw [hM]
    field_simp
    ring
  rw [e2, Int.floor_add_intCast]
  simp only [Int.even_iff]
  omega

/-! ## The shifts of the columns of odd parity -/

/-- The shifts down by `s` of the columns `[ρ/2 + 2iρ, 3ρ/2 + 2iρ]`, `i < n`. -/
def shiftList (ρ s : ℝ) (n : ℕ) : List Move :=
  (List.range n).map fun i => Move.shift (ρ / 2 + 2 * i * ρ) (3 * ρ / 2 + 2 * i * ρ) s

/-- The points of the columns of `shiftList`. -/
def oddCol (ρ : ℝ) (n : ℕ) (u : UnitAddCircle) : Prop :=
  ∃ i < n, rep u ∈ Icc (ρ / 2 + 2 * (i : ℝ) * ρ) (3 * ρ / 2 + 2 * i * ρ)

theorem shiftList_succ (ρ s : ℝ) (n : ℕ) :
    shiftList ρ s (n + 1) =
      shiftList ρ s n ++ [Move.shift (ρ / 2 + 2 * n * ρ) (3 * ρ / 2 + 2 * n * ρ) s] := by
  simp [shiftList, List.range_succ]

theorem totalCost_shiftList (ρ s : ℝ) (n : ℕ) :
    totalCost (shiftList ρ s n) = n * (2 * |s|) := by
  induction n with
  | zero => simp [shiftList, totalCost]
  | succ n ih =>
    rw [shiftList_succ, totalCost_append, ih]
    simp only [totalCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Move.cost]
    push_cast
    ring

theorem shiftList_valid {ρ : ℝ} (s : ℝ) (n : ℕ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ∀ μ ∈ shiftList ρ s n, μ.Valid := by
  simp only [shiftList, List.mem_map]
  rintro _ ⟨i, -, rfl⟩
  exact ⟨by linarith, by linarith⟩

open scoped Classical in
theorem compose_shiftList {ρ : ℝ} (s : ℝ) (hρ : 0 < ρ) :
    ∀ n : ℕ, 2 * (n : ℝ) * ρ ≤ 1 → ∀ z : TwoTorus,
      compose (shiftList ρ s n) z = if oddCol ρ n z.1 then down s z else z := by
  intro n
  induction n with
  | zero => intro _ z; simp [shiftList, oddCol, compose_nil]
  | succ n ih =>
    intro hn z
    push_cast at hn
    have hn' : 2 * (n : ℝ) * ρ ≤ 1 := by linarith
    rw [shiftList_succ, compose_append, ih hn' z, compose_cons, compose_nil]
    have hcol : ∀ y : TwoTorus, y ∈ column (ρ / 2 + 2 * (n : ℝ) * ρ) (3 * ρ / 2 + 2 * n * ρ) ↔
        rep y.1 ∈ Icc (ρ / 2 + 2 * (n : ℝ) * ρ) (3 * ρ / 2 + 2 * n * ρ) :=
      mem_column_iff (by positivity) (by linarith)
    have hsucc : oddCol ρ (n + 1) z.1 ↔ oddCol ρ n z.1 ∨
        rep z.1 ∈ Icc (ρ / 2 + 2 * (n : ℝ) * ρ) (3 * ρ / 2 + 2 * n * ρ) := by
      constructor
      · rintro ⟨i, hi, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact Or.inl ⟨i, hi, h⟩
        · exact Or.inr h
      · rintro (⟨i, hi, h⟩ | h)
        · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
        · exact ⟨n, Nat.lt_succ_self n, h⟩
    by_cases hz : oddCol ρ n z.1
    · rw [if_pos hz, if_pos (hsucc.2 (Or.inl hz))]
      obtain ⟨i, hi, h⟩ := hz
      have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
      have hnot : rep z.1 ∉ Icc (ρ / 2 + 2 * (n : ℝ) * ρ) (3 * ρ / 2 + 2 * n * ρ) := by
        intro h'
        nlinarith [h.2, h'.1, mul_le_mul_of_nonneg_right hi' hρ.le]
      simp only [Move.map]
      rw [if_neg (show down s z ∉ column _ _ from fun h'' => hnot ((hcol _).1 h''))]
    · rw [if_neg hz]
      simp only [Move.map]
      by_cases h' : rep z.1 ∈ Icc (ρ / 2 + 2 * (n : ℝ) * ρ) (3 * ρ / 2 + 2 * n * ρ)
      · rw [if_pos ((hcol z).2 h'), if_pos (hsucc.2 (Or.inr h'))]
      · rw [if_neg (show z ∉ column _ _ from fun h'' => h' ((hcol z).1 h'')),
          if_neg (fun h'' => (hsucc.1 h'').elim hz h')]

/-- Off the lines `x₁ = (2i + 3/2) ρ`, the columns of `shiftList` are those where
`⌊x₁/ρ + 1/2⌋` is odd. -/
theorem oddCol_iff {ρ : ℝ} {n : ℕ} (hρ : 0 < ρ) (hn : 2 * (n : ℝ) * ρ = 1) (u : UnitAddCircle)
    (hu : ∀ i < n, rep u ≠ (2 * i + 3 / 2) * ρ) :
    oddCol ρ n u ↔ Odd ⌊rep u / ρ + 1 / 2⌋ := by
  have h0 := (rep_mem u).1
  have h1 := (rep_mem u).2
  constructor
  · rintro ⟨i, hi, ha, hb⟩
    have hb' : rep u < 3 * ρ / 2 + 2 * i * ρ :=
      lt_of_le_of_ne hb (fun h => hu i hi (by rw [h]; ring))
    have l1 : 2 * (i : ℝ) + 1 / 2 ≤ rep u / ρ := by rw [le_div_iff₀ hρ]; linarith
    have l2 : rep u / ρ < 2 * (i : ℝ) + 3 / 2 := by rw [div_lt_iff₀ hρ]; linarith
    exact ⟨i, Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  · rintro ⟨j, hj⟩
    obtain ⟨hj1, hj2⟩ := Int.floor_eq_iff.1 hj
    push_cast at hj1 hj2
    have hq0 : 0 ≤ rep u / ρ := div_nonneg h0 hρ.le
    have hq1 : rep u / ρ < 2 * n := by rw [div_lt_iff₀ hρ]; linarith
    have hj0 : (-1 : ℤ) < j := by exact_mod_cast (by linarith : (-1 : ℝ) < j)
    have hjn : j < (n : ℤ) := by exact_mod_cast (by linarith : (j : ℝ) < n)
    have hc : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    refine ⟨j.toNat, by omega, ?_, ?_⟩
    · rw [hc]
      have : 2 * (j : ℝ) + 1 / 2 ≤ rep u / ρ := by linarith
      rw [le_div_iff₀ hρ] at this; linarith
    · rw [hc]
      have : rep u / ρ ≤ 2 * (j : ℝ) + 3 / 2 := by linarith
      rw [div_le_iff₀ hρ] at this; linarith

/-! ## Images under the shifts -/

open scoped Classical in
theorem image_eq_of_ite {f : TwoTorus → TwoTorus} (p : UnitAddCircle → Prop) (s : ℝ)
    (hf : ∀ z, f z = if p z.1 then down s z else z) (S : Set TwoTorus) :
    f '' S = {w | (if p w.1 then up s w else w) ∈ S} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [hf]
    by_cases h : p z.1
    · simpa [h, down, up] using hz
    · simpa [h] using hz
  · intro hw
    by_cases h : p w.1
    · refine ⟨up s w, by simpa [h] using hw, ?_⟩
      rw [hf]; simp [h, up, down]
    · exact ⟨w, by simpa [h] using hw, by rw [hf]; simp [h]⟩

theorem volume_image_null {f : TwoTorus → TwoTorus} {s : ℝ}
    (hf : ∀ z, f z = z ∨ f z = down s z) {N : Set TwoTorus} (hN : volume N = 0) :
    volume (f '' N) = 0 := by
  have hup : MeasurePreserving (up s) volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_add_right volume (s : UnitAddCircle))
  refine measure_mono_null ?_ (measure_union_null hN (hup.quasiMeasurePreserving.preimage_null hN))
  rintro _ ⟨z, hz, rfl⟩
  rcases hf z with h | h
  · rw [h]; exact Or.inl hz
  · rw [h]; right
    show up s (down s z) ∈ N
    simpa [up, down] using hz

open scoped Classical in
/-- The shifts carry `A_H` to the checkerboard `C_{H,ρ}`, up to a null set. -/
theorem shift_image_ae {H ρ : ℝ} {M n : ℕ} (hH : H * M = 1) (hρ : 0 < ρ)
    (hn : 2 * (n : ℝ) * ρ = 1) :
    volume ((compose (shiftList ρ (H / 2) n) '' stripes H) ∆ checker H ρ 0) = 0 := by
  rw [image_eq_of_ite (oddCol ρ n) (H / 2) (compose_shiftList _ hρ n hn.le)]
  let G : Set UnitAddCircle := ((Finset.range n).image
    fun i : ℕ => (((2 * i + 3 / 2) * ρ : ℝ) : UnitAddCircle) : Set UnitAddCircle)
  refine measure_mono_null ?_ (volume_lines (F := G) (G := ∅) (Finset.finite_toSet _) finite_empty)
  intro z hz
  refine Or.inl (by_contra fun hG => ?_)
  have hu : ∀ i < n, rep z.1 ≠ (2 * i + 3 / 2) * ρ := by
    intro i hi he
    apply hG
    show z.1 ∈ G
    simp only [G, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
    exact ⟨i, hi, by rw [← he, coe_rep]⟩
  have key := oddCol_iff hρ hn z.1 hu
  have hiff : ((if oddCol ρ n z.1 then up (H / 2) z else z) ∈ stripes H) ↔
      z ∈ checker H ρ 0 := by
    show _ ↔ Even (⌊2 * rep z.2 / H⌋ + ⌊(rep z.1 - 0) / ρ + 1 / 2⌋)
    rw [sub_zero, Int.even_add, ← mem_stripes_iff, ← Int.not_odd_iff_even, ← key]
    by_cases ho : oddCol ρ n z.1
    · rw [if_pos ho, up_mem_stripes hH]; tauto
    · rw [if_neg ho]; tauto
  rw [Set.mem_symmDiff, Set.mem_setOf_eq, hiff] at hz
  tauto

/-! ## Proposition 1.3 -/

theorem image_symmDiff_subset (f : TwoTorus → TwoTorus) (s t : Set TwoTorus) :
    (f '' s) ∆ (f '' t) ⊆ f '' (s ∆ t) := by
  intro y hy
  rw [Set.mem_symmDiff] at hy
  rcases hy with ⟨⟨x, hx, rfl⟩, h⟩ | ⟨⟨x, hx, rfl⟩, h⟩
  · exact ⟨x, by rw [Set.mem_symmDiff]; exact Or.inl ⟨hx, fun hx' => h ⟨x, hx', rfl⟩⟩, rfl⟩
  · exact ⟨x, by rw [Set.mem_symmDiff]; exact Or.inr ⟨hx, fun hx' => h ⟨x, hx', rfl⟩⟩, rfl⟩

theorem nat_lt_two_pow (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

/-- `τ = 1/N` for the natural number `N = 2^(J + Q + 2k + 11(24 + k))`. -/
theorem tau_eq (k J : ℕ) :
    Par.tau k J = 1 / ((2 ^ (J + Par.Q k + 2 * k + 11 * (24 + k)) : ℕ) : ℝ) := by
  simp only [Par.tau, Par.w, Par.rho, Par.H, Par.K, Par.m]
  push_cast
  simp only [div_pow, one_pow]
  field_simp
  ring

theorem proposition_1_3_of (h4 : section_4_statement) (h23 : lemma_2_3_statement) :
    proposition_1_3_statement := by
  obtain ⟨C₄, hC₄, k₀, h4⟩ := h4
  refine ⟨max (2 ^ (k₀ + 1)) (13 + 100000 * C₄), lt_max_of_lt_left (by positivity), ?_⟩
  intro J k hCk
  have hk : k₀ + 1 ≤ k :=
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (le_trans (le_max_left _ _) hCk)
  have hk1 : 1 ≤ k := by omega
  have hm0 : (0 : ℝ) < 2 ^ k := by positivity
  have hm1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hkm : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast Nat.succ_le_of_lt (nat_lt_two_pow k)
  have eH : Par.H k 0 = 1 / 2 ^ k := by simp [Par.H, Par.m]
  have eρ : Par.rho k 0 = 1 / 2 ^ k / 2 ^ k := by simp [Par.rho, Par.H, Par.m]
  -- Lemma 2.3 carries `A` to `A_{H₀}`.
  obtain ⟨ms₁, hv₁, hc₁, -, ha₁⟩ := h23 0 1 1 k le_rfl one_pos (by norm_num) le_rfl hk1
  simp only [Nat.cast_one, div_one, mul_one, zero_add, column_zero_one] at hc₁ ha₁
  have hY : volume ((compose ms₁ '' stripes 1) ∆ stripes (Par.H k 0)) = 0 := by
    unfold AgreeOn at ha₁; rw [inter_univ] at ha₁; rw [eH]; exact ha₁
  -- The shifts of the columns of odd parity make the checkerboard.
  obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = 2 ^ (k - 1) * 2 ^ k := ⟨_, rfl⟩
  have h2 : (2 : ℝ) ^ (k - 1) * 2 = 2 ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk1]
  have hn : 2 * (n : ℝ) * Par.rho k 0 = 1 := by
    rw [eρ, hn_def]; push_cast
    rw [show 2 * ((2 : ℝ) ^ (k - 1) * 2 ^ k) = 2 ^ k * 2 ^ k by rw [← h2]; ring]
    field_simp
  have hnm : (n : ℝ) ≤ (2 ^ k) ^ 2 := by
    rw [hn_def]; push_cast; rw [sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)) hm0.le
  have hρ0 : 0 < Par.rho k 0 := by rw [eρ]; positivity
  have hn1 : (1 : ℝ) ≤ n := by
    rw [hn_def]; push_cast
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hm1
  have hρ1 : Par.rho k 0 ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hn1 hρ0.le]
  have hH0 : 0 < Par.H k 0 := by rw [eH]; positivity
  have hH1 : Par.H k 0 ≤ 1 := by rw [eH]; exact (div_le_one hm0).2 hm1
  have hM : Par.H k 0 * ((2 ^ k : ℕ) : ℝ) = 1 := by rw [eH]; push_cast; field_simp
  have hf : ∀ z, compose (shiftList (Par.rho k 0) (Par.H k 0 / 2) n) z = z ∨
      compose (shiftList (Par.rho k 0) (Par.H k 0 / 2) n) z = down (Par.H k 0 / 2) z := by
    intro z
    rw [compose_shiftList _ hρ0 n hn.le]
    split_ifs <;> simp
  obtain ⟨X, hXdef⟩ : ∃ X, X = compose (shiftList (Par.rho k 0) (Par.H k 0 / 2) n) ''
      (compose ms₁ '' stripes 1) := ⟨_, rfl⟩
  have hX : volume (X ∆ checker (Par.H k 0) (Par.rho k 0) 0) = 0 := by
    rw [hXdef]
    exact measure_mono_null (symmDiff_triangle _
        (compose (shiftList (Par.rho k 0) (Par.H k 0 / 2) n) '' stripes (Par.H k 0)) _)
      (measure_union_null (measure_mono_null (image_symmDiff_subset _ _ _) (volume_image_null hf hY))
        (shift_image_ae hM hρ0 hn))
  have hAg : Agrees k (max J 1) 0 (S0 k) X := by
    refine ⟨?_, ?_, Or.inl ?_⟩
    · intro D hD j _
      simp only [S0, List.mem_singleton] at hD
      subst hD
      exact measure_mono_null inter_subset_right (volume_column_of_le (by simp))
    · intro p hp
      simp [S0] at hp
    · intro D hD
      simp only [S0, List.mem_singleton] at hD
      subst hD
      exact measure_mono_null inter_subset_left hX
  -- `refine_0(𝒮₀)` carries it to `F`.
  obtain ⟨ms₃, hv₃, hA₃, hc₃⟩ := h4 k (max J 1) (by omega) (le_max_right _ _) X hAg
  have hL : spanLeft (S0 k) = 0 := rfl
  have hR : spanRight k 0 (S0 k) = 1 := by
    show (0 : ℝ) + ((2 ^ (2 * k) : ℕ) : ℝ) * Par.rho k 0 = 1
    rw [eρ]; push_cast; rw [pow_mul', zero_add, sq]; field_simp
  unfold PropA AgreeOn at hA₃
  rw [hL, hR, column_zero_one, inter_univ, Par.F, tau_eq] at hA₃
  refine ⟨ms₁ ++ shiftList (Par.rho k 0) (Par.H k 0 / 2) n ++ ms₃, ?_, ?_,
    2 ^ (max J 1 + Par.Q k + 2 * k + 11 * (24 + k)), ?_, ?_⟩
  · intro μ hμ
    rcases List.mem_append.1 hμ with hμ | hμ
    · rcases List.mem_append.1 hμ with hμ | hμ
      · exact (hv₁ μ hμ).2
      · exact shiftList_valid _ n hρ0.le hρ1 μ hμ
    · exact hv₃ μ hμ
  · rw [totalCost_append, totalCost_append, totalCost_shiftList]
    have hc₂ : (n : ℝ) * (2 * |Par.H k 0 / 2|) ≤ (2 ^ k) ^ 2 := by
      rw [abs_of_pos (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hH1 (by positivity : (0 : ℝ) ≤ n)]
    rw [show Par.m k = (2 : ℝ) ^ k from rfl] at hc₃
    set L := Real.log ((2 : ℝ) ^ k) with hL
    have hL0 : 0 ≤ L := Real.log_nonneg hm1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hΛL : ((Par.Lambda k : ℕ) : ℝ) ≤ 37 * L := by
      rw [hL, Real.log_pow]
      simp only [Par.Lambda]; push_cast
      linarith [Real.log_two_gt_d9,
        mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_gt_d9) (by positivity : (0 : ℝ) ≤ k)]
    have hΛm : ((Par.Lambda k : ℕ) : ℝ) ≤ 25 * 2 ^ k := by
      simp only [Par.Lambda]; push_cast; linarith
    have hP0 : (0 : ℝ) ≤ ((Par.Lambda k : ℕ) : ℝ) ^ 3 := by positivity
    have hP37 : ((Par.Lambda k : ℕ) : ℝ) ^ 3 ≤ 50653 * L ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hΛL 3
      linarith [show (37 * L) ^ 3 = 50653 * L ^ 3 by ring]
    have hP25 : ((Par.Lambda k : ℕ) : ℝ) ^ 3 ≤ 15625 * ((2 : ℝ) ^ k) ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hΛm 3
      linarith [show (25 * (2 : ℝ) ^ k) ^ 3 = 15625 * ((2 : ℝ) ^ k) ^ 3 by ring]
    have hJ' : ((max J 1 : ℕ) : ℝ) ≤ J + 1 := by exact_mod_cast (by omega : max J 1 ≤ J + 1)
    have hJ0 : (0 : ℝ) ≤ J := by positivity
    have hT : ((max J 1 : ℕ) : ℝ) * ((Par.Lambda k : ℕ) : ℝ) ^ 3 / 2 ^ k ≤
        50653 * (J * L ^ 3 / 2 ^ k) + 15625 * ((2 : ℝ) ^ k) ^ 2 := by
      rw [div_le_iff₀ hm0, add_mul, mul_assoc 50653, div_mul_cancel₀ _ hm0.ne']
      linarith [mul_le_mul_of_nonneg_right hJ' hP0, mul_le_mul_of_nonneg_left hP37 hJ0]
    have hB0 : 0 ≤ (J : ℝ) * L ^ 3 / 2 ^ k := by positivity
    have hA0 : (0 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := by positivity
    have hmm : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ 2 := le_self_pow₀ hm1 (by norm_num)
    have hc₃' : totalCost ms₃ ≤
        C₄ * (((2 : ℝ) ^ k) ^ 2 + (50653 * (J * L ^ 3 / 2 ^ k) + 15625 * ((2 : ℝ) ^ k) ^ 2)) :=
      le_trans hc₃ (mul_le_mul_of_nonneg_left (by linarith) hC₄.le)
    have hmax := mul_le_mul_of_nonneg_right
      (le_max_right (2 ^ (k₀ + 1) : ℝ) (13 + 100000 * C₄)) (add_nonneg hA0 hB0)
    linarith [mul_nonneg hC₄.le hA0, mul_nonneg hC₄.le hB0]
  · push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · have e : compose (ms₁ ++ shiftList (Par.rho k 0) (Par.H k 0 / 2) n ++ ms₃) =
        compose ms₃ ∘ compose (shiftList (Par.rho k 0) (Par.H k 0 / 2) n) ∘ compose ms₁ :=
      funext fun z => by simp only [compose_append, Function.comp_apply]
    rw [e, image_comp, image_comp, ← hXdef]
    exact hA₃

end TwoThirds
