import TwoThirds.CompressMain

/-!
# Lemma 3.2: the pointwise identity of the construction (`.tex` lines 366, 368)

The construction is σ, the packing and the gathering at both centres (`Φ₀`, `Φ₁`), the cross
exchange χ, their undo (`Ψ₁`, `Ψ₀`), and σ again. Off the horizontal lines at the multiples of `B`
and the vertical lines at `x₀ + n τ`, it is `compressTarget` (`Compress_target_pt`):
* `Compress_conj` turns `Ψ₀ Ψ₁ χ Φ₁ Φ₀` into the exchange of `{Φ₀ ∈ G ∩ ℛ}` with its translate;
* the material fact (`Compress_material`) makes it the exchange of the slots `(p₀, p₀ + 2d)` and
  `(p₁, p₁ + 2d)` on `ℛ` (`Compress_swap_ex`);
* conjugated by σ, that exchange is `compressTarget` (`Compress_sigma`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

theorem Compress_swap_snd (E : Set TwoTorus) (a b w : ℝ) (z : TwoTorus) :
    (swapColumns E a b w z).2 = z.2 := by
  unfold swapColumns
  split_ifs <;> rfl

theorem Compress_sig_snd (E : Set TwoTorus) (l d p₀ A A' p₁ : ℝ) (z : TwoTorus) :
    (Compress_sig E l d p₀ A A' p₁ z).2 = z.2 := by
  unfold Compress_sig
  rw [Compress_swap_snd, Compress_swap_snd, Compress_swap_snd]

theorem Compress_offB_snd {B : ℝ} {w z : TwoTorus} (h : w.2 = z.2) (hz : Compress_offB B z) :
    Compress_offB B w := by
  intro n hn
  rw [h] at hn
  exact hz n hn

theorem Compress_offX_swap {E : Set TwoTorus} {a b w x₀ τ : ℝ} {z : TwoTorus} {m : ℤ}
    (hm : b - a = m * τ) (hz : Compress_offX x₀ τ z) :
    Compress_offX x₀ τ (swapColumns E a b w z) := by
  have hv : (pt (b - a) 0).1 = ((m * τ : ℝ) : UnitAddCircle) := by
    show ((b - a : ℝ) : UnitAddCircle) = _
    rw [hm]
  have h1 := Compress_offX_add hv hz
  unfold swapColumns
  split_ifs
  · rw [show ((z.1 + ((b - a : ℝ) : UnitAddCircle), z.2) : TwoTorus) = z + pt (b - a) 0 from
      Prod.ext rfl (by simp [pt])]
    exact h1.1
  · rw [show ((z.1 - ((b - a : ℝ) : UnitAddCircle), z.2) : TwoTorus) = z - pt (b - a) 0 from
      Prod.ext rfl (by simp [pt])]
    exact h1.2
  · exact hz

theorem Compress_offX_repZ {x₀ τ : ℝ} {z : TwoTorus} (hz : Compress_offX x₀ τ z) (n : ℤ) :
    rep z.1 ≠ x₀ + n * τ := fun h => hz n (by rw [← coe_rep z.1, h])

/-- A window moved by `c` is the window of the moved points. -/
theorem Compress_W_add {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hbc : b + c ≤ 1)
    (z : TwoTorus) : z + pt c 0 ∈ Compress_W (a + c) (b + c) ↔ z ∈ Compress_W a b := by
  have hm := rep_mem z.1
  have hrep : rep (z + pt c 0).1 = Int.fract (rep z.1 + c) := by
    have : (z + pt c 0).1 = ((rep z.1 + c : ℝ) : UnitAddCircle) := by
      simp only [Prod.fst_add, pt, AddCircle.coe_add, coe_rep]
    rw [this, rep_coe]
  show (a + c < rep (z + pt c 0).1 ∧ rep (z + pt c 0).1 < b + c) ↔ (a < rep z.1 ∧ rep z.1 < b)
  rw [hrep]
  by_cases h : rep z.1 + c < 1
  · rw [Int.fract_eq_self.2 ⟨by linarith [hm.1], h⟩]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · have h' : 1 ≤ rep z.1 + c := not_lt.1 h
    have f : Int.fract (rep z.1 + c) = rep z.1 + c - 1 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith [hm.2], 1, by push_cast; ring⟩
    rw [f]
    constructor <;> rintro ⟨h1, h2⟩ <;> exfalso <;> linarith [hm.1, hm.2]

/-- On a set of whole horizontal lines, an exchange of columns is an exchange of sets. -/
theorem Compress_swap_ex {E : Set TwoTorus} (hE : ∀ z z' : TwoTorus, z.2 = z'.2 → (z ∈ E ↔ z' ∈ E))
    {a b w δ : ℝ} (hδ : b = a + δ) (ha : 0 ≤ a) (_hw : 0 ≤ w) (hab : a + w ≤ b) (hb : b + w ≤ 1)
    (z : TwoTorus) :
    swapColumns E a b w z = exchange {z | z ∈ E ∧ a < rep z.1 ∧ rep z.1 < a + w}
      {z | z - pt δ 0 ∈ {z | z ∈ E ∧ a < rep z.1 ∧ rep z.1 < a + w}} (pt δ 0) z := by
  have hm := rep_mem z.1
  have hsub : (z - pt δ 0).2 = z.2 := by simp [pt]
  have hrep : rep (z - pt δ 0).1 = Int.fract (rep z.1 - δ) := by
    have : (z - pt δ 0).1 = ((rep z.1 - δ : ℝ) : UnitAddCircle) := by
      simp only [Prod.fst_sub, pt, AddCircle.coe_sub, coe_rep]
    rw [this, rep_coe]
  have e : b - a = δ := by rw [hδ]; ring
  unfold swapColumns
  rw [e]
  by_cases c1 : z ∈ E ∧ a < rep z.1 ∧ rep z.1 < a + w
  · rw [if_pos c1, ex_left (show z ∈ {z | z ∈ E ∧ a < rep z.1 ∧ rep z.1 < a + w} from c1)]
    exact Prod.ext rfl (by simp [pt])
  · rw [if_neg c1]
    by_cases c2 : z ∈ E ∧ b < rep z.1 ∧ rep z.1 < b + w
    · rw [if_pos c2]
      have hq : z - pt δ 0 ∈ {z | z ∈ E ∧ a < rep z.1 ∧ rep z.1 < a + w} := by
        refine ⟨(hE _ z hsub).2 c2.1, ?_⟩
        rw [hrep, Int.fract_eq_self.2 ⟨by linarith [c2.2.1], by linarith [hm.2]⟩]
        exact ⟨by linarith [c2.2.1], by linarith [c2.2.2]⟩
      rw [ex_right (show z ∉ {z | z ∈ E ∧ a < rep z.1 ∧ rep z.1 < a + w} from c1) hq]
      exact Prod.ext rfl (by simp [pt])
    · rw [if_neg c2]
      have hq : z - pt δ 0 ∉ {z | z ∈ E ∧ a < rep z.1 ∧ rep z.1 < a + w} := by
        rintro ⟨h1, h2, h3⟩
        apply c2
        refine ⟨(hE _ z hsub).1 h1, ?_⟩
        rw [hrep, Int.fract] at h2 h3
        have f1 := Int.floor_le (rep z.1 - δ)
        have f2 := Int.lt_floor_add_one (rep z.1 - δ)
        have n1 : ⌊rep z.1 - δ⌋ < 1 := by
          have : ((⌊rep z.1 - δ⌋ : ℤ) : ℝ) < 1 := by linarith [hm.2]
          exact_mod_cast this
        have n2 : (-2 : ℤ) < ⌊rep z.1 - δ⌋ := by
          have : ((-2 : ℤ) : ℝ) < ⌊rep z.1 - δ⌋ := by push_cast; linarith [hm.1]
          exact_mod_cast this
        rcases (show ⌊rep z.1 - δ⌋ = 0 ∨ ⌊rep z.1 - δ⌋ = -1 by omega) with h | h
        · rw [h] at h2 h3
          push_cast at h2 h3
          exact ⟨by linarith, by linarith⟩
        · rw [h] at h2 h3
          push_cast at h2 h3
          exfalso
          linarith [hm.1]
      rw [ex_none (show z ∉ {z | z ∈ E ∧ a < rep z.1 ∧ rep z.1 < a + w} from c1)
        (show z ∉ {z | z - pt δ 0 ∈ {z | z ∈ E ∧ a < rep z.1 ∧ rep z.1 < a + w}} from hq)]

/-- The gathered parts lie in the window. -/
theorem Compress_G_sub {α g B a s : ℝ} {κ σ : ℕ} (hg : 0 ≤ g) (ha : 0 < a)
    (hBs : B * 2 ^ σ = s) (haB : a ≤ B) (hα₀ : 0 ≤ α - g - s) (hα₁ : α + s ≤ 1) :
    Compress_G α g B a s κ σ ⊆ Compress_W (α - g - s) (α + s) := by
  intro z hz
  rw [Compress_G_eq] at hz
  obtain ⟨b, hb, hz'⟩ := hz
  obtain ⟨m, -, rfl⟩ := List.mem_map.1 hb
  have e0 : ((0 : ℕ) : ℝ) * (B * 2 ^ σ) = 0 := by simp
  have h2 : (0 : ℝ) < 2 ^ σ := by positivity
  have hav : a * 2 ^ σ ≤ B * 2 ^ σ := mul_le_mul_of_nonneg_right haB h2.le
  have hs0 : 0 ≤ s := by rw [← hBs]; exact mul_nonneg (by linarith) h2.le
  have h0 : 0 ≤ α - g - s + ((0 : ℕ) : ℝ) * (B * 2 ^ σ) + (B * 2 ^ σ - a * 2 ^ σ) := by
    linarith
  have h1 : α - g - s + ((0 : ℕ) : ℝ) * (B * 2 ^ σ) + (B * 2 ^ σ - a * 2 ^ σ) + a * 2 ^ σ ≤ 1 := by
    linarith
  have := Compress_rows_x' h0 h1 hz'
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The pointwise identity of the construction. -/
theorem Compress_target_pt {l r d d' α₀ c g p₀ p₁ B s H τ : ℝ} {κ η σ NB Na : ℕ} {ng : ℤ}
    (hB : 0 < B) (hτ : 0 < τ) (hBτ : B = NB * τ) (haτ : 2 * d = Na * τ) (hNa : 0 < Na)
    (hgτ : g = ng * τ) (h2a : 2 * (2 * d) ≤ B) (hg : 0 ≤ g) (hK : (2 : ℝ) ^ κ * B = 1)
    (hH : (2 : ℝ) ^ η * B = H) (hs : (2 : ℝ) ^ σ * B = s) (hση : 2 * σ + 2 ≤ η) (hηκ : η ≤ κ)
    (hd : 0 < d) (hl : 0 ≤ l - d) (o1 : l + d ≤ p₀) (o2 : p₀ + 2 * d ≤ l + r - 2 * d - d')
    (o3 : l + r - 2 * d - d' + d ≤ l + r + d + d') (o4 : l + r + d + d' + d ≤ p₁)
    (o5 : p₁ + 2 * d ≤ 1) (hp₀ : α₀ - g - 2 * d = p₀) (hp₁ : p₀ + c = p₁)
    (hα₀ : 0 ≤ α₀ - g - s) (hα₁ : α₀ + c + s ≤ 1) (hsep : α₀ + s ≤ α₀ + c - g - s)
    (hbr : ∀ b ∈ [l - d, l, l + d, p₀, p₀ + d, p₀ + 2 * d, l + r - 2 * d - d',
      l + r - 2 * d - d' + d, l + r + d + d', l + r + d + d' + d, p₁, p₁ + d, p₁ + 2 * d],
      ∃ n : ℤ, b = α₀ - g - s + n * τ)
    {z : TwoTorus} (hzB : Compress_offB B z) (hzX : Compress_offX (α₀ - g - s) τ z) :
    Compress_sig (rowsR H) l d p₀ (l + r - 2 * d - d') (l + r + d + d') p₁
      (Compress_Ψ α₀ g B (2 * d) s H κ σ (Compress_Ψ (α₀ + c) g B (2 * d) s H κ σ
        (exchange (Compress_G α₀ g B (2 * d) s κ σ ∩ rowsR H)
          {w | w - pt c 0 ∈ Compress_G α₀ g B (2 * d) s κ σ ∩ rowsR H} (pt c 0)
          (Compress_Φ (α₀ + c) g B (2 * d) s H κ σ (Compress_Φ α₀ g B (2 * d) s H κ σ
            (Compress_sig (rowsR H) l d p₀ (l + r - 2 * d - d') (l + r + d + d') p₁ z)))))) =
      compressTarget H l r d d' z := by
  have hE : ∀ z z' : TwoTorus, z.2 = z'.2 → (z ∈ rowsR H ↔ z' ∈ rowsR H) :=
    fun z z' h => Compress_rowsR_snd h
  have h2σ : (0 : ℝ) < 2 ^ σ := by positivity
  have hBs : B * 2 ^ σ = s := by rw [← hs]; ring
  have hsB : B ≤ s := by
    rw [← hs]
    nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := σ)]
  have hc0 : 0 ≤ c := by linarith
  -- the grid
  have grid : ∀ b ∈ [l - d, l, l + d, p₀, p₀ + d, p₀ + 2 * d, l + r - 2 * d - d',
      l + r - 2 * d - d' + d, l + r + d + d', l + r + d + d' + d, p₁, p₁ + d, p₁ + 2 * d],
      ∀ b' ∈ [l - d, l, l + d, p₀, p₀ + d, p₀ + 2 * d, l + r - 2 * d - d',
      l + r - 2 * d - d' + d, l + r + d + d', l + r + d + d' + d, p₁, p₁ + d, p₁ + 2 * d],
      ∃ m : ℤ, b' - b = m * τ := fun b hb b' hb' => by
    obtain ⟨n, hn⟩ := hbr b hb
    obtain ⟨n', hn'⟩ := hbr b' hb'
    exact ⟨n' - n, by rw [hn, hn']; push_cast; ring⟩
  obtain ⟨m3, e3⟩ := grid (l + r - 2 * d - d') (by simp) (p₁ + d) (by simp)
  obtain ⟨m2, e2⟩ := grid (l + r + d + d') (by simp) p₁ (by simp)
  obtain ⟨m1, e1⟩ := grid (l - d) (by simp) p₀ (by simp)
  obtain ⟨mc, ec⟩ := grid p₀ (by simp) p₁ (by simp)
  -- the point after σ
  have hyB := Compress_offB_snd (Compress_sig_snd (rowsR H) l d p₀ (l + r - 2 * d - d')
    (l + r + d + d') p₁ z) hzB
  have hyX : Compress_offX (α₀ - g - s) τ
      (Compress_sig (rowsR H) l d p₀ (l + r - 2 * d - d') (l + r + d + d') p₁ z) :=
    Compress_offX_swap e1 (Compress_offX_swap e2 (Compress_offX_swap e3 hzX))
  have hx : ∀ b ∈ [l - d, l, l + d, p₀, p₀ + d, p₀ + 2 * d, l + r - 2 * d - d',
      l + r - 2 * d - d' + d, l + r + d + d', l + r + d + d' + d, p₁, p₁ + d, p₁ + 2 * d],
      rep z.1 ≠ b := fun b hb => by
    obtain ⟨n, hn⟩ := hbr b hb
    rw [hn]
    exact Compress_offX_repZ hzX n
  have hsig := Compress_sigma hE hd hl o1 o2 o3 o4 o5 hx
  obtain ⟨y, hy⟩ : ∃ y, y =
      Compress_sig (rowsR H) l d p₀ (l + r - 2 * d - d') (l + r + d + d') p₁ z := ⟨_, rfl⟩
  rw [← hy] at hyB hyX hsig ⊢
  have hcv : (pt c 0).1 = ((mc * τ : ℝ) : UnitAddCircle) := by
    show ((c : ℝ) : UnitAddCircle) = _
    rw [show c = p₁ - p₀ by linarith, ec]
  have hycX := (Compress_offX_add hcv hyX).2
  have hycB : Compress_offB B (y - pt c 0) := Compress_offB_snd (by simp [pt]) hyB
  have mat : ∀ w, Compress_offB B w → Compress_offX (α₀ - g - s) τ w →
      (Compress_Φ α₀ g B (2 * d) s H κ σ w ∈ Compress_G α₀ g B (2 * d) s κ σ ∩ rowsR H ↔
        (α₀ - g - 2 * d < rep w.1 ∧ rep w.1 < α₀ - g) ∧ w ∈ rowsR H) := fun w hwB hwX =>
    Compress_material (α := α₀) (a := 2 * d) (H := H) hB hτ hBτ haτ hNa hgτ h2a hg hK hH hs
      hση hηκ hα₀ (by linarith) hwB hwX
  have F0 := Compress_Φ_facts (α := α₀) (a := 2 * d) (H := H) (κ := κ) hB hτ hBτ haτ hNa h2a
    hg hs hα₀ (by linarith) hK hH (by omega) hηκ
  have F1 := Compress_Φ_facts (α := α₀ + c) (a := 2 * d) (H := H) (κ := κ) hB hτ hBτ haτ hNa
    h2a hg hs (by linarith) hα₁ hK hH (by omega) hηκ
  have hW : ∀ w ∈ Compress_W (α₀ - g - s) (α₀ + s), w ∉ Compress_W (α₀ + c - g - s) (α₀ + c + s) :=
    fun w hw hw' => by
      have h1 : α₀ - g - s < rep w.1 ∧ rep w.1 < α₀ + s := hw
      have h2 : α₀ + c - g - s < rep w.1 ∧ rep w.1 < α₀ + c + s := hw'
      linarith [h1.2, h2.1]
  have hWc : ∀ w, w + pt c 0 ∈ Compress_W (α₀ + c - g - s) (α₀ + c + s) ↔
      w ∈ Compress_W (α₀ - g - s) (α₀ + s) := fun w => by
    have := Compress_W_add (a := α₀ - g - s) (b := α₀ + s) (c := c) hα₀ (by linarith) hc0
      (by linarith) w
    rwa [show α₀ - g - s + c = α₀ + c - g - s by ring, show α₀ + s + c = α₀ + c + s by ring]
      at this
  have hG : Compress_G α₀ g B (2 * d) s κ σ ∩ rowsR H ⊆ Compress_W (α₀ - g - s) (α₀ + s) :=
    fun w hw => Compress_G_sub hg (by linarith) hBs (by linarith) hα₀ (by linarith) hw.1
  have key := Compress_conj (Φ₀ := Compress_Φ α₀ g B (2 * d) s H κ σ)
    (Φ₁ := Compress_Φ (α₀ + c) g B (2 * d) s H κ σ) (Ψ₀ := Compress_Ψ α₀ g B (2 * d) s H κ σ)
    (Ψ₁ := Compress_Ψ (α₀ + c) g B (2 * d) s H κ σ) (c := pt c 0) hW hWc F0.1 F0.2.1 F0.2.2.1
    F0.2.2.2.1 F1.1 F1.2.1 (fun w => (F0.2.2.2.2 c w).1) (fun w => (F0.2.2.2.2 c w).2) hG y
  rw [key]
  have m0 : y ∈ {w | Compress_Φ α₀ g B (2 * d) s H κ σ w ∈
        Compress_G α₀ g B (2 * d) s κ σ ∩ rowsR H} ↔
      y ∈ {w | w ∈ rowsR H ∧ p₀ < rep w.1 ∧ rep w.1 < p₀ + 2 * d} := by
    show Compress_Φ α₀ g B (2 * d) s H κ σ y ∈ Compress_G α₀ g B (2 * d) s κ σ ∩ rowsR H ↔
      (y ∈ rowsR H ∧ p₀ < rep y.1 ∧ rep y.1 < p₀ + 2 * d)
    rw [mat y hyB hyX]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h3, by linarith, by linarith⟩
    · rintro ⟨h3, h1, h2⟩
      exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have m1 : y ∈ {w | Compress_Φ α₀ g B (2 * d) s H κ σ (w - pt c 0) ∈
        Compress_G α₀ g B (2 * d) s κ σ ∩ rowsR H} ↔
      y ∈ {w | w - pt c 0 ∈ {w | w ∈ rowsR H ∧ p₀ < rep w.1 ∧ rep w.1 < p₀ + 2 * d}} := by
    show Compress_Φ α₀ g B (2 * d) s H κ σ (y - pt c 0) ∈
        Compress_G α₀ g B (2 * d) s κ σ ∩ rowsR H ↔
      (y - pt c 0 ∈ rowsR H ∧ p₀ < rep (y - pt c 0).1 ∧ rep (y - pt c 0).1 < p₀ + 2 * d)
    rw [mat (y - pt c 0) hycB hycX]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h3, by linarith, by linarith⟩
    · rintro ⟨h3, h1, h2⟩
      exact ⟨⟨by linarith, by linarith⟩, h3⟩
  rw [Compress_ex_congr m0 m1, ← Compress_swap_ex hE (a := p₀) (b := p₁) (w := 2 * d) (δ := c)
    (by linarith) (by linarith) (by linarith) (by linarith) o5 y]
  exact hsig

end TwoThirds
