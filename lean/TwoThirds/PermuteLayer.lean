import TwoThirds.Path
import TwoThirds.Refine

/-!
# Lemma 2.2(a): tiles, realizations, and the exchange of disjoint blocks

`Perm_Realizes x y S n f c`: valid half turns of cost `≤ c`, fixing the outside of the square, a.e.
equal to `Perm_moveTiles f` (`= permuteTiles f` for a permutation). Realizations compose; blocks of
tiles with disjoint spans are exchanged one by one with Lemma 2.1. -/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus)

/-- The indices of the tiles. -/
abbrev Perm_Idx (n : ℕ) := Fin (2 ^ n) × Fin (2 ^ n)

/-- The translation from the tile `ι` to the tile `κ`. -/
def Perm_disp (S : ℝ) (n : ℕ) (ι κ : Perm_Idx n) : TwoTorus :=
  pt ((((κ.1 : ℕ) : ℝ) - ((ι.1 : ℕ) : ℝ)) * (S / 2 ^ n))
    ((((κ.2 : ℕ) : ℝ) - ((ι.2 : ℕ) : ℝ)) * (S / 2 ^ n))

open scoped Classical in
/-- The tile `ι` translated onto the tile `f ι`; `permuteTiles` for a function `f`. -/
def Perm_moveTiles (x y S : ℝ) (n : ℕ) (f : Perm_Idx n → Perm_Idx n) (z : TwoTorus) : TwoTorus :=
  if h : ∃ ι, z ∈ tile x y S n ι then z + Perm_disp S n h.choose (f h.choose) else z

theorem Perm_permuteTiles_eq (x y S : ℝ) (n : ℕ) (σ : Equiv.Perm (Perm_Idx n)) :
    permuteTiles x y S n σ = Perm_moveTiles x y S n σ := rfl

variable {x y S : ℝ} {n : ℕ}

theorem Perm_disp_add (ι κ μ : Perm_Idx n) : Perm_disp S n ι κ + Perm_disp S n κ μ = Perm_disp S n ι μ := by
  unfold Perm_disp; rw [← pt_add]; congr 1 <;> ring

theorem Perm_disp_self (ι : Perm_Idx n) : Perm_disp S n ι ι = 0 := by simp [Perm_disp, pt]

theorem Perm_tile_add {ι : Perm_Idx n} {z : TwoTorus} (hz : z ∈ tile x y S n ι) (κ : Perm_Idx n) :
    z + Perm_disp S n ι κ ∈ tile x y S n κ := by
  obtain ⟨a, b, ⟨h1, h2⟩, ⟨h3, h4⟩, rfl⟩ := exists_of_mem_rect hz
  unfold Perm_disp; rw [← pt_add]
  exact pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)

/-- An index times the side of a tile, plus the side, is at most `S`. -/
theorem Perm_idx_le (hS : 0 < S) (i : Fin (2 ^ n)) :
    ((i : ℕ) : ℝ) * (S / 2 ^ n) + S / 2 ^ n ≤ S := by
  have hs : 0 < S / 2 ^ n := by positivity
  have hN : (2 : ℝ) ^ n * (S / 2 ^ n) = S := by field_simp
  have : ((i : ℕ) : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have := mul_le_mul_of_nonneg_right this hs.le
  linarith

theorem Perm_nat_lt_of {i j : ℕ} {s : ℝ} (hs : 0 < s) (h : (i : ℝ) * s < j * s) : i < j := by
  exact_mod_cast lt_of_mul_lt_mul_right h hs.le

theorem Perm_tile_disjoint (hS : 0 < S) (hS1 : S ≤ 1) {ι κ : Perm_Idx n} (h : ι ≠ κ) :
    Disjoint (tile x y S n ι) (tile x y S n κ) := by
  have hs : 0 < S / 2 ^ n := by positivity
  have key : ∀ i j : Fin (2 ^ n), (i : ℕ) < j →
      ((i : ℕ) : ℝ) * (S / 2 ^ n) + S / 2 ^ n ≤ (j : ℕ) * (S / 2 ^ n) := fun i j hij => by
    have : ((i : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have := mul_le_mul_of_nonneg_right this hs.le
    linarith
  have nn : ∀ i : Fin (2 ^ n), 0 ≤ ((i : ℕ) : ℝ) * (S / 2 ^ n) := fun i => by positivity
  unfold tile
  rcases lt_trichotomy (ι.1 : ℕ) κ.1 with h1 | h1 | h1
  · exact rect_disjoint_gen (Or.inl ⟨by linarith [key _ _ h1],
      by linarith [Perm_idx_le hS κ.1, nn ι.1]⟩)
  · rcases lt_trichotomy (ι.2 : ℕ) κ.2 with h2 | h2 | h2
    · exact rect_disjoint_gen (Or.inr ⟨by linarith [key _ _ h2],
        by linarith [Perm_idx_le hS κ.2, nn ι.2]⟩)
    · exact absurd (Prod.ext (Fin.ext h1) (Fin.ext h2)) h
    · exact (rect_disjoint_gen (Or.inr ⟨by linarith [key _ _ h2],
        by linarith [Perm_idx_le hS ι.2, nn κ.2]⟩)).symm
  · exact (rect_disjoint_gen (Or.inl ⟨by linarith [key _ _ h1],
      by linarith [Perm_idx_le hS ι.1, nn κ.1]⟩)).symm

theorem Perm_tile_unique (hS : 0 < S) (hS1 : S ≤ 1) {ι κ : Perm_Idx n} {z : TwoTorus}
    (h₁ : z ∈ tile x y S n ι) (h₂ : z ∈ tile x y S n κ) : ι = κ := by
  by_contra h
  exact disjoint_left.1 (Perm_tile_disjoint hS hS1 h) h₁ h₂

theorem Perm_moveTiles_of_mem (hS : 0 < S) (hS1 : S ≤ 1) (f : Perm_Idx n → Perm_Idx n) {ι : Perm_Idx n}
    {z : TwoTorus} (hz : z ∈ tile x y S n ι) : Perm_moveTiles x y S n f z = z + Perm_disp S n ι (f ι) := by
  have h : ∃ ι, z ∈ tile x y S n ι := ⟨ι, hz⟩
  have e : h.choose = ι := Perm_tile_unique hS hS1 h.choose_spec hz
  unfold Perm_moveTiles
  rw [dif_pos h]
  simp only [e]

theorem Perm_moveTiles_of_not_mem (f : Perm_Idx n → Perm_Idx n) {z : TwoTorus}
    (h : ∀ ι, z ∉ tile x y S n ι) : Perm_moveTiles x y S n f z = z := by
  unfold Perm_moveTiles
  rw [dif_neg fun ⟨ι, hι⟩ => h ι hι]

theorem Perm_moveTiles_comp (hS : 0 < S) (hS1 : S ≤ 1) (f g : Perm_Idx n → Perm_Idx n) (z : TwoTorus) :
    Perm_moveTiles x y S n g (Perm_moveTiles x y S n f z) = Perm_moveTiles x y S n (g ∘ f) z := by
  by_cases h : ∃ ι, z ∈ tile x y S n ι
  · obtain ⟨ι, hι⟩ := h
    rw [Perm_moveTiles_of_mem hS hS1 f hι, Perm_moveTiles_of_mem hS hS1 g (Perm_tile_add hι _),
      Perm_moveTiles_of_mem hS hS1 _ hι, add_assoc, Perm_disp_add]
    rfl
  · push_neg at h
    rw [Perm_moveTiles_of_not_mem f h, Perm_moveTiles_of_not_mem g h, Perm_moveTiles_of_not_mem _ h]

theorem Perm_moveTiles_id (hS : 0 < S) (hS1 : S ≤ 1) (z : TwoTorus) : Perm_moveTiles x y S n id z = z := by
  by_cases h : ∃ ι, z ∈ tile x y S n ι
  · obtain ⟨ι, hι⟩ := h
    rw [Perm_moveTiles_of_mem hS hS1 id hι, id, Perm_disp_self, add_zero]
  · push_neg at h
    exact Perm_moveTiles_of_not_mem id h

/-- Valid half turns of cost at most `c`, fixing every point outside the square, equal almost
everywhere to `Perm_moveTiles f`. -/
def Perm_Realizes (x y S : ℝ) (n : ℕ) (f : Perm_Idx n → Perm_Idx n) (c : ℝ) : Prop :=
  ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ c ∧
    (∀ z, z ∉ closedRect x y S S → compose ms z = z) ∧
    ∀ᵐ z, compose ms z = Perm_moveTiles x y S n f z

theorem Perm_Realizes.mono {f : Perm_Idx n → Perm_Idx n} {c c' : ℝ} (h : Perm_Realizes x y S n f c) (hc : c ≤ c') :
    Perm_Realizes x y S n f c' := by
  obtain ⟨ms, hv, hk, hf, ha⟩ := h
  exact ⟨ms, hv, hk.trans hc, hf, ha⟩

theorem Perm_Realizes.id (hS : 0 < S) (hS1 : S ≤ 1) : Perm_Realizes x y S n id 0 :=
  ⟨[], by simp, le_of_eq totalCost_nil, fun _ _ => rfl,
    ae_of_all _ fun z => (Perm_moveTiles_id hS hS1 z).symm⟩

theorem Perm_Realizes.comp (hS : 0 < S) (hS1 : S ≤ 1) {f g : Perm_Idx n → Perm_Idx n} {c₁ c₂ : ℝ}
    (h₁ : Perm_Realizes x y S n f c₁) (h₂ : Perm_Realizes x y S n g c₂) :
    Perm_Realizes x y S n (g ∘ f) (c₁ + c₂) := by
  obtain ⟨m₁, v₁, k₁, f₁, a₁⟩ := h₁
  obtain ⟨m₂, v₂, k₂, f₂, a₂⟩ := h₂
  refine ⟨m₁ ++ m₂, fun μ hμ => ?_, ?_, fun z hz => ?_, ?_⟩
  · rcases List.mem_append.1 hμ with hμ | hμ
    exacts [v₁ μ hμ, v₂ μ hμ]
  · rw [totalCost_append]; linarith
  · rw [compose_append, f₁ z hz, f₂ z hz]
  · have mp := measurePreserving_compose (fun μ hμ => (v₁ μ hμ).1)
    filter_upwards [a₁, mp.quasiMeasurePreserving.ae a₂] with z h1 h2
    rw [compose_append, h2, h1, Perm_moveTiles_comp hS hS1]

theorem Perm_tile_swap {ι : Perm_Idx n} {z : TwoTorus} :
    z ∈ tile y x S n ι ↔ z.swap ∈ tile x y S n ι.swap := mem_rect_swap

theorem Perm_moveTiles_swap (hS : 0 < S) (hS1 : S ≤ 1) (f : Perm_Idx n → Perm_Idx n) (z : TwoTorus) :
    Perm_moveTiles y x S n (Prod.swap ∘ f ∘ Prod.swap) z = (Perm_moveTiles x y S n f z.swap).swap := by
  by_cases h : ∃ ι, z ∈ tile y x S n ι
  · obtain ⟨ι, hι⟩ := h
    rw [Perm_moveTiles_of_mem hS hS1 _ hι, Perm_moveTiles_of_mem hS hS1 f (Perm_tile_swap.1 hι)]
    rfl
  · push_neg at h
    rw [Perm_moveTiles_of_not_mem _ h, Perm_moveTiles_of_not_mem f fun ι hι => h ι.swap
      (Perm_tile_swap.2 (by rwa [Prod.swap_swap])), Prod.swap_swap]

theorem Perm_Realizes.flip (hS : 0 < S) (hS1 : S ≤ 1) {f : Perm_Idx n → Perm_Idx n} {c : ℝ}
    (h : Perm_Realizes x y S n f c) : Perm_Realizes y x S n (Prod.swap ∘ f ∘ Prod.swap) c := by
  obtain ⟨ms, hv, hk, hf, ha⟩ := h
  have hH : ∀ μ ∈ ms, μ.IsHalf := fun μ hμ => (hv μ hμ).1
  refine ⟨ms.map Move.flip, ?_, by rwa [totalCost_flip], fun z hz => ?_, ?_⟩
  · intro μ hμ
    obtain ⟨ν, hν, rfl⟩ := List.mem_map.1 hμ
    exact flip_valid (hv ν hν)
  · rw [compose_flip hH, hf z.swap (fun h' => hz (mem_closedRect_swap.2 h')), Prod.swap_swap]
  · have hsw := (Measure.measurePreserving_swap :
      MeasurePreserving Prod.swap (volume : Measure TwoTorus) volume).quasiMeasurePreserving.ae ha
    filter_upwards [hsw] with z hz
    rw [compose_flip hH, hz, Perm_moveTiles_swap hS hS1]

theorem Perm_cell{x S a : ℝ} (hS : 0 < S) (h₁ : x ≤ a) (h₂ : a ≤ x + S)
    (hne : ∀ k : ℕ, k ≤ 2 ^ n → a ≠ x + k * (S / 2 ^ n)) :
    ∃ k : ℕ, k < 2 ^ n ∧ x + k * (S / 2 ^ n) < a ∧ a < x + k * (S / 2 ^ n) + S / 2 ^ n := by
  have hs : 0 < S / 2 ^ n := by positivity
  have hN : (2 : ℝ) ^ n * (S / 2 ^ n) = S := by field_simp
  have k1 : (⌊(a - x) / (S / 2 ^ n)⌋₊ : ℝ) * (S / 2 ^ n) ≤ a - x := by
    have := Nat.floor_le (div_nonneg (by linarith : 0 ≤ a - x) hs.le)
    rwa [le_div_iff₀ hs] at this
  have k2 : a - x < ((⌊(a - x) / (S / 2 ^ n)⌋₊ : ℝ) + 1) * (S / 2 ^ n) := by
    have := Nat.lt_floor_add_one ((a - x) / (S / 2 ^ n))
    rwa [div_lt_iff₀ hs] at this
  set k := ⌊(a - x) / (S / 2 ^ n)⌋₊
  have hkN : k < 2 ^ n := by
    by_contra hc
    have h3 : ((2 ^ n : ℕ) : ℝ) ≤ k := by exact_mod_cast not_lt.1 hc
    push_cast at h3
    have := mul_le_mul_of_nonneg_right h3 hs.le
    exact hne (2 ^ n) le_rfl (by push_cast; linarith)
  exact ⟨k, hkN, lt_of_le_of_ne (by linarith) (fun e => hne k hkN.le (by linarith)),
    by linarith⟩

/-- Almost every point lies in a tile or outside the square. -/
theorem Perm_ae_tiles (hS : 0 < S) :
    ∀ᵐ z, (∃ ι, z ∈ tile x y S n ι) ∨ z ∉ closedRect x y S S := by
  have hF := (Set.finite_Iic (2 ^ n)).image
    fun k : ℕ => ((x + k * (S / 2 ^ n) : ℝ) : UnitAddCircle)
  have hG := (Set.finite_Iic (2 ^ n)).image
    fun k : ℕ => ((y + k * (S / 2 ^ n) : ℝ) : UnitAddCircle)
  rw [ae_iff]
  refine measure_mono_null (fun z hz => ?_) (volume_lines hF hG)
  simp only [not_or, not_not, mem_setOf_eq] at hz
  obtain ⟨hz, hc⟩ := hz
  obtain ⟨a, b, ⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩, rfl⟩ := exists_of_mem_closedRect hc
  by_contra hl
  simp only [mem_union, mem_setOf_eq, mem_image, mem_Iic, not_or, not_exists, not_and] at hl
  obtain ⟨k, hk, hk₁, hk₂⟩ := Perm_cell hS ha₁ ha₂ fun k hk e => hl.1 k hk (by rw [e]; rfl)
  obtain ⟨l, hl', hl₁, hl₂⟩ := Perm_cell hS hb₁ hb₂ fun k hk e => hl.2 k hk (by rw [e]; rfl)
  exact hz ⟨(⟨k, hk⟩, ⟨l, hl'⟩), pt_mem_rect hk₁ hk₂ hl₁ hl₂⟩

theorem Perm_int_eq_zero {t : ℝ} {m : ℤ} (h : t = m) (h₁ : -1 < t) (h₂ : t < 1) : m = 0 := by
  have : m < 1 := by exact_mod_cast (h ▸ h₂ : (m : ℝ) < 1)
  have : -1 < m := by exact_mod_cast (h ▸ h₁ : (-1 : ℝ) < m)
  omega

/-- A point of the tile `ι` lies in a block of tiles iff `ι` is one of its tiles. -/
theorem Perm_mem_block (hS : 0 < S) (hS1 : S ≤ 1) {ι : Perm_Idx n} {z : TwoTorus}
    (hz : z ∈ tile x y S n ι) {i j w h : ℕ} (hi : i + w ≤ 2 ^ n) (hj : j + h ≤ 2 ^ n) :
    z ∈ rect (x + i * (S / 2 ^ n)) (y + j * (S / 2 ^ n)) (w * (S / 2 ^ n)) (h * (S / 2 ^ n)) ↔
      i ≤ ι.1 ∧ (ι.1 : ℕ) < i + w ∧ j ≤ ι.2 ∧ (ι.2 : ℕ) < j + h := by
  have hs : 0 < S / 2 ^ n := by positivity
  have hN : (2 : ℝ) ^ n * (S / 2 ^ n) = S := by field_simp
  have bi : ((i : ℝ) + w) * (S / 2 ^ n) ≤ S := by
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i : ℝ) + w ≤ 2 ^ n) hs.le).trans_eq hN
  have bj : ((j : ℝ) + h) * (S / 2 ^ n) ≤ S := by
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j : ℝ) + h ≤ 2 ^ n) hs.le).trans_eq hN
  have n1 := Perm_idx_le hS ι.1
  have n2 := Perm_idx_le hS ι.2
  have p1 : 0 ≤ ((ι.1 : ℕ) : ℝ) * (S / 2 ^ n) := by positivity
  have p2 : 0 ≤ ((ι.2 : ℕ) : ℝ) * (S / 2 ^ n) := by positivity
  have q1 : 0 ≤ (i : ℝ) * (S / 2 ^ n) := by positivity
  have q2 : 0 ≤ (j : ℝ) * (S / 2 ^ n) := by positivity
  obtain ⟨a, b, ⟨h1, h2⟩, ⟨h3, h4⟩, rfl⟩ := exists_of_mem_rect hz
  constructor
  · intro hb
    obtain ⟨a', b', ⟨h5, h6⟩, ⟨h7, h8⟩, he⟩ := exists_of_mem_rect hb
    obtain ⟨⟨m, hm⟩, ⟨m', hm'⟩⟩ := pt_eq_iff.1 he
    have e1 := Perm_int_eq_zero hm.symm.symm (by linarith) (by linarith)
    have e2 := Perm_int_eq_zero hm'.symm.symm (by linarith) (by linarith)
    rw [e1, Int.cast_zero, sub_eq_zero] at hm
    rw [e2, Int.cast_zero, sub_eq_zero] at hm'
    subst hm hm'
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := Perm_nat_lt_of hs (i := i) (j := (ι.1 : ℕ) + 1) (by push_cast; linarith); omega
    · exact Perm_nat_lt_of hs (by push_cast; linarith)
    · have := Perm_nat_lt_of hs (i := j) (j := (ι.2 : ℕ) + 1) (by push_cast; linarith); omega
    · exact Perm_nat_lt_of hs (by push_cast; linarith)
  · rintro ⟨r1, r2, r3, r4⟩
    have s1 : (i : ℝ) * (S / 2 ^ n) ≤ (ι.1 : ℕ) * (S / 2 ^ n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast r1) hs.le
    have s2 : ((ι.1 : ℕ) + 1 : ℝ) * (S / 2 ^ n) ≤ (i + w : ℝ) * (S / 2 ^ n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast r2) hs.le
    have s3 : (j : ℝ) * (S / 2 ^ n) ≤ (ι.2 : ℕ) * (S / 2 ^ n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast r3) hs.le
    have s4 : ((ι.2 : ℕ) + 1 : ℝ) * (S / 2 ^ n) ≤ (j + h : ℝ) * (S / 2 ^ n) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast r4) hs.le
    exact pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)

theorem Perm_rect_sub_sq {x' y' w h : ℝ} (h₁ : x ≤ x') (h₂ : x' + w ≤ x + S) (h₃ : y ≤ y')
    (h₄ : y' + h ≤ y + S) : closedRect x' y' w h ⊆ closedRect x y S S := by
  intro z hz
  obtain ⟨a, b, ⟨a1, a2⟩, ⟨b1, b2⟩, rfl⟩ := exists_of_mem_closedRect hz
  exact ⟨(a, b), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩

theorem Perm_tile_sub (hS : 0 < S) (ι : Perm_Idx n) : tile x y S n ι ⊆ closedRect x y S S := by
  have p1 : 0 ≤ ((ι.1 : ℕ) : ℝ) * (S / 2 ^ n) := by positivity
  have p2 : 0 ≤ ((ι.2 : ℕ) : ℝ) * (S / 2 ^ n) := by positivity
  exact (rect_subset_closedRect le_rfl le_rfl).trans (Perm_rect_sub_sq (by linarith)
    (by linarith [Perm_idx_le hS ι.1]) (by linarith) (by linarith [Perm_idx_le hS ι.2]))

theorem Perm_neg_pt (a b : ℝ) : -pt a b = pt (-a) (-b) := by
  have h0 : pt 0 0 = 0 := by simp [pt]
  rw [show -a = 0 - a by ring, show -b = 0 - b by ring, pt_sub, h0, zero_sub]

/-- The exchange of the block `[i, i + w) × [j, j + t)` of tiles with its translate by `D` in the
first coordinate. -/
def Perm_bswap (i j w t D : ℕ) (ι : Perm_Idx n) : Perm_Idx n :=
  if hA : i ≤ (ι.1 : ℕ) ∧ (ι.1 : ℕ) < i + w ∧ j ≤ (ι.2 : ℕ) ∧ (ι.2 : ℕ) < j + t ∧
      (ι.1 : ℕ) + D < 2 ^ n then (⟨ι.1 + D, hA.2.2.2.2⟩, ι.2)
  else if i + D ≤ (ι.1 : ℕ) ∧ (ι.1 : ℕ) < i + D + w ∧ j ≤ (ι.2 : ℕ) ∧ (ι.2 : ℕ) < j + t then
    (⟨ι.1 - D, lt_of_le_of_lt (Nat.sub_le _ _) ι.1.isLt⟩, ι.2)
  else ι

/-- Lemma 2.1 exchanges two blocks of tiles. -/
theorem Perm_real_bswap (hS : 0 < S) (hS1 : S ≤ 1) {i j w t D : ℕ} (ht : 1 ≤ t) (htw : t ≤ w)
    (hwD : w ≤ D) (hi : i + D + w ≤ 2 ^ n) (hj : j + t ≤ 2 ^ n) :
    Perm_Realizes x y S n (Perm_bswap i j w t D) (20 * (w * (S / 2 ^ n)) * (D * (S / 2 ^ n))) := by
  have hs : 0 < S / 2 ^ n := by positivity
  have hN : (2 : ℝ) ^ n * (S / 2 ^ n) = S := by field_simp
  have cw : (1 : ℝ) ≤ w := by exact_mod_cast ht.trans htw
  have ct : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have bi : ((i : ℝ) + D + w) * (S / 2 ^ n) ≤ S := by
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i : ℝ) + D + w ≤ 2 ^ n)
      hs.le).trans_eq hN
  have bj : ((j : ℝ) + t) * (S / 2 ^ n) ≤ S := by
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j : ℝ) + t ≤ 2 ^ n) hs.le).trans_eq hN
  have q1 : 0 ≤ (i : ℝ) * (S / 2 ^ n) := by positivity
  have q2 : 0 ≤ (j : ℝ) * (S / 2 ^ n) := by positivity
  have e1 : (t : ℝ) * (S / 2 ^ n) ≤ w * (S / 2 ^ n) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast htw) hs.le
  have e2 : (w : ℝ) * (S / 2 ^ n) ≤ D * (S / 2 ^ n) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hwD) hs.le
  obtain ⟨ms, hv, hc, hf, ha⟩ := (lemma_2_1 (x + i * (S / 2 ^ n)) (y + j * (S / 2 ^ n))
    (w * (S / 2 ^ n)) (t * (S / 2 ^ n)) (D * (S / 2 ^ n)) (mul_pos (by linarith) hs)
    (mul_pos (by linarith) hs) e1 e2 (by linarith)).1
  have hsub := Perm_rect_sub_sq (x := x) (y := y) (S := S) (x' := x + i * (S / 2 ^ n))
    (y' := y + j * (S / 2 ^ n)) (w := D * (S / 2 ^ n) + w * (S / 2 ^ n)) (h := t * (S / 2 ^ n))
    (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨ms, hv, hc, fun z hz => hf z fun h' => hz (hsub h'), ?_⟩
  filter_upwards [ha, Perm_ae_tiles (x := x) (y := y) (n := n) hS] with z h1 h2
  rcases h2 with ⟨ι, hι⟩ | hout
  swap
  · rw [hf z fun h' => hout (hsub h'), Perm_moveTiles_of_not_mem _ fun ι hι => hout (Perm_tile_sub hS ι hι)]
  rw [h1, Perm_moveTiles_of_mem hS hS1 _ hι]
  have mA := Perm_mem_block hS hS1 hι (i := i) (j := j) (w := w) (h := t) (by omega) hj
  have mB := Perm_mem_block hS hS1 hι (i := i + D) (j := j) (w := w) (h := t) hi hj
  have eB : x + i * (S / 2 ^ n) + D * (S / 2 ^ n) = x + ((i + D : ℕ) : ℝ) * (S / 2 ^ n) := by
    push_cast; ring
  rw [exchange, eB]
  by_cases cA : i ≤ (ι.1 : ℕ) ∧ (ι.1 : ℕ) < i + w ∧ j ≤ (ι.2 : ℕ) ∧ (ι.2 : ℕ) < j + t
  · have hA : i ≤ (ι.1 : ℕ) ∧ (ι.1 : ℕ) < i + w ∧ j ≤ (ι.2 : ℕ) ∧ (ι.2 : ℕ) < j + t ∧
        (ι.1 : ℕ) + D < 2 ^ n := ⟨cA.1, cA.2.1, cA.2.2.1, cA.2.2.2, by omega⟩
    rw [if_pos (mA.2 cA), Perm_bswap, dif_pos hA]
    simp only [Perm_disp, Fin.val_mk]
    congr 2
    · push_cast; ring
    · ring
  have hA : ¬ (i ≤ (ι.1 : ℕ) ∧ (ι.1 : ℕ) < i + w ∧ j ≤ (ι.2 : ℕ) ∧ (ι.2 : ℕ) < j + t ∧
      (ι.1 : ℕ) + D < 2 ^ n) := fun h' => cA ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩
  rw [if_neg fun h' => cA (mA.1 h'), Perm_bswap, dif_neg hA]
  by_cases cB : i + D ≤ (ι.1 : ℕ) ∧ (ι.1 : ℕ) < i + D + w ∧ j ≤ (ι.2 : ℕ) ∧ (ι.2 : ℕ) < j + t
  · rw [if_pos (mB.2 cB), if_pos cB, sub_eq_add_neg, Perm_neg_pt]
    simp only [Perm_disp, Fin.val_mk]
    congr 2
    · rw [Nat.cast_sub (by omega)]; ring
    · ring
  · rw [if_neg fun h' => cB (mB.1 h'), if_neg cB, Perm_disp_self, add_zero]

/-- `ι` lies in the span `[i, i + D + w) × [j, j + t)` of the block at `p = (i, j)`. -/
def Perm_inSpan (w t D : ℕ) (p : ℕ × ℕ) (ι : Perm_Idx n) : Prop :=
  p.1 ≤ (ι.1 : ℕ) ∧ (ι.1 : ℕ) < p.1 + D + w ∧ p.2 ≤ (ι.2 : ℕ) ∧ (ι.2 : ℕ) < p.2 + t

/-- The exchanges of the blocks at the corners `L`, the first one first. -/
def Perm_mswap (w t D : ℕ) : List (ℕ × ℕ) → Perm_Idx n → Perm_Idx n
  | [] => id
  | p :: L => Perm_mswap w t D L ∘ Perm_bswap p.1 p.2 w t D

theorem Perm_bswap_out {w t D : ℕ} {p : ℕ × ℕ} {ι : Perm_Idx n} (h : ¬ Perm_inSpan w t D p ι) :
    Perm_bswap p.1 p.2 w t D ι = ι := by
  unfold Perm_inSpan at h
  unfold Perm_bswap
  split_ifs <;> first | rfl | omega

theorem Perm_bswap_in {w t D : ℕ} {p : ℕ × ℕ} {ι : Perm_Idx n} (h : Perm_inSpan w t D p ι) :
    Perm_inSpan w t D p (Perm_bswap p.1 p.2 w t D ι) := by
  unfold Perm_inSpan at *
  unfold Perm_bswap
  split_ifs <;> (try dsimp only) <;> omega

theorem Perm_mswap_out {w t D : ℕ} {L : List (ℕ × ℕ)} {ι : Perm_Idx n} (h : ∀ p ∈ L, ¬ Perm_inSpan w t D p ι) :
    Perm_mswap w t D L ι = ι := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    show Perm_mswap w t D L (Perm_bswap p.1 p.2 w t D ι) = ι
    rw [Perm_bswap_out (h p List.mem_cons_self)]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem Perm_mswap_in {w t D : ℕ} {L : List (ℕ × ℕ)}
    (hL : L.Pairwise fun p q => ∀ ι : Perm_Idx n, ¬ (Perm_inSpan w t D p ι ∧ Perm_inSpan w t D q ι))
    {p : ℕ × ℕ} (hp : p ∈ L) {ι : Perm_Idx n} (hι : Perm_inSpan w t D p ι) :
    Perm_mswap w t D L ι = Perm_bswap p.1 p.2 w t D ι := by
  induction L with
  | nil => simp at hp
  | cons q L ih =>
    rw [List.pairwise_cons] at hL
    show Perm_mswap w t D L (Perm_bswap q.1 q.2 w t D ι) = _
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Perm_mswap_out fun r hr hr' => hL.1 r hr _ ⟨Perm_bswap_in hι, hr'⟩
    · have hq : ¬ Perm_inSpan w t D q ι := fun h' => hL.1 p hp ι ⟨h', hι⟩
      rw [Perm_bswap_out hq]
      exact ih hL.2 hp

theorem Perm_real_mswap (hS : 0 < S) (hS1 : S ≤ 1) {w t D : ℕ} (ht : 1 ≤ t) (htw : t ≤ w)
    (hwD : w ≤ D) : ∀ L : List (ℕ × ℕ), (∀ p ∈ L, p.1 + D + w ≤ 2 ^ n ∧ p.2 + t ≤ 2 ^ n) →
      Perm_Realizes x y S n (Perm_mswap w t D L)
        (L.length * (20 * (w * (S / 2 ^ n)) * (D * (S / 2 ^ n))))
  | [], _ => (Perm_Realizes.id hS hS1).mono (by simp)
  | p :: L, hL => by
    have h1 := Perm_real_bswap (x := x) (y := y) hS hS1 ht htw hwD (hL p List.mem_cons_self).1
      (hL p List.mem_cons_self).2
    have h2 := Perm_real_mswap hS hS1 ht htw hwD L fun q hq => hL q (List.mem_cons_of_mem _ hq)
    refine (h1.comp hS hS1 h2).mono (le_of_eq ?_)
    simp only [List.length_cons]; push_cast; ring

end TwoThirds
