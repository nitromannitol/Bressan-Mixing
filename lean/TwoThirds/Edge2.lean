import TwoThirds.Edge1

/-!
# Lemma 3.1: `finish_t`, the rows and the cells (tex 253-259)

`finish_t(P) = rows(P) cells(P) refine_{t+Q}(P)` (tex 257): `rows(P)` is Lemma 2.3, carrying `A_e`
to `A_{2ρ'}` on `P`; `cells(P)` permutes the `4 × 4` subsquares of each square of side `2ρ'` in
`P` so that the set agrees with the checkerboard `C_{H',ρ'}` translated to the left edge of `P`.
This file has the transport of agreement through the moves, `rows(P)`, and the tiles of one
square with the two permutations of `cells(P)`.
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-! ## Agreement through moves -/

theorem Edge_agree_trans {X Y Z E : Set TwoTorus} (h1 : AgreeOn X Y E) (h2 : AgreeOn Y Z E) :
    AgreeOn X Z E :=
  measure_mono_null (fun z hz => (symmDiff_triangle X Y Z hz.1).imp (fun h => ⟨h, hz.2⟩)
    (fun h => ⟨h, hz.2⟩)) (measure_union_null h1 h2)

theorem Edge_agree_mono {X Y E E' : Set TwoTorus} (h : AgreeOn X Y E) (hE : E' ⊆ E) :
    AgreeOn X Y E' :=
  measure_mono_null (inter_subset_inter_right _ hE) h

/-- An a.e. bijection that fixes every point outside `E` carries agreement on `E`. -/
theorem Edge_agree_image {f : TwoTorus → TwoTorus} (hf : AeBij f) {E : Set TwoTorus}
    (hfix : ∀ z ∉ E, f z = z) {X Y : Set TwoTorus} (h : AgreeOn X Y E) :
    AgreeOn (f '' X) (f '' Y) E := by
  refine measure_mono_null ?_ (hf.2 _ h)
  rintro w ⟨hw, hwE⟩
  obtain ⟨z, hz, rfl⟩ := image_symmDiff_subset f X Y hw
  by_cases hzE : z ∈ E
  · exact ⟨z, ⟨hz, hzE⟩, rfl⟩
  · rw [hfix z hzE] at hwE; exact absurd hwE hzE

theorem Edge_compose_aeBij_half : ∀ ms : List Move, (∀ μ ∈ ms, μ.IsHalf) → AeBij (compose ms)
  | [], _ => by
    have e : compose [] = id := rfl
    rw [e]
    exact ⟨MeasurePreserving.id volume, fun N hN => by rw [Set.image_id]; exact hN⟩
  | μ :: ms, h => by
    have e : compose (μ :: ms) = compose ms ∘ μ.map := rfl
    have h1 : AeBij μ.map := by
      have hμ := h μ List.mem_cons_self
      rcases μ with _ | ⟨x, y, w, h'⟩ | _
      · exact (hμ : False).elim
      · exact half_aeBij x y w h'
      · exact (hμ : False).elim
    have h2 := Edge_compose_aeBij_half ms (fun ν hν => h ν (List.mem_cons_of_mem _ hν))
    rw [e]
    exact ⟨h2.1.comp h1.1, fun N hN => by rw [Set.image_comp]; exact h2.2 _ (h1.2 N hN)⟩

/-! ## `rows(P)` (tex 257) -/

/-- `rows(P)`: Lemma 2.3 carries a set that agrees with `A_{1/N}` on the column `P = [x, x + B]` to
one that agrees with `A_{1/(N 2^k)}` on `P`, by half turns that fix every point outside `P`, at
cost `12(kB + 1/N)`. -/
theorem rows_spec (h23 : lemma_2_3_statement) (x B : ℝ) (N k : ℕ) (hx : 0 ≤ x) (hB : 0 < B)
    (hxB : x + B ≤ 1) (hN : 1 ≤ N) (hk : 1 ≤ k) (Y : Set TwoTorus)
    (hY : AgreeOn Y (stripes (1 / (N : ℝ))) (column x (x + B))) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ 12 * (k * B + 1 / (N : ℝ)) ∧
      (∀ z, z ∉ column x (x + B) → compose ms z = z) ∧
      AgreeOn (compose ms '' Y) (stripes (1 / (N : ℝ) / 2 ^ k)) (column x (x + B)) := by
  obtain ⟨ms, hv, hc, hfix, ha⟩ := h23 x B N k hx hB hxB hN hk
  have hf := Edge_compose_aeBij_half ms fun μ hμ => (hv μ hμ).1
  exact ⟨ms, hv, hc, hfix, Edge_agree_trans (Edge_agree_image hf hfix hY) ha⟩

/-! ## The tiles of a square -/

theorem Edge_mem_rect_box {x y w h : ℝ} (hx : 0 ≤ x) (hxw : x + w ≤ 1) (hy : 0 ≤ y)
    (hyh : y + h ≤ 1) (z : TwoTorus) :
    z ∈ rect x y w h ↔ rep z.1 ∈ Ioo x (x + w) ∧ rep z.2 ∈ Ioo y (y + h) := by
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    simp only [pt, rep_coe_of_mem (a := a) ⟨by linarith [ha.1], by linarith [ha.2]⟩,
      rep_coe_of_mem (a := b) ⟨by linarith [hb.1], by linarith [hb.2]⟩]
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨(rep z.1, rep z.2), ⟨ha, hb⟩, by simp only [pt, coe_rep, Prod.mk.eta]⟩

theorem Edge_translate_mem_rect {x y w h : ℝ} (c d : ℝ) {z : TwoTorus} (hz : z ∈ rect x y w h) :
    z + pt c d ∈ rect (x + c) (y + d) w h := by
  obtain ⟨a, b, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, rfl⟩ := exists_of_mem_rect hz
  rw [← pt_add]
  exact pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)

theorem Edge_nat_eq_of_box {a b : ℕ} {t u : ℝ} (ht : 0 < t) (h1 : a * t < u) (h2 : u < a * t + t)
    (h3 : b * t < u) (h4 : u < b * t + t) : a = b := by
  have e1 : (a : ℝ) < b + 1 := by
    by_contra hc; push_neg at hc; nlinarith [mul_le_mul_of_nonneg_right hc ht.le]
  have e2 : (b : ℝ) < a + 1 := by
    by_contra hc; push_neg at hc; nlinarith [mul_le_mul_of_nonneg_right hc ht.le]
  have : a < b + 1 := by exact_mod_cast e1
  have : b < a + 1 := by exact_mod_cast e2
  omega

/-- The offset from the tile `ι` to the tile `κ` of a square of side `S` cut into `2^n × 2^n`. -/
def Edge_tileOff (S : ℝ) (n : ℕ) (ι κ : Fin (2 ^ n) × Fin (2 ^ n)) : TwoTorus :=
  pt ((((κ.1 : ℕ) : ℝ) - ((ι.1 : ℕ) : ℝ)) * (S / 2 ^ n))
    ((((κ.2 : ℕ) : ℝ) - ((ι.2 : ℕ) : ℝ)) * (S / 2 ^ n))

theorem Edge_tileOff_add (S : ℝ) (n : ℕ) (ι κ ν : Fin (2 ^ n) × Fin (2 ^ n)) :
    Edge_tileOff S n ι κ + Edge_tileOff S n κ ν = Edge_tileOff S n ι ν := by
  rw [Edge_tileOff, Edge_tileOff, Edge_tileOff, ← pt_add]; congr 1 <;> ring

theorem Edge_tileOff_self (S : ℝ) (n : ℕ) (ι : Fin (2 ^ n) × Fin (2 ^ n)) :
    Edge_tileOff S n ι ι = 0 := by
  simp [Edge_tileOff, pt]

theorem Edge_tile_translate {x y S : ℝ} {n : ℕ} {ι κ : Fin (2 ^ n) × Fin (2 ^ n)} {z : TwoTorus}
    (hz : z ∈ tile x y S n ι) : z + Edge_tileOff S n ι κ ∈ tile x y S n κ := by
  have h := Edge_translate_mem_rect ((((κ.1 : ℕ) : ℝ) - ((ι.1 : ℕ) : ℝ)) * (S / 2 ^ n))
    ((((κ.2 : ℕ) : ℝ) - ((ι.2 : ℕ) : ℝ)) * (S / 2 ^ n)) hz
  rw [show x + ((ι.1 : ℕ) : ℝ) * (S / 2 ^ n) + (((κ.1 : ℕ) : ℝ) - ((ι.1 : ℕ) : ℝ)) * (S / 2 ^ n) =
      x + ((κ.1 : ℕ) : ℝ) * (S / 2 ^ n) by ring,
    show y + ((ι.2 : ℕ) : ℝ) * (S / 2 ^ n) + (((κ.2 : ℕ) : ℝ) - ((ι.2 : ℕ) : ℝ)) * (S / 2 ^ n) =
      y + ((κ.2 : ℕ) : ℝ) * (S / 2 ^ n) by ring] at h
  exact h

/-- A square of side `S` in `[0, 1]²`. -/
structure Edge_SqBox (x y S : ℝ) : Prop where
  pos : 0 < S
  x0 : 0 ≤ x
  x1 : x + S ≤ 1
  y0 : 0 ≤ y
  y1 : y + S ≤ 1

theorem Edge_tile_rep {x y S : ℝ} {n : ℕ} (hb : Edge_SqBox x y S) {ι : Fin (2 ^ n) × Fin (2 ^ n)}
    {z : TwoTorus} (hz : z ∈ tile x y S n ι) :
    rep z.1 ∈ Ioo (x + ((ι.1 : ℕ) : ℝ) * (S / 2 ^ n)) (x + ((ι.1 : ℕ) : ℝ) * (S / 2 ^ n) + S / 2 ^ n) ∧
      rep z.2 ∈ Ioo (y + ((ι.2 : ℕ) : ℝ) * (S / 2 ^ n))
        (y + ((ι.2 : ℕ) : ℝ) * (S / 2 ^ n) + S / 2 ^ n) := by
  have ht : 0 < S / 2 ^ n := div_pos hb.pos (by positivity)
  have hS : (2 : ℝ) ^ n * (S / 2 ^ n) = S := by field_simp
  have h1 : ((ι.1 : ℕ) : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast ι.1.isLt
  have h2 : ((ι.2 : ℕ) : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast ι.2.isLt
  have k1 := mul_le_mul_of_nonneg_right h1 ht.le
  have k2 := mul_le_mul_of_nonneg_right h2 ht.le
  have a1 : 0 ≤ ((ι.1 : ℕ) : ℝ) * (S / 2 ^ n) := mul_nonneg (Nat.cast_nonneg _) ht.le
  have a2 : 0 ≤ ((ι.2 : ℕ) : ℝ) * (S / 2 ^ n) := mul_nonneg (Nat.cast_nonneg _) ht.le
  exact (Edge_mem_rect_box (by linarith [hb.x0]) (by linarith [hb.x1]) (by linarith [hb.y0])
    (by linarith [hb.y1]) z).1 hz

theorem Edge_tile_uniq {x y S : ℝ} {n : ℕ} (hb : Edge_SqBox x y S) {ι ι' : Fin (2 ^ n) × Fin (2 ^ n)}
    {z : TwoTorus} (h : z ∈ tile x y S n ι) (h' : z ∈ tile x y S n ι') : ι = ι' := by
  have ht : 0 < S / 2 ^ n := div_pos hb.pos (by positivity)
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := Edge_tile_rep hb h
  obtain ⟨⟨c1, c2⟩, d1, d2⟩ := Edge_tile_rep hb h'
  have e1 := Edge_nat_eq_of_box (a := (ι.1 : ℕ)) (b := (ι'.1 : ℕ)) (u := rep z.1 - x) ht
    (by linarith) (by linarith) (by linarith) (by linarith)
  have e2 := Edge_nat_eq_of_box (a := (ι.2 : ℕ)) (b := (ι'.2 : ℕ)) (u := rep z.2 - y) ht
    (by linarith) (by linarith) (by linarith) (by linarith)
  exact Prod.ext (Fin.ext e1) (Fin.ext e2)

theorem Edge_permute_tile {x y S : ℝ} {n : ℕ} (hb : Edge_SqBox x y S)
    (σ : Equiv.Perm (Fin (2 ^ n) × Fin (2 ^ n))) {ι : Fin (2 ^ n) × Fin (2 ^ n)} {z : TwoTorus}
    (hz : z ∈ tile x y S n ι) : permuteTiles x y S n σ z = z + Edge_tileOff S n ι (σ ι) := by
  have hex : ∃ ι, z ∈ tile x y S n ι := ⟨ι, hz⟩
  have e : hex.choose = ι := Edge_tile_uniq hb hex.choose_spec hz
  unfold permuteTiles
  rw [dif_pos hex]
  simp only [e, Edge_tileOff]

theorem Edge_permute_none {x y S : ℝ} {n : ℕ} (σ : Equiv.Perm (Fin (2 ^ n) × Fin (2 ^ n)))
    {z : TwoTorus} (hz : ∀ ι, z ∉ tile x y S n ι) : permuteTiles x y S n σ z = z := by
  unfold permuteTiles
  rw [dif_neg (fun ⟨ι, h⟩ => hz ι h)]

/-- The permutation by `σ⁻¹` undoes the permutation by `σ`. -/
theorem Edge_permute_inv {x y S : ℝ} {n : ℕ} (hb : Edge_SqBox x y S)
    (σ : Equiv.Perm (Fin (2 ^ n) × Fin (2 ^ n))) (z : TwoTorus) :
    permuteTiles x y S n σ⁻¹ (permuteTiles x y S n σ z) = z := by
  by_cases hz : ∃ ι, z ∈ tile x y S n ι
  · obtain ⟨ι, hι⟩ := hz
    have h1 := Edge_tile_translate (κ := σ ι) hι
    rw [Edge_permute_tile hb σ hι, Edge_permute_tile hb σ⁻¹ h1,
      show σ⁻¹ (σ ι) = ι from Equiv.symm_apply_apply σ ι, add_assoc, Edge_tileOff_add, Edge_tileOff_self,
      add_zero]
  · push_neg at hz
    rw [Edge_permute_none σ hz, Edge_permute_none σ⁻¹ hz]

/-- The tiles lie in the open square. -/
theorem Edge_tile_sub_square {x y S : ℝ} {n : ℕ} (hS : 0 < S) (ι : Fin (2 ^ n) × Fin (2 ^ n)) :
    tile x y S n ι ⊆ rect x y S S := by
  intro z hz
  have ht : 0 < S / 2 ^ n := div_pos hS (by positivity)
  have hS' : (2 : ℝ) ^ n * (S / 2 ^ n) = S := by field_simp
  have h1 : ((ι.1 : ℕ) : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast ι.1.isLt
  have h2 : ((ι.2 : ℕ) : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast ι.2.isLt
  have k1 := mul_le_mul_of_nonneg_right h1 ht.le
  have k2 := mul_le_mul_of_nonneg_right h2 ht.le
  obtain ⟨a, b, ⟨a1, a2⟩, ⟨b1, b2⟩, rfl⟩ := exists_of_mem_rect hz
  exact pt_mem_rect (by nlinarith [(Nat.cast_nonneg (ι.1 : ℕ) : (0 : ℝ) ≤ _)]) (by nlinarith)
    (by nlinarith [(Nat.cast_nonneg (ι.2 : ℕ) : (0 : ℝ) ≤ _)]) (by nlinarith)

/-- The permutation maps the open square into itself and fixes every other point. -/
theorem Edge_permute_maps {x y S : ℝ} {n : ℕ} (hb : Edge_SqBox x y S)
    (σ : Equiv.Perm (Fin (2 ^ n) × Fin (2 ^ n))) (z : TwoTorus) :
    (z ∈ rect x y S S → permuteTiles x y S n σ z ∈ rect x y S S) ∧
      (z ∉ rect x y S S → permuteTiles x y S n σ z = z) := by
  by_cases hz : ∃ ι, z ∈ tile x y S n ι
  · obtain ⟨ι, hι⟩ := hz
    refine ⟨fun _ => ?_, fun h => absurd (Edge_tile_sub_square hb.pos ι hι) h⟩
    rw [Edge_permute_tile hb σ hι]
    exact Edge_tile_sub_square hb.pos (σ ι) (Edge_tile_translate hι)
  · push_neg at hz
    rw [Edge_permute_none σ hz]
    exact ⟨id, fun _ => rfl⟩

/-- The permutation moves a point by `0` or by an offset with integer multiples of `S/2^n`. -/
theorem Edge_permute_offset {x y S : ℝ} {n : ℕ} (hb : Edge_SqBox x y S)
    (σ : Equiv.Perm (Fin (2 ^ n) × Fin (2 ^ n))) (z : TwoTorus) :
    ∃ a b : ℤ, permuteTiles x y S n σ z = z + pt (a * (S / 2 ^ n)) (b * (S / 2 ^ n)) := by
  by_cases hz : ∃ ι, z ∈ tile x y S n ι
  · obtain ⟨ι, hι⟩ := hz
    refine ⟨((σ ι).1 : ℕ) - ((ι.1 : ℕ) : ℤ), ((σ ι).2 : ℕ) - ((ι.2 : ℕ) : ℤ), ?_⟩
    rw [Edge_permute_tile hb σ hι, Edge_tileOff]; push_cast; rfl
  · push_neg at hz
    exact ⟨0, 0, by rw [Edge_permute_none σ hz]; simp [pt]⟩

/-! ## The permutations of `cells(P)` -/

/-- The relabelling of the rows: `0, 1, 2, 3 ↦ 0, 3, 1, 2`. -/
def Edge_rowPermEven : Equiv.Perm (Fin 4) :=
  ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩

/-- The relabelling of the rows: `0, 1, 2, 3 ↦ 1, 2, 0, 3`. -/
def Edge_rowPermOdd : Equiv.Perm (Fin 4) :=
  ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩

/-- The permutation `(a, b) ↦ (φ b, a)` of the `4 × 4` tiles: the two lower rows (`b < 2`), which
carry `A_{2ρ'}`, go to the columns `a = φ 0, φ 1`. -/
def Edge_cellPerm (φ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4 × Fin 4) :=
  (Equiv.prodComm (Fin 4) (Fin 4)).trans (Equiv.prodCongr φ (Equiv.refl _))

theorem Edge_cellPerm_fst (φ : Equiv.Perm (Fin 4)) (ι : Fin 4 × Fin 4) :
    (Edge_cellPerm φ ι).1 = φ ι.2 := rfl

/-- The tile `b` of a column of the checkerboard is in `A_{2ρ'}` (`b < 2`) if and only if its
image lies in a column of even parity `⌊(a + 1)/2⌋` (for `Edge_rowPermEven`) or odd parity (for
`Edge_rowPermOdd`). -/
theorem Edge_rowPermEven_spec : ∀ b : Fin 4, (b.val < 2 ↔ ((Edge_rowPermEven b).val + 1) / 2 % 2 = 0) := by
  decide

theorem Edge_rowPermOdd_spec : ∀ b : Fin 4, (b.val < 2 ↔ ((Edge_rowPermOdd b).val + 1) / 2 % 2 = 1) := by
  decide

/-! ## The colours on a tile -/

/-- `A_{2ρ'}` on the tile of row `b` of a square at height `2ρ'j`: with `u = y/(2ρ')`,
`fract u < 1/2` if and only if `b < 2`. -/
theorem Edge_fract_tile (j b : ℕ) (hb : b < 4) (u : ℝ) (h1 : j + b / 4 < u)
    (h2 : u < j + b / 4 + 1 / 4) : (Int.fract u < 1 / 2 ↔ b < 2) := by
  have hb' : (b : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 hb
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hf : ⌊u⌋ = (j : ℤ) := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [Int.fract, hf]
  push_cast
  constructor
  · intro h
    by_contra hb2
    have : (2 : ℝ) ≤ b := by exact_mod_cast not_lt.1 hb2
    linarith
  · intro hb2
    have : (b : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hb2
    linarith

/-- The column parity of the checkerboard on the tile of column `a` of the square `i`: with
`u = (x₁ - x)/ρ'`, `⌊u + 1/2⌋ = 2i + ⌊(a + 1)/2⌋`. -/
theorem Edge_floor_col_tile (i a : ℕ) (ha : a < 4) (u : ℝ) (h1 : 2 * i + a / 2 < u)
    (h2 : u < 2 * i + a / 2 + 1 / 2) :
    ⌊u + 1 / 2⌋ = 2 * (i : ℤ) + (((a + 1) / 2 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  interval_cases a <;> norm_num at h1 h2 ⊢ <;> first | (constructor <;> linarith) | linarith

/-- The row parity of the checkerboard `C_{H',ρ'}` with `H'/2 = 2ρ' q` on the square `j`: with
`j < u < j + 1`, `⌊u/q⌋ = j / q`. -/
theorem Edge_floor_row_tile (j q : ℕ) (hq : 0 < q) (u : ℝ) (h1 : (j : ℝ) < u) (h2 : u < j + 1) :
    ⌊u / q⌋ = ((j / q : ℕ) : ℤ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have k1 : ((j / q : ℕ) : ℝ) * q ≤ j := by exact_mod_cast Nat.div_mul_le_self j q
  have k2 : (j : ℝ) + 1 ≤ ((j / q : ℕ) + 1) * q := by
    have : j < j / q * q + q := Nat.lt_div_mul_add hq
    exact_mod_cast (show j + 1 ≤ (j / q + 1) * q by rw [add_mul, one_mul]; omega)
  rw [Int.floor_eq_iff, Int.cast_natCast]
  exact ⟨(le_div_iff₀ hq0).2 (by linarith), (div_lt_iff₀ hq0).2 (by linarith)⟩

end TwoThirds
