import TwoThirds.Path

/-!
# Lemma 2.2(b) from Lemma 2.2(a)

The proof of the paper (`.tex` line 183): the tiles of `T` are collected, by recursion over the
dyadic squares, into the lower left dyadic square `Q` of least side at least `√E`, by the moves of
Lemma 2.1 and of (a); then (a) permutes the tiles of `Q`, and the collection is undone.

A sequence of half turns that makes a permutation `π` of the tiles, fixes every point outside a
dyadic square and costs at most `c` is `Collect_Good … c π`; such permutations compose and invert
(`Collect_Good_mul`, `Collect_Good_inv`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus)

/-! ## Rectangles of the grid -/

theorem Collect_closed_sub {x₀ y₀ w₀ v₀ x₁ y₁ w₁ v₁ : ℝ} (a : x₀ ≤ x₁) (b : x₁ + w₁ ≤ x₀ + w₀)
    (c : y₀ ≤ y₁) (d : y₁ + v₁ ≤ y₀ + v₀) : closedRect x₁ y₁ w₁ v₁ ⊆ closedRect x₀ y₀ w₀ v₀ := by
  intro z hz
  obtain ⟨p, q, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, rfl⟩ := exists_of_mem_closedRect hz
  exact ⟨(p, q), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩

theorem Collect_rect_closed {x₀ y₀ w₀ v₀ x₁ y₁ w₁ v₁ : ℝ} (a : x₀ ≤ x₁) (b : x₁ + w₁ ≤ x₀ + w₀)
    (c : y₀ ≤ y₁) (d : y₁ + v₁ ≤ y₀ + v₀) : rect x₁ y₁ w₁ v₁ ⊆ closedRect x₀ y₀ w₀ v₀ := by
  intro z hz
  obtain ⟨p, q, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, rfl⟩ := exists_of_mem_rect hz
  exact ⟨(p, q), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩

theorem Collect_rect_sub {x₀ y₀ w₀ v₀ x₁ y₁ w₁ v₁ : ℝ} (a : x₀ ≤ x₁) (b : x₁ + w₁ ≤ x₀ + w₀)
    (c : y₀ ≤ y₁) (d : y₁ + v₁ ≤ y₀ + v₀) : rect x₁ y₁ w₁ v₁ ⊆ rect x₀ y₀ w₀ v₀ := by
  intro z hz
  obtain ⟨p, q, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, rfl⟩ := exists_of_mem_rect hz
  exact pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)

/-- Two rectangles in a common window of side one that meet overlap in both coordinates. -/
theorem Collect_rect_inter {x y x₀ y₀ w₀ v₀ x₁ y₁ w₁ v₁ : ℝ} {z : TwoTorus}
    (h₀ : z ∈ rect x₀ y₀ w₀ v₀) (h₁ : z ∈ rect x₁ y₁ w₁ v₁)
    (a₀ : x ≤ x₀) (a₁ : x ≤ x₁) (b₀ : x₀ + w₀ ≤ x + 1) (b₁ : x₁ + w₁ ≤ x + 1)
    (c₀ : y ≤ y₀) (c₁ : y ≤ y₁) (d₀ : y₀ + v₀ ≤ y + 1) (d₁ : y₁ + v₁ ≤ y + 1) :
    x₀ < x₁ + w₁ ∧ x₁ < x₀ + w₀ ∧ y₀ < y₁ + v₁ ∧ y₁ < y₀ + v₀ := by
  obtain ⟨p, q, ⟨e₁, e₂⟩, ⟨e₃, e₄⟩, rfl⟩ := exists_of_mem_rect h₀
  obtain ⟨p', q', ⟨f₁, f₂⟩, ⟨f₃, f₄⟩, he⟩ := exists_of_mem_rect h₁
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := pt_eq_iff.1 he
  have k1 : (k : ℝ) < 1 := by rw [← hk]; linarith
  have k2 : (-1 : ℝ) < k := by rw [← hk]; linarith
  have l1 : (l : ℝ) < 1 := by rw [← hl]; linarith
  have l2 : (-1 : ℝ) < l := by rw [← hl]; linarith
  have hk0 : k = 0 := by
    have : k < 1 := by exact_mod_cast k1
    have : -1 < k := by exact_mod_cast k2
    omega
  have hl0 : l = 0 := by
    have : l < 1 := by exact_mod_cast l1
    have : -1 < l := by exact_mod_cast l2
    omega
  subst hk0 hl0
  simp only [Int.cast_zero, sub_eq_zero] at hk hl
  subst hk hl
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The square of side `A` tiles with lower left tile `(a, b)`. -/
def Collect_grid (x y S : ℝ) (n a b A : ℕ) : Set TwoTorus :=
  rect (x + a * (S / 2 ^ n)) (y + b * (S / 2 ^ n)) (A * (S / 2 ^ n)) (A * (S / 2 ^ n))

theorem Collect_tile_grid (x y S : ℝ) (n : ℕ) (ι : Fin (2 ^ n) × Fin (2 ^ n)) :
    tile x y S n ι = Collect_grid x y S n ι.1 ι.2 1 := by
  simp only [tile, Collect_grid, Nat.cast_one, one_mul]

theorem Collect_le_S {S : ℝ} {n : ℕ} (hS : 0 < S) {a : ℕ} (h : a ≤ 2 ^ n) :
    (a : ℝ) * (S / 2 ^ n) ≤ S := by
  have h' : (a : ℝ) ≤ 2 ^ n := by exact_mod_cast h
  calc (a : ℝ) * (S / 2 ^ n) ≤ 2 ^ n * (S / 2 ^ n) := mul_le_mul_of_nonneg_right h' (by positivity)
    _ = S := by field_simp

theorem Collect_nat_lt {u : ℝ} (hu : 0 < u) {a b : ℕ} (h : (a : ℝ) * u < (b : ℝ) * u) : a < b := by
  exact_mod_cast lt_of_mul_lt_mul_right h hu.le

/-- Two squares of the grid that meet overlap in their indices. -/
theorem Collect_grid_inter {x y S : ℝ} {n : ℕ} (hS : 0 < S) (hS1 : S ≤ 1) {a b A a' b' A' : ℕ}
    {z : TwoTorus} (h₁ : z ∈ Collect_grid x y S n a b A) (h₂ : z ∈ Collect_grid x y S n a' b' A')
    (ha : a + A ≤ 2 ^ n) (hb : b + A ≤ 2 ^ n) (ha' : a' + A' ≤ 2 ^ n) (hb' : b' + A' ≤ 2 ^ n) :
    a < a' + A' ∧ a' < a + A ∧ b < b' + A' ∧ b' < b + A := by
  have hu : 0 < S / 2 ^ n := by positivity
  have e₁ := Collect_le_S hS ha
  have e₂ := Collect_le_S hS hb
  have e₃ := Collect_le_S hS ha'
  have e₄ := Collect_le_S hS hb'
  push_cast at e₁ e₂ e₃ e₄
  rw [add_mul] at e₁ e₂ e₃ e₄
  have p₁ : 0 ≤ (a : ℝ) * (S / 2 ^ n) := by positivity
  have p₂ : 0 ≤ (b : ℝ) * (S / 2 ^ n) := by positivity
  have p₃ : 0 ≤ (a' : ℝ) * (S / 2 ^ n) := by positivity
  have p₄ : 0 ≤ (b' : ℝ) * (S / 2 ^ n) := by positivity
  obtain ⟨r₁, r₂, r₃, r₄⟩ := Collect_rect_inter (x := x) (y := y) h₁ h₂ (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  refine ⟨Collect_nat_lt hu ?_, Collect_nat_lt hu ?_, Collect_nat_lt hu ?_, Collect_nat_lt hu ?_⟩
  all_goals push_cast; rw [add_mul]; linarith

theorem Collect_tile_unique {x y S : ℝ} {n : ℕ} (hS : 0 < S) (hS1 : S ≤ 1)
    {ι κ : Fin (2 ^ n) × Fin (2 ^ n)} {z : TwoTorus} (h₁ : z ∈ tile x y S n ι)
    (h₂ : z ∈ tile x y S n κ) : ι = κ := by
  rw [Collect_tile_grid] at h₁ h₂
  have := ι.1.isLt; have := ι.2.isLt; have := κ.1.isLt; have := κ.2.isLt
  obtain ⟨r₁, r₂, r₃, r₄⟩ := Collect_grid_inter hS hS1 h₁ h₂ (by omega) (by omega) (by omega)
    (by omega)
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-! ## The permutations of the tiles -/

/-- The translation that carries the tile `ι` onto the tile `κ`. -/
def Collect_off (S : ℝ) (n : ℕ) (ι κ : Fin (2 ^ n) × Fin (2 ^ n)) : TwoTorus :=
  pt ((((κ.1 : ℕ) : ℝ) - ((ι.1 : ℕ) : ℝ)) * (S / 2 ^ n))
    ((((κ.2 : ℕ) : ℝ) - ((ι.2 : ℕ) : ℝ)) * (S / 2 ^ n))

theorem Collect_pT_mem {x y S : ℝ} {n : ℕ} (hS : 0 < S) (hS1 : S ≤ 1)
    (σ : Equiv.Perm (Fin (2 ^ n) × Fin (2 ^ n))) {ι : Fin (2 ^ n) × Fin (2 ^ n)} {z : TwoTorus}
    (hz : z ∈ tile x y S n ι) : permuteTiles x y S n σ z = z + Collect_off S n ι (σ ι) := by
  have h : ∃ ι, z ∈ tile x y S n ι := ⟨ι, hz⟩
  have e : h.choose = ι := Collect_tile_unique hS hS1 h.choose_spec hz
  unfold permuteTiles
  rw [dif_pos h]
  simp only [e, Collect_off]

theorem Collect_pT_none {x y S : ℝ} {n : ℕ} (σ : Equiv.Perm (Fin (2 ^ n) × Fin (2 ^ n)))
    {z : TwoTorus} (hz : ∀ ι, z ∉ tile x y S n ι) : permuteTiles x y S n σ z = z := by
  unfold permuteTiles
  rw [dif_neg (fun ⟨ι, hι⟩ => hz ι hι)]

theorem Collect_off_mem {x y S : ℝ} {n : ℕ} {ι : Fin (2 ^ n) × Fin (2 ^ n)} (κ : Fin (2 ^ n) × Fin (2 ^ n))
    {z : TwoTorus} (hz : z ∈ tile x y S n ι) : z + Collect_off S n ι κ ∈ tile x y S n κ := by
  obtain ⟨p, q, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, rfl⟩ := exists_of_mem_rect hz
  rw [Collect_off, ← pt_add]
  refine pt_mem_rect ?_ ?_ ?_ ?_ <;> rw [sub_mul] at * <;> linarith

theorem Collect_off_add (S : ℝ) (n : ℕ) (ι κ ν : Fin (2 ^ n) × Fin (2 ^ n)) :
    Collect_off S n ι κ + Collect_off S n κ ν = Collect_off S n ι ν := by
  simp only [Collect_off, ← pt_add]
  congr 1 <;> ring

theorem Collect_off_self (S : ℝ) (n : ℕ) (ι : Fin (2 ^ n) × Fin (2 ^ n)) :
    Collect_off S n ι ι = 0 := by
  simp [Collect_off, pt]

theorem Collect_pT_mul {x y S : ℝ} {n : ℕ} (hS : 0 < S) (hS1 : S ≤ 1)
    (σ τ : Equiv.Perm (Fin (2 ^ n) × Fin (2 ^ n))) (z : TwoTorus) :
    permuteTiles x y S n τ (permuteTiles x y S n σ z) = permuteTiles x y S n (τ * σ) z := by
  by_cases h : ∃ ι, z ∈ tile x y S n ι
  · obtain ⟨ι, hι⟩ := h
    rw [Collect_pT_mem hS hS1 σ hι, Collect_pT_mem hS hS1 τ (Collect_off_mem _ hι),
      Collect_pT_mem hS hS1 _ hι, Equiv.Perm.mul_apply, add_assoc, Collect_off_add]
  · push_neg at h
    rw [Collect_pT_none _ h, Collect_pT_none _ h, Collect_pT_none _ h]

theorem Collect_pT_one {x y S : ℝ} {n : ℕ} (hS : 0 < S) (hS1 : S ≤ 1) (z : TwoTorus) :
    permuteTiles x y S n 1 z = z := by
  by_cases h : ∃ ι, z ∈ tile x y S n ι
  · obtain ⟨ι, hι⟩ := h
    rw [Collect_pT_mem hS hS1 1 hι, Equiv.Perm.one_apply, Collect_off_self, add_zero]
  · push_neg at h
    rw [Collect_pT_none _ h]

/-! ## Grid lines are null -/

theorem Collect_cell {x u a : ℝ} {N : ℕ} (hu : 0 < u) (h₁ : x ≤ a) (h₂ : a ≤ x + N * u)
    (hne : ∀ j : ℕ, j ≤ N → a ≠ x + j * u) : ∃ i : ℕ, i < N ∧ x + i * u < a ∧ a < x + i * u + u := by
  have h0 : 0 ≤ (a - x) / u := div_nonneg (by linarith) hu.le
  have hf : (⌊(a - x) / u⌋₊ : ℝ) ≤ (a - x) / u := Nat.floor_le h0
  have hf' : (a - x) / u < ⌊(a - x) / u⌋₊ + 1 := Nat.lt_floor_add_one _
  set i := ⌊(a - x) / u⌋₊
  have hi : (i : ℝ) * u ≤ a - x := by rwa [le_div_iff₀ hu] at hf
  have hi' : a - x < (i + 1) * u := by rwa [div_lt_iff₀ hu] at hf'
  have hN : (a - x) / u ≤ N := by rw [div_le_iff₀ hu]; linarith
  have hiN : i ≤ N := by exact_mod_cast hf.trans hN
  have hlt : x + i * u < a := lt_of_le_of_ne (by linarith) (fun e => hne i hiN e.symm)
  refine ⟨i, ?_, hlt, by linarith⟩
  by_contra hc
  have h3 : (N : ℝ) ≤ i := by exact_mod_cast not_lt.1 hc
  have := mul_le_mul_of_nonneg_right h3 hu.le
  linarith

/-- Almost every point of the square lies in a tile. -/
theorem Collect_cover {x y S : ℝ} {n : ℕ} (hS : 0 < S) :
    ∀ᵐ z, z ∈ closedRect x y S S → ∃ ι, z ∈ tile x y S n ι := by
  have hu : 0 < S / 2 ^ n := by positivity
  have hNu : ((2 ^ n : ℕ) : ℝ) * (S / 2 ^ n) = S := by push_cast; field_simp
  refine ae_iff.2 (measure_mono_null ?_ (volume_lines
    ((Set.finite_Iic (2 ^ n)).image fun j : ℕ => ((x + j * (S / 2 ^ n) : ℝ) : UnitAddCircle))
    ((Set.finite_Iic (2 ^ n)).image fun j : ℕ => ((y + j * (S / 2 ^ n) : ℝ) : UnitAddCircle))))
  intro z hz
  simp only [mem_setOf_eq, _root_.not_imp, not_exists] at hz
  obtain ⟨hc, hn⟩ := hz
  by_contra hL
  simp only [mem_union, mem_setOf_eq, mem_image, mem_Iic, not_or, not_exists, not_and] at hL
  obtain ⟨a, b, ⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩, rfl⟩ := exists_of_mem_closedRect hc
  obtain ⟨i, hi, hi₁, hi₂⟩ := Collect_cell (N := 2 ^ n) hu ha₁ (by rw [hNu]; exact ha₂)
    (fun j hj e => hL.1 j hj (by show _ = ((a : ℝ) : UnitAddCircle); rw [e]))
  obtain ⟨j, hj, hj₁, hj₂⟩ := Collect_cell (N := 2 ^ n) hu hb₁ (by rw [hNu]; exact hb₂)
    (fun k hk e => hL.2 k hk (by show _ = ((b : ℝ) : UnitAddCircle); rw [e]))
  exact hn (⟨i, hi⟩, ⟨j, hj⟩) (pt_mem_rect hi₁ hi₂ hj₁ hj₂)

/-- Two maps that agree on every tile and outside the square agree almost everywhere. -/
theorem Collect_ae_eq {x y S : ℝ} {n : ℕ} (hS : 0 < S) {f g : TwoTorus → TwoTorus}
    (h₁ : ∀ ι, ∀ z ∈ tile x y S n ι, f z = g z) (h₂ : ∀ z, z ∉ closedRect x y S S → f z = g z) :
    ∀ᵐ z, f z = g z := by
  filter_upwards [Collect_cover (x := x) (y := y) (n := n) hS] with z hz
  by_cases hc : z ∈ closedRect x y S S
  · obtain ⟨ι, hι⟩ := hz hc
    exact h₁ ι z hι
  · exact h₂ z hc

/-! ## Realized permutations -/

/-- The indices of the tiles. -/
abbrev Collect_Idx (n : ℕ) := Fin (2 ^ n) × Fin (2 ^ n)

/-- The tile `ι` lies in the square of side `L` tiles with lower left tile `(p₁, p₂)`. -/
def Collect_inSq {n : ℕ} (p₁ p₂ L : ℕ) (ι : Collect_Idx n) : Prop :=
  p₁ ≤ ι.1.val ∧ ι.1.val < p₁ + L ∧ p₂ ≤ ι.2.val ∧ ι.2.val < p₂ + L

/-- The closed square of side `L` tiles with lower left tile `(p₁, p₂)`. -/
def Collect_frame (x y S : ℝ) (n p₁ p₂ L : ℕ) : Set TwoTorus :=
  closedRect (x + p₁ * (S / 2 ^ n)) (y + p₂ * (S / 2 ^ n)) (L * (S / 2 ^ n)) (L * (S / 2 ^ n))

/-- `π` moves only tiles of the square `(p₁, p₂, L)` and is made by half turns of cost at most `c`
that fix every point outside the square. -/
def Collect_Good (x y S : ℝ) (n p₁ p₂ L : ℕ) (c : ℝ) (π : Equiv.Perm (Collect_Idx n)) : Prop :=
  (∀ ι, ¬ Collect_inSq p₁ p₂ L ι → π ι = ι) ∧
  ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ c ∧
    (∀ z, z ∉ Collect_frame x y S n p₁ p₂ L → compose ms z = z) ∧
    ∀ᵐ z, compose ms z = permuteTiles x y S n π z

section Good

variable {x y S : ℝ} {n p₁ p₂ L : ℕ}

theorem Collect_Good_one (hS : 0 < S) (hS1 : S ≤ 1) : Collect_Good x y S n p₁ p₂ L 0 1 :=
  ⟨fun _ _ => rfl, [], by simp, le_of_eq totalCost_nil, fun _ _ => rfl,
    ae_of_all _ fun z => (Collect_pT_one hS hS1 z).symm⟩

theorem Collect_Good_mul (hS : 0 < S) (hS1 : S ≤ 1) {c₁ c₂ : ℝ} {π₁ π₂ : Equiv.Perm (Collect_Idx n)}
    (h₁ : Collect_Good x y S n p₁ p₂ L c₁ π₁) (h₂ : Collect_Good x y S n p₁ p₂ L c₂ π₂) :
    Collect_Good x y S n p₁ p₂ L (c₁ + c₂) (π₂ * π₁) := by
  obtain ⟨s₁, ms₁, v₁, k₁, f₁, a₁⟩ := h₁
  obtain ⟨s₂, ms₂, v₂, k₂, f₂, a₂⟩ := h₂
  refine ⟨fun ι hι => by rw [Equiv.Perm.mul_apply, s₁ ι hι, s₂ ι hι], ms₁ ++ ms₂, ?_, ?_, ?_, ?_⟩
  · intro μ hμ
    rcases List.mem_append.1 hμ with hμ | hμ
    exacts [v₁ μ hμ, v₂ μ hμ]
  · rw [totalCost_append]; linarith
  · intro z hz
    rw [compose_append, f₁ z hz, f₂ z hz]
  · have key := ae_comp3 (f₃ := id) (g₃ := id)
      (measurePreserving_compose fun μ h => (v₁ μ h).1)
      (measurePreserving_compose fun μ h => (v₂ μ h).1) a₁ a₂ Filter.EventuallyEq.rfl
    filter_upwards [key] with z hz
    simp only [Function.comp_apply, id] at hz
    rw [compose_append, hz, Collect_pT_mul hS hS1]

theorem Collect_compose_rev {ms : List Move} (hh : ∀ μ ∈ ms, μ.IsHalf) (z : TwoTorus) :
    compose ms.reverse (compose ms z) = z := by
  induction ms generalizing z with
  | nil => rfl
  | cons μ ms ih =>
    rw [List.reverse_cons, compose_append, compose_cons μ ms z,
      ih (fun ν hν => hh ν (List.mem_cons_of_mem _ hν))]
    show μ.map (μ.map z) = z
    have hμ := hh μ List.mem_cons_self
    rcases μ with ⟨_, _, _⟩ | ⟨a, b, w, h⟩ | ⟨_, _, _, _, _, _⟩
    · exact (hμ : False).elim
    · exact half_half a b w h z
    · exact (hμ : False).elim

theorem Collect_Good_inv (hS : 0 < S) (hS1 : S ≤ 1) {c : ℝ} {π : Equiv.Perm (Collect_Idx n)}
    (h : Collect_Good x y S n p₁ p₂ L c π) : Collect_Good x y S n p₁ p₂ L c π⁻¹ := by
  obtain ⟨s, ms, v, k, f, a⟩ := h
  have hH : ∀ μ ∈ ms, μ.IsHalf := fun μ h => (v μ h).1
  have hH' : ∀ μ ∈ ms.reverse, μ.IsHalf := fun μ h => hH μ (List.mem_reverse.1 h)
  refine ⟨fun ι hι => Equiv.Perm.inv_eq_iff_eq.2 (s ι hι).symm, ms.reverse,
    fun μ hμ => v μ (List.mem_reverse.1 hμ), ?_, ?_, ?_⟩
  · simpa [totalCost, List.map_reverse, List.sum_reverse] using k
  · intro z hz
    have := Collect_compose_rev hH z
    rwa [f z hz] at this
  · have hq := (measurePreserving_compose hH').quasiMeasurePreserving.ae_eq_comp a
    filter_upwards [hq] with w hw
    simp only [Function.comp_apply] at hw
    have e := Collect_compose_rev hH' w
    rw [List.reverse_reverse] at e
    rw [e] at hw
    conv_rhs => rw [hw]
    rw [Collect_pT_mul hS hS1, inv_mul_cancel, Collect_pT_one hS hS1]

theorem Collect_cm {u : ℝ} (hu : 0 ≤ u) {a b c d : ℕ} (h : a + b ≤ c + d) :
    (a : ℝ) * u + b * u ≤ c * u + d * u := by
  have : ((a + b : ℕ) : ℝ) ≤ ((c + d : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  nlinarith

theorem Collect_Good_mono {q₁ q₂ L' : ℕ} {c c' : ℝ} {π : Equiv.Perm (Collect_Idx n)}
    (hS : 0 < S) (h : Collect_Good x y S n p₁ p₂ L c π) (e₁ : q₁ ≤ p₁) (e₂ : p₁ + L ≤ q₁ + L')
    (e₃ : q₂ ≤ p₂) (e₄ : p₂ + L ≤ q₂ + L') (hc : c ≤ c') : Collect_Good x y S n q₁ q₂ L' c' π := by
  obtain ⟨s, ms, v, k, f, a⟩ := h
  have hu : 0 ≤ S / 2 ^ n := by positivity
  refine ⟨fun ι hι => s ι fun h' => hι (by unfold Collect_inSq at *; omega), ms, v, k.trans hc,
    fun z hz => f z fun h' => hz (Collect_closed_sub ?_ ?_ ?_ ?_ h'), a⟩
  · have := mul_le_mul_of_nonneg_right (show (q₁ : ℝ) ≤ p₁ by exact_mod_cast e₁) hu; linarith
  · have := Collect_cm hu e₂; linarith
  · have := mul_le_mul_of_nonneg_right (show (q₂ : ℝ) ≤ p₂ by exact_mod_cast e₃) hu; linarith
  · have := Collect_cm hu e₄; linarith

end Good

/-! ## Exchanges of squares of tiles -/

section Block

variable {x y S : ℝ} {n : ℕ}

theorem Collect_pt_neg (a b : ℝ) : -pt a b = pt (-a) (-b) := by simp [pt]

theorem Collect_grid_square (hS : 0 < S) {a b A : ℕ} (ha : a + A ≤ 2 ^ n) (hb : b + A ≤ 2 ^ n) :
    Collect_grid x y S n a b A ⊆ closedRect x y S S := by
  have e₁ := Collect_le_S hS ha
  have e₂ := Collect_le_S hS hb
  push_cast at e₁ e₂
  rw [add_mul] at e₁ e₂
  have : 0 ≤ (a : ℝ) * (S / 2 ^ n) := by positivity
  have : 0 ≤ (b : ℝ) * (S / 2 ^ n) := by positivity
  exact Collect_rect_closed (by linarith) (by linarith) (by linarith) (by linarith)

theorem Collect_tile_square (hS : 0 < S) (ι : Collect_Idx n) :
    tile x y S n ι ⊆ closedRect x y S S := by
  rw [Collect_tile_grid]
  exact Collect_grid_square hS (by have := ι.1.isLt; omega) (by have := ι.2.isLt; omega)

theorem Collect_tile_sub (hS : 0 < S) {a b d : ℕ} {ι : Collect_Idx n} (h : Collect_inSq a b d ι) :
    tile x y S n ι ⊆ Collect_grid x y S n a b d := by
  have hu : 0 ≤ S / 2 ^ n := by positivity
  unfold Collect_inSq at h
  rw [Collect_tile_grid]
  have e₁ := mul_le_mul_of_nonneg_right (show (a : ℝ) ≤ (ι.1 : ℕ) by exact_mod_cast h.1) hu
  have e₂ := mul_le_mul_of_nonneg_right (show (b : ℝ) ≤ (ι.2 : ℕ) by exact_mod_cast h.2.2.1) hu
  have e₃ := Collect_cm hu (show (ι.1 : ℕ) + 1 ≤ a + d by omega)
  have e₄ := Collect_cm hu (show (ι.2 : ℕ) + 1 ≤ b + d by omega)
  exact Collect_rect_sub (by linarith) (by linarith) (by linarith) (by linarith)

theorem Collect_not_grid (hS : 0 < S) (hS1 : S ≤ 1) {a b d : ℕ} {ι : Collect_Idx n}
    {z : TwoTorus} (hz : z ∈ tile x y S n ι) (h : ¬ Collect_inSq a b d ι) (ha : a + d ≤ 2 ^ n)
    (hb : b + d ≤ 2 ^ n) : z ∉ Collect_grid x y S n a b d := by
  intro h'
  rw [Collect_tile_grid] at hz
  have := ι.1.isLt
  have := ι.2.isLt
  have := Collect_grid_inter hS hS1 hz h' (by omega) (by omega) ha hb
  unfold Collect_inSq at h
  omega

open scoped Classical in
/-- The exchange of the squares of side `d` tiles at `(a₁, a₂)` and `(a₁ + δ₁, a₂ + δ₂)`. -/
def Collect_bswF (a₁ a₂ δ₁ δ₂ d : ℕ) (ι : Collect_Idx n) : Collect_Idx n :=
  if h : Collect_inSq a₁ a₂ d ι ∧ a₁ + δ₁ + d ≤ 2 ^ n ∧ a₂ + δ₂ + d ≤ 2 ^ n then
    (⟨ι.1.val + δ₁, by unfold Collect_inSq at h; omega⟩,
      ⟨ι.2.val + δ₂, by unfold Collect_inSq at h; omega⟩)
  else if Collect_inSq (a₁ + δ₁) (a₂ + δ₂) d ι then
    (⟨ι.1.val - δ₁, by have := ι.1.isLt; omega⟩, ⟨ι.2.val - δ₂, by have := ι.2.isLt; omega⟩)
  else ι

variable {a₁ a₂ δ₁ δ₂ d : ℕ}

theorem Collect_bswF_A (hb₁ : a₁ + δ₁ + d ≤ 2 ^ n) (hb₂ : a₂ + δ₂ + d ≤ 2 ^ n) {ι : Collect_Idx n}
    (h : Collect_inSq a₁ a₂ d ι) :
    ((Collect_bswF a₁ a₂ δ₁ δ₂ d ι).1 : ℕ) = ι.1 + δ₁ ∧
      ((Collect_bswF a₁ a₂ δ₁ δ₂ d ι).2 : ℕ) = ι.2 + δ₂ := by
  unfold Collect_bswF
  rw [dif_pos ⟨h, hb₁, hb₂⟩]
  exact ⟨rfl, rfl⟩

theorem Collect_bswF_B {ι : Collect_Idx n} (hA : ¬ Collect_inSq a₁ a₂ d ι)
    (h : Collect_inSq (a₁ + δ₁) (a₂ + δ₂) d ι) :
    ((Collect_bswF a₁ a₂ δ₁ δ₂ d ι).1 : ℕ) + δ₁ = ι.1 ∧
      ((Collect_bswF a₁ a₂ δ₁ δ₂ d ι).2 : ℕ) + δ₂ = ι.2 := by
  unfold Collect_bswF
  rw [dif_neg (fun h' => hA h'.1), if_pos h]
  unfold Collect_inSq at h
  exact ⟨show (ι.1 : ℕ) - δ₁ + δ₁ = ι.1 by omega, show (ι.2 : ℕ) - δ₂ + δ₂ = ι.2 by omega⟩

theorem Collect_bswF_N {ι : Collect_Idx n} (hA : ¬ Collect_inSq a₁ a₂ d ι)
    (hB : ¬ Collect_inSq (a₁ + δ₁) (a₂ + δ₂) d ι) : Collect_bswF a₁ a₂ δ₁ δ₂ d ι = ι := by
  unfold Collect_bswF
  rw [dif_neg (fun h' => hA h'.1), if_neg hB]

theorem Collect_bsw_inv (hb₁ : a₁ + δ₁ + d ≤ 2 ^ n) (hb₂ : a₂ + δ₂ + d ≤ 2 ^ n)
    (hd : d ≤ δ₁ ∨ d ≤ δ₂) : Function.Involutive (Collect_bswF (n := n) a₁ a₂ δ₁ δ₂ d) := by
  intro ι
  by_cases hA : Collect_inSq a₁ a₂ d ι
  · obtain ⟨e₁, e₂⟩ := Collect_bswF_A (δ₁ := δ₁) (δ₂ := δ₂) hb₁ hb₂ hA
    have hB' : Collect_inSq (a₁ + δ₁) (a₂ + δ₂) d (Collect_bswF a₁ a₂ δ₁ δ₂ d ι) := by
      unfold Collect_inSq at *; omega
    have hA' : ¬ Collect_inSq a₁ a₂ d (Collect_bswF a₁ a₂ δ₁ δ₂ d ι) := by
      unfold Collect_inSq at *; omega
    obtain ⟨f₁, f₂⟩ := Collect_bswF_B hA' hB'
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  by_cases hB : Collect_inSq (a₁ + δ₁) (a₂ + δ₂) d ι
  · obtain ⟨e₁, e₂⟩ := Collect_bswF_B hA hB
    have hA' : Collect_inSq a₁ a₂ d (Collect_bswF a₁ a₂ δ₁ δ₂ d ι) := by
      unfold Collect_inSq at *; omega
    obtain ⟨f₁, f₂⟩ := Collect_bswF_A (δ₁ := δ₁) (δ₂ := δ₂) hb₁ hb₂ hA'
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · rw [Collect_bswF_N hA hB, Collect_bswF_N hA hB]

/-- The exchange of two squares of tiles as a permutation. -/
def Collect_bsw (hb₁ : a₁ + δ₁ + d ≤ 2 ^ n) (hb₂ : a₂ + δ₂ + d ≤ 2 ^ n) (hd : d ≤ δ₁ ∨ d ≤ δ₂) :
    Equiv.Perm (Collect_Idx n) :=
  Function.Involutive.toPerm _ (Collect_bsw_inv hb₁ hb₂ hd)

theorem Collect_bsw_ae (hS : 0 < S) (hS1 : S ≤ 1) (hb₁ : a₁ + δ₁ + d ≤ 2 ^ n)
    (hb₂ : a₂ + δ₂ + d ≤ 2 ^ n) (hd : d ≤ δ₁ ∨ d ≤ δ₂) :
    ∀ᵐ z, exchange (Collect_grid x y S n a₁ a₂ d) (Collect_grid x y S n (a₁ + δ₁) (a₂ + δ₂) d)
      (pt (δ₁ * (S / 2 ^ n)) (δ₂ * (S / 2 ^ n))) z = permuteTiles x y S n (Collect_bsw hb₁ hb₂ hd) z := by
  have g₁ : a₁ + d ≤ 2 ^ n := by omega
  have g₂ : a₂ + d ≤ 2 ^ n := by omega
  refine Collect_ae_eq (x := x) (y := y) (n := n) hS (fun ι z hz => ?_) (fun z hz => ?_)
  · rw [Collect_pT_mem hS hS1 _ hz, Collect_bsw, Function.Involutive.coe_toPerm]
    by_cases hA : Collect_inSq a₁ a₂ d ι
    · obtain ⟨e₁, e₂⟩ := Collect_bswF_A (δ₁ := δ₁) (δ₂ := δ₂) hb₁ hb₂ hA
      rw [ex_left (Collect_tile_sub hS hA hz), Collect_off, e₁, e₂]
      congr 2 <;> push_cast <;> ring
    by_cases hB : Collect_inSq (a₁ + δ₁) (a₂ + δ₂) d ι
    · obtain ⟨e₁, e₂⟩ := Collect_bswF_B hA hB
      have c₁ : (((Collect_bswF a₁ a₂ δ₁ δ₂ d ι).1 : ℕ) : ℝ) + δ₁ = (ι.1 : ℕ) := by
        exact_mod_cast e₁
      have c₂ : (((Collect_bswF a₁ a₂ δ₁ δ₂ d ι).2 : ℕ) : ℝ) + δ₂ = (ι.2 : ℕ) := by
        exact_mod_cast e₂
      rw [ex_right (Collect_not_grid hS hS1 hz hA g₁ g₂) (Collect_tile_sub hS hB hz), Collect_off,
        sub_eq_add_neg, Collect_pt_neg]
      congr 2
      · linear_combination (-(S / 2 ^ n)) * c₁
      · linear_combination (-(S / 2 ^ n)) * c₂
    · rw [ex_none (Collect_not_grid hS hS1 hz hA g₁ g₂)
        (Collect_not_grid hS hS1 hz hB (by omega) (by omega)), Collect_bswF_N hA hB,
        Collect_off_self, add_zero]
  · rw [ex_none (fun h => hz (Collect_grid_square hS g₁ g₂ h))
      (fun h => hz (Collect_grid_square hS (by omega) (by omega) h)),
      Collect_pT_none _ (fun ι h => hz (Collect_tile_square hS ι h))]

end Block

end TwoThirds
