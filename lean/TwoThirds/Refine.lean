import TwoThirds.Basic

/-!
# Lemma 2.3 (`l.refine`)

One step (`A_H` to `A_{H/2}` on `D = [α, α + B]`, `H = 1/N`): in each of `M` columns of width
`b ≤ H` and each period, half a turn of the middle half `[jH + H/4, jH + 3H/4]`. This is the
paper's `swap` of the middle quarters without its last two half turns, which keep the colors.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

theorem rect_disjoint_gen {x x' y y' w w' h h' : ℝ}
    (hd : (x + w ≤ x' ∧ x' + w' ≤ x + 1) ∨ (y + h ≤ y' ∧ y' + h' ≤ y + 1)) :
    Disjoint (rect x y w h) (rect x' y' w' h') := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨a, b, ⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩, rfl⟩ := exists_of_mem_rect hz
  obtain ⟨a', b', ⟨ha₁', ha₂'⟩, ⟨hb₁', hb₂'⟩, he⟩ := exists_of_mem_rect hz'
  obtain ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ := pt_eq_iff.1 he
  rcases hd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have : (n : ℝ) < 0 := by rw [← hn]; linarith
    have : (-1 : ℝ) < n := by rw [← hn]; linarith
    have : n < 0 := by exact_mod_cast ‹(n : ℝ) < 0›
    have : -1 < n := by exact_mod_cast ‹(-1 : ℝ) < n›
    omega
  · have : (m : ℝ) < 0 := by rw [← hm]; linarith
    have : (-1 : ℝ) < m := by rw [← hm]; linarith
    have : m < 0 := by exact_mod_cast ‹(m : ℝ) < 0›
    have : -1 < m := by exact_mod_cast ‹(-1 : ℝ) < m›
    omega

theorem fract_eq_sub (x : ℝ) (n : ℕ) (h₀ : (n : ℝ) ≤ x) (h₁ : x < n + 1) :
    Int.fract x = x - n :=
  Int.fract_eq_iff.2 ⟨by linarith, by linarith, n, by push_cast; ring⟩

theorem nat_eq_of_near {j j' : ℕ} {x : ℝ} (h₁ : (j : ℝ) ≤ x) (h₂ : x < j + 1)
    (h₃ : (j' : ℝ) ≤ x) (h₄ : x < j' + 1) : j = j' := by
  have : j < j' + 1 := by exact_mod_cast (show (j : ℝ) < j' + 1 by linarith)
  have : j' < j + 1 := by exact_mod_cast (show (j' : ℝ) < j + 1 by linarith)
  omega

theorem agree_trans {A B C E : Set TwoTorus} (h₁ : AgreeOn A B E) (h₂ : AgreeOn B C E) :
    AgreeOn A C E := by
  unfold AgreeOn at *
  refine measure_mono_null (fun z hz => ?_) (measure_union_null h₁ h₂)
  simp only [mem_union, mem_inter_iff, Set.mem_symmDiff] at hz ⊢
  tauto

theorem agree_of_iff {A B E N : Set TwoTorus} (hN : volume N = 0)
    (h : ∀ z ∈ E, z ∉ N → (z ∈ A ↔ z ∈ B)) : AgreeOn A B E := by
  unfold AgreeOn
  refine measure_mono_null (fun z hz => ?_) hN
  by_contra hzN
  obtain ⟨hz, hE⟩ := hz
  have := h z hE hzN
  rw [Set.mem_symmDiff] at hz
  tauto

/-- If `X` agrees with `f⁻¹ Y` on `D`, so does `f X` with `Y` (`f` fixes the points off `D`). -/
theorem agreeOn_image {f g : TwoTorus → TwoTorus} {X Y D : Set TwoTorus}
    (hg : MeasurePreserving g volume volume) (hfg : ∀ z, f (g z) = z) (hgf : ∀ z, g (f z) = z)
    (hD : ∀ z, z ∉ D → f z = z) (h : AgreeOn X (f ⁻¹' Y) D) : AgreeOn (f '' X) Y D := by
  unfold AgreeOn at *
  refine measure_mono_null (fun z hz => ?_) (hg.quasiMeasurePreserving.preimage_null h)
  obtain ⟨hz, hzD⟩ := hz
  have hw : g z ∈ D := by
    by_contra hw
    have e := hD _ hw
    rw [hfg] at e
    rw [← e] at hw
    exact hw hzD
  have e₁ : z ∈ f '' X ↔ g z ∈ X :=
    ⟨fun ⟨x, hx, e⟩ => by rw [← e, hgf]; exact hx, fun h => ⟨g z, h, hfg z⟩⟩
  have e₂ : g z ∈ f ⁻¹' Y ↔ z ∈ Y := by rw [mem_preimage, hfg]
  refine ⟨?_, hw⟩
  simp only [Set.mem_symmDiff, e₁] at hz
  simp only [Set.mem_symmDiff, e₂]
  exact hz

theorem compose_reverse_compose {ms : List Move} (hh : ∀ μ ∈ ms, μ.IsHalf) (z : TwoTorus) :
    compose ms.reverse (compose ms z) = z := by
  induction ms generalizing z with
  | nil => rfl
  | cons μ ms ih =>
    have hμ := hh μ List.mem_cons_self
    rw [List.reverse_cons, compose_append, compose_cons μ ms z,
      ih (fun ν hν => hh ν (List.mem_cons_of_mem _ hν))]
    rcases μ with _ | ⟨x, y, w, h⟩ | _
    · exact (hμ : False).elim
    · exact half_half x y w h z
    · exact (hμ : False).elim

/-- The half turns of the rectangles of size `w × t` with lower left corners `L`. -/
def halves (w t : ℝ) (L : List (ℝ × ℝ)) : List Move := L.map fun p => Move.half p.1 p.2 w t

theorem compose_halves_out {w t : ℝ} (L : List (ℝ × ℝ)) {z : TwoTorus}
    (hz : ∀ p ∈ L, z ∉ rect p.1 p.2 w t) : compose (halves w t L) z = z := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    show compose (halves w t L) ((Move.half q.1 q.2 w t).map z) = z
    rw [half_apply_of_not_mem (hz q List.mem_cons_self)]
    exact ih fun p hp => hz p (List.mem_cons_of_mem _ hp)

theorem compose_halves_in {w t : ℝ} {L : List (ℝ × ℝ)}
    (hL : L.Pairwise fun p q => Disjoint (rect p.1 p.2 w t) (rect q.1 q.2 w t))
    {p : ℝ × ℝ} (hp : p ∈ L) {z : TwoTorus} (hz : z ∈ rect p.1 p.2 w t) :
    compose (halves w t L) z = (Move.half p.1 p.2 w t).map z := by
  induction L with
  | nil => simp at hp
  | cons q L ih =>
    rw [List.pairwise_cons] at hL
    show compose (halves w t L) ((Move.half q.1 q.2 w t).map z) = _
    rcases List.mem_cons.1 hp with rfl | hp
    · exact compose_halves_out L fun r hr hzr => disjoint_left.1 (hL.1 r hr) (half_mem hz) hzr
    · have hzq : z ∉ rect q.1 q.2 w t := fun h' => disjoint_left.1 (hL.1 p hp) h' hz
      rw [half_apply_of_not_mem hzq]
      exact ih hL.2 hp

theorem totalCost_halves (w t : ℝ) (L : List (ℝ × ℝ)) :
    totalCost (halves w t L) = L.length * max w t ^ 2 := by
  induction L with
  | nil => simp [halves, totalCost]
  | cons p L ih =>
    show totalCost (Move.half p.1 p.2 w t :: halves w t L) = _
    rw [totalCost_cons, ih]
    simp only [Move.cost, List.length_cons]
    push_cast; ring

/-- The lower left corners of the middle halves of the periods of `A_H` in `M` columns. -/
def pieces (α b H : ℝ) (M N : ℕ) : List (ℝ × ℝ) :=
  (List.range M).flatMap fun i : ℕ => (List.range N).map fun j : ℕ =>
    (α + (i : ℝ) * b, (j : ℝ) * H + H / 4)

theorem mem_pieces {α b H : ℝ} {M N : ℕ} {p : ℝ × ℝ} :
    p ∈ pieces α b H M N ↔ ∃ i < M, ∃ j < N, (α + i * b, j * H + H / 4) = p := by
  unfold pieces
  constructor
  · intro hp
    obtain ⟨i, hi, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    exact ⟨i, List.mem_range.1 hi, j, List.mem_range.1 hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩

theorem length_pieces (α b H : ℝ) (M N : ℕ) : (pieces α b H M N).length = M * N := by
  simp [pieces]

theorem pieces_pairwise {α b H B : ℝ} {M N : ℕ} (hH : 0 < H) (hHN : H * N = 1) (hb : 0 < b)
    (hMb : M * b = B) (hα : 0 ≤ α) (h1 : α + B ≤ 1) :
    (pieces α b H M N).Pairwise fun p q => Disjoint (rect p.1 p.2 b (H / 2))
      (rect q.1 q.2 b (H / 2)) := by
  unfold pieces
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := M))⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := N))
    intro j j' _ hj' hjj'
    rw [List.mem_range] at hj'
    have e₁ : ((j : ℝ) + 1) * H ≤ j' * H :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hjj') hH.le
    have e₂ : ((j' : ℝ) + 1) * H ≤ N * H :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj') hH.le
    have e₃ : (0 : ℝ) ≤ j * H := by positivity
    dsimp only
    exact rect_disjoint_gen (Or.inr ⟨by linarith, by linarith⟩)
  · intro i i' _ hi' hii' p hp q hq
    rw [List.mem_range] at hi'
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨j', -, rfl⟩ := List.mem_map.1 hq
    have e₁ : ((i : ℝ) + 1) * b ≤ i' * b :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hii') hb.le
    have e₂ : ((i' : ℝ) + 1) * b ≤ M * b :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hb.le
    have e₃ : (0 : ℝ) ≤ i * b := by positivity
    dsimp only
    exact rect_disjoint_gen (Or.inl ⟨by linarith, by linarith⟩)

/-- At a point off the lines, the step carries the color of `A_H` to the color of `A_{H/2}`. -/
theorem step_iff {α B b H : ℝ} {M N : ℕ} (hH : 0 < H) (hHN : H * N = 1) (hb : 0 < b)
    (hMb : M * b = B) {a u : ℝ} (ha₁ : α ≤ a) (ha₂ : a ≤ α + B) (hu : u ∈ Ico (0 : ℝ) 1)
    (hx : ∀ i ≤ M, a ≠ α + i * b) (hy : ∀ q < 4 * N, u ≠ (q : ℝ) / (4 * N))
    (hL : (pieces α b H M N).Pairwise fun p q => Disjoint (rect p.1 p.2 b (H / 2))
      (rect q.1 q.2 b (H / 2))) :
    pt a u ∈ stripes H ↔ compose (halves b (H / 2) (pieces α b H M N)) (pt a u) ∈
      stripes (H / 2) := by
  have hN : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h] at hHN
    · exact_mod_cast h
  have hmem : ∀ v : ℝ, v ∈ Ico (0 : ℝ) 1 → ∀ c : ℝ,
      (pt c v ∈ stripes H ↔ Int.fract (v * N) < 1 / 2) ∧
      (pt c v ∈ stripes (H / 2) ↔ Int.fract (2 * (v * N)) < 1 / 2) := fun v hv c => by
    have e₁ : v / H = v * N := by
      rw [div_eq_iff hH.ne']; linear_combination (-v) * hHN
    have e₂ : v / (H / 2) = 2 * (v * N) := by
      rw [div_eq_iff (by positivity)]; linear_combination (-v) * hHN
    constructor
    · show Int.fract (rep (v : UnitAddCircle) / H) < 1 / 2 ↔ _
      rw [rep_coe_of_mem hv, e₁]
    · show Int.fract (rep (v : UnitAddCircle) / (H / 2)) < 1 / 2 ↔ _
      rw [rep_coe_of_mem hv, e₂]
  obtain ⟨hu₀, hu₁⟩ := hu
  obtain ⟨j, hj₁, hj₂⟩ : ∃ j : ℕ, (j : ℝ) ≤ u * N ∧ u * N < j + 1 :=
    ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have hjN : j < N := by exact_mod_cast (show (j : ℝ) < N by nlinarith)
  have hjH : ((j : ℝ) + 1) * H ≤ N * H :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) hH.le
  have huNH : u * N * H = u := by linear_combination u * hHN
  have hq : ∀ r : ℕ, r < 4 → u * N ≠ j + r / 4 := by
    intro r hr e
    apply hy (4 * j + r) (by omega)
    rw [eq_div_iff (by positivity)]
    push_cast
    linear_combination 4 * e
  have h1 : u * N ≠ j + 1 / 4 := fun e => hq 1 (by norm_num) (by push_cast; linarith)
  have h2 : u * N ≠ j + 1 / 2 := fun e => hq 2 (by norm_num) (by push_cast; linarith)
  have h3 : u * N ≠ j + 3 / 4 := fun e => hq 3 (by norm_num) (by push_cast; linarith)
  have hj0 : (0 : ℝ) ≤ j * H := by positivity
  have hfix : ∀ p ∈ pieces α b H M N, pt a u ∈ rect p.1 p.2 b (H / 2) →
      (j : ℝ) + 1 / 4 < u * N ∧ u * N < j + 3 / 4 := by
    intro p hp hz
    obtain ⟨i', -, j', hj', rfl⟩ := mem_pieces.1 hp
    dsimp only at hz
    obtain ⟨a', v, -, ⟨hv₁, hv₂⟩, he⟩ := exists_of_mem_rect hz
    have hj'1 : ((j' : ℝ) + 1) * H ≤ N * H :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj') hH.le
    have hj'0 : (0 : ℝ) ≤ j' * H := by positivity
    obtain ⟨-, n, hn⟩ := pt_eq_iff.1 he
    have : (n : ℝ) < 1 := by rw [← hn]; linarith
    have : (-1 : ℝ) < n := by rw [← hn]; linarith
    have hn0 : n = 0 := by
      have : n < 1 := by exact_mod_cast ‹(n : ℝ) < 1›
      have : -1 < n := by exact_mod_cast ‹(-1 : ℝ) < n›
      omega
    rw [hn0, Int.cast_zero, sub_eq_zero] at hn
    subst hn
    have q₁ : (j' * H + H / 4) * N = j' + 1 / 4 := by linear_combination (↑j' + 1 / 4) * hHN
    have q₂ : (j' * H + H / 4 + H / 2) * N = j' + 3 / 4 := by
      linear_combination (↑j' + 3 / 4) * hHN
    have e₁ := mul_lt_mul_of_pos_right hv₁ hN; have e₂ := mul_lt_mul_of_pos_right hv₂ hN
    have := nat_eq_of_near (j' := j') hj₁ hj₂ (by linarith) (by linarith)
    subst this
    exact ⟨by linarith, by linarith⟩
  rw [(hmem u ⟨hu₀, hu₁⟩ a).1, fract_eq_sub (u * N) j hj₁ hj₂]
  by_cases hmid : (j : ℝ) + 1 / 4 < u * N ∧ u * N < j + 3 / 4
  · -- the point lies in the piece of its column and period
    obtain ⟨i, hi₁, hi₂⟩ : ∃ i : ℕ, (i : ℝ) ≤ (a - α) / b ∧ (a - α) / b < i + 1 :=
      ⟨_, Nat.floor_le (div_nonneg (by linarith) hb.le), Nat.lt_floor_add_one _⟩
    rw [le_div_iff₀ hb] at hi₁; rw [div_lt_iff₀ hb] at hi₂
    have hne := hx M le_rfl; rw [hMb] at hne
    have haB : a < α + B := lt_of_le_of_ne ha₂ hne
    have hiM : i < M := by
      have : (i : ℝ) * b < M * b := by linarith
      exact_mod_cast lt_of_mul_lt_mul_right this hb.le
    have hia : α + i * b < a := lt_of_le_of_ne (by linarith) fun e => hx i hiM.le e.symm
    have hm₁ := mul_lt_mul_of_pos_right hmid.1 hH; have hm₂ := mul_lt_mul_of_pos_right hmid.2 hH
    have hz : pt a u ∈ rect (α + i * b) (j * H + H / 4) b (H / 2) :=
      pt_mem_rect hia (by linarith) (by linarith) (by linarith)
    have hp : (α + i * b, j * H + H / 4) ∈ pieces α b H M N := mem_pieces.2 ⟨i, hiM, j, hjN, rfl⟩
    rw [compose_halves_in hL hp hz]
    dsimp only
    rw [half_apply (α + i * b) (j * H + H / 4) b (H / 2) a u hia (by linarith) (by linarith)
      (by linarith)]
    have hu' : 2 * (j * H + H / 4) + H / 2 - u ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hu'N : (2 * (j * H + H / 4) + H / 2 - u) * N = 2 * (j : ℝ) + 1 - u * N := by
      linear_combination (2 * (j : ℝ) + 1) * hHN
    rw [(hmem _ hu' _).2, hu'N]
    by_cases hhalf : u * N < j + 1 / 2
    · rw [fract_eq_sub (2 * (2 * (j : ℝ) + 1 - u * N)) (2 * j + 1) (by push_cast; linarith)
        (by push_cast; linarith)]
      push_cast; constructor <;> intro <;> linarith
    · have : (j : ℝ) + 1 / 2 < u * N := lt_of_le_of_ne (not_lt.1 hhalf) (Ne.symm h2)
      rw [fract_eq_sub (2 * (2 * (j : ℝ) + 1 - u * N)) (2 * j) (by push_cast; linarith)
        (by push_cast; linarith)]
      push_cast; constructor <;> intro <;> linarith
  · -- the point lies in no piece and is fixed
    rw [compose_halves_out _ fun p hp hz => hmid (hfix p hp hz), (hmem u ⟨hu₀, hu₁⟩ a).2]
    by_cases hlow : u * N < j + 1 / 4
    · rw [fract_eq_sub (2 * (u * N)) (2 * j) (by push_cast; linarith) (by push_cast; linarith)]
      push_cast; constructor <;> intro <;> linarith
    · have hlow' : (j : ℝ) + 1 / 4 < u * N := lt_of_le_of_ne (not_lt.1 hlow) (Ne.symm h1)
      have : (j : ℝ) + 3 / 4 < u * N :=
        lt_of_le_of_ne (not_lt.1 fun h => hmid ⟨hlow', h⟩) (Ne.symm h3)
      rw [fract_eq_sub (2 * (u * N)) (2 * j + 1) (by push_cast; linarith)
        (by push_cast; linarith)]
      push_cast; constructor <;> intro <;> linarith

/-- One step: `A_H` to `A_{H/2}` on `D`, at cost at most `B + H`. -/
theorem refine_step_local {α B : ℝ} {N : ℕ} (hN : 1 ≤ N) (hα : 0 ≤ α) (hB : 0 < B) (h1 : α + B ≤ 1) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ B + 1 / (N : ℝ) ∧
      (∀ μ ∈ ms, ∀ z ∉ column α (α + B), μ.map z = z) ∧
      (∀ z, z ∉ column α (α + B) → compose ms z = z) ∧
      ∀ X, AgreeOn X (stripes (1 / (N : ℝ))) (column α (α + B)) →
        AgreeOn (compose ms '' X) (stripes (1 / (N : ℝ) / 2)) (column α (α + B)) := by
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := by positivity
  set H : ℝ := 1 / (N : ℝ) with hHdef
  have hH : 0 < H := by positivity
  have hHN : H * N = 1 := by rw [hHdef, one_div, inv_mul_cancel₀ hNne]
  have hH1 : H ≤ 1 := by rw [hHdef, div_le_one (by positivity)]; exact hN0
  set M := ⌈B * N⌉₊ with hMdef
  have hBM : B * N ≤ M := Nat.le_ceil _
  have hMB : (M : ℝ) < B * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hBM
  have hMne : (M : ℝ) ≠ 0 := hM.ne'
  set b := B / M with hbdef
  have hb : 0 < b := by positivity
  have hMb : (M : ℝ) * b = B := by rw [hbdef]; field_simp
  have hbH : b ≤ H := by
    rw [hbdef, hHdef, div_le_div_iff₀ hM (by positivity)]; linarith
  have hL := pieces_pairwise (B := B) hH hHN hb hMb hα h1
  have hHh : ∀ μ ∈ halves b (H / 2) (pieces α b H M N), μ.IsHalf := fun μ hμ => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hμ
    trivial
  have hpiece : ∀ p ∈ pieces α b H M N, ∀ z ∉ column α (α + B),
      z ∉ rect p.1 p.2 b (H / 2) := by
    intro p hp z hz hzp
    apply hz
    obtain ⟨i, hi, j, -, rfl⟩ := mem_pieces.1 hp
    dsimp only at hzp
    obtain ⟨a', v, ⟨h₁, h₂⟩, -, rfl⟩ := exists_of_mem_rect hzp
    have e : ((i : ℝ) + 1) * b ≤ M * b :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hb.le
    have : (0 : ℝ) ≤ i * b := by positivity
    exact ⟨a', ⟨by linarith, by linarith⟩, rfl⟩
  have hfix : ∀ z, z ∉ column α (α + B) →
      compose (halves b (H / 2) (pieces α b H M N)) z = z :=
    fun z hz => compose_halves_out _ fun p hp => hpiece p hp z hz
  refine ⟨halves b (H / 2) (pieces α b H M N), fun μ hμ => ?_, ?_, ?_, hfix, fun X hX => ?_⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hμ
    exact ⟨trivial, hb, by linarith, by positivity, by linarith⟩
  · rw [totalCost_halves, length_pieces]
    have hmax : max b (H / 2) ^ 2 ≤ H ^ 2 :=
      pow_le_pow_left₀ (le_max_of_le_right (by positivity)) (max_le hbH (by linarith)) 2
    have e : (M : ℝ) * N * H ^ 2 = M * H := by linear_combination ((M : ℝ) * H) * hHN
    have e' : B * N * H = B := by linear_combination B * hHN
    calc ((M * N : ℕ) : ℝ) * max b (H / 2) ^ 2 ≤ ((M * N : ℕ) : ℝ) * H ^ 2 :=
          mul_le_mul_of_nonneg_left hmax (by positivity)
      _ ≤ B + H := by
          push_cast; rw [e]; linarith [mul_lt_mul_of_pos_right hMB hH]
  · intro μ hμ z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hμ
    exact half_apply_of_not_mem (hpiece p hp z hz)
  · have hrev : ∀ μ ∈ (halves b (H / 2) (pieces α b H M N)).reverse, μ.IsHalf :=
      fun μ hμ => hHh μ (List.mem_reverse.1 hμ)
    refine agreeOn_image (measurePreserving_compose hrev) (fun z => ?_)
      (compose_reverse_compose hHh) hfix (agree_trans hX ?_)
    · have := compose_reverse_compose hrev z
      rwa [List.reverse_reverse] at this
    refine agree_of_iff (volume_lines
      ((Set.finite_Iic M).image fun i : ℕ => ((α + i * b : ℝ) : UnitAddCircle))
      ((Set.finite_Iio (4 * N)).image fun q : ℕ => (((q : ℝ) / (4 * N) : ℝ) : UnitAddCircle)))
      ?_
    rintro z ⟨a, ⟨ha₁, ha₂⟩, hza⟩ hzN
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Ico (0 : ℝ) 1, z = pt a u :=
      ⟨rep z.2, rep_mem z.2, Prod.ext hza.symm (coe_rep z.2).symm⟩
    refine step_iff hH hHN hb hMb ha₁ ha₂ hu (fun i hi e => ?_) (fun q hq e => ?_) hL
    · exact hzN (Or.inl ⟨i, hi, by simp [pt, e]⟩)
    · exact hzN (Or.inr ⟨q, hq, by simp [pt, e]⟩)

theorem refine_step {α B : ℝ} {N : ℕ} (hN : 1 ≤ N) (hα : 0 ≤ α) (hB : 0 < B) (h1 : α + B ≤ 1) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ B + 1 / (N : ℝ) ∧
      (∀ z, z ∉ column α (α + B) → compose ms z = z) ∧
      ∀ X, AgreeOn X (stripes (1 / (N : ℝ))) (column α (α + B)) →
        AgreeOn (compose ms '' X) (stripes (1 / (N : ℝ) / 2)) (column α (α + B)) := by
  obtain ⟨ms,hv,hc,_,hf,ha⟩ := refine_step_local hN hα hB h1
  exact ⟨ms,hv,hc,hf,ha⟩

theorem refine_iter_local {α B : ℝ} {N : ℕ} (hN : 1 ≤ N) (hα : 0 ≤ α) (hB : 0 < B) (h1 : α + B ≤ 1)
    (k : ℕ) : ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ k * B + 2 * (1 / (N : ℝ)) - 2 * (1 / (N : ℝ) / 2 ^ k) ∧
      (∀ μ ∈ ms, ∀ z ∉ column α (α + B), μ.map z = z) ∧
      (∀ z, z ∉ column α (α + B) → compose ms z = z) ∧
      AgreeOn (compose ms '' stripes (1 / (N : ℝ))) (stripes (1 / (N : ℝ) / 2 ^ k))
        (column α (α + B)) := by
  induction k with
  | zero =>
    refine ⟨[], by simp, by simp [totalCost_nil], by simp, fun z _ => rfl, ?_⟩
    rw [show compose [] = id from rfl, Set.image_id, pow_zero, div_one]
    simp [AgreeOn]
  | succ k ih =>
    obtain ⟨ms, hv, hc, hs, hf, ha⟩ := ih
    obtain ⟨ms', hv', hc', hs', hf', ha'⟩ :=
      refine_step_local (N := N * 2 ^ k) (Nat.mul_pos (by omega) (by positivity)) hα hB h1
    have e : (1 : ℝ) / ((N * 2 ^ k : ℕ) : ℝ) = 1 / N / 2 ^ k := by push_cast; ring
    rw [e] at hc' ha'
    have e' : (1 : ℝ) / N / 2 ^ (k + 1) = 1 / N / 2 ^ k / 2 := by ring
    refine ⟨ms ++ ms', fun μ hμ => ?_, ?_, ?_, fun z hz => ?_, ?_⟩
    · rcases List.mem_append.1 hμ with hμ | hμ
      exacts [hv μ hμ, hv' μ hμ]
    · rw [totalCost_append, e']
      push_cast; linarith
    · exact fun μ hμ => (List.mem_append.mp hμ).elim (hs μ) (hs' μ)
    · rw [compose_append, hf z hz, hf' z hz]
    · rw [show compose (ms ++ ms') = compose ms' ∘ compose ms from
        funext fun z => compose_append ms ms' z, Set.image_comp, e']
      exact ha' _ ha

theorem refine_iter {α B : ℝ} {N : ℕ} (hN : 1 ≤ N) (hα : 0 ≤ α) (hB : 0 < B) (h1 : α + B ≤ 1)
    (k : ℕ) : ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ k * B + 2 * (1 / (N : ℝ)) - 2 * (1 / (N : ℝ) / 2 ^ k) ∧
      (∀ z, z ∉ column α (α + B) → compose ms z = z) ∧
      AgreeOn (compose ms '' stripes (1 / (N : ℝ))) (stripes (1 / (N : ℝ) / 2 ^ k))
        (column α (α + B)) := by
  obtain ⟨ms,hv,hc,_,hf,ha⟩ := refine_iter_local hN hα hB h1 k
  exact ⟨ms,hv,hc,hf,ha⟩

/-- Lemma 2.3 (`l.refine`). -/
theorem lemma_2_3 : lemma_2_3_statement := by
  intro α B N k hα hB h1 hN _
  obtain ⟨ms, hv, hc, hf, ha⟩ := refine_iter hN hα hB h1 k
  refine ⟨ms, hv, ?_, hf, ha⟩
  have : (0 : ℝ) ≤ 1 / N / 2 ^ k := by positivity
  have : (0 : ℝ) ≤ k * B := by positivity
  have : (0 : ℝ) ≤ 1 / N := by positivity
  linarith
