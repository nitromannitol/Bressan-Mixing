import Superexponential.Section2.Columns
import Superexponential.Section2.Outside

/-!
# Section 2, Steps 2 and 3: the exchange identity (2.2) and property (a)_w

This file proves the exchange identity (2.2) (`e.exchange`) on the generic points, that the
direct order (2.3) (`e.direct`) maps `A_w ∩ D` to a set that agrees with `A_{h_min}` on `D`, that
the images of a generic point of `D` under (2.1) and (2.3) differ by a vertical shift by a multiple
of `w/2`, which maps `A_{h_min}` to itself, and from these property (a)_w on the generic points,
by induction on the level. The statements `Inside.exchange`, `Inside.direct_stripes`,
`Inside.refine_eq_direct_shift` and `Inside.refine_stripes` are those of
`Superexponential.Section2`.
-/

noncomputable section

open Set MeasureTheory

namespace Superexponential

variable {n J m : ℕ} {a : ℝ}

/-! ## Preliminaries -/

namespace Inside

/-- The standing hypotheses of Steps 2 and 3 on the column of level `m + 1` with left edge `a`. -/
structure Cfg (n J m : ℕ) (a : ℝ) : Prop where
  even : Even n
  two : 2 ≤ n
  grid : ∃ j : ℕ, a = j * hmin n J
  fit : a + width n J (m + 1) ≤ 1

/-- The coordinates `(x, y)` of a generic point: `0 < x < 1`, both off the grid `(h_min/2)ℤ`. -/
def Gp (n J : ℕ) (x y : ℝ) : Prop :=
  0 < x ∧ x < 1 ∧ ¬ OnGrid (hmin n J) x ∧ ¬ OnGrid (hmin n J) y

/-- The vertical shift by `c · w/2`, `w = n^{m+1} h_min`. -/
def vs (n J m : ℕ) (c : ℤ) (z : TwoTorus) : TwoTorus :=
  (z.1, z.2 + ((c * (width n J (m + 1) / 2) : ℝ) : UnitAddCircle))

lemma Gp.mem_generic (hn : n ≠ 0) {x y : ℝ} (h : Gp n J x y) :
    pt x y ∈ generic (hmin n J) :=
  (pt_mem_generic_iff (hmin_mul_pow hn) x y).2 ⟨h.2.2.1, h.2.2.2⟩

lemma exists_gp (hn : n ≠ 0) {z : TwoTorus} (hz : z ∈ generic (hmin n J)) :
    ∃ x y : ℝ, Gp n J x y ∧ z = pt x y := by
  obtain ⟨x, y, hx0, hx1, -, -, rfl⟩ := exists_eq_pt z
  have h := (pt_mem_generic_iff (hmin_mul_pow hn) x y).1 hz
  refine ⟨x, y, ⟨?_, hx1, h.1, h.2⟩, rfl⟩
  rcases hx0.lt_or_eq with h' | h'
  · exact h'
  · exact absurd (h' ▸ onGrid_zero (hmin n J)) h.1

lemma vs_pt (c : ℤ) (x y : ℝ) :
    vs n J m c (pt x y) = pt x (y + c * (width n J (m + 1) / 2)) :=
  pt_snd_add _ _ _

lemma onGrid_vs (c : ℤ) : OnGrid (hmin n J) (c * (width n J (m + 1) / 2)) :=
  (onGrid_width_div_two n J (m + 1)).intCast_mul c

lemma Gp.vs {x y : ℝ} (h : Gp n J x y) (c : ℤ) : Gp n J x (y + c * (width n J (m + 1) / 2)) :=
  ⟨h.1, h.2.1, h.2.2.1, fun h' => h.2.2.2 ((onGrid_add_iff (onGrid_vs c)).1 h')⟩

lemma vs_vs (c d : ℤ) (z : TwoTorus) : vs n J m c (vs n J m d z) = vs n J m (c + d) z := by
  obtain ⟨x, y, -, -, -, -, rfl⟩ := exists_eq_pt z
  rw [vs_pt, vs_pt, vs_pt]
  congr 1
  push_cast
  ring

lemma vs_zero (z : TwoTorus) : vs n J m 0 z = z := by
  obtain ⟨x, y, -, -, -, -, rfl⟩ := exists_eq_pt z
  rw [vs_pt]
  simp

lemma vs_mem_stripes_iff (hn : Even n) (hn0 : n ≠ 0) (c : ℤ) (z : TwoTorus) :
    vs n J m c z ∈ stripes (hmin n J) ↔ z ∈ stripes (hmin n J) := by
  obtain ⟨x, y, -, -, -, -, rfl⟩ := exists_eq_pt z
  rw [vs_pt]
  have h := width_succ_div_two (n := n) (J := J) (m := m) hn
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = n / 2 := ⟨_, rfl⟩
  rw [← hq] at h
  have e : (c : ℝ) * (width n J (m + 1) / 2) =
      ((c * (q : ℤ) * ((n : ℤ) ^ m) : ℤ) : ℝ) * hmin n J := by
    rw [h]
    unfold width
    push_cast
    ring
  rw [e]
  exact pt_mem_stripes_add_iff (hmin_mul_pow hn0) x y _

/-! ### Facts on `Cfg` -/

lemma Cfg.n_ne (C : Cfg n J m a) : n ≠ 0 := by have := C.two; omega

lemma Cfg.a_nonneg (C : Cfg n J m a) : 0 ≤ a := by
  obtain ⟨j, rfl⟩ := C.grid
  have := hmin_pos (n := n) (J := J) (by have := C.two; omega)
  exact mul_nonneg (Nat.cast_nonneg _) this.le

lemma Cfg.ℓ_pos (C : Cfg n J m a) : 0 < width n J m := width_pos (by have := C.two; omega)

lemma Cfg.w_eq (_C : Cfg n J m a) : width n J (m + 1) = n * width n J m := width_succ

lemma Cfg.xi_nonneg (C : Cfg n J m a) {i : ℕ} (hi : 1 ≤ i) : 0 ≤ subLeft n J m a i := by
  unfold subLeft
  have := C.a_nonneg
  have := C.ℓ_pos
  have : (1 : ℝ) ≤ i := by exact_mod_cast hi
  nlinarith

lemma Cfg.xi_add_le (C : Cfg n J m a) {i : ℕ} (hin : i ≤ n) :
    subLeft n J m a i + width n J m ≤ 1 := by
  have h := C.fit
  rw [C.w_eq] at h
  have := C.ℓ_pos
  have : (i : ℝ) ≤ n := by exact_mod_cast hin
  unfold subLeft
  nlinarith

lemma Cfg.xi_succ (_C : Cfg n J m a) (i : ℕ) :
    subLeft n J m a (i + 1) = subLeft n J m a i + width n J m := subLeft_succ i

lemma Cfg.xi_grid (C : Cfg n J m a) {i : ℕ} (hi : 1 ≤ i) :
    ∃ j : ℕ, subLeft n J m a i = j * hmin n J := by
  obtain ⟨j, hj⟩ := C.grid
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  refine ⟨j + i' * n ^ m, ?_⟩
  unfold subLeft width
  rw [hj]
  push_cast
  ring

lemma Cfg.xi_onGrid (C : Cfg n J m a) (i : ℕ) : OnGrid (hmin n J) (subLeft n J m a i) :=
  onGrid_subLeft C.grid m i

lemma Cfg.ℓ_onGrid (_C : Cfg n J m a) : OnGrid (hmin n J) (width n J m) := onGrid_width n J m

lemma Cfg.ℓ2_onGrid (_C : Cfg n J m a) : OnGrid (hmin n J) (width n J m / 2) :=
  onGrid_width_div_two n J m

/-- The hypotheses for the column `D_i` as a column of level `m`. -/
lemma Cfg.sub_fit (C : Cfg n J m a) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    0 ≤ subLeft n J m a i ∧ subLeft n J m a i + width n J m ≤ 1 :=
  ⟨C.xi_nonneg hi, C.xi_add_le hin⟩

lemma Gp.ne_grid {x t : ℝ} {y : ℝ} (h : Gp n J x y) (ht : OnGrid (hmin n J) t) : x ≠ t :=
  fun e => h.2.2.1 (e ▸ ht)

lemma Gp.sub_w2 {x y : ℝ} (h : Gp n J x y) :
    Gp n J x (y - width n J (m + 1) / 2) :=
  ⟨h.1, h.2.1, h.2.2.1, fun h' => h.2.2.2
    ((onGrid_sub_iff (onGrid_width_div_two n J (m + 1))).1 h')⟩

/-- Membership of a generic point in an open column in coordinates. -/
lemma Gp.mem_openColumn_iff {x y α β : ℝ} (h : Gp n J x y) (hα : 0 ≤ α) (hβ : β ≤ 1) :
    pt x y ∈ openColumn α β ↔ α < x ∧ x < β :=
  pt_mem_openColumn_iff hα hβ h.1.le h.2.1 y

lemma Cfg.onGrid_two_mul (_C : Cfg n J m a) {t : ℝ} (ht : OnGrid (hmin n J) t) :
    OnGrid (hmin n J) (2 * t) := by
  simpa using ht.intCast_mul 2

lemma Cfg.onGrid_rowBase (C : Cfg n J m a) (y : ℝ) :
    OnGrid (hmin n J) (rowBase (width n J m) y) :=
  C.ℓ_onGrid.intCast_mul _

lemma Cfg.ne_mul (C : Cfg n J m a) {y : ℝ} (hy : ¬ OnGrid (hmin n J) y) :
    ∀ k : ℤ, y ≠ k * width n J m :=
  fun k e => hy (e ▸ C.ℓ_onGrid.intCast_mul k)

lemma Cfg.hw2 (C : Cfg n J m a) :
    width n J (m + 1) / 2 = ((n / 2 : ℕ) : ℝ) * width n J m := width_succ_div_two C.even

lemma Cfg.rowBase_sub_w2 (C : Cfg n J m a) (y : ℝ) :
    rowBase (width n J m) (y - width n J (m + 1) / 2) =
      rowBase (width n J m) y - width n J (m + 1) / 2 := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = n / 2 := ⟨_, rfl⟩
  have h := rowBase_add_intCast_mul C.ℓ_pos y (-(q : ℤ))
  rw [C.hw2, ← hq]
  rw [show y - (q : ℝ) * width n J m = y + ((-(q : ℤ) : ℤ) : ℝ) * width n J m by
    push_cast; ring, h]
  push_cast
  ring

/-! ### `ρ_i = refine(D_i)` on generic points -/

section Wrappers

variable (C : Cfg n J m a) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) {x y : ℝ} (hxy : Gp n J x y)
include C hi hin hxy

lemma rho_fix_left (hx : x < subLeft n J m a i) :
    compose (refine n J m (subLeft n J m a i)) (pt x y) = pt x y := by
  obtain ⟨h0, h1⟩ := C.sub_fit hi hin
  have := C.ℓ_pos
  refine Outside.refine_fixes_left C.even C.two h0 h1 _ ?_
  rw [hxy.mem_openColumn_iff le_rfl (by linarith)]
  exact ⟨hxy.1, hx⟩

lemma rho_shift_right (hx : subLeft n J m a i + width n J m < x) :
    compose (refine n J m (subLeft n J m a i)) (pt x y) =
      pt x (y - width n J (m + 1) / 2) := by
  obtain ⟨h0, h1⟩ := C.sub_fit hi hin
  have := C.ℓ_pos
  rw [Outside.refine_shifts_right C.even C.two h0 h1 _ ?_]
  · rw [C.w_eq, mul_div_assoc]
    exact pt_snd_sub x y _
  · rw [hxy.mem_openColumn_iff (by linarith) le_rfl]
    exact ⟨hx, hxy.2.1⟩

lemma rho_in (hx0 : subLeft n J m a i < x) (hx1 : x < subLeft n J m a i + width n J m) :
    ∃ x' y' : ℝ, Gp n J x' y' ∧ subLeft n J m a i < x' ∧ x' < subLeft n J m a i + width n J m ∧
      compose (refine n J m (subLeft n J m a i)) (pt x y) = pt x' y' := by
  obtain ⟨h0, h1⟩ := C.sub_fit hi hin
  have hmem : pt x y ∈ openColumn (subLeft n J m a i) (subLeft n J m a i + width n J m) :=
    (hxy.mem_openColumn_iff h0 h1).2 ⟨hx0, hx1⟩
  have hmaps := refine_mapsTo C.two h0 h1 hmem
  have hgen : compose (refine n J m (subLeft n J m a i)) (pt x y) ∈ generic (hmin n J) :=
    (refine_mem_generic_iff C.two (C.xi_grid hi) h1 _).2 (hxy.mem_generic C.n_ne)
  obtain ⟨x', y', hg, he⟩ := exists_gp C.n_ne hgen
  rw [he, hg.mem_openColumn_iff h0 h1] at hmaps
  exact ⟨x', y', hg, hmaps.1, hmaps.2, he⟩


/-! ### `shift(D_i)`, `turn(D_i)` on generic points -/

lemma P_fix (hx : x ≤ subLeft n J m a i ∨ subLeft n J m a i + width n J m ≤ x) :
    compose (shiftSub n J m a i :: turnSub n J m a i) (pt x y) = pt x y := by
  obtain ⟨h0, h1⟩ := C.sub_fit hi hin
  have := C.ℓ_pos
  refine prepare_fixes C.two C.grid C.fit hi hin _ (hxy.mem_generic C.n_ne) ?_
  rw [hxy.mem_openColumn_iff h0 h1]
  rintro ⟨h2, h3⟩
  rcases hx with h | h <;> linarith

lemma P_in (hx0 : subLeft n J m a i < x) (hx1 : x < subLeft n J m a i + width n J m) :
    ∃ x' y' : ℝ, Gp n J x' y' ∧ subLeft n J m a i < x' ∧ x' < subLeft n J m a i + width n J m ∧
      compose (shiftSub n J m a i :: turnSub n J m a i) (pt x y) = pt x' y' ∧
      (pt x' y' ∈ stripes (width n J m) ↔ pt x y ∈ stripes (width n J (m + 1))) := by
  obtain ⟨h0, h1⟩ := C.sub_fit hi hin
  have hmem : pt x y ∈ generic (hmin n J) ∩
      openColumn (subLeft n J m a i) (subLeft n J m a i + width n J m) :=
    ⟨hxy.mem_generic C.n_ne, (hxy.mem_openColumn_iff h0 h1).2 ⟨hx0, hx1⟩⟩
  obtain ⟨⟨hg, hc⟩, hs⟩ := prepare_stripes C.even C.two C.grid C.fit hi hin _ hmem
  obtain ⟨x', y', hg', he⟩ := exists_gp C.n_ne hg
  rw [he, hg'.mem_openColumn_iff h0 h1] at hc
  rw [he] at hs
  exact ⟨x', y', hg', hc.1, hc.2, he, hs⟩

lemma S_fix (hx : x ≤ subLeft n J m a i + width n J m / 2 ∨ subLeft n J m a i + width n J m ≤ x) :
    (shiftSub n J m a i).map (pt x y) = pt x y := by
  obtain ⟨h0, h1⟩ := C.sub_fit hi hin
  have := C.ℓ_pos
  refine shiftSub_map_of_not_mem C.two C.grid C.fit hi hin _ (hxy.mem_generic C.n_ne) ?_
  rw [hxy.mem_openColumn_iff (by linarith) h1]
  rintro ⟨h2, h3⟩
  rcases hx with h | h <;> linarith

lemma S_in (hx0 : subLeft n J m a i + width n J m / 2 < x)
    (hx1 : x < subLeft n J m a i + width n J m) :
    (shiftSub n J m a i).map (pt x y) = pt x (y - width n J (m + 1) / 2) := by
  obtain ⟨h0, h1⟩ := C.sub_fit hi hin
  have := C.ℓ_pos
  rw [shiftSub_map_of_mem i _ ((hxy.mem_openColumn_iff (by linarith) h1).2 ⟨hx0, hx1⟩)]
  exact pt_snd_sub x y _

lemma T_fix (hx : x ≤ subLeft n J m a i ∨ subLeft n J m a i + width n J m ≤ x) :
    compose (turnSub n J m a i) (pt x y) = pt x y := by
  obtain ⟨h0, h1⟩ := C.sub_fit hi hin
  have := C.ℓ_pos
  refine turnSub_fixes C.two C.grid C.fit hi hin _ (hxy.mem_generic C.n_ne) ?_
  rw [hxy.mem_openColumn_iff h0 h1]
  rintro ⟨h2, h3⟩
  rcases hx with h | h <;> linarith


end Wrappers

/-! ### `swap(D_k)` on generic points -/

section Swap

variable (C : Cfg n J m a) {x y : ℝ} (hxy : Gp n J x y)

variable {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 1)
include C hxy hk hkn

lemma swap_pt (hx : x ∈ Ioo (subLeft n J m a k - width n J m / 2) (subLeft n J m a k) ∪
      Ioo (subLeft n J m a k + width n J m) (subLeft n J m a k + 3 * width n J m / 2)) :
    compose (swapSub n J m a k) (pt x y) =
      pt (2 * subLeft n J m a k + width n J m - x)
        (2 * rowBase (width n J m) y + width n J m - y) ∧
    Gp n J (2 * subLeft n J m a k + width n J m - x)
        (2 * rowBase (width n J m) y + width n J m - y) := by
  have hℓ := C.ℓ_pos
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e1 : subLeft n J m a (k' + 1) = subLeft n J m a k' + width n J m := subLeft_succ k'
  have h1 := C.xi_nonneg (i := k') (by omega)
  have h2 := C.xi_add_le (i := k' + 2) (by omega)
  have e2 : subLeft n J m a (k' + 2) = subLeft n J m a (k' + 1) + width n J m := subLeft_succ _
  refine ⟨swapSub_pt_of_mem C.two C.grid C.fit hk hkn hxy.2.2.1 hxy.2.2.2 hx, ?_, ?_, ?_, ?_⟩
  · rcases hx with h | h <;> simp only [mem_Ioo] at h <;> linarith [h.1, h.2]
  · rcases hx with h | h <;> simp only [mem_Ioo] at h <;> linarith [h.1, h.2]
  · have hc : OnGrid (hmin n J) (2 * subLeft n J m a (k' + 1) + width n J m) :=
      (C.onGrid_two_mul (C.xi_onGrid _)).add C.ℓ_onGrid
    exact fun h => hxy.2.2.1 ((onGrid_sub_left_iff hc).1 h)
  · have hc : OnGrid (hmin n J) (2 * rowBase (width n J m) y + width n J m) :=
      (C.onGrid_two_mul (C.onGrid_rowBase y)).add C.ℓ_onGrid
    exact fun h => hxy.2.2.2 ((onGrid_sub_left_iff hc).1 h)


lemma exchange_S (hx0 : subLeft n J m a k + width n J m < x)
    (hx1 : x < subLeft n J m a k + 3 * width n J m / 2) :
    compose (swapSub n J m a k ++ refine n J m (subLeft n J m a k) ++ swapSub n J m a k)
      (pt x y) = pt x y := by
  have hℓ := C.ℓ_pos
  obtain ⟨e1, g1⟩ := swap_pt C hxy hk hkn (Or.inr (mem_Ioo.2 ⟨hx0, hx1⟩))
  simp only [compose_append]
  rw [e1, rho_fix_left C (by omega) (by omega) g1 (by linarith)]
  obtain ⟨e2, -⟩ := swap_pt C g1 hk hkn (Or.inl (mem_Ioo.2 ⟨by linarith, by linarith⟩))
  rw [e2, rowBase_reflect hℓ (C.ne_mul hxy.2.2.2)]
  congr 1 <;> ring

lemma exchange_P (hx0 : subLeft n J m a k - width n J m / 2 < x) (hx1 : x < subLeft n J m a k) :
    compose (swapSub n J m a k ++ refine n J m (subLeft n J m a k) ++ swapSub n J m a k)
      (pt x y) = pt x (y - width n J (m + 1) / 2) ∧
    compose (shiftSub n J m a (k - 1) :: refine n J m (subLeft n J m a k)) (pt x y) =
      pt x (y - width n J (m + 1) / 2) := by
  have hℓ := C.ℓ_pos
  have e1 : subLeft n J m a k = subLeft n J m a (k - 1) + width n J m := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simpa using subLeft_succ (n := n) (J := J) (m := m) (a := a) k'
  have hk1 := C.xi_nonneg (i := k - 1) (by omega)
  have hk2 := C.xi_add_le (i := k - 1) (by omega)
  have hk3 := C.xi_add_le (i := k + 1) (by omega)
  have e3 : subLeft n J m a (k + 1) = subLeft n J m a k + width n J m := subLeft_succ k
  constructor
  · obtain ⟨e2, g2⟩ := swap_pt C hxy hk hkn (Or.inl (mem_Ioo.2 ⟨hx0, hx1⟩))
    simp only [compose_append]
    rw [e2, rho_shift_right C (i := k) (by omega) (by omega) g2 (by linarith)]
    have g3 := g2.sub_w2 (m := m)
    obtain ⟨e4, -⟩ := swap_pt C g3 hk hkn (Or.inr (mem_Ioo.2 ⟨by linarith, by linarith⟩))
    rw [e4, C.rowBase_sub_w2, rowBase_reflect hℓ (C.ne_mul hxy.2.2.2)]
    congr 1 <;> ring
  · simp only [compose_cons]
    rw [S_in C (i := k - 1) (by omega) (by omega) hxy (by linarith) (by linarith)]
    exact rho_fix_left C (by omega) (by omega) (hxy.sub_w2) hx1


lemma swap_fix (hx : x ≤ subLeft n J m a k - width n J m / 2 ∨ subLeft n J m a k ≤ x)
    (hx' : x ≤ subLeft n J m a k + width n J m ∨ subLeft n J m a k + 3 * width n J m / 2 ≤ x) :
    compose (swapSub n J m a k) (pt x y) = pt x y := by
  refine swapSub_pt_of_not_mem C.two C.grid C.fit hk hkn hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2 ?_
  rintro (h | h) <;> simp only [mem_Ioo] at h <;> rcases hx with h1 | h1 <;>
    rcases hx' with h2 | h2 <;> linarith [h.1, h.2]

lemma exchange_out (hx : x ≤ subLeft n J m a k - width n J m / 2 ∨ subLeft n J m a k ≤ x)
    (hx' : x ≤ subLeft n J m a k + width n J m ∨
      subLeft n J m a k + width n J m + width n J m / 2 ≤ x) :
    compose (swapSub n J m a k ++ refine n J m (subLeft n J m a k) ++ swapSub n J m a k)
      (pt x y) =
    compose (shiftSub n J m a (k - 1) :: refine n J m (subLeft n J m a k)) (pt x y) := by
  have hℓ := C.ℓ_pos
  have e1 : subLeft n J m a k = subLeft n J m a (k - 1) + width n J m := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simpa using subLeft_succ (n := n) (J := J) (m := m) (a := a) k'
  have ne1 : x ≠ subLeft n J m a k := hxy.ne_grid (C.xi_onGrid k)
  have ne2 : x ≠ subLeft n J m a k + width n J m := by
    rw [← subLeft_succ k]; exact hxy.ne_grid (C.xi_onGrid _)
  have hx2 : x ≤ subLeft n J m a k + width n J m ∨
      subLeft n J m a k + 3 * width n J m / 2 ≤ x := by
    rcases hx' with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  simp only [compose_append, compose_cons]
  have hSx : x ≤ subLeft n J m a (k - 1) + width n J m / 2 ∨
      subLeft n J m a (k - 1) + width n J m ≤ x := by
    rcases hx with h | h
    · left; linarith
    · right; linarith
  rw [S_fix C (i := k - 1) (by omega) (by omega) hxy hSx, swap_fix C hxy hk hkn hx hx2]
  rcases lt_or_gt_of_ne ne1 with h1 | h1
  · rw [rho_fix_left C (i := k) (by omega) (by omega) hxy h1]
    exact swap_fix C hxy hk hkn hx hx2
  rcases lt_or_gt_of_ne ne2 with h2 | h2
  · obtain ⟨x', y', g', h3, h4, e⟩ := rho_in C (i := k) (by omega) (by omega) hxy h1 h2
    rw [e]
    exact swap_fix C g' hk hkn (Or.inr h3.le) (Or.inl h4.le)
  · rw [rho_shift_right C (i := k) (by omega) (by omega) hxy h2]
    exact swap_fix C hxy.sub_w2 hk hkn hx hx2


lemma exchange_all (hx' : x ≤ subLeft n J m a k + width n J m ∨
      subLeft n J m a k + width n J m + width n J m / 2 ≤ x) :
    compose (swapSub n J m a k ++ refine n J m (subLeft n J m a k) ++ swapSub n J m a k)
      (pt x y) =
    compose (shiftSub n J m a (k - 1) :: refine n J m (subLeft n J m a k)) (pt x y) := by
  by_cases hP : subLeft n J m a k - width n J m / 2 < x ∧ x < subLeft n J m a k
  · exact (exchange_P C hxy hk hkn hP.1 hP.2).1.trans (exchange_P C hxy hk hkn hP.1 hP.2).2.symm
  · refine exchange_out C hxy hk hkn ?_ hx'
    by_cases h : x ≤ subLeft n J m a k - width n J m / 2
    · exact Or.inl h
    · right; by_contra h'; replace h := not_le.1 h; replace h' := not_le.1 h'; exact hP ⟨h, h'⟩

end Swap

end Inside

/-- **(2.2)** (`e.exchange`): for `2 ≤ k ≤ n - 1`, `swap(D_k) refine(D_k) swap(D_k)` agrees with
`shift(D_{k-1}) refine(D_k)` outside the left half of `D_{k+1}`, and with the identity on it. -/
theorem Inside.exchange (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) {k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n - 1) :
    (∀ z ∈ generic (hmin n J),
      z ∉ openColumn (subLeft n J m a (k + 1)) (subLeft n J m a (k + 1) + width n J m / 2) →
        compose (swapSub n J m a k ++ refine n J m (subLeft n J m a k) ++ swapSub n J m a k) z =
          compose (shiftSub n J m a (k - 1) :: refine n J m (subLeft n J m a k)) z) ∧
    (∀ z ∈ generic (hmin n J) ∩
        openColumn (subLeft n J m a (k + 1)) (subLeft n J m a (k + 1) + width n J m / 2),
      compose (swapSub n J m a k ++ refine n J m (subLeft n J m a k) ++ swapSub n J m a k) z =
        z) := by
  have C : Inside.Cfg n J m a := ⟨hn, hn2, ha, haw⟩
  have hℓ := C.ℓ_pos
  have e3 : subLeft n J m a (k + 1) = subLeft n J m a k + width n J m := subLeft_succ k
  have h0 : 0 ≤ subLeft n J m a k + width n J m := by
    rw [← e3]; exact C.xi_nonneg (by omega)
  have h1 : subLeft n J m a k + width n J m + width n J m / 2 ≤ 1 := by
    have := C.xi_add_le (i := k + 1) (by omega)
    rw [e3] at this; linarith
  rw [e3]
  constructor
  · intro z hz hnot
    obtain ⟨x, y, hxy, rfl⟩ := Inside.exists_gp C.n_ne hz
    rw [hxy.mem_openColumn_iff h0 h1] at hnot
    by_cases hP : subLeft n J m a k - width n J m / 2 < x ∧ x < subLeft n J m a k
    · exact (Inside.exchange_P C hxy hk hkn hP.1 hP.2).1.trans
        (Inside.exchange_P C hxy hk hkn hP.1 hP.2).2.symm
    · refine Inside.exchange_out C hxy hk hkn ?_ ?_
      · by_cases h : x ≤ subLeft n J m a k - width n J m / 2
        · exact Or.inl h
        · right; by_contra h'; replace h := not_le.1 h; replace h' := not_le.1 h'; exact hP ⟨h, h'⟩
      · by_cases h : x ≤ subLeft n J m a k + width n J m
        · exact Or.inl h
        · right
          by_contra h'
          replace h := not_le.1 h
          replace h' := not_le.1 h'
          exact hnot ⟨h, h'⟩
  · rintro z ⟨hz, hc⟩
    obtain ⟨x, y, hxy, rfl⟩ := Inside.exists_gp C.n_ne hz
    rw [hxy.mem_openColumn_iff h0 h1] at hc
    exact Inside.exchange_S C hxy hk hkn hc.1 (by linarith [hc.2])

/-! ## The direct order (2.3) -/

namespace Inside

/-- The block `shift(D_{i+1}) turn(D_{i+1}) refine(D_{i+1})` of the direct order. -/
def dblock (n J m : ℕ) (a : ℝ) (i : ℕ) : List Move :=
  (shiftSub n J m a (i + 1) :: turnSub n J m a (i + 1)) ++
    refine n J m (subLeft n J m a (i + 1))

/-- The last `N` blocks of the direct order, `D_N, …, D_1`. -/
def directN (n J m : ℕ) (a : ℝ) (N : ℕ) : List Move :=
  (List.range N).reverse.flatMap (dblock n J m a)

lemma direct_eq_directN : direct n J m a = directN n J m a n := rfl

lemma directN_zero : directN n J m a 0 = [] := rfl

lemma directN_succ (N : ℕ) : directN n J m a (N + 1) = dblock n J m a N ++ directN n J m a N := by
  simp [directN, List.range_succ]

lemma Cfg.xi_le (_C : Cfg n J m a) {i i' : ℕ} (h : i ≤ i') :
    subLeft n J m a i ≤ subLeft n J m a i' := by
  have := _C.ℓ_pos
  have : (i : ℝ) ≤ i' := by exact_mod_cast h
  unfold subLeft
  nlinarith

section Direct

variable (C : Cfg n J m a) {x y : ℝ} (hxy : Gp n J x y) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
include C hxy hi hin

/-- `shift(D_i) turn(D_i) refine(D_i)` maps a generic point of `D_i` to a generic point of `D_i`. -/
lemma land (hx0 : subLeft n J m a i < x) (hx1 : x < subLeft n J m a i + width n J m) :
    ∃ x₁ y₁ x₂ y₂ : ℝ, Gp n J x₁ y₁ ∧ subLeft n J m a i < x₁ ∧
      x₁ < subLeft n J m a i + width n J m ∧
      compose (shiftSub n J m a i :: turnSub n J m a i) (pt x y) = pt x₁ y₁ ∧
      (pt x₁ y₁ ∈ stripes (width n J m) ↔ pt x y ∈ stripes (width n J (m + 1))) ∧
      Gp n J x₂ y₂ ∧ subLeft n J m a i < x₂ ∧ x₂ < subLeft n J m a i + width n J m ∧
      compose (refine n J m (subLeft n J m a i)) (pt x₁ y₁) = pt x₂ y₂ := by
  obtain ⟨x₁, y₁, g₁, h₁, h₁', e₁, s₁⟩ := P_in C hi hin hxy hx0 hx1
  obtain ⟨x₂, y₂, g₂, h₂, h₂', e₂⟩ := rho_in C hi hin g₁ h₁ h₁'
  exact ⟨x₁, y₁, x₂, y₂, g₁, h₁, h₁', e₁, s₁, g₂, h₂, h₂', e₂⟩

end Direct

section Dblock

variable (C : Cfg n J m a) {x y : ℝ} (hxy : Gp n J x y) {i : ℕ} (hin : i + 1 ≤ n)
include C hxy hin

lemma dblock_fix (hx : x < subLeft n J m a (i + 1)) :
    compose (dblock n J m a i) (pt x y) = pt x y := by
  unfold dblock
  rw [compose_append, P_fix C (i := i + 1) (by omega) hin hxy (Or.inl hx.le)]
  exact rho_fix_left C (i := i + 1) (by omega) hin hxy hx

lemma dblock_shift (hx : subLeft n J m a (i + 1) + width n J m < x) :
    compose (dblock n J m a i) (pt x y) = vs n J m (-1) (pt x y) := by
  unfold dblock
  rw [compose_append, P_fix C (i := i + 1) (by omega) hin hxy (Or.inr hx.le),
    rho_shift_right C (i := i + 1) (by omega) hin hxy hx, vs_pt]
  congr 1
  push_cast
  ring

end Dblock

/-- The trace of the direct order on a generic point of `D_j`. -/
lemma directN_trace (C : Cfg n J m a) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    ∀ N, N ≤ n → ∀ x y : ℝ, Gp n J x y → subLeft n J m a j < x →
      x < subLeft n J m a j + width n J m →
      (j ≤ N → compose (directN n J m a N) (pt x y) =
          vs n J m (-((j : ℤ) - 1)) (compose (refine n J m (subLeft n J m a j))
            (compose (shiftSub n J m a j :: turnSub n J m a j) (pt x y)))) ∧
      (N < j → compose (directN n J m a N) (pt x y) = vs n J m (-(N : ℤ)) (pt x y)) := by
  intro N
  induction N with
  | zero =>
    intro _ x y _ _ _
    refine ⟨fun h => by omega, fun _ => ?_⟩
    rw [directN_zero, compose_nil]
    simpa using (vs_zero (pt x y)).symm
  | succ N ih =>
    intro hN x y hxy hx0 hx1
    have hℓ := C.ℓ_pos
    rw [directN_succ]
    simp only [compose_append]
    constructor
    · intro hjN
      rcases Nat.lt_or_ge j (N + 1) with h | h
      · have hle := C.xi_le (show j + 1 ≤ N + 1 by omega)
        rw [subLeft_succ j] at hle
        rw [dblock_fix C hxy (i := N) hN (by linarith)]
        exact (ih (by omega) x y hxy hx0 hx1).1 (by omega)
      · obtain rfl : j = N + 1 := by omega
        obtain ⟨x₁, y₁, x₂, y₂, g₁, -, -, e₁, -, g₂, h₂, h₂', e₂⟩ :=
          land C hxy hj hjn hx0 hx1
        have : compose (dblock n J m a N) (pt x y) = pt x₂ y₂ := by
          unfold dblock; rw [compose_append, e₁, e₂]
        rw [this, e₁, e₂, (ih (by omega) x₂ y₂ g₂ h₂ h₂').2 (by omega)]
        congr 1
        push_cast
        ring
    · intro hjN
      have hle := C.xi_le (show N + 2 ≤ j by omega)
      rw [show N + 2 = (N + 1) + 1 from rfl, subLeft_succ (N + 1)] at hle
      rw [dblock_shift C hxy (i := N) hN (by linarith)]
      have h := (ih (by omega) x _ (hxy.vs (m := m) (-1)) hx0 hx1).2 (by omega)
      rw [← vs_pt, vs_vs] at h
      rw [h]
      congr 1
      push_cast
      ring


/-! ## The recursion (2.1) -/

/-- The block `swap(D_k) refine(D_k) swap(D_k) turn(D_{k-1})` of (2.1), `k = i + 2`. -/
def blk (n J m : ℕ) (a : ℝ) (i : ℕ) : List Move :=
  swapSub n J m a (i + 2) ++ refine n J m (subLeft n J m a (i + 2)) ++ swapSub n J m a (i + 2) ++
    turnSub n J m a (i + 1)

/-- The product of the first `N` blocks `k = N + 1, …, 2` of (2.1) (in this order). -/
def blocks (n J m : ℕ) (a : ℝ) (N : ℕ) : List Move :=
  (List.range N).reverse.flatMap (blk n J m a)

lemma blocks_zero : blocks n J m a 0 = [] := rfl

lemma blocks_succ (N : ℕ) : blocks n J m a (N + 1) = blk n J m a N ++ blocks n J m a N := by
  simp [blocks, List.range_succ]

lemma refine_succ_eq :
    refine n J (m + 1) a =
      (shiftSub n J m a n :: turnSub n J m a n) ++ refine n J m (subLeft n J m a n) ++
      (shiftSub n J m a (n - 1) :: turnSub n J m a (n - 1)) ++ blocks n J m a (n - 2) ++
      refine n J m (subLeft n J m a 1) := rfl

lemma Cfg.xi_step (_C : Cfg n J m a) (i : ℕ) :
    subLeft n J m a (i + 2) = subLeft n J m a (i + 1) + width n J m := subLeft_succ (i + 1)

section Blk

variable (C : Cfg n J m a) {x y : ℝ} (hxy : Gp n J x y) {i : ℕ} (hin : i + 3 ≤ n)
include C hxy hin

omit C hxy hin in
lemma blk_eq (z : TwoTorus) : compose (blk n J m a i) z =
    compose (turnSub n J m a (i + 1))
      (compose (swapSub n J m a (i + 2) ++ refine n J m (subLeft n J m a (i + 2)) ++
        swapSub n J m a (i + 2)) z) := by
  unfold blk
  simp only [compose_append]

lemma blk_exchange (hx' : x ≤ subLeft n J m a (i + 2) + width n J m ∨
      subLeft n J m a (i + 2) + width n J m + width n J m / 2 ≤ x) :
    compose (blk n J m a i) (pt x y) =
      compose (turnSub n J m a (i + 1))
        (compose (refine n J m (subLeft n J m a (i + 2)))
          ((shiftSub n J m a (i + 1)).map (pt x y))) := by
  rw [blk_eq _, exchange_all C hxy (k := i + 2) (by omega) (by omega) hx']
  rfl

lemma blk_fix (hx : x < subLeft n J m a (i + 1)) :
    compose (blk n J m a i) (pt x y) = pt x y := by
  have hℓ := C.ℓ_pos
  have e := C.xi_step i
  rw [blk_exchange C hxy hin (Or.inl (by linarith)),
    S_fix C (i := i + 1) (by omega) (by omega) hxy (Or.inl (by linarith)),
    rho_fix_left C (i := i + 2) (by omega) (by omega) hxy (by linarith)]
  exact T_fix C (i := i + 1) (by omega) (by omega) hxy (Or.inl hx.le)

lemma blk_prev (hx0 : subLeft n J m a (i + 1) < x) (hx1 : x < subLeft n J m a (i + 2)) :
    compose (blk n J m a i) (pt x y) =
      compose (shiftSub n J m a (i + 1) :: turnSub n J m a (i + 1)) (pt x y) := by
  have hℓ := C.ℓ_pos
  have e := C.xi_step i
  rw [blk_exchange C hxy hin (Or.inl (by linarith))]
  simp only [compose_cons]
  by_cases hs : subLeft n J m a (i + 1) + width n J m / 2 < x
  · rw [S_in C (i := i + 1) (by omega) (by omega) hxy hs (by linarith)]
    rw [rho_fix_left C (i := i + 2) (by omega) (by omega) hxy.sub_w2 (by linarith)]
  · rw [S_fix C (i := i + 1) (by omega) (by omega) hxy (Or.inl (not_lt.1 hs))]
    rw [rho_fix_left C (i := i + 2) (by omega) (by omega) hxy (by linarith)]

lemma blk_cur (hx0 : subLeft n J m a (i + 2) < x)
    (hx1 : x < subLeft n J m a (i + 2) + width n J m) :
    compose (blk n J m a i) (pt x y) =
      compose (refine n J m (subLeft n J m a (i + 2))) (pt x y) := by
  have hℓ := C.ℓ_pos
  have e := C.xi_step i
  rw [blk_exchange C hxy hin (Or.inl (by linarith)),
    S_fix C (i := i + 1) (by omega) (by omega) hxy (Or.inr (by linarith))]
  obtain ⟨x', y', g', h0, h1, e'⟩ := rho_in C (i := i + 2) (by omega) (by omega) hxy hx0 hx1
  rw [e']
  exact T_fix C (i := i + 1) (by omega) (by omega) g' (Or.inr (by linarith))

lemma blk_right (hx : subLeft n J m a (i + 3) < x) :
    ∃ c : ℤ, compose (blk n J m a i) (pt x y) = vs n J m c (pt x y) := by
  have hℓ := C.ℓ_pos
  have e := C.xi_step i
  have e3 : subLeft n J m a (i + 3) = subLeft n J m a (i + 2) + width n J m :=
    subLeft_succ (i + 2)
  by_cases hs : x < subLeft n J m a (i + 2) + width n J m + width n J m / 2
  · refine ⟨0, ?_⟩
    rw [blk_eq _,
      exchange_S C hxy (k := i + 2) (by omega) (by omega) (by linarith) (by linarith),
      T_fix C (i := i + 1) (by omega) (by omega) hxy (Or.inr (by linarith)), vs_zero]
  · refine ⟨-1, ?_⟩
    rw [blk_exchange C hxy hin (Or.inr (not_lt.1 hs)),
      S_fix C (i := i + 1) (by omega) (by omega) hxy (Or.inr (by linarith)),
      rho_shift_right C (i := i + 2) (by omega) (by omega) hxy (by linarith),
      T_fix C (i := i + 1) (by omega) (by omega) hxy.sub_w2 (Or.inr (by linarith)), vs_pt]
    congr 1
    push_cast
    ring

end Blk

/-- The blocks `k = N + 1, …, 2` of (2.1) shift by a multiple of `w/2` a generic point to the
right of `D_{N+1}`. -/
lemma blocks_shift (C : Cfg n J m a) : ∀ N, N + 2 ≤ n → ∀ x y : ℝ, Gp n J x y →
    subLeft n J m a (N + 2) < x →
      ∃ c : ℤ, compose (blocks n J m a N) (pt x y) = vs n J m c (pt x y) := by
  intro N
  induction N with
  | zero => intro _ x y _ _; exact ⟨0, by rw [blocks_zero, compose_nil, vs_zero]⟩
  | succ N ih =>
    intro hN x y hxy hx
    rw [blocks_succ, compose_append]
    obtain ⟨c, hc⟩ := blk_right C hxy (i := N) (by omega) hx
    have hle : subLeft n J m a (N + 2) < x :=
      lt_of_le_of_lt (C.xi_le (by omega)) hx
    obtain ⟨c', hc'⟩ := ih (by omega) x _ (hxy.vs (m := m) c) hle
    refine ⟨c' + c, ?_⟩
    rw [hc, vs_pt c x y, hc', ← vs_pt c x y, vs_vs]

/-- The blocks `k = N + M + 1, …, N + 2` fix a generic point to the left of `D_{N+1}`. -/
lemma blocks_fix (C : Cfg n J m a) (N : ℕ) : ∀ M, N + M + 2 ≤ n → ∀ x y : ℝ, Gp n J x y →
    x < subLeft n J m a (N + 1) →
      compose (blocks n J m a (N + M)) (pt x y) = compose (blocks n J m a N) (pt x y) := by
  intro M
  induction M with
  | zero => intros; rfl
  | succ M ih =>
    intro hM x y hxy hx
    rw [show N + (M + 1) = (N + M) + 1 from rfl, blocks_succ, compose_append,
      blk_fix C hxy (i := N + M) (by omega) (lt_of_lt_of_le hx (C.xi_le (by omega)))]
    exact ih (by omega) x y hxy hx

/-- After `shift(D_j) turn(D_j)`, the blocks `k = j, …, 2` and `refine(D_1)` apply `refine(D_j)`
up to a vertical shift by a multiple of `w/2`. -/
lemma finish_trace (C : Cfg n J m a) {j : ℕ} (hj : 1 ≤ j) (hjn : j + 1 ≤ n) {x y : ℝ}
    (hxy : Gp n J x y) (hx0 : subLeft n J m a j < x)
    (hx1 : x < subLeft n J m a j + width n J m) :
    ∃ c : ℤ, compose (refine n J m (subLeft n J m a 1))
        (compose (blocks n J m a (j - 1)) (pt x y)) =
      vs n J m c (compose (refine n J m (subLeft n J m a j)) (pt x y)) := by
  have hℓ := C.ℓ_pos
  rcases Nat.lt_or_ge j 2 with h | h
  · obtain rfl : j = 1 := by omega
    exact ⟨0, by rw [vs_zero]; rfl⟩
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    rw [show j' + 2 - 1 = j' + 1 from rfl, blocks_succ, compose_append,
      blk_cur C hxy (i := j') (by omega) hx0 hx1]
    obtain ⟨x₂, y₂, g₂, h₂, h₂', e₂⟩ := rho_in C (i := j' + 2) (by omega) (by omega) hxy hx0 hx1
    obtain ⟨c, hc⟩ := blocks_shift C j' (by omega) x₂ y₂ g₂ h₂
    refine ⟨c + -1, ?_⟩
    have h1 : subLeft n J m a 1 + width n J m < x₂ := by
      have := C.xi_le (show 2 ≤ j' + 2 by omega)
      rw [show subLeft n J m a 2 = subLeft n J m a 1 + width n J m from subLeft_succ 1] at this
      linarith
    rw [e₂, hc, vs_pt c x₂ y₂, rho_shift_right C (i := 1) le_rfl (by omega) (g₂.vs (m := m) c) h1,
      vs_pt (c + -1) x₂ y₂]
    congr 1
    push_cast
    ring


lemma Cfg.xi_pred (_C : Cfg n J m a) (hn : 1 ≤ n) :
    subLeft n J m a n = subLeft n J m a (n - 1) + width n J m := by
  have := subLeft_succ (n := n) (J := J) (m := m) (a := a) (n - 1)
  rwa [Nat.sub_add_cancel hn] at this

/-- **Step 3, trace of (2.1)**: on a generic point of `D_j`, the recursion (2.1) acts as
`shift(D_j) turn(D_j) refine(D_j)` followed by a vertical shift by a multiple of `w/2`. -/
lemma refine_trace (C : Cfg n J m a) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) {x y : ℝ}
    (hxy : Gp n J x y) (hx0 : subLeft n J m a j < x)
    (hx1 : x < subLeft n J m a j + width n J m) :
    ∃ c : ℤ, compose (refine n J (m + 1) a) (pt x y) =
      vs n J m c (compose (refine n J m (subLeft n J m a j))
        (compose (shiftSub n J m a j :: turnSub n J m a j) (pt x y))) := by
  have hℓ := C.ℓ_pos
  have hn2 := C.two
  have hxn : subLeft n J m a n = subLeft n J m a (n - 1) + width n J m := C.xi_pred (by omega)
  rw [refine_succ_eq]
  simp only [compose_append]
  obtain ⟨x₁, y₁, x₂, y₂, g₁, h₁, h₁', e₁, -, g₂, h₂, h₂', e₂⟩ := land C hxy hj hjn hx0 hx1
  rcases Nat.lt_or_ge j n with hjlt | hjge
  · -- `j < n`: `P_n` and `ρ_n` fix the point
    have hjx : subLeft n J m a (j + 1) ≤ subLeft n J m a n := C.xi_le (by omega)
    have hjx' : subLeft n J m a (j + 1) = subLeft n J m a j + width n J m := subLeft_succ j
    rw [P_fix C (i := n) (by omega) le_rfl hxy (Or.inl (by linarith)),
      rho_fix_left C (i := n) (by omega) le_rfl hxy (by linarith)]
    rcases Nat.lt_or_ge j (n - 1) with hjlt' | hjge'
    · -- `j ≤ n - 2`
      have hjy : subLeft n J m a (j + 1) ≤ subLeft n J m a (n - 1) := C.xi_le (by omega)
      rw [P_fix C (i := n - 1) (by omega) (by omega) hxy (Or.inl (by linarith)),
        show n - 2 = j + (n - 2 - j) by omega,
        blocks_fix C j (n - 2 - j) (by omega) x y hxy (by linarith)]
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [blocks_succ, compose_append,
        blk_prev C hxy (i := j') (by omega) hx0 (by rw [C.xi_step]; linarith), e₁]
      obtain ⟨c, hc⟩ := finish_trace C hj (by omega) g₁ h₁ h₁'
      exact ⟨c, hc⟩
    · -- `j = n - 1`
      obtain rfl : j = n - 1 := by omega
      rw [e₁]
      obtain ⟨c, hc⟩ := finish_trace C hj (by omega) g₁ h₁ h₁'
      rw [show n - 2 = n - 1 - 1 by omega]
      exact ⟨c, hc⟩
  · -- `j = n`
    obtain rfl : n = j := by omega
    have hn1 : subLeft n J m a (n - 1) + width n J m ≤ x₂ := by linarith
    rw [e₁, e₂, P_fix C (i := n - 1) (by omega) (by omega) g₂ (Or.inr hn1)]
    have hbn : subLeft n J m a (n - 2 + 2) = subLeft n J m a n := by rw [Nat.sub_add_cancel hn2]
    obtain ⟨c, hc⟩ := blocks_shift C (n - 2) (by omega) x₂ y₂ g₂ (by rw [hbn]; exact h₂)
    have h1 : subLeft n J m a 1 + width n J m < x₂ := by
      have := C.xi_le (show 2 ≤ n by omega)
      rw [show subLeft n J m a 2 = subLeft n J m a 1 + width n J m from subLeft_succ 1] at this
      linarith
    refine ⟨c + -1, ?_⟩
    rw [hc, vs_pt c x₂ y₂, rho_shift_right C (i := 1) le_rfl (by omega) (g₂.vs (m := m) c) h1,
      vs_pt (c + -1) x₂ y₂]
    congr 1
    push_cast
    ring


lemma Cfg.exists_index (C : Cfg n J m a) {x y : ℝ} (hxy : Gp n J x y) (h0 : a < x)
    (h1 : x < a + width n J (m + 1)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ subLeft n J m a j < x ∧ x < subLeft n J m a j + width n J m := by
  have hℓ := C.ℓ_pos
  set t := (x - a) / width n J m with ht
  have hxt : x = a + t * width n J m := by
    rw [ht, div_mul_cancel₀ _ hℓ.ne']; ring
  have ht0 : 0 < t := div_pos (by linarith) hℓ
  have htn : t < n := by
    rw [ht, div_lt_iff₀ hℓ]; rw [C.w_eq] at h1; linarith
  have hf : ⌊t⌋₊ < n := (Nat.floor_lt ht0.le).2 htn
  have hf1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0.le
  have hf2 : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  have hxj : subLeft n J m a (⌊t⌋₊ + 1) = a + ⌊t⌋₊ * width n J m := by
    unfold subLeft; push_cast; ring
  have hf3 : (⌊t⌋₊ : ℝ) < t := by
    refine lt_of_le_of_ne hf1 fun e => hxy.ne_grid (C.xi_onGrid (⌊t⌋₊ + 1)) ?_
    rw [hxj, hxt, e]
  refine ⟨⌊t⌋₊ + 1, by omega, by omega, ?_, ?_⟩
  · rw [hxj, hxt]; nlinarith
  · rw [hxj, hxt]; nlinarith

lemma Cfg.sub_in_col (C : Cfg n J m a) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    a ≤ subLeft n J m a j ∧ subLeft n J m a j + width n J m ≤ a + width n J (m + 1) := by
  have h1 := C.xi_le (show 1 ≤ j by omega)
  have h2 := C.xi_le hjn
  rw [subLeft_one] at h1
  have := subLeft_self_add_width (n := n) (J := J) (m := m) (a := a) C.n_ne
  constructor
  · exact h1
  · linarith

/-- Property (a)_ℓ for the column of level `m` with left edge `b`, on the generic points. -/
def StripesA (n J m : ℕ) (b : ℝ) : Prop :=
  ∀ z ∈ generic (hmin n J) ∩ openColumn b (b + width n J m),
    compose (refine n J m b) z ∈ generic (hmin n J) ∩ openColumn b (b + width n J m) ∧
      (compose (refine n J m b) z ∈ stripes (hmin n J) ↔ z ∈ stripes (width n J m))

/-- The step of Step 3 for stripes: after `shift(D_j) turn(D_j) refine(D_j)` and a vertical shift
by a multiple of `w/2`, a generic point of `D_j` lies in `D`, and in `A_{h_min}` iff the point lies
in `A_w`, given (a)_ℓ for `D_j`. -/
lemma stripes_step (C : Cfg n J m a) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n)
    (hIH : StripesA n J m (subLeft n J m a j)) {x y : ℝ} (hxy : Gp n J x y)
    (hx0 : subLeft n J m a j < x) (hx1 : x < subLeft n J m a j + width n J m) (c : ℤ) :
    vs n J m c (compose (refine n J m (subLeft n J m a j))
        (compose (shiftSub n J m a j :: turnSub n J m a j) (pt x y))) ∈
        generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)) ∧
      (vs n J m c (compose (refine n J m (subLeft n J m a j))
        (compose (shiftSub n J m a j :: turnSub n J m a j) (pt x y))) ∈ stripes (hmin n J) ↔
        pt x y ∈ stripes (width n J (m + 1))) := by
  obtain ⟨x₁, y₁, x₂, y₂, g₁, h₁, h₁', e₁, s₁, g₂, h₂, h₂', e₂⟩ := land C hxy hj hjn hx0 hx1
  obtain ⟨hc0, hc1⟩ := C.sub_in_col hj hjn
  obtain ⟨hb0, hb1⟩ := C.sub_fit hj hjn
  have hmem : pt x₁ y₁ ∈ generic (hmin n J) ∩
      openColumn (subLeft n J m a j) (subLeft n J m a j + width n J m) :=
    ⟨g₁.mem_generic C.n_ne, (g₁.mem_openColumn_iff hb0 hb1).2 ⟨h₁, h₁'⟩⟩
  obtain ⟨-, hst⟩ := hIH _ hmem
  rw [e₂] at hst
  rw [e₁, e₂, vs_pt]
  have g3 := g₂.vs (m := m) c
  refine ⟨⟨g3.mem_generic C.n_ne, (g3.mem_openColumn_iff C.a_nonneg C.fit).2
    ⟨by linarith, by linarith⟩⟩, ?_⟩
  rw [← vs_pt, vs_mem_stripes_iff C.even C.n_ne, hst, s₁]

/-- (a)_w for `w = h_min`. -/
lemma stripesA_zero (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J 0 ≤ 1) : StripesA n J 0 a := by
  have hn0 : n ≠ 0 := by omega
  have hpos := hmin_pos (n := n) (J := J) (by omega)
  rw [width_zero] at haw
  unfold StripesA
  rw [width_zero]
  rintro z ⟨hz, hc⟩
  obtain ⟨x, y, hxy, rfl⟩ := exists_gp hn0 hz
  obtain ⟨j, hj⟩ := ha
  have ha0 : 0 ≤ a := by rw [hj]; exact mul_nonneg (Nat.cast_nonneg _) hpos.le
  have hag : OnGrid (hmin n J) a := ⟨2 * j, by rw [hj]; push_cast; ring⟩
  have hhg : OnGrid (hmin n J) (hmin n J / 2) := ⟨1, by simp⟩
  have hc' := (hxy.mem_openColumn_iff ha0 (by linarith)).1 hc
  have ne : x ≠ a + hmin n J / 2 := hxy.ne_grid (hag.add hhg)
  have hmap : refine n J 0 a = [Move.shift (a + hmin n J / 2) 1 (-(n * hmin n J / 2))] := rfl
  rw [hmap]
  rcases lt_or_gt_of_ne ne with h | h
  · have e : compose [Move.shift (a + hmin n J / 2) 1 (-(n * hmin n J / 2))] (pt x y) = pt x y :=
      Move.map_shift_pt_of_not_mem (by linarith) le_rfl hxy.1 hxy.2.1 (Or.inl h) _ _
    rw [e]
    exact ⟨⟨hxy.mem_generic hn0, hc⟩, Iff.rfl⟩
  · have e : compose [Move.shift (a + hmin n J / 2) 1 (-(n * hmin n J / 2))] (pt x y) =
        pt x (y + -(n * hmin n J / 2)) :=
      Move.map_shift_pt_of_mem h.le hxy.2.1.le _ _
    rw [e]
    have hg : OnGrid (hmin n J) (-(n * hmin n J / 2)) := ⟨-(n : ℤ), by push_cast; ring⟩
    have g' : Gp n J x (y + -(n * hmin n J / 2)) :=
      ⟨hxy.1, hxy.2.1, hxy.2.2.1, fun h' => hxy.2.2.2 ((onGrid_add_iff hg).1 h')⟩
    refine ⟨⟨g'.mem_generic hn0, (g'.mem_openColumn_iff ha0 (by linarith)).2 hc'⟩, ?_⟩
    obtain ⟨r, hr⟩ := hn
    have e2 : -((n : ℝ) * hmin n J / 2) = ((-(r : ℤ) : ℤ) : ℝ) * hmin n J := by
      rw [hr]; push_cast; ring
    rw [e2]
    exact pt_mem_stripes_add_iff (hmin_mul_pow hn0) x y _

/-- (a)_w on the generic points, by induction on the level. -/
lemma refine_stripes_aux (hn : Even n) (hn2 : 2 ≤ n) :
    ∀ (m : ℕ) (a : ℝ), (∃ j : ℕ, a = j * hmin n J) → a + width n J m ≤ 1 →
      StripesA n J m a := by
  intro m
  induction m with
  | zero => intro a ha haw; exact stripesA_zero hn hn2 ha haw
  | succ m ih =>
    intro a ha haw
    have C : Cfg n J m a := ⟨hn, hn2, ha, haw⟩
    have hIH : ∀ i, 1 ≤ i → i ≤ n → StripesA n J m (subLeft n J m a i) :=
      fun i hi hin => ih _ (C.xi_grid hi) (C.xi_add_le hin)
    rintro z ⟨hz, hc⟩
    obtain ⟨x, y, hxy, rfl⟩ := exists_gp C.n_ne hz
    rw [hxy.mem_openColumn_iff C.a_nonneg C.fit] at hc
    obtain ⟨j, hj, hjn, hx0, hx1⟩ := C.exists_index hxy hc.1 hc.2
    obtain ⟨c, hc⟩ := refine_trace C hj hjn hxy hx0 hx1
    rw [hc]
    exact stripes_step C hj hjn (hIH j hj hjn) hxy hx0 hx1 c

lemma direct_stripes_of (C : Cfg n J m a)
    (hIH : ∀ i, 1 ≤ i → i ≤ n → StripesA n J m (subLeft n J m a i)) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)),
      compose (direct n J m a) z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)) ∧
        (compose (direct n J m a) z ∈ stripes (hmin n J) ↔ z ∈ stripes (width n J (m + 1))) := by
  rintro z ⟨hz, hc⟩
  obtain ⟨x, y, hxy, rfl⟩ := exists_gp C.n_ne hz
  rw [hxy.mem_openColumn_iff C.a_nonneg C.fit] at hc
  obtain ⟨j, hj, hjn, hx0, hx1⟩ := C.exists_index hxy hc.1 hc.2
  rw [direct_eq_directN, (directN_trace C hj hjn n le_rfl x y hxy hx0 hx1).1 hjn]
  exact stripes_step C hj hjn (hIH j hj hjn) hxy hx0 hx1 _

end Inside

/-- **(2.3)** (`e.direct`): the direct order maps a generic point of `D` to a generic point of
`D`, which lies in `A_{h_min}` iff the point lies in `A_w`. -/
theorem Inside.direct_stripes (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J (m + 1) ≤ 1) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)),
      compose (direct n J m a) z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)) ∧
        (compose (direct n J m a) z ∈ stripes (hmin n J) ↔ z ∈ stripes (width n J (m + 1))) := by
  have C : Inside.Cfg n J m a := ⟨hn, hn2, ha, haw⟩
  exact Inside.direct_stripes_of C fun i hi hin =>
    Inside.refine_stripes_aux hn hn2 m _ (C.xi_grid hi) (C.xi_add_le hin)

/-- **Step 3**: the images of a generic point of `D` under (2.1) and under (2.3) differ by a
vertical shift by a multiple of `w/2`. -/
theorem Inside.refine_eq_direct_shift (hn : Even n) (hn2 : 2 ≤ n)
    (ha : ∃ j : ℕ, a = j * hmin n J) (haw : a + width n J (m + 1) ≤ 1) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn a (a + width n J (m + 1)), ∃ c : ℤ,
      compose (refine n J (m + 1) a) z =
        ((compose (direct n J m a) z).1,
          (compose (direct n J m a) z).2 +
            ((c * (width n J (m + 1) / 2) : ℝ) : UnitAddCircle)) := by
  have C : Inside.Cfg n J m a := ⟨hn, hn2, ha, haw⟩
  rintro z ⟨hz, hc⟩
  obtain ⟨x, y, hxy, rfl⟩ := Inside.exists_gp C.n_ne hz
  rw [hxy.mem_openColumn_iff C.a_nonneg C.fit] at hc
  obtain ⟨j, hj, hjn, hx0, hx1⟩ := C.exists_index hxy hc.1 hc.2
  obtain ⟨c, hc⟩ := Inside.refine_trace C hj hjn hxy hx0 hx1
  refine ⟨c + (j - 1), ?_⟩
  rw [hc, Inside.direct_eq_directN,
    (Inside.directN_trace C hj hjn n le_rfl x y hxy hx0 hx1).1 hjn]
  show _ = Inside.vs n J m _ (Inside.vs n J m _ _)
  rw [Inside.vs_vs]
  congr 1
  ring

/-- **(a)_w** on the generic points: `refine(D)` maps a generic point of `D` to a generic point
of `D`, which lies in `A_{h_min}` iff the point lies in `A_w`. -/
theorem Inside.refine_stripes (hn : Even n) (hn2 : 2 ≤ n) (ha : ∃ j : ℕ, a = j * hmin n J)
    (haw : a + width n J m ≤ 1) :
    ∀ z ∈ generic (hmin n J) ∩ openColumn a (a + width n J m),
      compose (refine n J m a) z ∈ generic (hmin n J) ∩ openColumn a (a + width n J m) ∧
        (compose (refine n J m a) z ∈ stripes (hmin n J) ↔ z ∈ stripes (width n J m)) := by
  exact Inside.refine_stripes_aux hn hn2 m a ha haw

end Superexponential
