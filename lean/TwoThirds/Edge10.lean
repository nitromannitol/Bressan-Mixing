import TwoThirds.Edge9

/-! # Lemma 3.1, Step 2: one halving halves `u` and `d` (tex 288). -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-! ## Grids of squares -/

/-- The heights `q s`, `q < N`, `P q`, of a column of squares of side `s`. -/
def Edge_grid (N : ℕ) (P : ℕ → Bool) (s : ℝ) : List ℝ :=
  ((List.range N).filter P).map fun q : ℕ => (q : ℝ) * s

theorem Edge_mem_grid {N : ℕ} {P : ℕ → Bool} {s y : ℝ} :
    y ∈ Edge_grid N P s ↔ ∃ q < N, P q = true ∧ y = q * s := by
  simp only [Edge_grid, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨q, ⟨hq, hP⟩, rfl⟩; exact ⟨q, hq, hP, rfl⟩
  · rintro ⟨q, hq, hP, rfl⟩; exact ⟨q, ⟨hq, hP⟩, rfl⟩

theorem Edge_q_bound {N q : ℕ} {s : ℝ} (hs : 0 < s) (hN : (N : ℝ) * s ≤ 1) (hq : q < N) :
    0 ≤ (q : ℝ) * s ∧ (q : ℝ) * s + s ≤ 1 := by
  have : (q : ℝ) + 1 ≤ N := by exact_mod_cast hq
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hs.le, by nlinarith⟩

theorem Edge_sq_sep {q q' : ℕ} {s : ℝ} (hs : 0 < s) (h : q ≠ q') :
    (q : ℝ) * s + s ≤ q' * s ∨ (q' : ℝ) * s + s ≤ q * s := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : (q : ℝ) + 1 ≤ q' := by exact_mod_cast h
    left; nlinarith
  · have : (q' : ℝ) + 1 ≤ q := by exact_mod_cast h
    right; nlinarith

theorem Edge_grid_ok {N : ℕ} (P : ℕ → Bool) {s : ℝ} (hs : 0 < s) (hN : (N : ℝ) * s ≤ 1) :
    (∀ y ∈ Edge_grid N P s, 0 ≤ y ∧ y + s ≤ 1) ∧
      (Edge_grid N P s).Pairwise (fun y y' => y + s ≤ y' ∨ y' + s ≤ y) := by
  refine ⟨fun y hy => ?_, List.Pairwise.map _ (fun a b hab => Edge_sq_sep hs hab)
    (List.Nodup.filter _ List.nodup_range)⟩
  obtain ⟨q, hq, -, rfl⟩ := Edge_mem_grid.1 hy
  exact Edge_q_bound hs hN hq

/-- A square of the grid of side `s` whose index is not in the grid meets none of its squares. -/
theorem Edge_not_in_grid {N q : ℕ} {P : ℕ → Bool} {x x' s : ℝ} (hs : 0 < s)
    (hN : (N : ℝ) * s ≤ 1) (hq : q < N) (hPq : P q = false) (hx : 0 ≤ x) (hx1 : x + s ≤ 1)
    (hx' : 0 ≤ x') (hx1' : x' + s ≤ 1) {w : TwoTorus} (hw : w ∈ rect x' (q * s) s s) :
    w ∉ ⋃ y ∈ Edge_grid N P s, rect x y s s := by
  intro h
  obtain ⟨y, hy, hw'⟩ := mem_iUnion₂.1 h
  obtain ⟨q', hq', hP', rfl⟩ := Edge_mem_grid.1 hy
  have hne : q ≠ q' := by rintro rfl; rw [hPq] at hP'; exact Bool.false_ne_true hP'
  obtain ⟨b1, b2⟩ := Edge_q_bound hs hN hq
  obtain ⟨c1, c2⟩ := Edge_q_bound hs hN hq'
  exact Edge_rect_sep hx' hx1' hx hx1 b1 b2 c1 c2 (Or.inr (Or.inr (Edge_sq_sep hs hne))) hw hw'

/-! ## Points of the torus -/

theorem Edge_up_pt (D : ℝ) (v : TwoTorus) : up D v = v + pt 0 D :=
  Prod.ext (by simp [up, pt]) rfl

theorem Edge_up_pt_sub (D : ℝ) (v : TwoTorus) : up D v = v + pt 0 (D - 1) := by
  have h := AddCircle.coe_add_period (p := (1 : ℝ)) (D - 1)
  rw [sub_add_cancel] at h
  refine Prod.ext (by simp [up, pt]) ?_
  show v.2 + ((D : ℝ) : UnitAddCircle) = v.2 + ((D - 1 : ℝ) : UnitAddCircle)
  rw [h]

theorem Edge_finTarget_left {k J t n : ℕ} {x0 : ℝ} {Y : Set TwoTorus} {v : TwoTorus}
    (hx0 : 0 ≤ x0) (hx1 : x0 + Par.e k t * n < 1) (h0 : 0 < rep v.1) (h1 : rep v.1 < x0) :
    v ∈ Edge_finTarget k J t n x0 Y ↔ v ∈ Y := by
  have he : 0 ≤ Par.e k t * n := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; positivity
  simp only [Edge_finTarget, mem_setOf_eq]
  constructor
  · rintro (h | h | h)
    · exact h.2.2
    · exfalso; linarith [h.1]
    · exfalso; linarith [((mem_column_iff hx0 hx1 v).1 h.1).1]
  · intro h; exact Or.inl ⟨h0, h1, h⟩

theorem Edge_finTarget_right {k J t n : ℕ} {x0 : ℝ} {Y : Set TwoTorus} {v : TwoTorus}
    (hx0 : 0 ≤ x0) (hx1 : x0 + Par.e k t * n < 1) (h : x0 + Par.e k t * n < rep v.1) :
    v ∈ Edge_finTarget k J t n x0 Y ↔ up (Par.V k * (Par.e k t * n) / 2) v ∈ Y := by
  have he : 0 ≤ Par.e k t * n := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; positivity
  simp only [Edge_finTarget, mem_setOf_eq]
  constructor
  · rintro (h' | h' | h')
    · exfalso; linarith [h'.2.1]
    · exact h'.2
    · exfalso; linarith [((mem_column_iff hx0 hx1 v).1 h'.1).2]
  · intro h'; exact Or.inr (Or.inl ⟨h, h'⟩)

/-! ## One halving halves `u` and `d` -/

/-- Tex 288, "This halves `u` and `d`": with the grid of side `s = u/2` (`N s = 1`), the spacing
`d = 2M s` with `2M ∣ N`, the height `p = m s ≤ d/2` and the shift `V e n/2 = d/2 = M s`, the
halving of `halving_step` with `g₁ = {q s : q mod 2M < m}` and `g₃ = {q s : M ≤ q mod 2M < M + m}`
carries a set prepared on the rectangles `[a - u, a] × (i d + [0, p])` to one prepared on the
rectangles `[a - u/2, a] × (i d/2 + [0, p])`, square by square. -/
theorem Edge_halving_prepared {k J t n N M m : ℕ} {a b x0 u : ℝ} (hu : 0 < u) (hua : u ≤ a)
    (hax : a ≤ x0) (hxb : x0 + Par.e k t * n ≤ b) (hb : b + u / 2 ≤ 1)
    (hN : (N : ℝ) * (u / 2) = 1) (hMN : 2 * M ∣ N) (hmM : m ≤ M)
    (hD : Par.V k * (Par.e k t * n) / 2 = M * (u / 2)) {Y : Set TwoTorus}
    (HY : ∀ q < N, q % (2 * M) < m →
      AgreeOn Y (stripes (Par.e k t)) (rect (a - u) (q * (u / 2)) (u / 2) (u / 2)) ∧
      AgreeOn Y (stripes (Par.e k t)) (rect (a - u / 2) (q * (u / 2)) (u / 2) (u / 2))) :
    ∀ q < N, q % M < m →
      AgreeOn {w | Edge_sqEx (a - u / 2) (b - (a - u / 2)) (u / 2)
          (Edge_grid N (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m)) (u / 2)) w ∈
          Edge_finTarget k J t n x0 {v | Edge_sqEx (a - u) (b - (a - u)) (u / 2)
            (Edge_grid N (fun q => decide (q % (2 * M) < m)) (u / 2)) v ∈ Y}}
        (stripes (Par.e k t)) (rect (a - u / 2) (q * (u / 2)) (u / 2) (u / 2)) := by
  intro q hq hqm
  have hs : 0 < u / 2 := by linarith
  have hN' : (N : ℝ) * (u / 2) ≤ 1 := hN.le
  have he : 0 ≤ Par.e k t * n := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; positivity
  have hx0 : 0 ≤ x0 := by linarith
  have hx1 : x0 + Par.e k t * n < 1 := by linarith
  have hg1b := (Edge_grid_ok (fun q => decide (q % (2 * M) < m)) hs hN').1
  have hg3b := (Edge_grid_ok (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m)) hs hN').1
  obtain ⟨b1, b2⟩ := Edge_q_bound hs hN' hq
  have hM : 0 < M := Nat.pos_of_ne_zero fun h => by subst h; rw [Nat.mod_zero] at hqm; omega
  have hMN' : 2 * M ≤ N := Nat.le_of_dvd (by omega) hMN
  obtain ⟨r, hr⟩ : ∃ r, q % (2 * M) = r := ⟨_, rfl⟩
  have hr2 : r < 2 * M := hr ▸ Nat.mod_lt q (by omega)
  have hrM : r % M = q % M := by rw [← hr]; exact Nat.mod_mod_of_dvd q (dvd_mul_left M 2)
  rcases lt_or_ge r M with h1 | h1
  · -- the rectangle stays: nothing moves it
    rw [Nat.mod_eq_of_lt h1] at hrM
    have hc : q % (2 * M) < m := by rw [hr, hrM]; exact hqm
    refine Edge_agree_trans (Edge_agree_of_eq_on fun w hw => ?_) (HY q hq hc).2
    have hb1 := (Edge_mem_rect_box (by linarith) (by linarith) b1 b2 w).1 hw
    have hE3 : Edge_sqEx (a - u / 2) (b - (a - u / 2)) (u / 2)
        (Edge_grid N (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m)) (u / 2)) w = w := by
      unfold Edge_sqEx
      exact Edge_ex_out (Edge_not_in_grid hs hN' hq (decide_eq_false (by rw [hr]; omega))
        (by linarith) (by linarith) (by linarith) (by linarith) hw)
        (Edge_out_sq hg3b (by linarith) (by linarith) (Or.inl (by linarith [hb1.1.2])))
    have hE1 : Edge_sqEx (a - u) (b - (a - u)) (u / 2)
        (Edge_grid N (fun q => decide (q % (2 * M) < m)) (u / 2)) w = w := by
      unfold Edge_sqEx
      exact Edge_ex_out (Edge_out_sq hg1b (by linarith) (by linarith) (Or.inr (by linarith [hb1.1.1])))
        (Edge_out_sq hg1b (by linarith) (by linarith) (Or.inl (by linarith [hb1.1.2])))
    show _ ∈ Edge_finTarget k J t n x0 _ ↔ w ∈ Y
    rw [hE3, Edge_finTarget_left hx0 hx1 (by linarith [hb1.1.1]) (by linarith [hb1.1.2])]
    show Edge_sqEx (a - u) (b - (a - u)) (u / 2)
      (Edge_grid N (fun q => decide (q % (2 * M) < m)) (u / 2)) w ∈ Y ↔ w ∈ Y
    rw [hE1]
  · -- the rectangle comes back from the right, moved down by `d/2`
    have e : r % M = r - M := by
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
    have hrm : r - M < m := by rw [← e, hrM]; exact hqm
    have hmod : (q + M) % (2 * M) = r - M := by
      rw [Nat.add_mod, hr, Nat.mod_eq_of_lt (show M < 2 * M by omega),
        Nat.mod_eq_sub_mod (show 2 * M ≤ r + M by omega),
        Nat.mod_eq_of_lt (show r + M - 2 * M < 2 * M by omega)]
      omega
    obtain ⟨q2, hq2N, hq2P, hup⟩ : ∃ q2 < N, q2 % (2 * M) < m ∧
        ∀ v ∈ rect b (q * (u / 2)) (u / 2) (u / 2),
          up (Par.V k * (Par.e k t * n) / 2) v ∈ rect b (q2 * (u / 2)) (u / 2) (u / 2) := by
      rcases lt_or_ge (q + M) N with hw | hw
      · refine ⟨q + M, hw, by rw [hmod]; omega, fun v hv => ?_⟩
        have := Edge_translate_mem_rect 0 (Par.V k * (Par.e k t * n) / 2) hv
        rw [← Edge_up_pt, add_zero] at this
        rwa [show (q : ℝ) * (u / 2) + Par.V k * (Par.e k t * n) / 2 = ((q + M : ℕ) : ℝ) * (u / 2) by
          rw [hD]; push_cast; ring] at this
      · obtain ⟨c, hc⟩ := hMN
        have e1 : (q + M - N) % (2 * M) = (q + M) % (2 * M) := by
          conv_rhs => rw [show q + M = q + M - N + 2 * M * c by rw [← hc]; omega]
          rw [Nat.add_mul_mod_self_left]
        refine ⟨q + M - N, by omega, by rw [e1, hmod]; omega, fun v hv => ?_⟩
        have := Edge_translate_mem_rect 0 (Par.V k * (Par.e k t * n) / 2 - 1) hv
        rw [← Edge_up_pt_sub, add_zero] at this
        rwa [show (q : ℝ) * (u / 2) + (Par.V k * (Par.e k t * n) / 2 - 1) =
          ((q + M - N : ℕ) : ℝ) * (u / 2) by
          rw [hD, Nat.cast_sub hw]; push_cast; linear_combination hN] at this
    have hmU : MeasurePreserving (up (Par.V k * (Par.e k t * n) / 2)) volume volume :=
      (MeasurePreserving.id volume).prod
        (measurePreserving_add_right volume ((Par.V k * (Par.e k t * n) / 2 : ℝ) : UnitAddCircle))
    have nE : ∀ (x X : ℝ) (ys : List ℝ) (Nn : Set TwoTorus), volume Nn = 0 →
        volume (Edge_sqEx x X (u / 2) ys ⁻¹' Nn) = 0 := fun x X ys Nn hNn => by
      unfold Edge_sqEx; exact Edge_exchange_null _ hNn
    have hnull := nE (a - u / 2) (b - (a - u / 2))
      (Edge_grid N (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m)) (u / 2)) _
      (hmU.quasiMeasurePreserving.preimage_null
      (nE (a - u) (b - (a - u)) (Edge_grid N (fun q => decide (q % (2 * M) < m)) (u / 2)) _
        (HY q2 hq2N hq2P).1))
    refine measure_mono_null (fun w hw => ?_) hnull
    obtain ⟨hw1, hwR⟩ := hw
    have hE3 : Edge_sqEx (a - u / 2) (b - (a - u / 2)) (u / 2)
        (Edge_grid N (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m)) (u / 2)) w =
        w + pt (b - (a - u / 2)) 0 := by
      unfold Edge_sqEx
      exact Edge_ex_pos (mem_iUnion₂.2 ⟨q * (u / 2), Edge_mem_grid.2
        ⟨q, hq, decide_eq_true (by rw [hr]; exact ⟨h1, by omega⟩), rfl⟩, hwR⟩)
    have hv : w + pt (b - (a - u / 2)) 0 ∈ rect b (q * (u / 2)) (u / 2) (u / 2) := by
      have := Edge_tr_right (X := b - (a - u / 2)) hwR
      rwa [show a - u / 2 + (b - (a - u / 2)) = b by ring] at this
    have hvb := (Edge_mem_rect_box (by linarith) hb b1 b2 _).1 hv
    have hv2 := hup _ hv
    have hv2b := (Edge_mem_rect_box (by linarith) hb (Edge_q_bound hs hN' hq2N).1
      (Edge_q_bound hs hN' hq2N).2 _).1 hv2
    have hv2' : up (Par.V k * (Par.e k t * n) / 2) (w + pt (b - (a - u / 2)) 0) ∈
        rect (a - u + (b - (a - u))) (q2 * (u / 2)) (u / 2) (u / 2) := by
      rw [show a - u + (b - (a - u)) = b by ring]; exact hv2
    have hE1 : Edge_sqEx (a - u) (b - (a - u)) (u / 2)
        (Edge_grid N (fun q => decide (q % (2 * M) < m)) (u / 2))
        (up (Par.V k * (Par.e k t * n) / 2) (w + pt (b - (a - u / 2)) 0)) =
        up (Par.V k * (Par.e k t * n) / 2) (w + pt (b - (a - u / 2)) 0) - pt (b - (a - u)) 0 := by
      unfold Edge_sqEx
      exact Edge_ex_mid (Edge_out_sq hg1b (by linarith) (by linarith)
        (Or.inr (by linarith [hv2b.1.1]))) (mem_iUnion₂.2 ⟨q2 * (u / 2), Edge_mem_grid.2
          ⟨q2, hq2N, decide_eq_true hq2P, rfl⟩, hv2'⟩)
    have hT : w ∈ {w | Edge_sqEx (a - u / 2) (b - (a - u / 2)) (u / 2)
          (Edge_grid N (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m)) (u / 2)) w ∈
          Edge_finTarget k J t n x0 {v | Edge_sqEx (a - u) (b - (a - u)) (u / 2)
            (Edge_grid N (fun q => decide (q % (2 * M) < m)) (u / 2)) v ∈ Y}} ↔
        up (Par.V k * (Par.e k t * n) / 2) (w + pt (b - (a - u / 2)) 0) - pt (b - (a - u)) 0 ∈
          Y := by
      show _ ∈ Edge_finTarget k J t n x0 _ ↔ _
      rw [hE3, Edge_finTarget_right hx0 hx1 (by linarith [hvb.1.1])]
      show Edge_sqEx (a - u) (b - (a - u)) (u / 2)
        (Edge_grid N (fun q => decide (q % (2 * M) < m)) (u / 2))
        (up (Par.V k * (Par.e k t * n) / 2) (w + pt (b - (a - u / 2)) 0)) ∈ Y ↔ _
      rw [hE1]
    have hS : up (Par.V k * (Par.e k t * n) / 2) (w + pt (b - (a - u / 2)) 0) - pt (b - (a - u)) 0 ∈
        stripes (Par.e k t) ↔ w ∈ stripes (Par.e k t) := by
      rw [mem_stripes_iff, mem_stripes_iff]
      have h2 : (up (Par.V k * (Par.e k t * n) / 2) (w + pt (b - (a - u / 2)) 0) -
          pt (b - (a - u)) 0).2 = (up (Par.V k * (Par.e k t * n) / 2) w).2 := by simp [up, pt]
      rw [h2]
      exact (mem_stripes_iff _ _).symm.trans ((Edge_shift_stripes_e k t n w).trans
        (mem_stripes_iff _ _))
    simp only [mem_preimage]
    rw [hE3, hE1]
    refine ⟨?_, Edge_tr_left (x := a - u) (X := b - (a - u)) hv2'⟩
    rw [mem_symmDiff] at hw1 ⊢
    rw [hT, ← hS] at hw1
    exact hw1

end TwoThirds
