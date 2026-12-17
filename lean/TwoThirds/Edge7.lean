import TwoThirds.Edge6

/-! # Lemma 3.1: finished columns stay finished (tex 261); `exchange_squares` (tex 280). -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-! ## Finished columns stay finished (tex 261) -/

/-- `e_t = 2^(J+Q-t) K⁴ τ` for `t ≤ J + Q`. -/
theorem Edge_e_tau (k J t d : ℕ) (hd : J + Par.Q k = t + d) :
    Par.e k t = ((2 ^ d * 2 ^ (4 * (24 + k)) : ℕ) : ℝ) * Par.tau k J := by
  simp only [Par.e, Par.tau, Par.w, Par.rho, Par.H, Par.K, Par.m]
  rw [hd]; push_cast
  simp only [one_div, inv_pow, pow_add]; field_simp; ring

/-- The move down by `V e n/2` maps `F = A_τ` to itself: the finishes of later parts keep the
earlier parts finished. -/
theorem Edge_shift_stripes_F (k J t n : ℕ) (ht : t ≤ J + Par.Q k) (z : TwoTorus) :
    up (Par.V k * (Par.e k t * n) / 2) z ∈ Par.F k J ↔ z ∈ Par.F k J := by
  obtain ⟨d, hd⟩ : ∃ d, J + Par.Q k = t + d := ⟨J + Par.Q k - t, by omega⟩
  have hj : Par.V k * (Par.e k t * n) / 2 = (((2 ^ 23 * 2 ^ k * 2 ^ k * n *
      (2 ^ d * 2 ^ (4 * (24 + k))) : ℕ) : ℤ) : ℝ) * Par.tau k J := by
    rw [Edge_e_tau k J t d hd]; simp only [Par.V, Par.K, Par.m]; push_cast; ring
  rw [Par.F, hj]
  exact Edge_up_stripes (M := 2 ^ (J + Par.Q k + 2 * k + 11 * (24 + k)))
    (by rw [tau_eq]; exact one_div_mul_cancel (by positivity)) _ z

/-! ## `exchange_squares` (tex 280) -/

/-- Rectangles of height `p ≤ D` at the heights `jD` and `j'D` meet only if `j = j'`. -/
theorem Edge_row_eq {x x' w w' p D : ℝ} {j j' : ℕ} (hD : 0 < D) (hpD : p ≤ D) (hx : 0 ≤ x)
    (hxw : x + w ≤ 1) (hx' : 0 ≤ x') (hxw' : x' + w' ≤ 1) (h1 : (j : ℝ) * D + p ≤ 1)
    (h2 : (j' : ℝ) * D + p ≤ 1) {z : TwoTorus} (hz : z ∈ rect x (j * D) w p)
    (hz' : z ∈ rect x' (j' * D) w' p) : j = j' := by
  obtain ⟨-, b1, b2⟩ := (Edge_mem_rect_box hx hxw (mul_nonneg (Nat.cast_nonneg _) hD.le) h1 z).1 hz
  obtain ⟨-, c1, c2⟩ := (Edge_mem_rect_box hx' hxw' (mul_nonneg (Nat.cast_nonneg _) hD.le) h2 z).1 hz'
  exact Edge_nat_eq_of_box hD b1 (by linarith) c1 (by linarith)

/-- `exchange_squares` (tex 280): the pairs of squares `A_j = [l, l + p] × [jD, jD + p]` and
`B_j = A_j + (r, 0)`, `j < n_r`, one full and the other empty, are all made prepared (`A_e`,
`e = 2u`) by `Edge_pair_spec`, one period after the other, at cost `n_r O(p r + p² n²)`. -/
theorem exchange_squares (h21 : lemma_2_1_statement) (h22a : lemma_2_2_a_statement) :
    ∃ C > (0 : ℝ), ∀ (n h Dn : ℕ) (hh : h % 2 = 0) (hh2 : 2 * h = 2 ^ n) (f : ℕ → ℕ)
    (hf : ∀ j, f j < 2) (l r p u D : ℝ) (Y : Set TwoTorus) (nr : ℕ), 0 < u → p = h * u →
    2 * p ≤ r → 0 ≤ l → l + r + p ≤ 1 → D = Dn * (2 * u) → 0 < Dn → 2 * p ≤ D → nr * D ≤ 1 →
    (∀ j < nr, AgreeOn Y {_z | f j = 1} (rect l (j * D) p p) ∧
      AgreeOn Y {_z | f j = 0} (rect (l + r) (j * D) p p)) →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ nr * (40 * p * r + C * n ^ 2 * (2 * p) ^ 2) ∧
      (∀ z, z ∉ column l (l + r + p) → compose ms z = z) ∧
      (∀ j < nr, AgreeOn (compose ms '' Y) (stripes (2 * u)) (rect l (j * D) p p) ∧
        AgreeOn (compose ms '' Y) (stripes (2 * u)) (rect (l + r) (j * D) p p)) ∧
      AgreeOn (compose ms '' Y) Y
        {z | ∀ j < nr, z ∉ rect l (j * D) p p ∧ z ∉ rect (l + r) (j * D) p p} := by
  obtain ⟨C, hC, hps⟩ := Edge_pair_spec h21 h22a
  refine ⟨C, hC, fun n h Dn hh hh2 f hf l r p u D Y nr hu hpu hpr hl hlr hD hDn hpD hnr hY => ?_⟩
  have h0 : 0 < h := by have := Nat.one_le_two_pow (n := n); omega
  have hp : 0 < p := by rw [hpu]; have : (0 : ℝ) < h := Nat.cast_pos.2 h0; positivity
  have hD0 : 0 < D := by rw [hD]; exact mul_pos (Nat.cast_pos.2 hDn) (by linarith)
  induction nr with
  | zero =>
    refine ⟨[], by simp, by simp [totalCost], fun z _ => rfl,
      fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
    rw [show compose [] = id from rfl, Set.image_id]
    simp [AgreeOn]
  | succ N ih =>
    push_cast at hnr
    obtain ⟨ms, hv, hc, hf0, hS, hO⟩ := ih (by linarith) fun j hj => hY j (by omega)
    have hN1 : (N : ℝ) * D + p ≤ 1 := by linarith
    have hrow : ∀ (z : TwoTorus) (j : ℕ), j < N →
        z ∈ rect l (N * D) p p ∪ rect (l + r) (N * D) p p →
        z ∉ rect l (j * D) p p ∧ z ∉ rect (l + r) (j * D) p p := by
      intro z j hj hz
      have hj1 : (j : ℝ) * D + p ≤ 1 := by
        have : ((j : ℝ) + 1) * D ≤ N * D :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hD0.le
        linarith
      have ne : ∀ x x' w w' : ℝ, 0 ≤ x → x + w ≤ 1 → 0 ≤ x' → x' + w' ≤ 1 →
          z ∈ rect x (N * D) w p → z ∉ rect x' (j * D) w' p := fun x x' w w' a b c d h1 h2 =>
        absurd (Edge_row_eq hD0 (by linarith) a b c d hN1 hj1 h1 h2) (by omega)
      rcases hz with hz | hz
      · exact ⟨ne _ _ _ _ hl (by linarith) hl (by linarith) hz,
          ne _ _ _ _ hl (by linarith) (by linarith) hlr hz⟩
      · exact ⟨ne _ _ _ _ (by linarith) hlr hl (by linarith) hz,
          ne _ _ _ _ (by linarith) hlr (by linarith) hlr hz⟩
    have hA1 := Edge_agree_trans (Edge_agree_mono hO fun z hz j hj => hrow z j hj (Or.inl hz))
      (hY N (by omega)).1
    have hB1 := Edge_agree_trans (Edge_agree_mono hO fun z hz j hj => hrow z j hj (Or.inr hz))
      (hY N (by omega)).2
    obtain ⟨m2, hv2, hc2, hf2, hA2, hB2, hO2⟩ := hps n h (f N) (N * Dn) hh (hf N) hh2 l (N * D) r
      p u (compose ms '' Y) hu hpu hpr hl hlr (by rw [hD]; push_cast; ring) (by linarith) hA1 hB1
    have himg : compose (ms ++ m2) '' Y = compose m2 '' (compose ms '' Y) := by
      rw [← Set.image_comp]; congr 1; funext z; exact compose_append _ _ z
    refine ⟨ms ++ m2, fun μ hμ => (List.mem_append.1 hμ).elim (hv μ) (hv2 μ), ?_,
      fun z hz => by rw [compose_append, hf0 z hz, hf2 z hz], fun j hj => ?_, ?_⟩
    · rw [totalCost_append]; push_cast; linarith
    · rw [himg]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact ⟨Edge_agree_trans (Edge_agree_mono hO2 fun z hz hz' => (hrow z j hj hz').1 hz)
          (hS j hj).1, Edge_agree_trans (Edge_agree_mono hO2 fun z hz hz' =>
          (hrow z j hj hz').2 hz) (hS j hj).2⟩
      · exact ⟨hA2, hB2⟩
    · rw [himg]
      refine Edge_agree_trans (Edge_agree_mono hO2 fun z hz hz' => ?_)
        (Edge_agree_mono hO fun z hz j hj => hz j (by omega))
      rcases hz' with hz' | hz'
      exacts [(hz N (by omega)).1 hz', (hz N (by omega)).2 hz']

/-! ## `Edge_exchange_image`: Lemma 2.1 for many pairs of squares (tex 288) -/

theorem Edge_ex_pos {R R' : Set TwoTorus} {d z : TwoTorus} (h : z ∈ R) :
    exchange R R' d z = z + d := by unfold exchange; rw [if_pos h]
theorem Edge_ex_mid {R R' : Set TwoTorus} {d z : TwoTorus} (h : z ∉ R) (h' : z ∈ R') :
    exchange R R' d z = z - d := by unfold exchange; rw [if_neg h, if_pos h']
theorem Edge_ex_out {R R' : Set TwoTorus} {d z : TwoTorus} (h : z ∉ R) (h' : z ∉ R') :
    exchange R R' d z = z := by unfold exchange; rw [if_neg h, if_neg h']
theorem Edge_tr_right {x y w h X : ℝ} {z : TwoTorus} (hz : z ∈ rect x y w h) :
    z + pt X 0 ∈ rect (x + X) y w h := by
  have := Edge_translate_mem_rect X 0 hz; rwa [add_zero] at this
theorem Edge_tr_left {x y w h X : ℝ} {z : TwoTorus} (hz : z ∈ rect (x + X) y w h) :
    z - pt X 0 ∈ rect x y w h := by
  rw [sub_eq_add_neg, Edge_pt_neg, neg_zero]
  have := Edge_translate_mem_rect (-X) 0 hz; rwa [show x + X + -X = x by ring, add_zero] at this
/-- Squares of side `s` in `[0, 1]²`, separated horizontally or vertically, are disjoint. -/
theorem Edge_rect_sep {a b y y' s : ℝ} (ha : 0 ≤ a) (ha1 : a + s ≤ 1) (hb : 0 ≤ b)
    (hb1 : b + s ≤ 1) (hy : 0 ≤ y) (hy1 : y + s ≤ 1) (hy' : 0 ≤ y') (hy1' : y' + s ≤ 1)
    (hsep : a + s ≤ b ∨ b + s ≤ a ∨ y + s ≤ y' ∨ y' + s ≤ y) {z : TwoTorus}
    (h1 : z ∈ rect a y s s) (h2 : z ∈ rect b y' s s) : False := by
  obtain ⟨⟨c1, c2⟩, d1, d2⟩ := (Edge_mem_rect_box ha ha1 hy hy1 z).1 h1
  obtain ⟨⟨e1, e2⟩, f1, f2⟩ := (Edge_mem_rect_box hb hb1 hy' hy1' z).1 h2
  rcases hsep with h | h | h | h <;> linarith
theorem Edge_mem_cons {a s y : ℝ} {ys : List ℝ} {z : TwoTorus} :
    z ∈ (⋃ y' ∈ y :: ys, rect a y' s s) ↔ z ∈ rect a y s s ∨ z ∈ ⋃ y' ∈ ys, rect a y' s s := by
  simp only [mem_iUnion, List.mem_cons, exists_prop]
  constructor
  · rintro ⟨y', h | h, hz⟩
    · subst h; exact Or.inl hz
    · exact Or.inr ⟨y', h, hz⟩
  · rintro (hz | ⟨y', h, hz⟩)
    · exact ⟨y, Or.inl rfl, hz⟩
    · exact ⟨y', Or.inr h, hz⟩

/-- Lemma 2.1 for the squares `[x, x + s] × [y, y + s]`, `y ∈ ys`, at separated heights, each
exchanged with its translate by `(X, 0)`, one after the other. -/
theorem Edge_exchange_list (h21 : lemma_2_1_statement) {x s X : ℝ} (hs : 0 < s) (hsX : s ≤ X)
    (hx : 0 ≤ x) (hX : x + X + s ≤ 1) : ∀ ys : List ℝ, (∀ y ∈ ys, 0 ≤ y ∧ y + s ≤ 1) →
    ys.Pairwise (fun y y' => y + s ≤ y' ∨ y' + s ≤ y) →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ ys.length * (20 * s * X) ∧
      (∀ z, (∀ y ∈ ys, z ∉ closedRect x y (X + s) s) → compose ms z = z) ∧
      ∀ᵐ z, compose ms z = exchange (⋃ y ∈ ys, rect x y s s) (⋃ y ∈ ys, rect (x + X) y s s)
        (pt X 0) z
  | [], _, _ => ⟨[], by simp, by simp [totalCost], fun z _ => rfl, Filter.Eventually.of_forall
      fun z => by show z = _; rw [Edge_ex_out (by simp) (by simp)]⟩
  | y :: ys, hys, hp => by
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.1 hp
    obtain ⟨hy0, hy1⟩ := hys y List.mem_cons_self
    obtain ⟨m2, hv2, hc2, hf2, ha2⟩ := Edge_exchange_list h21 hs hsX hx hX ys
      (fun y' h => hys y' (List.mem_cons_of_mem _ h)) hp2
    obtain ⟨m1, hv1, hc1, hf1, ha1⟩ := (h21 x y s s X hs hs le_rfl hsX (by linarith)).1
    have a0 : 0 ≤ x + X := by linarith
    have a1 : x + s ≤ 1 := by linarith
    have nS : ∀ a b : ℝ, 0 ≤ a → a + s ≤ 1 → 0 ≤ b → b + s ≤ 1 → ∀ z, z ∈ rect a y s s →
        z ∉ ⋃ y' ∈ ys, rect b y' s s := fun a b ha ha1 hb hb1 z hz hS => by
      obtain ⟨y', hy', hz'⟩ := mem_iUnion₂.1 hS
      obtain ⟨c0, c1⟩ := hys y' (List.mem_cons_of_mem _ hy')
      exact Edge_rect_sep ha ha1 hb hb1 hy0 hy1 c0 c1 (Or.inr (Or.inr (hp1 y' hy'))) hz hz'
    have key : ∀ z, exchange (⋃ y' ∈ ys, rect x y' s s) (⋃ y' ∈ ys, rect (x + X) y' s s) (pt X 0)
        (exchange (rect x y s s) (rect (x + X) y s s) (pt X 0) z) = exchange
        (⋃ y' ∈ y :: ys, rect x y' s s) (⋃ y' ∈ y :: ys, rect (x + X) y' s s) (pt X 0) z := by
      intro z
      by_cases h1 : z ∈ rect x y s s
      · have h1' : z + pt X 0 ∈ rect (x + X) y s s := Edge_tr_right h1
        rw [Edge_ex_pos h1, Edge_ex_out (nS _ _ a0 hX hx a1 _ h1') (nS _ _ a0 hX a0 hX _ h1'),
          Edge_ex_pos (Edge_mem_cons.2 (Or.inl h1))]
      · by_cases h2 : z ∈ rect (x + X) y s s
        · have h2' : z - pt X 0 ∈ rect x y s s := Edge_tr_left h2
          rw [Edge_ex_mid h1 h2, Edge_ex_out (nS _ _ hx a1 hx a1 _ h2') (nS _ _ hx a1 a0 hX _ h2'),
            Edge_ex_mid (fun h => (Edge_mem_cons.1 h).elim h1 (nS _ _ a0 hX hx a1 z h2))
            (Edge_mem_cons.2 (Or.inl h2))]
        · rw [Edge_ex_out h1 h2]
          by_cases h3 : z ∈ ⋃ y' ∈ ys, rect x y' s s
          · rw [Edge_ex_pos h3, Edge_ex_pos (Edge_mem_cons.2 (Or.inr h3))]
          · have h3' : z ∉ ⋃ y' ∈ y :: ys, rect x y' s s := fun h => (Edge_mem_cons.1 h).elim h1 h3
            by_cases h4 : z ∈ ⋃ y' ∈ ys, rect (x + X) y' s s
            · rw [Edge_ex_mid h3 h4, Edge_ex_mid h3' (Edge_mem_cons.2 (Or.inr h4))]
            · rw [Edge_ex_out h3 h4, Edge_ex_out h3' fun h => (Edge_mem_cons.1 h).elim h2 h4]
    have hm1 := measurePreserving_compose fun μ hμ => (hv1 μ hμ).1
    refine ⟨m1 ++ m2, fun μ hμ => (List.mem_append.1 hμ).elim (hv1 μ) (hv2 μ), ?_,
      fun z hz => ?_, ?_⟩
    · rw [totalCost_append, List.length_cons]; push_cast; linarith
    · rw [compose_append, hf1 z (hz y List.mem_cons_self),
        hf2 z fun y' h => hz y' (List.mem_cons_of_mem _ h)]
    · have hae : compose (m1 ++ m2) =ᵐ[volume] fun z => exchange (⋃ y' ∈ ys, rect x y' s s)
          (⋃ y' ∈ ys, rect (x + X) y' s s) (pt X 0)
          (exchange (rect x y s s) (rect (x + X) y s s) (pt X 0) z) := by
        rw [show compose (m1 ++ m2) = compose m2 ∘ compose m1 from
          funext fun z => compose_append _ _ z]
        exact (hm1.quasiMeasurePreserving.ae_eq_comp ha2).trans (Filter.EventuallyEq.fun_comp ha1 _)
      exact hae.mono fun z hz => hz.trans (key z)

/-- `Edge_exchange_image`: the moves of `Edge_exchange_list` carry every set `Y` to its preimage
under the exchange of the two unions of squares, which is an involution. -/
theorem Edge_exchange_image (h21 : lemma_2_1_statement) {x s X : ℝ} (hs : 0 < s) (hsX : s ≤ X)
    (hx : 0 ≤ x) (hX : x + X + s ≤ 1) (ys : List ℝ) (hys : ∀ y ∈ ys, 0 ≤ y ∧ y + s ≤ 1)
    (hp : ys.Pairwise (fun y y' => y + s ≤ y' ∨ y' + s ≤ y)) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ ys.length * (20 * s * X) ∧
      (∀ z, (∀ y ∈ ys, z ∉ closedRect x y (X + s) s) → compose ms z = z) ∧
      ∀ Y : Set TwoTorus, AgreeOn (compose ms '' Y) {w | exchange (⋃ y ∈ ys, rect x y s s)
        (⋃ y ∈ ys, rect (x + X) y s s) (pt X 0) w ∈ Y} univ := by
  obtain ⟨ms, hv, hc, hf, hae⟩ := Edge_exchange_list h21 hs hsX hx hX ys hys hp
  refine ⟨ms, hv, hc, hf, fun Y => Edge_agree_invol (Edge_compose_aeBij_half ms
    fun μ hμ => (hv μ hμ).1) hae (Edge_exchange_invol (fun z hz => ?_) (fun z hz => ?_)
    (Set.disjoint_left.2 fun z h1 h2 => ?_)) Y⟩
  · obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨y, hy, Edge_tr_right hz⟩
  · obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨y, hy, Edge_tr_left hz⟩
  · obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 h1
    obtain ⟨y', hy', hz'⟩ := mem_iUnion₂.1 h2
    exact Edge_rect_sep hx (by linarith) (by linarith) hX (hys y hy).1 (hys y hy).2 (hys y' hy').1
      (hys y' hy').2 (Or.inl (by linarith)) hz hz'

end TwoThirds
