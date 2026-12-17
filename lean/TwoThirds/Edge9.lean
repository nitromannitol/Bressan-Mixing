import TwoThirds.Edge8

/-! # Lemma 3.1, Step 2: one halving (tex 288). -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-! ## Helpers -/

theorem Edge_agree_of_eq_on {A B E : Set TwoTorus} (h : ∀ w ∈ E, (w ∈ A ↔ w ∈ B)) :
    AgreeOn A B E :=
  measure_mono_null (fun w hw => by
    have h1 := hw.1
    have h2 := h w hw.2
    rw [mem_symmDiff] at h1
    exact absurd h1 (by tauto)) measure_empty

theorem Edge_agree_union {X Y A B : Set TwoTorus} (h1 : AgreeOn X Y A) (h2 : AgreeOn X Y B) :
    AgreeOn X Y (A ∪ B) :=
  measure_mono_null (fun z hz => by rw [inter_union_distrib_left] at hz; exact hz)
    (measure_union_null h1 h2)

theorem Edge_agree_pre {g : TwoTorus → TwoTorus}
    (hg : ∀ N : Set TwoTorus, volume N = 0 → volume (g ⁻¹' N) = 0) {A B : Set TwoTorus}
    (h : AgreeOn A B univ) : AgreeOn {w | g w ∈ A} {w | g w ∈ B} univ :=
  measure_mono_null (show ({w | g w ∈ A} ∆ {w | g w ∈ B}) ∩ univ ⊆ g ⁻¹' ((A ∆ B) ∩ univ) from
    fun w hw => ⟨hw.1, mem_univ _⟩) (hg _ h)

/-- An exchange pulls null sets back to null sets. -/
theorem Edge_exchange_null {R R' : Set TwoTorus} (d : TwoTorus) {N : Set TwoTorus}
    (hN : volume N = 0) : volume (exchange R R' d ⁻¹' N) = 0 := by
  have hm : ∀ c : TwoTorus, MeasurePreserving (fun w : TwoTorus => w + c) volume volume :=
    fun c => (measurePreserving_add_right volume c.1).prod (measurePreserving_add_right volume c.2)
  refine measure_mono_null (fun w hw => ?_) (measure_union_null (measure_union_null hN
    ((hm d).quasiMeasurePreserving.preimage_null hN))
    ((hm (-d)).quasiMeasurePreserving.preimage_null hN))
  simp only [mem_preimage] at hw
  by_cases h1 : w ∈ R
  · rw [Edge_ex_pos h1] at hw; exact Or.inl (Or.inr hw)
  · by_cases h2 : w ∈ R'
    · rw [Edge_ex_mid h1 h2, sub_eq_add_neg] at hw; exact Or.inr hw
    · rw [Edge_ex_out h1 h2] at hw; exact Or.inl (Or.inl hw)

theorem Edge_closedRect_sub_column {x y W h : ℝ} {z : TwoTorus} (hz : z ∈ closedRect x y W h) :
    z ∈ column x (x + W) := by
  obtain ⟨a, b, ha, -, rfl⟩ := exists_of_mem_closedRect hz
  exact ⟨a, ⟨by linarith [ha.1], by linarith [ha.2]⟩, rfl⟩

/-- A point left or right of the column `[x, x + s]` is in none of the squares of side `s` on it. -/
theorem Edge_out_sq {x s : ℝ} {ys : List ℝ} (hys : ∀ y ∈ ys, 0 ≤ y ∧ y + s ≤ 1) (hx : 0 ≤ x)
    (hx1 : x + s ≤ 1) {w : TwoTorus} (hw : rep w.1 ≤ x ∨ x + s ≤ rep w.1) :
    w ∉ ⋃ y ∈ ys, rect x y s s := fun h => by
  obtain ⟨y, hy, hw'⟩ := mem_iUnion₂.1 h
  have := ((Edge_mem_rect_box hx hx1 (hys y hy).1 (hys y hy).2 w).1 hw').1
  rcases hw with h | h <;> linarith [this.1, this.2]

theorem Edge_image3 (l1 l2 l3 : List Move) (Y : Set TwoTorus) :
    compose (l1 ++ l2 ++ l3) '' Y = compose l3 '' (compose l2 '' (compose l1 '' Y)) := by
  rw [← Set.image_comp, ← Set.image_comp]; congr 1; funext z
  simp only [Function.comp_apply, compose_append]

/-- The exchange of the squares `[x, x + s] × [y, y + s]`, `y ∈ ys`, with their translates by
`(X, 0)` (Lemma 2.1 in parallel, `Edge_exchange_image`). -/
def Edge_sqEx (x X s : ℝ) (ys : List ℝ) : TwoTorus → TwoTorus :=
  exchange (⋃ y ∈ ys, rect x y s s) (⋃ y ∈ ys, rect (x + X) y s s) (pt X 0)

/-! ## A finish as a map (tex 261) -/

/-- The set after the finish of the part `[x₀, x₀ + e n]` of a prepared column, applied to `Y`:
`Y` to the left, `F` on the part, and `Y` moved down by `V e n/2` to the right. -/
def Edge_finTarget (k J t n : ℕ) (x0 : ℝ) (Y : Set TwoTorus) : Set TwoTorus :=
  {v | (0 < rep v.1 ∧ rep v.1 < x0 ∧ v ∈ Y) ∨
    (x0 + Par.e k t * n < rep v.1 ∧ up (Par.V k * (Par.e k t * n) / 2) v ∈ Y) ∨
    (v ∈ column x0 (x0 + Par.e k t * n) ∧ v ∈ Par.F k J)}

theorem Edge_finTarget_congr {k J t n : ℕ} {x0 : ℝ} {Y Y' : Set TwoTorus}
    (h : AgreeOn Y Y' univ) :
    AgreeOn (Edge_finTarget k J t n x0 Y) (Edge_finTarget k J t n x0 Y') univ := by
  have hu := Edge_agree_up (Par.V k * (Par.e k t * n) / 2) (fun z => Iff.rfl) h
  refine measure_mono_null (fun w hw => ?_) (measure_union_null h hu)
  simp only [Edge_finTarget, mem_inter_iff, mem_univ, and_true, mem_symmDiff, mem_setOf_eq,
    mem_union] at hw ⊢
  tauto

/-- The three clauses of a finish give its image on the whole torus. -/
theorem Edge_fin_target {k J t n : ℕ} {x0 : ℝ} (hx0 : 0 ≤ x0) (hx1 : x0 + Par.e k t * n < 1)
    {Y Y2 : Set TwoTorus} (hF : AgreeOn Y2 (Par.F k J) (column x0 (x0 + Par.e k t * n)))
    (hL : AgreeOn Y2 Y {z | 0 < rep z.1 ∧ rep z.1 < x0})
    (hR : AgreeOn Y2 {z | up (Par.V k * (Par.e k t * n) / 2) z ∈ Y}
      {z | x0 + Par.e k t * n < rep z.1}) :
    AgreeOn Y2 (Edge_finTarget k J t n x0 Y) univ := by
  have he : 0 ≤ Par.e k t * n := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; positivity
  have mc := fun z => mem_column_iff hx0 hx1 z
  have aL : AgreeOn Y2 (Edge_finTarget k J t n x0 Y) {z | 0 < rep z.1 ∧ rep z.1 < x0} :=
    Edge_agree_trans hL (Edge_agree_of_eq_on fun w hw => by
      simp only [Edge_finTarget, mem_setOf_eq]
      constructor
      · intro h; exact Or.inl ⟨hw.1, hw.2, h⟩
      · rintro (h | h | h)
        · exact h.2.2
        · exfalso; linarith [h.1, hw.2]
        · exfalso; linarith [((mc w).1 h.1).1, hw.2])
  have aR : AgreeOn Y2 (Edge_finTarget k J t n x0 Y) {z | x0 + Par.e k t * n < rep z.1} :=
    Edge_agree_trans hR (Edge_agree_of_eq_on fun w hw => by
      have hw' : x0 + Par.e k t * n < rep w.1 := hw
      simp only [Edge_finTarget, mem_setOf_eq]
      constructor
      · intro h; exact Or.inr (Or.inl ⟨hw', h⟩)
      · rintro (h | h | h)
        · exfalso; linarith [h.2.1]
        · exact h.2
        · exfalso; linarith [((mc w).1 h.1).2])
  have aC : AgreeOn Y2 (Edge_finTarget k J t n x0 Y) (column x0 (x0 + Par.e k t * n)) :=
    Edge_agree_trans hF (Edge_agree_of_eq_on fun w hw => by
      have hr := (mc w).1 hw
      simp only [Edge_finTarget, mem_setOf_eq]
      constructor
      · intro h; exact Or.inr (Or.inr ⟨hw, h⟩)
      · rintro (h | h | h)
        · exfalso; linarith [h.2.1, hr.1]
        · exfalso; linarith [h.1, hr.2]
        · exact h.2)
  refine Edge_agree_lines (F := {((0 : ℝ) : UnitAddCircle)}) (finite_singleton _)
    (Edge_agree_union (Edge_agree_union aL aR) aC) fun z _ => ?_
  rcases (rep_mem z.1).1.eq_or_lt with h0 | h0
  · exact Or.inr (mem_singleton_iff.2 (by rw [← coe_rep z.1, ← h0]))
  · left
    by_cases h1 : rep z.1 < x0
    · exact Or.inl (Or.inl ⟨h0, h1⟩)
    · by_cases h2 : x0 + Par.e k t * n < rep z.1
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ((mc z).2 ⟨not_lt.1 h1, not_lt.1 h2⟩)

/-- `finish_parts` with the image on both sides for every set, as in `Edge_finish_spec`. -/
theorem Edge_parts_half (hS : SlideAeBij) (h23 : lemma_2_3_statement)
    (h22a : lemma_2_2_a_statement) : ∃ C > (0 : ℝ), ∀ (k J t : ℕ) (x : ℝ) (n : ℕ), 2 ≤ k →
    1 ≤ n → 0 ≤ x → x + Par.e k t * n ≤ 1 →
    ∃ (ms : List Move) (nc : ℕ), (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ C * (k + 1) * (Par.e k t * n) ∧
      (∀ z, z ∉ column x (x + Par.e k t * n) → compose ms z = z) ∧
      IsInput k (t + Par.Q k) [bareSegment x nc] ∧
      activeWidth k (t + Par.Q k) [bareSegment x nc] = Par.e k t * n ∧
      ∀ R : Input → Set TwoTorus → List Move, IsRefine k J (t + Par.Q k) R → ∀ Y : Set TwoTorus,
      AgreeOn Y (stripes (Par.e k t)) (column x (x + Par.e k t * n)) →
      (∀ μ ∈ Edge_fin R ms x nc Y, μ.Valid) ∧
      AgreeOn (compose (Edge_fin R ms x nc Y) '' Y) (Par.F k J) (column x (x + Par.e k t * n)) ∧
      (∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < x → compose (Edge_fin R ms x nc Y) z = z) ∧
      (∀ z : TwoTorus, x + Par.e k t * n < rep z.1 →
        compose (Edge_fin R ms x nc Y) z = down (Par.V k * (Par.e k t * n) / 2) z) ∧
      AgreeOn (compose (Edge_fin R ms x nc Y) '' Y) Y {z | 0 < rep z.1 ∧ rep z.1 < x} ∧
      AgreeOn (compose (Edge_fin R ms x nc Y) '' Y)
        {z | up (Par.V k * (Par.e k t * n) / 2) z ∈ Y} {z | x + Par.e k t * n < rep z.1} := by
  obtain ⟨C, hC, hfin⟩ := Edge_finish_spec hS h23 h22a
  refine ⟨3900 + C, by linarith, fun k J t x n hk hn hx hxn => ?_⟩
  have hNe : (((2 ^ (t + 2 * k + 7 * (24 + k)) : ℕ)) : ℝ) ≠ 0 := by positivity
  have hBe : 2 * Par.rho k (t + Par.Q k) * ((n * 2 ^ (311 + 13 * k) : ℕ) : ℝ) = Par.e k t * n := by
    have h := Edge_rho'_e k t
    rw [← Edge_inv_e k t, div_mul_eq_mul_div, one_mul, eq_div_iff hNe]
    push_cast at h ⊢
    linear_combination (n : ℝ) * h
  have hB2 : ((2 * (n * 2 ^ (311 + 13 * k)) : ℕ) : ℝ) * Par.rho k (t + Par.Q k) =
      Par.e k t * n := by rw [← hBe]; push_cast; ring
  have he0 : 0 < Par.e k t := by simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; positivity
  have hBn : Par.e k t ≤ Par.e k t * n := le_mul_of_one_le_right he0.le (by exact_mod_cast hn)
  have hnc : 1 ≤ n * 2 ^ (311 + 13 * k) := Nat.mul_le_mul hn Nat.one_le_two_pow
  obtain ⟨ms, hv, hc, hf, hall⟩ := hfin k J t x (n * 2 ^ (311 + 13 * k)) hk hnc hx
    (by rw [hBe]; exact hxn)
  rw [hBe] at hc hf hall
  refine ⟨ms, 2 * (n * 2 ^ (311 + 13 * k)), hv, ?_, hf,
    bare_isInput _ _ x _ (by omega) hx (by rw [hB2]; exact hxn), by rw [bare_activeWidth, hB2],
    hall⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB0 : 0 ≤ Par.e k t * n := by linarith
  have h1 : (311 + 13 * (k : ℝ)) * (Par.e k t * n) ≤ 324 * ((k + 1) * (Par.e k t * n)) := by
    nlinarith
  have h2 : Par.e k t * n ≤ (k + 1) * (Par.e k t * n) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hC.le
  have e4 : (3900 + C) * (k + 1) * (Par.e k t * n) =
      3900 * ((k + 1) * (Par.e k t * n)) + C * ((k + 1) * (Par.e k t * n)) := by ring
  rw [e4]
  linarith

/-! ## One halving (tex 288) -/

/-- The program of one halving: the exchange `ms1` of the left halves with the squares at `b`,
`finish_t` of the part `[x₀, x₀ + e n]` of the supply, and the exchange `ms2` back. -/
def Edge_halvProg (ms1 msf ms2 : List Move) (x0 : ℝ) (nc : ℕ) : List Step :=
  ms1.map Step.move ++ (msf.map Step.move ++ [Step.call [bareSegment x0 nc]]) ++ ms2.map Step.move

/-- `halving_step` (tex 288): the left halves `[a - u, a - u/2] × (y + [0, u/2])`, `y ∈ g₁`, are
exchanged with the squares at `b`, right of the part `[x₀, x₀ + e n]` of the supply; the part is
finished, which moves them down by `V e n/2`; the squares at `b` at the heights `g₃` are exchanged
back into `[a - u/2, a]`. The image of every set `Y` is the explicit set of the statement: `Y` pulled
back by the two exchanges and the finish (`Edge_finTarget`). -/
theorem halving_step (hS : SlideAeBij) (h21 : lemma_2_1_statement) (h23 : lemma_2_3_statement)
    (h22a : lemma_2_2_a_statement) : ∃ C > (0 : ℝ), ∀ (k J t n : ℕ) (a b x0 u : ℝ)
    (g1 g3 : List ℝ), 2 ≤ k → 1 ≤ n → 0 < u → u ≤ a → a ≤ x0 → x0 + Par.e k t * n ≤ b →
    b + u / 2 ≤ 1 → (∀ y ∈ g1, 0 ≤ y ∧ y + u / 2 ≤ 1) →
    g1.Pairwise (fun y y' => y + u / 2 ≤ y' ∨ y' + u / 2 ≤ y) →
    (∀ y ∈ g3, 0 ≤ y ∧ y + u / 2 ≤ 1) →
    g3.Pairwise (fun y y' => y + u / 2 ≤ y' ∨ y' + u / 2 ≤ y) →
    ∃ (ms1 msf ms2 : List Move) (nc : ℕ), (∀ μ ∈ ms1 ++ msf ++ ms2, μ.IsHalf ∧ μ.Valid) ∧
      totalCost (ms1 ++ msf ++ ms2) ≤
        (g1.length + g3.length) * (10 * u * (b - a + u)) + C * (k + 1) * (Par.e k t * n) ∧
      IsInput k (t + Par.Q k) [bareSegment x0 nc] ∧
      activeWidth k (t + Par.Q k) [bareSegment x0 nc] = Par.e k t * n ∧
      ∀ R : Input → Set TwoTorus → List Move, IsRefine k J (t + Par.Q k) R → ∀ Y : Set TwoTorus,
      AgreeOn Y (stripes (Par.e k t)) (column x0 (x0 + Par.e k t * n)) →
      (∀ μ ∈ run R (Edge_halvProg ms1 msf ms2 x0 nc) Y, μ.Valid) ∧
      AgreeOn (compose (run R (Edge_halvProg ms1 msf ms2 x0 nc) Y) '' Y)
        {w | Edge_sqEx (a - u / 2) (b - (a - u / 2)) (u / 2) g3 w ∈ Edge_finTarget k J t n x0
          {v | Edge_sqEx (a - u) (b - (a - u)) (u / 2) g1 v ∈ Y}} univ ∧
      (∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < a - u →
        compose (run R (Edge_halvProg ms1 msf ms2 x0 nc) Y) z = z) ∧
      (∀ z : TwoTorus, b + u / 2 < rep z.1 →
        compose (run R (Edge_halvProg ms1 msf ms2 x0 nc) Y) z =
          down (Par.V k * (Par.e k t * n) / 2) z) := by
  obtain ⟨C, hC, hpart⟩ := Edge_parts_half hS h23 h22a
  refine ⟨C, hC, fun k J t n a b x0 u g1 g3 hk hn hu hua hax hxb hb hg1 hp1 hg3 hp3 => ?_⟩
  have he : 0 ≤ Par.e k t * n := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; positivity
  obtain ⟨ms1, hv1, hc1, hf1, hI1⟩ := Edge_exchange_image h21 (x := a - u) (s := u / 2)
    (X := b - (a - u)) (by linarith) (by linarith) (by linarith) (by linarith) g1 hg1 hp1
  obtain ⟨ms2, hv2, hc2, hf2, hI3⟩ := Edge_exchange_image h21 (x := a - u / 2) (s := u / 2)
    (X := b - (a - u / 2)) (by linarith) (by linarith) (by linarith) (by linarith) g3 hg3 hp3
  have hI1' : ∀ Y : Set TwoTorus, AgreeOn (compose ms1 '' Y)
      {w | Edge_sqEx (a - u) (b - (a - u)) (u / 2) g1 w ∈ Y} univ := hI1
  have hI3' : ∀ Y : Set TwoTorus, AgreeOn (compose ms2 '' Y)
      {w | Edge_sqEx (a - u / 2) (b - (a - u / 2)) (u / 2) g3 w ∈ Y} univ := hI3
  obtain ⟨msf, nc, hvf, hcf, -, hIn, hAW, hR⟩ := hpart k J t x0 n hk hn (by linarith)
    (by linarith)
  refine ⟨ms1, msf, ms2, nc, fun μ hμ => ?_, ?_, hIn, hAW, fun R hRf Y hY => ?_⟩
  · simp only [List.mem_append] at hμ
    rcases hμ with (h | h) | h
    exacts [hv1 μ h, hvf μ h, hv2 μ h]
  · rw [totalCost_append, totalCost_append]
    have k1 : (g1.length : ℝ) * (20 * (u / 2) * (b - (a - u))) ≤
        g1.length * (10 * u * (b - a + u)) :=
      mul_le_mul_of_nonneg_left (le_of_eq (by ring)) (Nat.cast_nonneg _)
    have k3 : (g3.length : ℝ) * (20 * (u / 2) * (b - (a - u / 2))) ≤
        g3.length * (10 * u * (b - a + u)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
    nlinarith
  have hB : ∀ W, run R (ms2.map Step.move) W = ms2 := fun W => by
    simpa [run] using Edge_run_moves R [] ms2 W
  have hrun : run R (Edge_halvProg ms1 msf ms2 x0 nc) Y =
      ms1 ++ Edge_fin R msf x0 nc (compose ms1 '' Y) ++ ms2 := by
    rw [Edge_halvProg, Edge_run_append, Edge_run_moves, hB]; rfl
  have hcolE : ∀ w ∈ column x0 (x0 + Par.e k t * n),
      Edge_sqEx (a - u) (b - (a - u)) (u / 2) g1 w = w := by
    intro w hw
    have hr := (mem_column_iff (by linarith) (by linarith) w).1 hw
    unfold Edge_sqEx
    exact Edge_ex_out (Edge_out_sq hg1 (by linarith) (by linarith) (Or.inr (by linarith [hr.1])))
      (Edge_out_sq hg1 (by linarith) (by linarith) (Or.inl (by linarith [hr.2])))
  have hY1 : AgreeOn (compose ms1 '' Y) (stripes (Par.e k t)) (column x0 (x0 + Par.e k t * n)) :=
    Edge_agree_trans (Edge_agree_mono (hI1' Y) (subset_univ _)) (Edge_agree_trans
      (Edge_agree_of_eq_on fun w hw => by
        show Edge_sqEx (a - u) (b - (a - u)) (u / 2) g1 w ∈ Y ↔ w ∈ Y
        rw [hcolE w hw]) hY)
  obtain ⟨hVf, hFf, hLf, hRtf, hALf, hARf⟩ := hR R hRf _ hY1
  have hT2 := Edge_agree_trans (Edge_fin_target (by linarith) (by linarith) hFf hALf hARf)
    (Edge_finTarget_congr (hI1' Y))
  have hfinal := Edge_agree_trans (hI3' _)
    (Edge_agree_pre (fun N hN => by unfold Edge_sqEx; exact Edge_exchange_null _ hN) hT2)
  refine ⟨?_, by rw [hrun, Edge_image3]; exact hfinal, fun z h1 h2 => ?_, fun z h => ?_⟩
  · rw [hrun]
    intro μ hμ
    simp only [List.mem_append] at hμ
    rcases hμ with (h | h) | h
    exacts [(hv1 μ h).2, hVf μ h, (hv2 μ h).2]
  · have k1 : compose ms1 z = z := hf1 z fun y _ hz => Edge_not_mem_column
      (α := a - u) (β := a - u + (b - (a - u) + u / 2)) (by linarith) (by linarith)
      (Or.inl ⟨h1, by linarith⟩) (Edge_closedRect_sub_column hz)
    have k2 : compose ms2 z = z := hf2 z fun y _ hz => Edge_not_mem_column
      (α := a - u / 2) (β := a - u / 2 + (b - (a - u / 2) + u / 2)) (by linarith) (by linarith)
      (Or.inl ⟨h1, by linarith⟩) (Edge_closedRect_sub_column hz)
    rw [hrun, compose_append, compose_append, k1, hLf z h1 (by linarith), k2]
  · have k1 : compose ms1 z = z := hf1 z fun y _ hz => Edge_not_mem_column
      (α := a - u) (β := a - u + (b - (a - u) + u / 2)) (by linarith) (by linarith)
      (Or.inr (by linarith)) (Edge_closedRect_sub_column hz)
    have k2 : compose ms2 (down (Par.V k * (Par.e k t * n) / 2) z) =
        down (Par.V k * (Par.e k t * n) / 2) z := hf2 _ fun y _ hz => Edge_not_mem_column
      (α := a - u / 2) (β := a - u / 2 + (b - (a - u / 2) + u / 2)) (by linarith) (by linarith)
      (z := down (Par.V k * (Par.e k t * n) / 2) z)
      (Or.inr (show a - u / 2 + (b - (a - u / 2) + u / 2) <
        rep (down (Par.V k * (Par.e k t * n) / 2) z).1 from
        (by linarith : a - u / 2 + (b - (a - u / 2) + u / 2) < rep z.1)))
      (Edge_closedRect_sub_column hz)
    rw [hrun, compose_append, compose_append, k1, hRtf z (by linarith), k2]

end TwoThirds
