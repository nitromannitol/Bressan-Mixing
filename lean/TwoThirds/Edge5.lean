import TwoThirds.Edge4

/-! # Lemma 3.1: `finish_t` (tex 259) and finishing in parts (tex 261). -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-! ## Helpers -/

/-- The moves of a program that starts with plain moves. -/
theorem Edge_run_moves (R : Input → Set TwoTorus → List Move) (ss : List Step) :
    ∀ (ms : List Move) (X : Set TwoTorus),
      run R (ms.map Step.move ++ ss) X = ms ++ run R ss (compose ms '' X)
  | [], X => by simp [run, compose]
  | μ :: ms, X => by
    rw [List.map_cons, List.cons_append, run, Edge_run_moves R ss ms, List.cons_append]
    congr 2
    rw [← Set.image_comp]; rfl

/-- The moves of two programs, one after the other. -/
theorem Edge_run_append (R : Input → Set TwoTorus → List Move) :
    ∀ (ss ss' : List Step) (X : Set TwoTorus),
      run R (ss ++ ss') X = run R ss X ++ run R ss' (compose (run R ss X) '' X)
  | [], ss', X => by
    rw [List.nil_append, show compose (run R [] X) = id from rfl, Set.image_id]; rfl
  | Step.move μ :: ss, ss', X => by
    simp only [List.cons_append, run]
    rw [Edge_run_append R ss ss', show compose (run R ss (μ.map '' X)) '' (μ.map '' X) =
      compose (μ :: run R ss (μ.map '' X)) '' X by rw [← Set.image_comp]; rfl]
  | Step.call S :: ss, ss', X => by
    simp only [List.cons_append, run, List.append_assoc]
    rw [Edge_run_append R ss ss', show compose (run R ss (compose (R S X) '' X)) ''
        (compose (R S X) '' X) = compose (R S X ++ run R ss (compose (R S X) '' X)) '' X by
      rw [← Set.image_comp]; congr 1; funext z; exact (compose_append _ _ z).symm]

/-- The moves of the program `ms, call [bareSegment x n]` of `finish_t` on the set `Y`. -/
def Edge_fin (R : Input → Set TwoTorus → List Move) (ms : List Move) (x : ℝ) (n : ℕ)
    (Y : Set TwoTorus) : List Move :=
  run R (ms.map Step.move ++ [Step.call [bareSegment x n]]) Y

theorem Edge_fin_eq (R : Input → Set TwoTorus → List Move) (ms : List Move) (x : ℝ) (n : ℕ)
    (Y : Set TwoTorus) : Edge_fin R ms x n Y = ms ++ R [bareSegment x n] (compose ms '' Y) := by
  rw [Edge_fin, Edge_run_moves]; simp [run]

/-- A point strictly to the left or to the right of `[α, β] ⊆ [0, 1]` is not in the column. -/
theorem Edge_not_mem_column {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1) {z : TwoTorus}
    (h : (0 < rep z.1 ∧ rep z.1 < α) ∨ β < rep z.1) : z ∉ column α β := by
  rintro ⟨t, ⟨h1, h2⟩, e⟩
  rw [← e] at h
  rcases lt_or_ge t 1 with ht | ht
  · rw [rep_coe_of_mem ⟨by linarith, ht⟩] at h
    rcases h with ⟨-, h⟩ | h <;> linarith
  · rw [rep_coe, show t = 1 by linarith, Int.fract_one] at h
    rcases h with ⟨h, -⟩ | h <;> linarith

/-- A column `[α, β]` with `0 ≤ α`, `β ≤ x ≤ 1` lies left of `x`, up to the lines `x₁ ∈ {0, x}`. -/
theorem Edge_column_left {α β x : ℝ} (hα : 0 ≤ α) (hβ : β ≤ x) (hx : x ≤ 1) {z : TwoTorus}
    (hz : z ∈ column α β) : (0 < rep z.1 ∧ rep z.1 < x) ∨
      z.1 ∈ ({((0 : ℝ) : UnitAddCircle), ((x : ℝ) : UnitAddCircle)} : Set UnitAddCircle) := by
  obtain ⟨t, ⟨h1, h2⟩, e⟩ := hz
  rw [← e]
  rcases (le_trans hα h1).eq_or_lt with h0 | h0
  · exact Or.inr (by rw [← h0]; exact mem_insert _ _)
  rcases (le_trans h2 hβ).eq_or_lt with h3 | h3
  · exact Or.inr (by rw [h3]; exact mem_insert_of_mem _ (mem_singleton _))
  rw [rep_coe_of_mem ⟨h0.le, by linarith⟩]
  exact Or.inl ⟨h0, h3⟩

/-- A column `[α, β]` with `0 ≤ x ≤ α`, `β ≤ 1` lies right of `x`, up to the lines `x₁ ∈ {x, 1}`. -/
theorem Edge_column_right {α β x : ℝ} (hx : 0 ≤ x) (hα : x ≤ α) (hβ : β ≤ 1) {z : TwoTorus}
    (hz : z ∈ column α β) : x < rep z.1 ∨
      z.1 ∈ ({((x : ℝ) : UnitAddCircle), ((1 : ℝ) : UnitAddCircle)} : Set UnitAddCircle) := by
  obtain ⟨t, ⟨h1, h2⟩, e⟩ := hz
  rw [← e]
  rcases (le_trans hα h1).eq_or_lt with h0 | h0
  · exact Or.inr (by rw [← h0]; exact mem_insert _ _)
  rcases (le_trans h2 hβ).eq_or_lt with h3 | h3
  · exact Or.inr (by rw [h3]; exact mem_insert_of_mem _ (mem_singleton _))
  rw [rep_coe_of_mem ⟨by linarith, h3⟩]
  exact Or.inl h0

/-- Agreement passes to a region contained in `E` up to finitely many vertical lines. -/
theorem Edge_agree_lines {X Y E E' : Set TwoTorus} {F : Set UnitAddCircle} (hF : F.Finite)
    (h : AgreeOn X Y E) (hE : ∀ z ∈ E', z ∈ E ∨ z.1 ∈ F) : AgreeOn X Y E' := by
  refine measure_mono_null (fun z hz => ?_)
    (measure_union_null h (volume_lines (F := F) (G := ∅) hF finite_empty))
  rcases hE z hz.2 with h' | h'
  · exact Or.inl ⟨hz.1, h'⟩
  · exact Or.inr (Or.inl h')

/-- Agreement on a region invariant under `up d` passes to the preimages under `up d`. -/
theorem Edge_agree_up (d : ℝ) {Y' Y E : Set TwoTorus} (hE : ∀ z, up d z ∈ E ↔ z ∈ E)
    (h : AgreeOn Y' Y E) : AgreeOn {z | up d z ∈ Y'} {z | up d z ∈ Y} E := by
  have hm : MeasurePreserving (up d) volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_add_right volume (d : UnitAddCircle))
  refine measure_mono_null (fun z hz => ?_) (hm.quasiMeasurePreserving.preimage_null h)
  obtain ⟨hz, hzE⟩ := hz
  exact ⟨hz, (hE z).2 hzE⟩

theorem Edge_up_zero (Y : Set TwoTorus) : {z | up 0 z ∈ Y} = Y := by
  ext z; simp [up]

theorem Edge_down_zero (z : TwoTorus) : down 0 z = z := by
  simp [down]

/-- A move up by a multiple of `H` maps `A_H` to itself, for `1/H` an integer. -/
theorem Edge_up_stripes {H : ℝ} {M : ℕ} (hH : H * M = 1) (j : ℤ) (w : TwoTorus) :
    up (j * H) w ∈ stripes H ↔ w ∈ stripes H := by
  have hH0 : H ≠ 0 := by rintro rfl; simp at hH
  have hM : (M : ℝ) = 1 / H := by rw [eq_div_iff hH0, mul_comm]; exact hH
  rw [mem_stripes_iff, mem_stripes_iff]
  have e1 : (up (j * H) w).2 = ((rep w.2 + j * H : ℝ) : UnitAddCircle) := by
    simp only [up, AddCircle.coe_add, coe_rep]
  have e2 : 2 * rep (up (j * H) w).2 / H =
      2 * rep w.2 / H + ((2 * j - 2 * (⌊rep w.2 + j * H⌋ * (M : ℤ)) : ℤ) : ℝ) := by
    rw [e1, rep_coe, Int.fract]
    push_cast
    rw [hM]
    field_simp
    ring
  rw [e2, Int.floor_add_intCast]
  simp only [Int.even_iff]
  omega

/-! ## `finish_t(P)` (tex 259) -/

/-- `1/e = 2^(t + 2k + 7Λ)`. -/
theorem Edge_inv_e (k t : ℕ) :
    1 / ((2 ^ (t + 2 * k + 7 * (24 + k)) : ℕ) : ℝ) = Par.e k t := by
  simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; push_cast
  simp only [one_div, inv_pow, pow_add]; field_simp; ring

set_option exponentiation.threshold 1000 in
/-- `2ρ' · (1/e) · 2^(13Λ - 1) = 1`, with `13Λ - 1 = 311 + 13k`. -/
theorem Edge_rho'_e (k t : ℕ) :
    2 * Par.rho k (t + Par.Q k) * (((2 ^ (t + 2 * k + 7 * (24 + k)) : ℕ) : ℝ) *
      2 ^ (311 + 13 * k)) = 1 := by
  simp only [Par.rho, Par.H, Par.Q, Par.Lambda, Par.m]; push_cast
  simp only [one_div, inv_pow, pow_add, mul_add]; field_simp; ring

/-- The move down by `V e n / 2` (`V/2 ∈ 2ℕ`) maps `A_e` to itself (tex 261). -/
theorem Edge_shift_stripes_e (k t n : ℕ) (z : TwoTorus) :
    up (Par.V k * (Par.e k t * n) / 2) z ∈ stripes (Par.e k t) ↔ z ∈ stripes (Par.e k t) := by
  have hj : Par.V k * (Par.e k t * n) / 2 =
      (((2 ^ 23 * 2 ^ k * 2 ^ k * n : ℕ) : ℤ) : ℝ) * Par.e k t := by
    simp only [Par.V, Par.K, Par.m]; push_cast; ring
  rw [hj]
  exact Edge_up_stripes (M := 2 ^ (t + 2 * k + 7 * (24 + k)))
    (by rw [← Edge_inv_e k t]; exact one_div_mul_cancel (by positivity)) _ z

/-- `finish_t(P) = rows(P) cells(P) refine_{t+Q}(P)` (tex 259) on a prepared column
`P = [x, x + B]`, `B = 2ρ' n_c`. The moves `ms` of `rows(P) cells(P)` are chosen before the set:
half turns that fix every point outside `P`, of cost `O(ΛB)`. For every family `R` with (a), (b)
and every set prepared on `P`, the program `ms, call` finishes `P`, fixes every point to the left
of `P`, moves every point to its right down by `VB/2`, and the image is known on both sides. -/
theorem Edge_finish_spec (hS : SlideAeBij) (h23 : lemma_2_3_statement)
    (h22a : lemma_2_2_a_statement) : ∃ C > (0 : ℝ), ∀ (k J t : ℕ) (x : ℝ) (nc : ℕ), 2 ≤ k →
    1 ≤ nc → 0 ≤ x → x + 2 * Par.rho k (t + Par.Q k) * nc ≤ 1 →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ 12 * ((311 + 13 * (k : ℝ)) * (2 * Par.rho k (t + Par.Q k) * nc) +
        Par.e k t) + C * (2 * Par.rho k (t + Par.Q k) * nc) ∧
      (∀ z, z ∉ column x (x + 2 * Par.rho k (t + Par.Q k) * nc) → compose ms z = z) ∧
      ∀ R : Input → Set TwoTorus → List Move, IsRefine k J (t + Par.Q k) R → ∀ Y : Set TwoTorus,
      AgreeOn Y (stripes (Par.e k t)) (column x (x + 2 * Par.rho k (t + Par.Q k) * nc)) →
      (∀ μ ∈ Edge_fin R ms x (2 * nc) Y, μ.Valid) ∧
      AgreeOn (compose (Edge_fin R ms x (2 * nc) Y) '' Y) (Par.F k J)
        (column x (x + 2 * Par.rho k (t + Par.Q k) * nc)) ∧
      (∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < x → compose (Edge_fin R ms x (2 * nc) Y) z = z) ∧
      (∀ z : TwoTorus, x + 2 * Par.rho k (t + Par.Q k) * nc < rep z.1 →
        compose (Edge_fin R ms x (2 * nc) Y) z =
          down (Par.V k * (2 * Par.rho k (t + Par.Q k) * nc) / 2) z) ∧
      AgreeOn (compose (Edge_fin R ms x (2 * nc) Y) '' Y) Y {z | 0 < rep z.1 ∧ rep z.1 < x} ∧
      AgreeOn (compose (Edge_fin R ms x (2 * nc) Y) '' Y)
        {z | up (Par.V k * (2 * Par.rho k (t + Par.Q k) * nc) / 2) z ∈ Y}
        {z | x + 2 * Par.rho k (t + Par.Q k) * nc < rep z.1} := by
  obtain ⟨C, hC, hprep⟩ := prep_spec h23 h22a
  refine ⟨C, hC, fun k J t x nc hk hnc hx hxB => ?_⟩
  have hρ : 0 < Par.rho k (t + Par.Q k) := by simp only [Par.rho, Par.H, Par.m]; positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 ^ (t + 2 * k + 7 * (24 + k)) := ⟨_, rfl⟩
  obtain ⟨kk, hkk⟩ : ∃ kk : ℕ, kk = 311 + 13 * k := ⟨_, rfl⟩
  have he : 1 / (N : ℝ) = Par.e k t := by rw [hN]; exact Edge_inv_e k t
  have hrN : 2 * Par.rho k (t + Par.Q k) * (N * 2 ^ kk) = 1 := by
    rw [hN, hkk]; exact Edge_rho'_e k t
  have hY0 : AgreeOn (stripes (1 / (N : ℝ))) (stripes (1 / (N : ℝ)))
      (column x (x + 2 * Par.rho k (t + Par.Q k) * nc)) := by simp [AgreeOn]
  obtain ⟨m1, hv1, hc1, hf1, ha1⟩ := hprep x (Par.rho k (t + Par.Q k)) (2 ^ (k - 2)) nc N kk hρ
    (by positivity) hx hxB (by rw [hN]; exact Nat.one_le_two_pow) (by omega) (by omega) hrN _ hY0
  have h4 : (4 : ℝ) * 2 ^ (k - 2) = 2 ^ k := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_cancel' hk]
  have hq : 4 * Par.rho k (t + Par.Q k) * (((2 ^ (k - 2) : ℕ)) : ℝ) = Par.H k (t + Par.Q k) := by
    rw [Edge_H_eq, Edge_m_eq]; push_cast; rw [← h4]; ring
  have hB' : ((2 * nc : ℕ) : ℝ) * Par.rho k (t + Par.Q k) = 2 * Par.rho k (t + Par.Q k) * nc := by
    push_cast; ring
  have hf := Edge_compose_aeBij_half m1 fun μ hμ => (hv1 μ hμ).1
  have hcost : totalCost m1 ≤ 12 * ((311 + 13 * (k : ℝ)) * (2 * Par.rho k (t + Par.Q k) * nc) +
      Par.e k t) + C * (2 * Par.rho k (t + Par.Q k) * nc) := by
    have e3 : (nc : ℝ) * (N * 2 ^ kk) * Par.rho k (t + Par.Q k) ^ 2 =
        2 * Par.rho k (t + Par.Q k) * nc / 4 := by
      linear_combination ((nc : ℝ) * Par.rho k (t + Par.Q k) / 2) * hrN
    have hB0 : 0 ≤ 2 * Par.rho k (t + Par.Q k) * nc := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    push_cast at hc1
    rw [e3, he, hkk] at hc1
    push_cast at hc1
    have : C * (2 * Par.rho k (t + Par.Q k) * nc / 4) ≤ C * (2 * Par.rho k (t + Par.Q k) * nc) :=
      mul_le_mul_of_nonneg_left (by linarith) hC.le
    linarith
  refine ⟨m1, hv1, hcost, hf1, fun R hR Y hY => ?_⟩
  rw [← he] at hY
  have hY1 := Edge_agree_trans (Edge_agree_image hf hf1 hY) ha1
  rw [hq, ← hB'] at hY1
  obtain ⟨hv2, hF, hL, hRt, hAL, hAR⟩ := call_spec hS k J (t + Par.Q k) R hR x (2 * nc) (by omega)
    hx (by rw [hB']; exact hxB) (compose m1 '' Y) hY1
  rw [hB'] at hF hRt hAR
  have hfL : ∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < x → compose m1 z = z := fun z h1 h2 =>
    hf1 z (Edge_not_mem_column hx hxB (Or.inl ⟨h1, h2⟩))
  have hfR : ∀ z : TwoTorus, x + 2 * Par.rho k (t + Par.Q k) * nc < rep z.1 →
      compose m1 z = down 0 z := fun z h => by
    rw [Edge_down_zero]; exact hf1 z (Edge_not_mem_column hx hxB (Or.inr h))
  have hO := image_outside hf hfL hfR Y
  rw [Edge_up_zero] at hO
  have himg : compose (m1 ++ R [bareSegment x (2 * nc)] (compose m1 '' Y)) '' Y =
      compose (R [bareSegment x (2 * nc)] (compose m1 '' Y)) '' (compose m1 '' Y) := by
    rw [← Set.image_comp]; congr 1; funext z; exact compose_append _ _ z
  rw [Edge_fin_eq]
  exact ⟨fun μ hμ => (List.mem_append.1 hμ).elim (fun h => (hv1 μ h).2) (hv2 μ),
    by rw [himg]; exact hF, fun z h1 h2 => by rw [compose_append, hfL z h1 h2, hL z h1 h2],
    fun z h => by rw [compose_append, hf1 z (Edge_not_mem_column hx hxB (Or.inr h)), hRt z h],
    by rw [himg]; exact Edge_agree_trans hAL hO.1, by
      rw [himg]; exact Edge_agree_trans hAR (Edge_agree_up _ (fun z => Iff.rfl) hO.2)⟩

/-! ## Finishing in parts (tex 261) -/

/-- Finishing in parts (tex 261): a part `[x, x + en]` of a prepared column is finished by
`finish_t` at cost `O(Λ e n)`, with one call of active width `en`. Every point to its left is
fixed, and every point to its right moves down by `V e n/2`, a multiple of `e`. So a column to the
left keeps its agreement with any set, and a column to the right keeps its agreement with any set
invariant under that shift, such as `A_e` (`Edge_shift_stripes_e`): the parts not yet finished
stay prepared. -/
theorem finish_parts (hS : SlideAeBij) (h23 : lemma_2_3_statement)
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
      (∀ (α β : ℝ) (Z : Set TwoTorus), 0 ≤ α → β ≤ x → AgreeOn Y Z (column α β) →
        AgreeOn (compose (Edge_fin R ms x nc Y) '' Y) Z (column α β)) ∧
      (∀ (α β : ℝ) (Z : Set TwoTorus), x + Par.e k t * n ≤ α → β ≤ 1 →
        (∀ z, up (Par.V k * (Par.e k t * n) / 2) z ∈ Z ↔ z ∈ Z) → AgreeOn Y Z (column α β) →
        AgreeOn (compose (Edge_fin R ms x nc Y) '' Y) Z (column α β)) := by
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
  have hx1 : x ≤ 1 := by linarith
  have hnc : 1 ≤ n * 2 ^ (311 + 13 * k) := Nat.mul_le_mul hn Nat.one_le_two_pow
  obtain ⟨ms, hv, hc, hf, hall⟩ := hfin k J t x (n * 2 ^ (311 + 13 * k)) hk hnc hx
    (by rw [hBe]; exact hxn)
  rw [hBe] at hc hf hall
  refine ⟨ms, 2 * (n * 2 ^ (311 + 13 * k)), hv, ?_, hf,
    bare_isInput _ _ x _ (by omega) hx (by rw [hB2]; exact hxn), by rw [bare_activeWidth, hB2],
    fun R hR Y hY => ?_⟩
  · have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hB0 : 0 ≤ Par.e k t * n := by linarith
    have h1 : (311 + 13 * (k : ℝ)) * (Par.e k t * n) ≤ 324 * ((k + 1) * (Par.e k t * n)) := by
      nlinarith
    have h2 : Par.e k t * n ≤ (k + 1) * (Par.e k t * n) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hC.le
    have e4 : (3900 + C) * (k + 1) * (Par.e k t * n) =
        3900 * ((k + 1) * (Par.e k t * n)) + C * ((k + 1) * (Par.e k t * n)) := by ring
    rw [e4]
    linarith
  obtain ⟨hV, hF, hL, hRt, hAL, hAR⟩ := hall R hR Y hY
  refine ⟨hV, hF, hL, hRt, fun α β Z hα hβ hYZ => ?_, fun α β Z hα hβ hZ hYZ => ?_⟩
  · exact Edge_agree_trans (Edge_agree_lines ((finite_singleton _).insert _) hAL
      fun z hz => Edge_column_left hα hβ hx1 hz) hYZ
  · have e1 : {z | up (Par.V k * (Par.e k t * n) / 2) z ∈ Z} = Z := Set.ext hZ
    have h2 := Edge_agree_up (E := column α β) (Par.V k * (Par.e k t * n) / 2)
      (fun z => Iff.rfl) hYZ
    rw [e1] at h2
    exact Edge_agree_trans (Edge_agree_lines ((finite_singleton _).insert _) hAR
      fun z hz => Edge_column_right (by linarith) hα hβ hz) h2

end TwoThirds
