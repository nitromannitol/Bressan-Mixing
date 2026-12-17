import TwoThirds.Edge22

/-! # Lemma 3.1, Step 1: the reserved squares (tex 280).

"In each left part we reserve disjoint columns of width `p_a` … In the column for `a` we use the
squares of side `p_a` with lower edges at the multiples of `D_a`. Each of them lies in `A_H` or in its
complement, since `D_a` divides `H/2`, and the corresponding squares at `c` and `c'` are opposite. We
bring each pair together by Lemma 2.1, permute their tiles of side `e/2` by Lemma 2.2(a) so that both
are prepared, and move them back" (tex 280): `exchange_squares` once for each `a`, from the smallest. -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-- The reserved square `q` of the round `a = 2^(i+1)` left of the arm of the core `[x, x + w]`. -/
def Edge_sq (k t : ℕ) (x : ℝ) (i q : ℕ) : Set TwoTorus :=
  rect (x - Par.w k t - 2 * edgeP k t (i + 1) + edgeP k t 1) (q * edgeD k t (i + 1))
    (edgeP k t (i + 1)) (edgeP k t (i + 1))

/-- Off the reserved squares of the rounds `i < n` at both cores. -/
def Edge_sqOff (k t : ℕ) (κ κ' : ℝ) (n : ℕ) (z : TwoTorus) : Prop :=
  ∀ i < n, ∀ q < 2 ^ (t + k + (k - i - 1) + 1), z ∉ Edge_sq k t κ i q ∧ z ∉ Edge_sq k t κ' i q

theorem Edge_rect_x {x y s h : ℝ} (hx0 : 0 ≤ x) (hx1 : x + s ≤ 1) {z : TwoTorus}
    (hz : z ∈ rect x y s h) : x < rep z.1 ∧ rep z.1 < x + s := by
  obtain ⟨a, b, ⟨h1, h2⟩, -, rfl⟩ := exists_of_mem_rect hz
  show x < rep (pt a b).1 ∧ rep (pt a b).1 < x + s
  simp only [pt]
  rw [rep_coe_of_mem ⟨by linarith, by linarith⟩]
  exact ⟨h1, h2⟩

theorem Edge_rect_y {x y s h : ℝ} (hy0 : 0 ≤ y) (hy1 : y + h ≤ 1) {z : TwoTorus}
    (hz : z ∈ rect x y s h) : y < rep z.2 ∧ rep z.2 < y + h := by
  obtain ⟨a, b, -, ⟨h1, h2⟩, rfl⟩ := exists_of_mem_rect hz
  show y < rep (pt a b).2 ∧ rep (pt a b).2 < y + h
  simp only [pt]
  rw [rep_coe_of_mem ⟨by linarith, by linarith⟩]
  exact ⟨h1, h2⟩

theorem Edge_column_mono {α β α' β' : ℝ} (h1 : α' ≤ α) (h2 : β ≤ β') :
    column α β ⊆ column α' β' := by
  rintro z ⟨s, ⟨hs1, hs2⟩, e⟩
  exact ⟨s, ⟨by linarith, by linarith⟩, e⟩

theorem Edge_P_twice (k t : ℕ) {i j : ℕ} (h : i < j) : 2 * edgeP k t i ≤ edgeP k t j := by
  have hW := Edge_w_pos k t
  have h2 : (2 : ℝ) * 2 ^ i ≤ 2 ^ j := by
    rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) h
  rw [Edge_P_eq, Edge_P_eq]
  have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 ^ 12 * Par.w k t)
  linarith

/-- The tiles of tex 280: `D_a = 2^(i+168+7k) e` and `p_a = 2^(i+158+6k) e/2`. -/
theorem Edge_sq_scales (k t i : ℕ) :
    edgeD k t (i + 1) = ((2 ^ (i + 168 + 7 * k) : ℕ) : ℝ) * (2 * (Par.e k t / 2)) ∧
    edgeP k t (i + 1) = ((2 * 2 ^ (i + 157 + 6 * k) : ℕ) : ℝ) * (Par.e k t / 2) ∧
    2 * edgeP k t (i + 1) ≤ edgeD k t (i + 1) := by
  have hW := Edge_w_pos k t
  refine ⟨?_, ?_, ?_⟩
  · rw [Edge_D_eq, Edge_m_eq]; simp only [Par.e, Par.K, Par.m]; push_cast; field_simp; ring
  · rw [Edge_P_eq]; simp only [Par.e, Par.K, Par.m]; push_cast; field_simp; ring
  · rw [Edge_P_eq, Edge_D_eq, Edge_m_eq]
    have h0 : (0 : ℝ) < 2 ^ (i + 1) * Par.w k t := by positivity
    have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h2k h0.le]

/-- The squares at the heights moved up by `H/2` are the same squares, re-indexed modulo `1`, since
`D_a` divides `H/2` and `c D_a = 1` (tex 280, 282): the form of `Edge_prep k t κ' (H/2)`. -/
theorem Edge_sq_shift (k t i : ℕ) (hi : i < k - 2) (x : ℝ) (Y : Set TwoTorus)
    (h : ∀ q : ℕ, q < 2 ^ (t + k + (k - i - 1) + 1) → AgreeOn Y (stripes (Par.e k t))
      (rect x (q * edgeD k t (i + 1)) (edgeP k t (i + 1)) (edgeP k t (i + 1)))) :
    ∀ q : ℕ, q < 2 ^ (t + k + (k - i - 1) + 1) → AgreeOn Y (stripes (Par.e k t))
      (rect x (q * edgeD k t (i + 1) + Par.H k t / 2) (edgeP k t (i + 1)) (edgeP k t (i + 1))) := by
  intro q _
  obtain ⟨N, hN⟩ := Edge_D_dvd k t (i + 1) (by omega)
  obtain ⟨hcD, -⟩ := Edge_round_scales k t i hi
  have hc0 : 0 < 2 ^ (t + k + (k - i - 1) + 1) := by positivity
  obtain ⟨a, b, hab, ha⟩ : ∃ a b : ℕ, q + N = a + 2 ^ (t + k + (k - i - 1) + 1) * b ∧
      a < 2 ^ (t + k + (k - i - 1) + 1) :=
    ⟨(q + N) % _, (q + N) / _, (Nat.mod_add_div _ _).symm, Nat.mod_lt _ hc0⟩
  have h1 : (q : ℝ) + N = a + (2 : ℝ) ^ (t + k + (k - i - 1) + 1) * b := by exact_mod_cast hab
  have hcD' := hcD
  push_cast at hcD'
  have e : (q : ℝ) * edgeD k t (i + 1) + Par.H k t / 2 = a * edgeD k t (i + 1) + (b : ℕ) := by
    rw [hN]; linear_combination edgeD k t (i + 1) * h1 + (b : ℝ) * hcD'
  rw [e, Edge_rect_add_nat]
  exact h a ha

/-- The squares of Step 1 (tex 280): after these moves, the reserved squares of every round at the
cores `[κ, κ + w]` and `[κ + ρ, κ + ρ + w]` are prepared, and the set is unchanged elsewhere. -/
theorem Edge_step1_squares (h21 : lemma_2_1_statement) (h22a : lemma_2_2_a_statement) :
    ∃ C > (0 : ℝ), ∀ (k t : ℕ), 3 ≤ k → ∀ (κ : ℝ) (X0 Y : Set TwoTorus),
    (X0 = stripes (Par.H k t) ∨ X0 = (stripes (Par.H k t))ᶜ) →
    Par.w k t + 2 * edgeP k t (k - 2) ≤ κ → κ + Par.rho k t ≤ 1 →
    AgreeOn Y X0 (column (κ - Par.w k t - 2 * edgeP k t (k - 2)) κ) →
    AgreeOn Y X0ᶜ (column (κ + Par.rho k t - Par.w k t - 2 * edgeP k t (k - 2)) (κ + Par.rho k t)) →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ C * Par.w k t * (Par.Lambda k : ℝ) ^ 3 ∧
      (∀ z, z ∉ column (κ - Par.w k t - 2 * edgeP k t (k - 2)) (κ + Par.rho k t) →
        compose ms z = z) ∧
      (∀ i < k - 2, ∀ q < 2 ^ (t + k + (k - i - 1) + 1),
        AgreeOn (compose ms '' Y) (stripes (Par.e k t)) (Edge_sq k t κ i q) ∧
        AgreeOn (compose ms '' Y) (stripes (Par.e k t)) (Edge_sq k t (κ + Par.rho k t) i q)) ∧
      AgreeOn (compose ms '' Y) Y {z | Edge_sqOff k t κ (κ + Par.rho k t) (k - 2) z} := by
  obtain ⟨C, hC, hP⟩ := exchange_squares h21 h22a
  refine ⟨40 * 2 ^ 13 + 196 * C, by positivity, fun k t hk κ X0 Y hX0 hκ0 hκ1 hY hY' => ?_⟩
  have hW := Edge_w_pos k t
  have hp1 : 0 < edgeP k t 1 := by rw [Edge_P_eq]; positivity
  have hρ : 0 < Par.rho k t := by rw [Edge_rho_eq, Edge_m_eq]; positivity
  have hsm := Edge_P_small k t
  have hL1 : (1 : ℝ) ≤ (Par.Lambda k : ℝ) := by
    simp only [Par.Lambda]; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  -- the squares of the round `i` at the core `x` lie in `(x - w - 2p + p₁, x - w - p + p₁)`
  have hsqx : ∀ x : ℝ, Par.w k t + 2 * edgeP k t (k - 2) ≤ x → x ≤ 1 → ∀ i < k - 2, ∀ q z,
      z ∈ Edge_sq k t x i q → x - Par.w k t - 2 * edgeP k t (i + 1) + edgeP k t 1 < rep z.1 ∧
        rep z.1 < x - Par.w k t - edgeP k t (i + 1) + edgeP k t 1 := by
    intro x hx0 hx1 i hi q z hz
    have hpi : edgeP k t (i + 1) ≤ edgeP k t (k - 2) := Edge_P_mono k t (by omega)
    have hp1i : edgeP k t 1 ≤ edgeP k t (i + 1) := Edge_P_mono k t (by omega)
    have := Edge_rect_x (by linarith) (by linarith) hz
    constructor <;> linarith [this.1, this.2]
  have hsqL := hsqx κ hκ0 (by linarith)
  have hsqR := hsqx (κ + Par.rho k t) (by linarith) hκ1
  -- the induction over the rounds
  have main : ∀ n ≤ k - 2, ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ n * ((40 * 2 ^ 13 + 196 * C) * Par.w k t * (Par.Lambda k : ℝ) ^ 2) ∧
      (∀ z, z ∉ column (κ - Par.w k t - 2 * edgeP k t (k - 2)) (κ + Par.rho k t) →
        compose ms z = z) ∧
      (∀ i < n, ∀ q < 2 ^ (t + k + (k - i - 1) + 1),
        AgreeOn (compose ms '' Y) (stripes (Par.e k t)) (Edge_sq k t κ i q) ∧
        AgreeOn (compose ms '' Y) (stripes (Par.e k t)) (Edge_sq k t (κ + Par.rho k t) i q)) ∧
      AgreeOn (compose ms '' Y) Y {z | Edge_sqOff k t κ (κ + Par.rho k t) n z} := by
    intro n
    induction n with
    | zero =>
      intro _
      have e : compose [] '' Y = Y := by ext z; simp [compose]
      refine ⟨[], by simp, by simp [totalCost], fun z _ => rfl,
        fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
      rw [e]; simp [AgreeOn]
    | succ n ih =>
      intro hn
      obtain ⟨ms, hv, hc, hfix, hprep, hagree⟩ := ih (by omega)
      have hi : n < k - 2 := by omega
      obtain ⟨hcD, hpb, hp0, -, hb0, -⟩ := Edge_round_scales k t n hi
      obtain ⟨hDf, hPf, h2pD⟩ := Edge_sq_scales k t n
      obtain ⟨N, hN⟩ := Edge_D_dvd k t (n + 1) (by omega)
      have hD0 : 0 < edgeD k t (n + 1) := by rw [Edge_D_eq, Edge_m_eq]; positivity
      have hH0 : 0 < Par.H k t := by simp only [Par.H, Par.m]; positivity
      have hN0 : 0 < N := by
        rcases Nat.eq_zero_or_pos N with h | h
        · rw [h, Nat.cast_zero, zero_mul] at hN; linarith
        · exact h
      obtain ⟨f, hf, hfX⟩ := Edge_band_const hX0 hD0 hN0 (by linarith)
      have hpm : edgeP k t (n + 1) ≤ edgeP k t (k - 2) := Edge_P_mono k t (by omega)
      have hp1n : edgeP k t 1 ≤ edgeP k t (n + 1) := Edge_P_mono k t (by omega)
      set c : ℕ := 2 ^ (t + k + (k - n - 1) + 1) with hcdef
      have hjD : ∀ j < c, (j : ℝ) * edgeD k t (n + 1) + edgeP k t (n + 1) ≤ 1 := fun j hj => by
        have : (j : ℝ) + 1 ≤ c := by exact_mod_cast hj
        nlinarith
      -- the squares of the round `n` lie off those of the earlier rounds
      have hoffL : ∀ j < c, ∀ z ∈ Edge_sq k t κ n j, Edge_sqOff k t κ (κ + Par.rho k t) n z := by
        intro j _ z hz i hin q _
        have h2 := Edge_P_twice k t (show i + 1 < n + 1 by omega)
        have a := hsqL n hi j z hz
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have b := hsqL i (by omega) q z h; linarith [a.2, b.1]
        · have b := hsqR i (by omega) q z h; linarith [a.2, b.1]
      have hoffR : ∀ j < c, ∀ z ∈ Edge_sq k t (κ + Par.rho k t) n j,
          Edge_sqOff k t κ (κ + Par.rho k t) n z := by
        intro j _ z hz i hin q _
        have h2 := Edge_P_twice k t (show i + 1 < n + 1 by omega)
        have a := hsqR n hi j z hz
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have b := hsqL i (by omega) q z h
          have hpi : edgeP k t (i + 1) ≤ edgeP k t (k - 2) := Edge_P_mono k t (by omega)
          linarith [a.1, b.2]
        · have b := hsqR i (by omega) q z h; linarith [a.2, b.1]
      have eR : κ - Par.w k t - 2 * edgeP k t (n + 1) + edgeP k t 1 + Par.rho k t =
          κ + Par.rho k t - Par.w k t - 2 * edgeP k t (n + 1) + edgeP k t 1 := by ring
      have hYr : ∀ j < c,
          AgreeOn (compose ms '' Y) {_z | f j = 1}
            (rect (κ - Par.w k t - 2 * edgeP k t (n + 1) + edgeP k t 1) (j * edgeD k t (n + 1))
              (edgeP k t (n + 1)) (edgeP k t (n + 1))) ∧
          AgreeOn (compose ms '' Y) {_z | f j = 0}
            (rect (κ - Par.w k t - 2 * edgeP k t (n + 1) + edgeP k t 1 + Par.rho k t)
              (j * edgeD k t (n + 1)) (edgeP k t (n + 1)) (edgeP k t (n + 1))) := by
        intro j hj
        have hy0 : (0 : ℝ) ≤ j * edgeD k t (n + 1) := by positivity
        have hband : ∀ x z, z ∈ rect x (j * edgeD k t (n + 1)) (edgeP k t (n + 1))
            (edgeP k t (n + 1)) → (z ∈ X0 ↔ f j = 1) := fun x z hz => by
          have := Edge_rect_y hy0 (hjD j hj) hz
          exact hfX j z this.1 (by linarith [this.2])
        constructor
        · refine Edge_agree_trans (Edge_agree_mono hagree fun z hz => hoffL j hj z hz)
            (Edge_agree_trans (Edge_agree_mono hY fun z hz => ?_)
              (Edge_agree_of_eq_on fun z hz => hband _ z hz))
          have a := hsqL n hi j z hz
          exact ⟨rep z.1, ⟨by linarith, by linarith⟩, coe_rep z.1⟩
        · rw [eR]
          refine Edge_agree_trans (Edge_agree_mono hagree fun z hz => hoffR j hj z hz)
            (Edge_agree_trans (Edge_agree_mono hY' fun z hz => ?_)
              (Edge_agree_of_eq_on fun z hz => ?_))
          · have a := hsqR n hi j z hz
            exact ⟨rep z.1, ⟨by linarith, by linarith⟩, coe_rep z.1⟩
          · have := hband _ z hz
            have := hf j
            show z ∉ X0 ↔ f j = 0
            constructor
            · intro h; by_contra h'; exact h ((hband _ z hz).2 (by omega))
            · intro h h'; have := (hband _ z hz).1 h'; omega
      obtain ⟨ms', hv', hc', hfix', hprep', hagree'⟩ := hP (n + 159 + 6 * k)
        (2 * 2 ^ (n + 157 + 6 * k)) (2 ^ (n + 168 + 7 * k)) (Nat.mul_mod_right 2 _) (by ring) f hf
        (κ - Par.w k t - 2 * edgeP k t (n + 1) + edgeP k t 1) (Par.rho k t) (edgeP k t (n + 1))
        (Par.e k t / 2) (edgeD k t (n + 1)) (compose ms '' Y) c
        (by simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; positivity) hPf
        (by linarith) (by linarith) (by linarith) hDf (by positivity) h2pD (le_of_eq hcD) hYr
      have hst : stripes (2 * (Par.e k t / 2)) = stripes (Par.e k t) := by
        rw [show 2 * (Par.e k t / 2) = Par.e k t by ring]
      rw [hst] at hprep'
      have himg : compose (ms ++ ms') '' Y = compose ms' '' (compose ms '' Y) := by
        rw [show compose (ms ++ ms') = compose ms' ∘ compose ms from funext (compose_append ms ms'),
          Set.image_comp]
      -- the cost of the round
      have hcinv : (c : ℝ) = 1 / edgeD k t (n + 1) := eq_one_div_of_mul_eq_one_left hcD
      have hpr : (c : ℝ) * (edgeP k t (n + 1) * Par.rho k t) = 2 ^ 13 * Par.w k t := by
        rw [hcinv, ← Edge_P_rho k t (n + 1)]; ring
      have hpp : (c : ℝ) * edgeP k t (n + 1) ^ 2 = edgeB k t (n + 1) := by
        rw [hpb]; linear_combination edgeB k t (n + 1) * hcD
      have hbW : edgeB k t (n + 1) ≤ Par.w k t := Edge_B_le k t (n + 1) (by omega)
      have hround : ∀ x : ℝ, 0 ≤ x → x ≤ 7 * (Par.Lambda k : ℝ) →
          (c : ℝ) * (40 * edgeP k t (n + 1) * Par.rho k t + C * x ^ 2 * (2 * edgeP k t (n + 1)) ^ 2)
            ≤ (40 * 2 ^ 13 + 196 * C) * Par.w k t * (Par.Lambda k : ℝ) ^ 2 := by
        intro x hx0 hx
        rw [show (c : ℝ) * (40 * edgeP k t (n + 1) * Par.rho k t +
            C * x ^ 2 * (2 * edgeP k t (n + 1)) ^ 2) =
            40 * ((c : ℝ) * (edgeP k t (n + 1) * Par.rho k t)) +
              4 * C * x ^ 2 * ((c : ℝ) * edgeP k t (n + 1) ^ 2) by ring, hpr, hpp]
        have hx2 : x ^ 2 ≤ 49 * (Par.Lambda k : ℝ) ^ 2 := by nlinarith
        have e1 : 4 * C * x ^ 2 * edgeB k t (n + 1) ≤ 4 * C * (49 * (Par.Lambda k : ℝ) ^ 2) *
            Par.w k t :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx2 (by positivity)) hbW hb0 (by positivity)
        have e2 : Par.w k t ≤ Par.w k t * (Par.Lambda k : ℝ) ^ 2 :=
          le_mul_of_one_le_right hW.le (one_le_pow₀ hL1)
        linarith
      have hnn : ((n + 159 + 6 * k : ℕ) : ℝ) ≤ 7 * (Par.Lambda k : ℝ) := by
        have : n + 159 + 6 * k ≤ 7 * Par.Lambda k := by simp only [Par.Lambda]; omega
        exact_mod_cast this
      refine ⟨ms ++ ms', fun μ h => (List.mem_append.1 h).elim (hv μ) (hv' μ), ?_,
        fun z hz => ?_, fun i hin q hq => ?_, ?_⟩
      · rw [totalCost_append]
        have := hc'.trans (hround _ (Nat.cast_nonneg _) hnn)
        push_cast
        linarith
      · rw [compose_append, hfix z hz]
        refine hfix' z fun h => hz (Edge_column_mono ?_ ?_ h)
        · linarith
        · linarith
      · rw [himg]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hin with hin | rfl
        · have hsub : ∀ x, x = κ ∨ x = κ + Par.rho k t → ∀ z ∈ Edge_sq k t x i q,
              ∀ j < c, z ∉ rect (κ - Par.w k t - 2 * edgeP k t (n + 1) + edgeP k t 1)
                (j * edgeD k t (n + 1)) (edgeP k t (n + 1)) (edgeP k t (n + 1)) ∧
              z ∉ rect (κ - Par.w k t - 2 * edgeP k t (n + 1) + edgeP k t 1 + Par.rho k t)
                (j * edgeD k t (n + 1)) (edgeP k t (n + 1)) (edgeP k t (n + 1)) := by
            intro x hx z hz j hj
            rw [eR]
            refine ⟨fun h => (hoffL j hj z h i hin q hq).1 ?_, fun h => (hoffR j hj z h i hin q hq).2 ?_⟩
            · rcases hx with rfl | rfl
              · exact hz
              · exact absurd hz (hoffL j hj z h i hin q hq).2
            · rcases hx with rfl | rfl
              · exact absurd hz (hoffR j hj z h i hin q hq).1
              · exact hz
          exact ⟨Edge_agree_trans (Edge_agree_mono hagree' fun z hz => hsub κ (Or.inl rfl) z hz)
              (hprep i hin q hq).1,
            Edge_agree_trans (Edge_agree_mono hagree' fun z hz => hsub _ (Or.inr rfl) z hz)
              (hprep i hin q hq).2⟩
        · have h2 := (hprep' q hq).2
          rw [eR] at h2
          exact ⟨(hprep' q hq).1, h2⟩
      · rw [himg]
        refine Edge_agree_trans (Edge_agree_mono hagree' fun z hz j hj => ?_)
          (Edge_agree_mono hagree fun z hz i hin q hq => hz i (by omega) q hq)
        rw [eR]
        exact hz n (by omega) j hj
  obtain ⟨ms, hv, hc, hfix, hprep, hagree⟩ := main (k - 2) le_rfl
  refine ⟨ms, hv, hc.trans ?_, hfix, hprep, hagree⟩
  have hk2 : ((k - 2 : ℕ) : ℝ) ≤ (Par.Lambda k : ℝ) := by
    exact_mod_cast (by simp only [Par.Lambda]; omega : k - 2 ≤ Par.Lambda k)
  have hB : 0 ≤ (40 * 2 ^ 13 + 196 * C) * Par.w k t * (Par.Lambda k : ℝ) ^ 2 := by positivity
  calc ((k - 2 : ℕ) : ℝ) * ((40 * 2 ^ 13 + 196 * C) * Par.w k t * (Par.Lambda k : ℝ) ^ 2)
      ≤ (Par.Lambda k : ℝ) * ((40 * 2 ^ 13 + 196 * C) * Par.w k t * (Par.Lambda k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hk2 hB
    _ = (40 * 2 ^ 13 + 196 * C) * Par.w k t * (Par.Lambda k : ℝ) ^ 3 := by ring

end TwoThirds
