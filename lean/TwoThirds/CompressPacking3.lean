import TwoThirds.CompressPacking2

/-!
# Lemma 3.2, the packing: the rounds and their composition (`.tex` line 366)

* Steps whose moves other than the shifts are half turns preserve area (`Compress_steps_mp`).
* The pieces of a round: the indices `k < K` with `k mod 2P < Q`, for pieces of side `u`, cells
  of height `2d = 2P u` and lower rectangles of height `s = Q u` (`Compress_ks`); their number
  (`Compress_count`), periodicity (`Compress_ks_cl`) and position (`Compress_ks_top`).
* One round with these pieces, its cost `10 s (3u + 2g)/d` and its map (`Compress_round`).
* The rounds `r < R` with `u = 2^r B` and `d = 2^r s`, at cost `50 B` each (`Compress_pack`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-! ## Area -/

/-- The moves of the step other than the shifts of a vertical exchange are half turns. -/
def Compress_HalfStep : VStep → Prop
  | .move μ => μ.IsHalf
  | .vexch _ _ inner => ∀ μ ∈ inner, μ.IsHalf

theorem Compress_step_mp (H : ℝ) (edge : Fin 2 → ℝ) {s : VStep} (hs : Compress_HalfStep s) :
    MeasurePreserving (compose (VStep.moves H edge s)) volume volume := by
  cases s with
  | move μ => exact measurePreserving_compose fun ν h => by rw [List.mem_singleton.1 h]; exact hs
  | vexch i θ inner =>
    have e : compose (VStep.moves H edge (.vexch i θ inner)) =
        (Move.shift (edge i) 1 (H - θ)).map ∘ compose inner ∘ (Move.shift (edge i) 1 θ).map := by
      funext z
      simp only [VStep.moves, compose_cons, compose_append]
      rfl
    rw [e]
    exact (Compress_shift_mp _ _ _).comp
      ((measurePreserving_compose hs).comp (Compress_shift_mp _ _ _))

theorem Compress_steps_mp (H : ℝ) (edge : Fin 2 → ℝ) {vs : List VStep}
    (hs : ∀ s ∈ vs, Compress_HalfStep s) :
    MeasurePreserving (compose (vs.flatMap (VStep.moves H edge))) volume volume := by
  induction vs with
  | nil => exact MeasurePreserving.id volume
  | cons s vs ih =>
    have e : compose ((s :: vs).flatMap (VStep.moves H edge)) =
        compose (vs.flatMap (VStep.moves H edge)) ∘ compose (VStep.moves H edge s) := by
      funext z
      rw [List.flatMap_cons, compose_append]
      rfl
    rw [e]
    exact (ih fun t ht => hs t (List.mem_cons_of_mem _ ht)).comp
      (Compress_step_mp H edge (hs s List.mem_cons_self))

/-! ## The pieces of a round -/

/-- The indices `k < K` with `k mod 2P < Q`. -/
def Compress_ks (K P Q : ℕ) : List ℕ := (List.range K).filter fun k => k % (2 * P) < Q

theorem Compress_count (m Q : ℕ) (M : ℕ) :
    ((List.range (m * M)).filter fun k => k % m < Q).length ≤ M * Q := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [mul_add_one, List.range_add, List.filter_append, List.length_append, List.filter_map,
      List.length_map, add_one_mul]
    refine Nat.add_le_add ih ?_
    have hs : ((List.range m).filter ((fun k => decide (k % m < Q)) ∘ (m * M + ·))) ⊆
        List.range Q := by
      intro j hj
      rw [List.mem_filter, List.mem_range] at hj
      obtain ⟨hj1, hj2⟩ := hj
      have : (m * M + j) % m = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj1]
      simp only [Function.comp_apply, this, decide_eq_true_eq] at hj2
      exact List.mem_range.2 hj2
    exact (((List.nodup_range (n := m)).filter _).subperm hs).length_le.trans
      (List.length_range (n := Q)).le

theorem Compress_ks_cl {K P Q a : ℕ} (hK : 0 < K) (hPa : 2 * P ∣ a) (hPK : 2 * P ∣ K) {k : ℕ}
    (hk : k ∈ Compress_ks K P Q) : (k + a) % K ∈ Compress_ks K P Q := by
  rw [Compress_ks, List.mem_filter, List.mem_range] at hk ⊢
  refine ⟨Nat.mod_lt _ hK, ?_⟩
  obtain ⟨c, rfl⟩ := hPa
  rw [Nat.mod_mod_of_dvd _ hPK, Nat.add_mul_mod_self_left]
  exact hk.2

theorem Compress_ks_top {K P Q k : ℕ} (hQP : Q ≤ P) (hdvd : 2 * P ∣ K)
    (hk : k ∈ Compress_ks K P Q) : k + P + 1 ≤ K := by
  rw [Compress_ks, List.mem_filter, List.mem_range] at hk
  obtain ⟨hk1, hk2⟩ := hk
  simp only [decide_eq_true_eq] at hk2
  obtain ⟨c, rfl⟩ := hdvd
  have h1 := Nat.div_add_mod k (2 * P)
  have h2 : k / (2 * P) < c := Nat.div_lt_of_lt_mul hk1
  have h3 : 2 * P * (k / (2 * P)) + 2 * P ≤ 2 * P * c := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ h2
  generalize 2 * P * (k / (2 * P)) = X at h1 h3
  generalize 2 * P * c = Y at h3 ⊢
  generalize k % (2 * P) = r at h1 hk2
  omega

/-! ## One round -/

/-- One packing round on the pieces `Compress_ks K P Q` of side `u` (`.tex` line 366), with
`K u = 1`, `Hu u = H`, `P u = d`, `Q u = s`: a vertical exchange at offset `H - d` and Lemma 2.1
exchanges, at cost `10 s (3u + 2g)/d`, realizing `Compress_packStep` modulo `H`, which commutes
with the moves by multiples of `H`. -/
theorem Compress_round {H V e g u d s : ℝ} (edge : Fin 2 → ℝ) (i : Fin 2) {K Hu P Q : ℕ}
    (hu : 0 < u) (hg : 0 ≤ g) (hd : 0 < d) (hdH : d < H) (hK : (K : ℝ) * u = 1)
    (hHu : (Hu : ℝ) * u = H) (hP : (P : ℝ) * u = d) (hQ : (Q : ℝ) * u = s) (hQP : Q ≤ P)
    (hPHu : 2 * P ∣ Hu) (hHK : Hu ∣ K) (hα₀ : 0 ≤ edge i - g - 2 * u) (hα₁ : edge i + u ≤ 1)
    (hdV : ∃ j : ℤ, 2 * d / V = j * e) (hHV : ∃ j : ℤ, 2 * H / V = j * e) :
    ∃ vs : List VStep, (∀ s ∈ vs, s.Valid) ∧ (∀ s ∈ vs, s.OffsetOk H V e) ∧
      (∀ s ∈ vs, Compress_HalfStep s) ∧
      (vs.map VStep.cost).sum ≤ 10 * s * (3 * u + 2 * g) / d ∧
      (∀ j, vs.countP (VStep.across j) ≤ 1) ∧
      Compress_EqH H (compose (vs.flatMap (VStep.moves H edge)))
        (Compress_packStep (edge i) g u 0 d (H - d) (Compress_ks K P Q)) ∧
      ∀ (j : ℤ) w, Compress_packStep (edge i) g u 0 d (H - d) (Compress_ks K P Q) (up (j * H) w) =
        up (j * H) (Compress_packStep (edge i) g u 0 d (H - d) (Compress_ks K P Q) w) := by
  set ks := Compress_ks K P Q with hks
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hK
      norm_num at hK
    · exact h
  have hP0 : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hP
      linarith
    · exact h
  have hHuK : Hu ≤ K := Nat.le_of_dvd hK0 hHK
  have hPK : 2 * P ∣ K := dvd_trans hPHu hHK
  have hnd : ks.Nodup := (List.nodup_range (n := K)).filter _
  have hlt : ∀ k ∈ ks, k < K := fun k hk => List.mem_range.1 (List.mem_filter.1 hk).1
  have hcl : ∀ k ∈ ks, (k + Hu) % K ∈ ks := fun k hk => Compress_ks_cl hK0 hPHu hPK hk
  have hcl' : ∀ k ∈ ks, (k + (K - Hu)) % K ∈ ks := fun k hk =>
    Compress_ks_cl hK0 ((Nat.dvd_add_left hPHu).1 (by rw [Nat.sub_add_cancel hHuK]; exact hPK))
      hPK hk
  have hper : ∀ (b y₀ : ℝ) (j : ℤ) w, up (j * H) w ∈ Compress_rows b u y₀ u ks ↔
      w ∈ Compress_rows b u y₀ u ks :=
    fun b y₀ j w => Compress_rows_up hHu hK hHuK hlt hcl hcl' j w
  have htop : ∀ k ∈ ks, (0 : ℝ) + d + k * u + u ≤ 1 := fun k hk => by
    have h := Compress_ks_top hQP hPK hk
    have h' : ((k + P + 1 : ℕ) : ℝ) * u ≤ K * u :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) hu.le
    push_cast at h'
    linarith
  obtain ⟨ms₁, v₁, c₁, -, a₁⟩ := Compress_rows_ex (b := edge i - g - u) (X := u + g) (w := u)
    (t := u) (y₀ := 0 + d) hnd hu le_rfl (by linarith) (by linarith) (by linarith)
    (by linarith) htop
  obtain ⟨ms₂, v₂, c₂, -, a₂⟩ := Compress_rows_ex (b := edge i - g - 2 * u) (X := 2 * u + g)
    (w := u) (t := u) (y₀ := 0) hnd hu le_rfl (by linarith) hα₀ (by linarith) le_rfl
    (fun k hk => by have := htop k hk; linarith)
  rw [show edge i - g - u + (u + g) = edge i by ring] at a₁
  rw [show edge i - g - 2 * u + (2 * u + g) = edge i by ring] at a₂
  have hA : ∀ z ∈ Compress_rows (edge i - g - u) u (0 + d) u ks, z ∉ column (edge i) 1 := by
    rintro z ⟨k, -, hz⟩ ⟨s, ⟨s₁, s₂⟩, hs⟩
    obtain ⟨p, q, ⟨p₁, p₂⟩, -, rfl⟩ := exists_of_mem_rect hz
    have e1 : Int.fract p = p := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    have e2 := congrArg rep hs
    simp only [pt, rep_coe] at e2
    rw [e1] at e2
    rcases s₂.lt_or_eq with s₃ | s₃
    · rw [Int.fract_eq_self.2 ⟨by linarith, s₃⟩] at e2
      linarith
    · have : Int.fract (1 : ℝ) = 0 := by simp
      rw [s₃, this] at e2
      linarith
  have hA' : ∀ z ∈ Compress_rows (edge i) u (0 + d) u ks, z ∈ column (edge i) 1 := by
    rintro z ⟨k, -, hz⟩
    obtain ⟨p, q, ⟨p₁, p₂⟩, -, rfl⟩ := exists_of_mem_rect hz
    exact ⟨p, ⟨p₁.le, by linarith⟩, rfl⟩
  have hv : ∀ z ∈ Compress_rows (edge i - g - u) u (0 + d) u ks,
      z + pt (u + g) 0 ∈ Compress_rows (edge i) u (0 + d) u ks := by
    rintro z ⟨k, hk, hz⟩
    refine ⟨k, hk, ?_⟩
    have := add_mem_rect (u + g) hz
    rwa [show edge i - g - u + (u + g) = edge i by ring] at this
  have hv' : ∀ z ∈ Compress_rows (edge i) u (0 + d) u ks,
      z - pt (u + g) 0 ∈ Compress_rows (edge i - g - u) u (0 + d) u ks := by
    rintro z ⟨k, hk, hz⟩
    refine ⟨k, hk, ?_⟩
    have := sub_mem_rect (u + g) hz
    rwa [show edge i - (u + g) = edge i - g - u by ring] at this
  have h₁ : Compress_EqH H (compose (VStep.moves H edge (.vexch i (H - d) ms₁)))
      (exchange (Compress_rows (edge i - g - u) u (0 + d) u ks)
        {w | down (H - d) w ∈ Compress_rows (edge i) u (0 + d) u ks}
        (pt (u + g) 0 + ((0 : UnitAddCircle), ((H - d : ℝ) : UnitAddCircle)))) := by
    filter_upwards [Compress_vexch_EqH H (H - d) edge i a₁] with z ⟨j, hj⟩
    exact ⟨j, by rw [hj, Compress_conj_ex hA hA' hv hv']⟩
  have hs1 : Compress_HalfStep (VStep.vexch i (H - d) ms₁) := fun μ h => (v₁ μ h).1
  have hc0 : ∀ j : Fin 2, (ms₂.map VStep.move).countP (VStep.across j) = 0 := fun j =>
    List.countP_eq_zero.2 fun s hs => by
      obtain ⟨μ, -, rfl⟩ := List.mem_map.1 hs
      simp [VStep.across]
  have hcomm : ∀ (j : ℤ) w, Compress_packStep (edge i) g u 0 d (H - d) ks (up (j * H) w) =
      up (j * H) (Compress_packStep (edge i) g u 0 d (H - d) ks w) := by
    intro j w
    have hR' : ∀ w, up (-H) w ∈ Compress_rows (edge i) u 0 u ks ↔
        w ∈ Compress_rows (edge i) u 0 u ks := fun w => by
      have := hper (edge i) 0 (-1) w
      simpa using this
    rw [Compress_packStep_cycle hR']
    simp only [Function.comp_apply]
    rw [Compress_ex_up (hper _ _ j) (hper _ _ j), Compress_ex_up (hper _ _ j) (hper _ _ j)]
  refine ⟨VStep.vexch i (H - d) ms₁ :: ms₂.map VStep.move, ?_, ?_, ?_, ?_, ?_, ?_, hcomm⟩
  · intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact fun μ h => (v₁ μ h).2
    · obtain ⟨μ, hμ, rfl⟩ := List.mem_map.1 hs
      exact (v₂ μ hμ).2
  · intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · obtain ⟨a, ha⟩ := hdV
      obtain ⟨b, hb⟩ := hHV
      refine ⟨by linarith, by linarith, ⟨b - a, ?_⟩, ⟨a, ?_⟩⟩
      · push_cast
        rw [sub_mul, ← ha, ← hb]
        ring
      · rw [show H - (H - d) = d by ring]
        exact ha
    · obtain ⟨μ, -, rfl⟩ := List.mem_map.1 hs
      trivial
  · intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact hs1
    · obtain ⟨μ, hμ, rfl⟩ := List.mem_map.1 hs
      exact (v₂ μ hμ).1
  · rw [List.map_cons, List.sum_cons, List.map_map,
      show VStep.cost ∘ VStep.move = Move.cost from rfl]
    change totalCost ms₁ + totalCost ms₂ ≤ _
    obtain ⟨c, hc⟩ := hPK
    have hLn : ks.length ≤ c * Q := by
      rw [hks, Compress_ks, hc]
      exact Compress_count (2 * P) Q c
    have hL : (ks.length : ℝ) ≤ c * Q := by exact_mod_cast hLn
    have hK' := hK
    rw [hc] at hK'
    push_cast at hK'
    have hcd : (c : ℝ) * (2 * d) = 1 := by
      rw [← hP]
      linear_combination hK'
    have hX : 0 ≤ 20 * u * (3 * u + 2 * g) :=
      mul_nonneg (mul_nonneg (by norm_num) hu.le) (by linarith)
    have hsum : totalCost ms₁ + totalCost ms₂ ≤ c * Q * (20 * u * (3 * u + 2 * g)) := by
      have e : (ks.length : ℝ) * (20 * u * (u + g)) + ks.length * (20 * u * (2 * u + g)) =
          ks.length * (20 * u * (3 * u + 2 * g)) := by ring
      nlinarith [mul_le_mul_of_nonneg_right hL hX]
    have key : (c : ℝ) * Q * (20 * u * (3 * u + 2 * g)) * d = 10 * s * (3 * u + 2 * g) := by
      rw [← hQ]
      linear_combination (10 * Q * u * (3 * u + 2 * g)) * hcd
    rw [le_div_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_right hsum hd.le]
  · intro j
    rw [List.countP_cons, hc0]
    split <;> simp
  · have e : compose ((VStep.vexch i (H - d) ms₁ :: ms₂.map VStep.move).flatMap
        (VStep.moves H edge)) =
        compose ms₂ ∘ compose (VStep.moves H edge (.vexch i (H - d) ms₁)) := by
      funext z
      rw [List.flatMap_cons, Compress_flatMap_move, compose_append]
      rfl
    rw [e]
    exact Compress_EqH_comp (Compress_step_mp H edge hs1) h₁ (Compress_EqH_of_ae a₂)
      (fun j w => Compress_ex_up (hper _ _ j) (hper _ _ j) _ w)

/-! ## The rounds -/

/-- The first `R` packing rounds, with `u = 2^r B`, `d = 2^r s`, `K = 2^(κ - r)` pieces per unit
height, `P = d/u = 2^σ = s/B` and `Q = s/u = 2^(σ - r)`. -/
def Compress_packAll (α g B s H : ℝ) (κ σ : ℕ) : ℕ → TwoTorus → TwoTorus
  | 0 => id
  | r + 1 => Compress_packStep α g (B * 2 ^ r) 0 (s * 2 ^ r) (H - s * 2 ^ r)
      (Compress_ks (2 ^ (κ - r)) (2 ^ σ) (2 ^ (σ - r))) ∘ Compress_packAll α g B s H κ σ r

/-- The packing (`.tex` line 366). `R ≤ σ = log₂(s/B)` rounds, with
`1 = 2^κ B`, `H = 2^η B`, `s = 2^σ B` and `2σ + 1 ≤ η ≤ κ`, cost at most `50 B` each and use one
vertical exchange across `Y_i` each. -/
theorem Compress_pack {H V e g B s : ℝ} (edge : Fin 2 → ℝ) (i : Fin 2) {κ η σ : ℕ}
    (hB : 0 < B) (hg : 0 ≤ g) (hgB : g ≤ B) (hK : (2 : ℝ) ^ κ * B = 1)
    (hH : (2 : ℝ) ^ η * B = H) (hs : (2 : ℝ) ^ σ * B = s) (hση : 2 * σ + 1 ≤ η) (hηκ : η ≤ κ)
    (hα₀ : 0 ≤ edge i - g - s) (hα₁ : edge i + s ≤ 1)
    (hdV : ∀ r < σ, ∃ j : ℤ, 2 * (s * 2 ^ r) / V = j * e) (hHV : ∃ j : ℤ, 2 * H / V = j * e)
    (R : ℕ) (hR : R ≤ σ) :
    ∃ vs : List VStep, (∀ s ∈ vs, s.Valid) ∧ (∀ s ∈ vs, s.OffsetOk H V e) ∧
      (∀ s ∈ vs, Compress_HalfStep s) ∧ (vs.map VStep.cost).sum ≤ R * (50 * B) ∧
      (∀ j, vs.countP (VStep.across j) ≤ R) ∧
      Compress_EqH H (compose (vs.flatMap (VStep.moves H edge)))
        (Compress_packAll (edge i) g B s H κ σ R) ∧
      ∀ (j : ℤ) w, Compress_packAll (edge i) g B s H κ σ R (up (j * H) w) =
        up (j * H) (Compress_packAll (edge i) g B s H κ σ R w) := by
  have hs0 : 0 < s := by rw [← hs]; positivity
  induction R with
  | zero =>
    refine ⟨[], by simp, by simp, by simp, by simp, by simp, ?_, fun j w => rfl⟩
    exact Compress_EqH_of_ae (ae_of_all _ fun z => rfl)
  | succ r ih =>
    obtain ⟨vs, hv, ho, hh, hc, hn, hE, hcomm⟩ := ih (by omega)
    have hr : r < σ := by omega
    have h2r : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    have hpow : ∀ a b : ℕ, b ≤ a → (2 : ℝ) ^ a = 2 ^ (a - b) * 2 ^ b := fun a b h => by
      rw [← pow_add, Nat.sub_add_cancel h]
    have hu2 : 2 * (B * 2 ^ r) ≤ s := by
      have h1 : (2 : ℝ) ^ (r + 1) ≤ 2 ^ σ := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 := mul_le_mul_of_nonneg_left h1 hB.le
      rw [pow_succ] at h2
      rw [← hs]
      linarith
    have hdH : s * 2 ^ r < H := by
      have h1 : (2 : ℝ) ^ σ * 2 ^ r < 2 ^ η := by
        rw [← pow_add]
        exact pow_lt_pow_right₀ (by norm_num) (by omega)
      rw [← hs, ← hH]
      nlinarith [mul_lt_mul_of_pos_right h1 hB]
    obtain ⟨ws, wv, wo, wh, wc, wn, wE, wcomm⟩ := Compress_round (H := H) (V := V) (e := e)
      (g := g) (u := B * 2 ^ r) (d := s * 2 ^ r) (s := s) edge i (K := 2 ^ (κ - r))
      (Hu := 2 ^ (η - r)) (P := 2 ^ σ) (Q := 2 ^ (σ - r)) (mul_pos hB (by positivity)) hg
      (mul_pos hs0 (by positivity)) hdH
      (by push_cast; rw [← hK, hpow κ r (by omega)]; ring)
      (by push_cast; rw [← hH, hpow η r (by omega)]; ring)
      (by push_cast; rw [← hs]; ring)
      (by push_cast; rw [← hs, hpow σ r (by omega)]; ring)
      (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le σ r))
      (by rw [← pow_succ']; exact Nat.pow_dvd_pow 2 (by omega))
      (Nat.pow_dvd_pow 2 (by omega)) (by linarith) (by linarith) (hdV r hr) hHV
    refine ⟨vs ++ ws, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.1 ht with h | h
      exacts [hv t h, wv t h]
    · intro t ht
      rcases List.mem_append.1 ht with h | h
      exacts [ho t h, wo t h]
    · intro t ht
      rcases List.mem_append.1 ht with h | h
      exacts [hh t h, wh t h]
    · rw [List.map_append, List.sum_append]
      have hround : 10 * s * (3 * (B * 2 ^ r) + 2 * g) / (s * 2 ^ r) ≤ 50 * B := by
        rw [div_le_iff₀ (mul_pos hs0 (by positivity))]
        have h1 : g ≤ B * 2 ^ r := by nlinarith [mul_le_mul_of_nonneg_left h2r hB.le]
        nlinarith [mul_le_mul_of_nonneg_left h1 hs0.le]
      push_cast
      linarith
    · intro j
      rw [List.countP_append]
      have := hn j
      have := wn j
      omega
    · have ecomp : compose ((vs ++ ws).flatMap (VStep.moves H edge)) =
          compose (ws.flatMap (VStep.moves H edge)) ∘ compose (vs.flatMap (VStep.moves H edge)) := by
        funext z
        rw [List.flatMap_append, compose_append]
        rfl
      rw [ecomp]
      exact Compress_EqH_comp (Compress_steps_mp H edge hh) hE wE wcomm
    · intro j w
      simp only [Compress_packAll, Function.comp_apply]
      rw [hcomm, wcomm]

end TwoThirds
