import TwoThirds.CompressGatherMoves

/-!
# Lemma 3.2: the packing and the gathering act in a window (`.tex` lines 366, 368)

* The window `a < x < b` (`Compress_W`). An exchange whose two sets and their images lie in the
  window fixes the points outside it and maps it into itself (`Compress_ex_win`).
* So do the packing, its undo, and the gathering, in the window `(α - g - s, α + s)`
  (`Compress_packAll_win`, `Compress_gAll_win`).
* The packing moves by multiples of `τ` (`Compress_packAll_offX`); its undo at `α + c` is the
  translate of its undo at `α` (`Compress_packInvAll_trans`).
* The gathering commutes with the moves by multiples of `H` (`Compress_gAll_up`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- The window `a < x < b`. -/
def Compress_W (a b : ℝ) : Set TwoTorus := {z | a < rep z.1 ∧ rep z.1 < b}

theorem Compress_rows_x' {b w y₀ t : ℝ} {ks : List ℕ} {z : TwoTorus} (hb : 0 ≤ b)
    (hbw : b + w ≤ 1) (hz : z ∈ Compress_rows b w y₀ t ks) : b < rep z.1 ∧ rep z.1 < b + w := by
  obtain ⟨k, -, hz⟩ := hz
  obtain ⟨p, q, ⟨h₁, h₂⟩, -, rfl⟩ := exists_of_mem_rect hz
  simp only [pt]
  rw [rep_coe_of_mem ⟨by linarith, by linarith⟩]
  exact ⟨h₁, h₂⟩

theorem Compress_rep_addv {X : ℝ} {z v : TwoTorus} (hv : v.1 = (X : UnitAddCircle))
    (h₀ : 0 ≤ rep z.1 + X) (h₁ : rep z.1 + X < 1) : rep (z + v).1 = rep z.1 + X := by
  have : (z + v).1 = ((rep z.1 + X : ℝ) : UnitAddCircle) := by
    rw [Prod.fst_add, hv, AddCircle.coe_add, coe_rep]
  rw [this, rep_coe_of_mem ⟨h₀, h₁⟩]

theorem Compress_rep_subv {X : ℝ} {z v : TwoTorus} (hv : v.1 = (X : UnitAddCircle))
    (h₀ : 0 ≤ rep z.1 - X) (h₁ : rep z.1 - X < 1) : rep (z - v).1 = rep z.1 - X := by
  have : (z - v).1 = ((rep z.1 - X : ℝ) : UnitAddCircle) := by
    rw [Prod.fst_sub, hv, AddCircle.coe_sub, coe_rep]
  rw [this, rep_coe_of_mem ⟨h₀, h₁⟩]

/-- An exchange whose sets and images lie in the window `(a, b)` acts in the window. -/
theorem Compress_ex_win {P Q : Set TwoTorus} {v : TwoTorus} {a b X : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1) (hv : v.1 = (X : UnitAddCircle))
    (hP : ∀ z ∈ P, a < rep z.1 ∧ rep z.1 < b ∧ a < rep z.1 + X ∧ rep z.1 + X < b)
    (hQ : ∀ z ∈ Q, a < rep z.1 ∧ rep z.1 < b ∧ a < rep z.1 - X ∧ rep z.1 - X < b) :
    (∀ z ∉ Compress_W a b, exchange P Q v z = z) ∧
      ∀ z ∈ Compress_W a b, exchange P Q v z ∈ Compress_W a b := by
  refine ⟨fun z hz => ex_none (fun h => hz ⟨(hP z h).1, (hP z h).2.1⟩)
    (fun h => hz ⟨(hQ z h).1, (hQ z h).2.1⟩), fun z hz => ?_⟩
  by_cases h1 : z ∈ P
  · rw [ex_left h1]
    obtain ⟨-, -, c₁, c₂⟩ := hP z h1
    have e := Compress_rep_addv hv (by linarith) (by linarith)
    exact ⟨by rw [e]; exact c₁, by rw [e]; exact c₂⟩
  by_cases h2 : z ∈ Q
  · rw [ex_right h1 h2]
    obtain ⟨-, -, c₁, c₂⟩ := hQ z h2
    have e := Compress_rep_subv hv (by linarith) (by linarith)
    exact ⟨by rw [e]; exact c₁, by rw [e]; exact c₂⟩
  · rw [ex_none h1 h2]
    exact hz

/-! ## The packing -/

theorem Compress_packStep_win {α g u y₀ d θ s : ℝ} {ks : List ℕ} (hu : 0 < u) (hg : 0 ≤ g)
    (h2u : 2 * u ≤ s) (hα₀ : 0 ≤ α - g - s) (hα₁ : α + s ≤ 1) :
    (∀ z ∉ Compress_W (α - g - s) (α + s), Compress_packStep α g u y₀ d θ ks z = z) ∧
      ∀ z ∈ Compress_W (α - g - s) (α + s),
        Compress_packStep α g u y₀ d θ ks z ∈ Compress_W (α - g - s) (α + s) := by
  have w₁ := Compress_ex_win (P := Compress_rows (α - g - u) u (y₀ + d) u ks)
    (Q := {w | down θ w ∈ Compress_rows α u (y₀ + d) u ks})
    (v := pt (u + g) 0 + ((0 : UnitAddCircle), (θ : UnitAddCircle))) (X := u + g)
    (a := α - g - s) (b := α + s) hα₀ hα₁ (by simp [pt])
    (fun z h => by
      have := Compress_rows_x' (by linarith) (by linarith) h
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
    (fun z h => by
      have := Compress_rows_x' (z := down θ z) (by linarith) (by linarith) h
      have e : (down θ z).1 = z.1 := rfl
      rw [e] at this
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
  have w₂ := Compress_ex_win (P := Compress_rows (α - g - 2 * u) u y₀ u ks)
    (Q := Compress_rows α u y₀ u ks) (v := pt (2 * u + g) 0) (X := 2 * u + g)
    (a := α - g - s) (b := α + s) hα₀ hα₁ rfl
    (fun z h => by
      have := Compress_rows_x' (by linarith) (by linarith) h
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
    (fun z h => by
      have := Compress_rows_x' (by linarith) (by linarith) h
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
  unfold Compress_packStep
  refine ⟨fun z hz => ?_, fun z hz => w₂.2 _ (w₁.2 z hz)⟩
  simp only [Function.comp_apply]
  rw [w₁.1 z hz, w₂.1 z hz]

theorem Compress_packInv_win {α g u y₀ d H s : ℝ} {ks : List ℕ} (hu : 0 < u) (hg : 0 ≤ g)
    (h2u : 2 * u ≤ s) (hα₀ : 0 ≤ α - g - s) (hα₁ : α + s ≤ 1) :
    (∀ z ∉ Compress_W (α - g - s) (α + s), Compress_packInv α g u y₀ d H ks z = z) ∧
      ∀ z ∈ Compress_W (α - g - s) (α + s),
        Compress_packInv α g u y₀ d H ks z ∈ Compress_W (α - g - s) (α + s) := by
  have w₁ := Compress_ex_win (P := Compress_rows (α - g - u) u (y₀ + d) u ks)
    (Q := Compress_rows α u y₀ u ks)
    (v := pt (u + g) 0 + ((0 : UnitAddCircle), ((H - d : ℝ) : UnitAddCircle))) (X := u + g)
    (a := α - g - s) (b := α + s) hα₀ hα₁ (by simp [pt])
    (fun z h => by
      have := Compress_rows_x' (by linarith) (by linarith) h
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
    (fun z h => by
      have := Compress_rows_x' (by linarith) (by linarith) h
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
  have w₂ := Compress_ex_win (P := Compress_rows (α - g - 2 * u) u y₀ u ks)
    (Q := Compress_rows α u y₀ u ks) (v := pt (2 * u + g) 0) (X := 2 * u + g)
    (a := α - g - s) (b := α + s) hα₀ hα₁ rfl
    (fun z h => by
      have := Compress_rows_x' (by linarith) (by linarith) h
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
    (fun z h => by
      have := Compress_rows_x' (by linarith) (by linarith) h
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
  unfold Compress_packInv
  refine ⟨fun z hz => ?_, fun z hz => w₁.2 _ (w₂.2 z hz)⟩
  simp only [Function.comp_apply]
  rw [w₂.1 z hz, w₁.1 z hz]

theorem Compress_two_pow_le {B s : ℝ} {σ r : ℕ} (hB : 0 < B) (hs : (2 : ℝ) ^ σ * B = s)
    (hr : r < σ) : 2 * (B * 2 ^ r) ≤ s := by
  have h1 : (2 : ℝ) ^ (r + 1) ≤ 2 ^ σ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 := mul_le_mul_of_nonneg_left h1 hB.le
  rw [pow_succ] at h2
  rw [← hs]
  linarith

/-- The packing and its undo act in the window `(α - g - s, α + s)`. -/
theorem Compress_packAll_win {α g B s H : ℝ} {κ σ : ℕ} (hB : 0 < B) (hg : 0 ≤ g)
    (hs : (2 : ℝ) ^ σ * B = s) (hα₀ : 0 ≤ α - g - s) (hα₁ : α + s ≤ 1) (R : ℕ) (hR : R ≤ σ) :
    (∀ z ∉ Compress_W (α - g - s) (α + s), Compress_packAll α g B s H κ σ R z = z) ∧
      (∀ z ∈ Compress_W (α - g - s) (α + s),
        Compress_packAll α g B s H κ σ R z ∈ Compress_W (α - g - s) (α + s)) ∧
      (∀ z ∉ Compress_W (α - g - s) (α + s), Compress_packInvAll α g B s H κ σ R z = z) ∧
      ∀ z ∈ Compress_W (α - g - s) (α + s),
        Compress_packInvAll α g B s H κ σ R z ∈ Compress_W (α - g - s) (α + s) := by
  induction R with
  | zero => exact ⟨fun z _ => rfl, fun z h => h, fun z _ => rfl, fun z h => h⟩
  | succ r ih =>
    obtain ⟨f1, f2, f3, f4⟩ := ih (by omega)
    have hu2 := Compress_two_pow_le hB hs (r := r) (by omega)
    have hu : 0 < B * 2 ^ r := mul_pos hB (by positivity)
    obtain ⟨p1, p2⟩ := Compress_packStep_win (α := α) (g := g) (u := B * 2 ^ r) (y₀ := 0)
      (d := s * 2 ^ r) (θ := H - s * 2 ^ r)
      (ks := Compress_ks (2 ^ (κ - r)) (2 ^ σ) (2 ^ (σ - r))) hu hg hu2 hα₀ hα₁
    obtain ⟨q1, q2⟩ := Compress_packInv_win (α := α) (g := g) (u := B * 2 ^ r) (y₀ := 0)
      (d := s * 2 ^ r) (H := H)
      (ks := Compress_ks (2 ^ (κ - r)) (2 ^ σ) (2 ^ (σ - r))) hu hg hu2 hα₀ hα₁
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · show Compress_stepR α g B s H κ σ r (Compress_packAll α g B s H κ σ r z) = z
      rw [f1 z hz]
      exact p1 z hz
    · show Compress_stepR α g B s H κ σ r (Compress_packAll α g B s H κ σ r z) ∈ _
      exact p2 _ (f2 z hz)
    · show Compress_packInvAll α g B s H κ σ r (Compress_invR α g B s H κ σ r z) = z
      rw [show Compress_invR α g B s H κ σ r z = z from q1 z hz]
      exact f3 z hz
    · show Compress_packInvAll α g B s H κ σ r (Compress_invR α g B s H κ σ r z) ∈ _
      exact f4 _ (q2 z hz)

theorem Compress_packStep_offX {x₀ τ α g u y₀ d θ H : ℝ} {ks : List ℕ} {nu ng : ℤ}
    (hu : u = nu * τ) (hg : g = ng * τ) {w : TwoTorus} (hw : Compress_offX x₀ τ w) :
    Compress_offX x₀ τ (Compress_packStep α g u y₀ d θ ks w) ∧
      Compress_offX x₀ τ (Compress_packInv α g u y₀ d H ks w) := by
  have h1 : ∀ θ' : ℝ, (pt (u + g) 0 + ((0 : UnitAddCircle), (θ' : UnitAddCircle))).1 =
      ((((nu + ng : ℤ) : ℝ) * τ : ℝ) : UnitAddCircle) := fun θ' => by
    simp only [pt, Prod.fst_add, add_zero]
    congr 1
    push_cast
    rw [hu, hg]
    ring
  have h2 : (pt (2 * u + g) 0).1 = ((((2 * nu + ng : ℤ) : ℝ) * τ : ℝ) : UnitAddCircle) := by
    simp only [pt]
    congr 1
    push_cast
    rw [hu, hg]
    ring
  unfold Compress_packStep Compress_packInv
  simp only [Function.comp_apply]
  exact ⟨Compress_offX_ex h2 (Compress_offX_ex (h1 θ) hw),
    Compress_offX_ex (h1 (H - d)) (Compress_offX_ex h2 hw)⟩

/-- The packing and its undo move by multiples of `τ`, so they keep the points off the vertical
lines at `x₀ + n τ`. -/
theorem Compress_packAll_offX {x₀ τ α g B s H : ℝ} {κ σ NB : ℕ} {ng : ℤ} (hB : B = NB * τ)
    (hg : g = ng * τ) (R : ℕ) {w : TwoTorus} (hw : Compress_offX x₀ τ w) :
    Compress_offX x₀ τ (Compress_packAll α g B s H κ σ R w) ∧
      Compress_offX x₀ τ (Compress_packInvAll α g B s H κ σ R w) := by
  induction R generalizing w with
  | zero => exact ⟨hw, hw⟩
  | succ r ih =>
    have hu : B * 2 ^ r = (((NB * 2 ^ r : ℕ) : ℤ) : ℝ) * τ := by
      push_cast
      rw [hB]
      ring
    refine ⟨?_, ?_⟩
    · show Compress_offX x₀ τ (Compress_stepR α g B s H κ σ r (Compress_packAll α g B s H κ σ r w))
      exact (Compress_packStep_offX (H := H) hu hg (ih hw).1).1
    · show Compress_offX x₀ τ (Compress_packInvAll α g B s H κ σ r (Compress_invR α g B s H κ σ r w))
      exact (ih (Compress_packStep_offX (θ := 0) hu hg hw).2).2

theorem Compress_packInv_trans (α g u y₀ d H c : ℝ) (ks : List ℕ) (z : TwoTorus) :
    Compress_packInv (α + c) g u y₀ d H ks (z + pt c 0) =
      Compress_packInv α g u y₀ d H ks z + pt c 0 := by
  unfold Compress_packInv
  simp only [Function.comp_apply]
  have r : ∀ b b' : ℝ, b' = b + c → ∀ y : ℝ, ∀ w, w + pt c 0 ∈ Compress_rows b' u y u ks ↔
      w ∈ Compress_rows b u y u ks := fun b b' e y w => by rw [e]; exact Compress_rows_trans
  rw [Compress_ex_trans (r (α - g - 2 * u) _ (by ring) _) (r α _ rfl _),
    Compress_ex_trans (r (α - g - u) _ (by ring) _) (r α _ rfl _)]

/-- The undo of the packing at `α + c` is the translate by `c` of the undo at `α`. -/
theorem Compress_packInvAll_trans (α g B s H c : ℝ) (κ σ R : ℕ) (z : TwoTorus) :
    Compress_packInvAll (α + c) g B s H κ σ R (z + pt c 0) =
      Compress_packInvAll α g B s H κ σ R z + pt c 0 := by
  induction R generalizing z with
  | zero => rfl
  | succ r ih =>
    show Compress_packInvAll (α + c) g B s H κ σ r
      (Compress_invR (α + c) g B s H κ σ r (z + pt c 0)) = _
    unfold Compress_invR
    rw [Compress_packInv_trans, ih]
    rfl

/-! ## The gathering -/

theorem Compress_gΓ_win {x₀ U v s a b : ℝ} {N : ℕ} {ks : List ℕ} (hv : 0 < v)
    (h2v : 2 * v ≤ U) (ha : 0 ≤ a) (hb : b ≤ 1) (hax : a ≤ x₀) (hxb : x₀ + 2 * N * U ≤ b) :
    (∀ z ∉ Compress_W a b, Compress_gΓ x₀ U v s N ks z = z) ∧
      ∀ z ∈ Compress_W a b, Compress_gΓ x₀ U v s N ks z ∈ Compress_W a b := by
  have hU : 0 < U := by linarith
  have hNU : ∀ m < N, (m : ℝ) * U + U ≤ N * U := fun m hm => by
    have : ((m + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hm
    push_cast at this
    nlinarith
  have hm0 : ∀ m : ℕ, (0 : ℝ) ≤ m * U := fun m => mul_nonneg (Nat.cast_nonneg m) hU.le
  unfold Compress_gΓ
  refine Compress_ex_win (P := Compress_gA x₀ U v s N ks) (Q := Compress_gA' x₀ U v s N ks)
    (X := U - v) ha hb rfl (fun z h => ?_) (fun z h => ?_)
  · obtain ⟨_, hb', hz⟩ := h
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb'
    rw [List.mem_range] at hm
    have := Compress_rows_x' (by nlinarith [hm0 m]) (by nlinarith [hNU m hm, hm0 m]) hz
    exact ⟨by nlinarith [hm0 m], by nlinarith [hNU m hm], by nlinarith [hm0 m],
      by nlinarith [hNU m hm]⟩
  · obtain ⟨_, hb', hz⟩ := h
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb'
    rw [List.mem_range] at hm
    have := Compress_rows_x' (by nlinarith [hm0 m]) (by nlinarith [hNU m hm, hm0 m]) hz
    exact ⟨by nlinarith [hm0 m], by nlinarith [hNU m hm], by nlinarith [hm0 m],
      by nlinarith [hNU m hm]⟩

/-- The gathering and its undo act in the window `(a, b) ⊇ (x₀, x₀ + s)`. -/
theorem Compress_gAll_win {x₀ B a s a' b' : ℝ} {σ : ℕ} {ks : List ℕ} (ha0 : 0 < a)
    (h2a : 2 * a ≤ B) (hs : (2 : ℝ) ^ σ * B = s) (ha' : 0 ≤ a') (hb' : b' ≤ 1) (hax : a' ≤ x₀)
    (hxb : x₀ + s ≤ b') (R : ℕ) (hR : R ≤ σ) :
    (∀ z ∉ Compress_W a' b', Compress_gAll x₀ B a s σ ks R z = z) ∧
      (∀ z ∈ Compress_W a' b', Compress_gAll x₀ B a s σ ks R z ∈ Compress_W a' b') ∧
      (∀ z ∉ Compress_W a' b', Compress_gInvAll x₀ B a s σ ks R z = z) ∧
      ∀ z ∈ Compress_W a' b', Compress_gInvAll x₀ B a s σ ks R z ∈ Compress_W a' b' := by
  induction R with
  | zero => exact ⟨fun z _ => rfl, fun z h => h, fun z _ => rfl, fun z h => h⟩
  | succ r ih =>
    obtain ⟨f1, f2, f3, f4⟩ := ih (by omega)
    have hr : r < σ := by omega
    have h2r : (0 : ℝ) < 2 ^ r := by positivity
    have hNU : 2 * ((2 ^ (σ - (r + 1)) : ℕ) : ℝ) * (B * 2 ^ r) = s := by
      rw [← hs]
      push_cast
      rw [show (2 : ℝ) ^ σ = 2 ^ (σ - (r + 1)) * 2 ^ (r + 1) by
        rw [← pow_add, Nat.sub_add_cancel hr], pow_succ]
      ring
    obtain ⟨p1, p2⟩ := Compress_gΓ_win (x₀ := x₀) (U := B * 2 ^ r) (v := a * 2 ^ r) (s := s)
      (N := 2 ^ (σ - (r + 1))) (ks := ks) (mul_pos ha0 h2r) (by nlinarith) ha' hb' hax
      (by rw [hNU]; exact hxb)
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · show Compress_gR x₀ B a s σ ks r (Compress_gAll x₀ B a s σ ks r z) = z
      rw [f1 z hz]
      exact p1 z hz
    · show Compress_gR x₀ B a s σ ks r (Compress_gAll x₀ B a s σ ks r z) ∈ _
      exact p2 _ (f2 z hz)
    · show Compress_gInvAll x₀ B a s σ ks r (Compress_gR x₀ B a s σ ks r z) = z
      rw [show Compress_gR x₀ B a s σ ks r z = z from p1 z hz]
      exact f3 z hz
    · show Compress_gInvAll x₀ B a s σ ks r (Compress_gR x₀ B a s σ ks r z) ∈ _
      exact f4 _ (p2 z hz)

theorem Compress_cols_per {bs : List ℝ} {w' u H : ℝ} {K Hu P Q : ℕ} (hK : (K : ℝ) * u = 1)
    (hHu : (Hu : ℝ) * u = H) (hPHu : P ∣ Hu) (hHK : Hu ∣ K) (j : ℤ) (w : TwoTorus) :
    up (j * H) w ∈ Compress_cols bs w' 0 u (Compress_ksAll K P Q) ↔
      w ∈ Compress_cols bs w' 0 u (Compress_ksAll K P Q) := by
  unfold Compress_cols
  simp only [mem_setOf_eq]
  exact exists_congr fun b => and_congr_right fun _ =>
    Compress_ksAll_per hK hHu hPHu hHK b w' 0 j w

/-- The gathering commutes with the moves by multiples of `H`. -/
theorem Compress_gAll_up {x₀ B a s H : ℝ} {σ K Hu P Q : ℕ} (hK : (K : ℝ) * s = 1)
    (hHu : (Hu : ℝ) * s = H) (hPHu : P ∣ Hu) (hHK : Hu ∣ K) (R : ℕ) (j : ℤ) (w : TwoTorus) :
    Compress_gAll x₀ B a s σ (Compress_ksAll K P Q) R (up (j * H) w) =
        up (j * H) (Compress_gAll x₀ B a s σ (Compress_ksAll K P Q) R w) ∧
      Compress_gInvAll x₀ B a s σ (Compress_ksAll K P Q) R (up (j * H) w) =
        up (j * H) (Compress_gInvAll x₀ B a s σ (Compress_ksAll K P Q) R w) := by
  have hΓ : ∀ r w, Compress_gR x₀ B a s σ (Compress_ksAll K P Q) r (up (j * H) w) =
      up (j * H) (Compress_gR x₀ B a s σ (Compress_ksAll K P Q) r w) := fun r w =>
    Compress_ex_up (fun w => Compress_cols_per hK hHu hPHu hHK j w)
      (fun w => Compress_cols_per hK hHu hPHu hHK j w) _ w
  induction R generalizing w with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    refine ⟨?_, ?_⟩
    · show Compress_gR x₀ B a s σ _ r (Compress_gAll x₀ B a s σ _ r (up (j * H) w)) =
        up (j * H) (Compress_gR x₀ B a s σ _ r (Compress_gAll x₀ B a s σ _ r w))
      rw [(ih w).1, hΓ]
    · show Compress_gInvAll x₀ B a s σ _ r (Compress_gR x₀ B a s σ _ r (up (j * H) w)) =
        up (j * H) (Compress_gInvAll x₀ B a s σ _ r (Compress_gR x₀ B a s σ _ r w))
      rw [hΓ, (ih _).2]

end TwoThirds
