import TwoThirds.CompressGatherR

/-!
# Lemma 3.2: all rounds of the gathering (`.tex` line 368)

Round `j < σ` (`Compress_gR`) works on columns of width `U = 2^j B` with parts of width
`v = 2^j a`; the rounds `j < R` (`Compress_gAll`) and their undo (`Compress_gInvAll`, the same
rounds in the opposite order) carry the parts of the `2^σ` columns of width `B` of a square of side
`s = 2^σ B` to one part of width `2^σ a` at its right side, and back off the vertical lines at
`x₀ + n τ` (`Compress_gather_all`). At the other centre the rounds are the translates
(`Compress_gAll_trans`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

theorem Compress_cols_trans {f f' : ℕ → ℝ} {N : ℕ} {w y₀ t c : ℝ} {ks : List ℕ}
    (hf : ∀ m, f' m = f m + c) {z : TwoTorus} :
    z + pt c 0 ∈ Compress_cols ((List.range N).map f') w y₀ t ks ↔
      z ∈ Compress_cols ((List.range N).map f) w y₀ t ks := by
  unfold Compress_cols
  simp only [mem_setOf_eq, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, h⟩
    rw [hf] at h
    exact ⟨_, ⟨m, hm, rfl⟩, Compress_rows_trans.1 h⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, h⟩
    refine ⟨_, ⟨m, hm, rfl⟩, ?_⟩
    rw [hf]
    exact Compress_rows_trans.2 h

/-- A gathering round at `x₀ + c` is the translate by `c` of the round at `x₀`. -/
theorem Compress_gΓ_trans (x₀ U v s c : ℝ) (N : ℕ) (ks : List ℕ) (z : TwoTorus) :
    Compress_gΓ (x₀ + c) U v s N ks (z + pt c 0) = Compress_gΓ x₀ U v s N ks z + pt c 0 :=
  Compress_ex_trans (fun w => Compress_cols_trans fun m => by ring)
    (fun w => Compress_cols_trans fun m => by ring) z

/-- Round `j` of the gathering. -/
def Compress_gR (x₀ B a s : ℝ) (σ : ℕ) (ks : List ℕ) (j : ℕ) : TwoTorus → TwoTorus :=
  Compress_gΓ x₀ (B * 2 ^ j) (a * 2 ^ j) s (2 ^ (σ - (j + 1))) ks

/-- The first `R` rounds of the gathering. -/
def Compress_gAll (x₀ B a s : ℝ) (σ : ℕ) (ks : List ℕ) : ℕ → TwoTorus → TwoTorus
  | 0 => id
  | j + 1 => Compress_gR x₀ B a s σ ks j ∘ Compress_gAll x₀ B a s σ ks j

/-- The first `R` rounds of the gathering undone, the last first. -/
def Compress_gInvAll (x₀ B a s : ℝ) (σ : ℕ) (ks : List ℕ) : ℕ → TwoTorus → TwoTorus
  | 0 => id
  | j + 1 => Compress_gInvAll x₀ B a s σ ks j ∘ Compress_gR x₀ B a s σ ks j

/-- The parts after `j` rounds. -/
def Compress_gSj (x₀ B a s : ℝ) (σ : ℕ) (ks : List ℕ) (j : ℕ) : Set TwoTorus :=
  Compress_gS x₀ (B * 2 ^ j) (a * 2 ^ j) s (2 ^ (σ - j)) ks

theorem Compress_gAll_trans (x₀ B a s c : ℝ) (σ : ℕ) (ks : List ℕ) (R : ℕ) (z : TwoTorus) :
    Compress_gAll (x₀ + c) B a s σ ks R (z + pt c 0) = Compress_gAll x₀ B a s σ ks R z + pt c 0 := by
  induction R with
  | zero => rfl
  | succ r ih =>
    show Compress_gR (x₀ + c) B a s σ ks r (Compress_gAll (x₀ + c) B a s σ ks r (z + pt c 0)) = _
    rw [ih]
    exact Compress_gΓ_trans _ _ _ _ _ _ _ _

theorem Compress_gInvAll_trans (x₀ B a s c : ℝ) (σ : ℕ) (ks : List ℕ) (R : ℕ) (z : TwoTorus) :
    Compress_gInvAll (x₀ + c) B a s σ ks R (z + pt c 0) =
      Compress_gInvAll x₀ B a s σ ks R z + pt c 0 := by
  induction R generalizing z with
  | zero => rfl
  | succ r ih =>
    show Compress_gInvAll (x₀ + c) B a s σ ks r (Compress_gR (x₀ + c) B a s σ ks r (z + pt c 0)) = _
    unfold Compress_gR
    rw [Compress_gΓ_trans, ih]
    rfl

theorem Compress_gΓ_snd (x₀ U v s : ℝ) (N : ℕ) (ks : List ℕ) (z : TwoTorus) :
    (Compress_gΓ x₀ U v s N ks z).2 = z.2 :=
  Compress_ex_snd (by simp [pt]) z

/-- The rounds keep the heights. -/
theorem Compress_gAll_snd (x₀ B a s : ℝ) (σ : ℕ) (ks : List ℕ) (R : ℕ) (z : TwoTorus) :
    (Compress_gAll x₀ B a s σ ks R z).2 = z.2 ∧ (Compress_gInvAll x₀ B a s σ ks R z).2 = z.2 := by
  induction R generalizing z with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    refine ⟨?_, ?_⟩
    · show (Compress_gR x₀ B a s σ ks r (Compress_gAll x₀ B a s σ ks r z)).2 = z.2
      rw [Compress_gR, Compress_gΓ_snd, (ih z).1]
    · show (Compress_gInvAll x₀ B a s σ ks r (Compress_gR x₀ B a s σ ks r z)).2 = z.2
      rw [(ih _).2, Compress_gR, Compress_gΓ_snd]

/-- All rounds of the gathering: the parts of the columns of width `B` go to the parts after `R`
rounds, and back off the vertical lines; `Compress_gInvAll` is the inverse; the rounds keep the
points off the lines. Here `B = N_B τ`, `a = N_a τ`, `2a ≤ B` and `s = 2^σ B`. -/
theorem Compress_gather_all {x₀ B a s τ : ℝ} {σ NB Na : ℕ} {ks : List ℕ} (hτ : 0 < τ)
    (hB : B = NB * τ) (ha : a = Na * τ) (hNa : 0 < Na) (h2a : 2 * a ≤ B) (hx₀ : 0 ≤ x₀)
    (hs : (2 : ℝ) ^ σ * B = s) (hx₁ : x₀ + s ≤ 1) (hs0 : 0 ≤ s)
    (htop : ∀ k ∈ ks, (k : ℝ) * s + s ≤ 1) (R : ℕ) (hR : R ≤ σ) :
    (∀ z ∈ Compress_gSj x₀ B a s σ ks 0,
        Compress_gAll x₀ B a s σ ks R z ∈ Compress_gSj x₀ B a s σ ks R) ∧
      (∀ w ∈ Compress_gSj x₀ B a s σ ks R, Compress_offX x₀ τ w →
        Compress_gInvAll x₀ B a s σ ks R w ∈ Compress_gSj x₀ B a s σ ks 0) ∧
      (∀ z, Compress_gInvAll x₀ B a s σ ks R (Compress_gAll x₀ B a s σ ks R z) = z) ∧
      (∀ z, Compress_gAll x₀ B a s σ ks R (Compress_gInvAll x₀ B a s σ ks R z) = z) ∧
      ∀ w, Compress_offX x₀ τ w → Compress_offX x₀ τ (Compress_gAll x₀ B a s σ ks R w) ∧
        Compress_offX x₀ τ (Compress_gInvAll x₀ B a s σ ks R w) := by
  have ha0 : 0 < a := by rw [ha]; exact mul_pos (by exact_mod_cast hNa) hτ
  have hNaB : 2 * Na ≤ NB := by
    have h' : ((2 * Na : ℕ) : ℝ) * τ ≤ (NB : ℝ) * τ := by
      push_cast
      rw [← hB]
      linarith [h2a, ha]
    have := le_of_mul_le_mul_right h' hτ
    exact_mod_cast this
  induction R with
  | zero => exact ⟨fun z h => h, fun w h _ => h, fun z => rfl, fun z => rfl, fun w h => ⟨h, h⟩⟩
  | succ r ih =>
    obtain ⟨f1, b1, j1, j2, o1⟩ := ih (by omega)
    have hr : r < σ := by omega
    have h2r : (0 : ℝ) < 2 ^ r := by positivity
    have eN : 2 ^ (σ - r) = 2 * 2 ^ (σ - (r + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have hNU : x₀ + 2 * ((2 ^ (σ - (r + 1)) : ℕ) : ℝ) * (B * 2 ^ r) ≤ 1 := by
      have : (2 : ℝ) * ((2 ^ (σ - (r + 1)) : ℕ) : ℝ) * (B * 2 ^ r) = s := by
        rw [← hs]
        push_cast
        rw [show (2 : ℝ) ^ σ = 2 ^ (σ - (r + 1)) * 2 ^ (r + 1) by
          rw [← pow_add, Nat.sub_add_cancel hr], pow_succ]
        ring
      linarith
    obtain ⟨F, Bk, I⟩ := Compress_gather_round (x₀ := x₀) (U := B * 2 ^ r) (v := a * 2 ^ r)
      (s := s) (N := 2 ^ (σ - (r + 1))) (ks := ks) (mul_pos ha0 h2r) (by nlinarith) hx₀ hNU hs0
      htop
    have eS : ∀ j, Compress_gSj x₀ B a s σ ks j =
        Compress_gS x₀ (B * 2 ^ j) (a * 2 ^ j) s (2 ^ (σ - j)) ks := fun j => rfl
    have eS1 : Compress_gSj x₀ B a s σ ks (r + 1) =
        Compress_gS x₀ (2 * (B * 2 ^ r)) (2 * (a * 2 ^ r)) s (2 ^ (σ - (r + 1))) ks := by
      rw [eS, pow_succ, show B * (2 ^ r * 2) = 2 * (B * 2 ^ r) by ring,
        show a * (2 ^ r * 2) = 2 * (a * 2 ^ r) by ring]
    have eS0 : Compress_gSj x₀ B a s σ ks r =
        Compress_gS x₀ (B * 2 ^ r) (a * 2 ^ r) s (2 * 2 ^ (σ - (r + 1))) ks := by
      rw [eS, eN]
    -- the round moves by a multiple of `τ`
    have hv1 : (pt (B * 2 ^ r - a * 2 ^ r) 0).1 =
        (((((2 ^ r * NB - 2 ^ r * Na : ℤ)) : ℝ) * τ : ℝ) : UnitAddCircle) := by
      simp only [pt]
      congr 1
      push_cast
      rw [hB, ha]
      ring
    have oR : ∀ w, Compress_offX x₀ τ w → Compress_offX x₀ τ (Compress_gR x₀ B a s σ ks r w) :=
      fun w hw => Compress_offX_ex hv1 hw
    -- the middle lines are on the grid
    have hline : ∀ w, Compress_offX x₀ τ w → ∀ m : ℕ,
        rep w.1 ≠ x₀ + m * (2 * (B * 2 ^ r)) + (2 * (B * 2 ^ r) - a * 2 ^ r) := by
      intro w hw m
      have hle : Na * 2 ^ r ≤ (2 * m + 2) * NB * 2 ^ r := by
        have : Na ≤ (2 * m + 2) * NB := by nlinarith [hNaB]
        exact Nat.mul_le_mul_right _ this
      have := Compress_offX_rep hw ((2 * m + 2) * NB * 2 ^ r - Na * 2 ^ r)
      rw [Nat.cast_sub hle] at this
      push_cast at this
      intro h
      apply this
      rw [h, hB, ha]
      ring
    refine ⟨fun z hz => ?_, fun w hw hl => ?_, fun z => ?_, fun z => ?_,
      fun w hw => ⟨oR _ (o1 w hw).1, (o1 _ (oR w hw)).2⟩⟩
    · show Compress_gR x₀ B a s σ ks r (Compress_gAll x₀ B a s σ ks r z) ∈ _
      rw [eS1]
      exact F _ (by rw [← eS0]; exact f1 z hz)
    · show Compress_gInvAll x₀ B a s σ ks r (Compress_gR x₀ B a s σ ks r w) ∈ _
      rw [eS1] at hw
      have h1 := Bk w hw (hline w hl)
      rw [← eS0] at h1
      exact b1 _ h1 (oR w hl)
    · show Compress_gInvAll x₀ B a s σ ks r (Compress_gR x₀ B a s σ ks r
        (Compress_gR x₀ B a s σ ks r (Compress_gAll x₀ B a s σ ks r z))) = z
      rw [Compress_gR, I, j1]
    · show Compress_gR x₀ B a s σ ks r (Compress_gAll x₀ B a s σ ks r
        (Compress_gInvAll x₀ B a s σ ks r (Compress_gR x₀ B a s σ ks r z))) = z
      rw [j2, Compress_gR, I]

end TwoThirds
