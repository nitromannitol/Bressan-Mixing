import TwoThirds.Collect
import TwoThirds.Path

/-!
# Lemma 2.2(b), part 2: exchanges, the sub-square, and moving tiles into a square

Items 1–3 of the open list of report 01 (`.tex` line 183):
* `Collect_Good_h`, `Collect_Good_v`: two squares of tiles exchanged by Lemma 2.1.
* `Collect_Good_sub`: Lemma 2.2(a) on a dyadic sub-square.
* `Collect_card_square`, `Collect_exists_perm_into`: a permutation that moves a set of tiles into
  a set at least as large.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus)

variable {x y S : ℝ} {n : ℕ}

theorem Collect_P_le {u : ℝ} (hu : 0 ≤ u) {a b : ℕ} (h : a ≤ b) : (a : ℝ) * u ≤ b * u :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) hu

/-- The exchange of two squares of tiles from a sequence of half turns that makes it. -/
theorem Collect_P_good {p₁ p₂ L a₁ a₂ δ₁ δ₂ d : ℕ} (hS : 0 < S) (hS1 : S ≤ 1)
    (hb₁ : a₁ + δ₁ + d ≤ 2 ^ n) (hb₂ : a₂ + δ₂ + d ≤ 2 ^ n) (hd : d ≤ δ₁ ∨ d ≤ δ₂)
    (e₁ : p₁ ≤ a₁) (e₂ : a₁ + δ₁ + d ≤ p₁ + L) (e₃ : p₂ ≤ a₂) (e₄ : a₂ + δ₂ + d ≤ p₂ + L)
    {c : ℝ} {ms : List Move} (v : ∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) (k : totalCost ms ≤ c)
    (f : ∀ z, z ∉ Collect_frame x y S n p₁ p₂ L → compose ms z = z)
    (a : ∀ᵐ z, compose ms z = exchange (Collect_grid x y S n a₁ a₂ d)
      (Collect_grid x y S n (a₁ + δ₁) (a₂ + δ₂) d) (pt (δ₁ * (S / 2 ^ n)) (δ₂ * (S / 2 ^ n))) z) :
    Collect_Good x y S n p₁ p₂ L c (Collect_bsw hb₁ hb₂ hd) := by
  refine ⟨fun ι hι => ?_, ms, v, k, f, ?_⟩
  · rw [Collect_bsw, Function.Involutive.coe_toPerm]
    exact Collect_bswF_N (fun h => hι (by unfold Collect_inSq at *; omega))
      (fun h => hι (by unfold Collect_inSq at *; omega))
  · filter_upwards [a, Collect_bsw_ae (x := x) (y := y) hS hS1 hb₁ hb₂ hd] with z h1 h2
    rw [h1, h2]

/-- Item 1: the horizontal exchange of the squares `(a₁, a₂)` and `(a₁ + δ, a₂)` of side `d`. -/
theorem Collect_Good_h (hS : 0 < S) (hS1 : S ≤ 1) {p₁ p₂ L a₁ a₂ d δ : ℕ} (hd1 : 1 ≤ d)
    (hdδ : d ≤ δ) (hb₁ : a₁ + δ + d ≤ 2 ^ n) (hb₂ : a₂ + 0 + d ≤ 2 ^ n) (e₁ : p₁ ≤ a₁)
    (e₂ : a₁ + δ + d ≤ p₁ + L) (e₃ : p₂ ≤ a₂) (e₄ : a₂ + 0 + d ≤ p₂ + L) :
    Collect_Good x y S n p₁ p₂ L (20 * (d * (S / 2 ^ n)) * (δ * (S / 2 ^ n)))
      (Collect_bsw hb₁ hb₂ (Or.inl hdδ)) := by
  have hu : 0 < S / 2 ^ n := by positivity
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hX := Collect_le_S hS (show δ + d ≤ 2 ^ n by omega)
  push_cast [add_mul] at hX
  obtain ⟨ms, v, k, f, a⟩ := (lemma_2_1 (x + a₁ * (S / 2 ^ n)) (y + a₂ * (S / 2 ^ n))
    (d * (S / 2 ^ n)) (d * (S / 2 ^ n)) (δ * (S / 2 ^ n)) (mul_pos (by linarith) hu)
    (mul_pos (by linarith) hu) le_rfl (Collect_P_le hu.le hdδ) (by linarith)).1
  refine Collect_P_good hS hS1 hb₁ hb₂ _ e₁ e₂ e₃ e₄ v k (fun z hz => f z fun h => hz ?_) ?_
  · have h1 := Collect_P_le hu.le e₁
    have h2 := Collect_P_le hu.le e₂
    have h3 := Collect_P_le hu.le e₃
    have h4 := Collect_P_le hu.le e₄
    push_cast [add_mul] at h1 h2 h3 h4
    unfold Collect_frame
    exact Collect_closed_sub (by linarith) (by linarith) (by linarith) (by linarith) h
  · filter_upwards [a] with z hz
    rw [hz]
    simp only [Collect_grid, Nat.cast_add, Nat.cast_zero, add_zero, zero_mul, add_mul, add_assoc]

/-- Item 1: the vertical exchange of the squares `(a₁, a₂)` and `(a₁, a₂ + δ)` of side `d`. -/
theorem Collect_Good_v (hS : 0 < S) (hS1 : S ≤ 1) {p₁ p₂ L a₁ a₂ d δ : ℕ} (hd1 : 1 ≤ d)
    (hdδ : d ≤ δ) (hb₁ : a₁ + 0 + d ≤ 2 ^ n) (hb₂ : a₂ + δ + d ≤ 2 ^ n) (e₁ : p₁ ≤ a₁)
    (e₂ : a₁ + 0 + d ≤ p₁ + L) (e₃ : p₂ ≤ a₂) (e₄ : a₂ + δ + d ≤ p₂ + L) :
    Collect_Good x y S n p₁ p₂ L (20 * (d * (S / 2 ^ n)) * (δ * (S / 2 ^ n)))
      (Collect_bsw hb₁ hb₂ (Or.inr hdδ)) := by
  have hu : 0 < S / 2 ^ n := by positivity
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hX := Collect_le_S hS (show δ + d ≤ 2 ^ n by omega)
  push_cast [add_mul] at hX
  obtain ⟨ms, v, k, f, a⟩ := (lemma_2_1 (x + a₁ * (S / 2 ^ n)) (y + a₂ * (S / 2 ^ n))
    (d * (S / 2 ^ n)) (d * (S / 2 ^ n)) (δ * (S / 2 ^ n)) (mul_pos (by linarith) hu)
    (mul_pos (by linarith) hu) le_rfl (Collect_P_le hu.le hdδ) (by linarith)).2
  refine Collect_P_good hS hS1 hb₁ hb₂ _ e₁ e₂ e₃ e₄ v k (fun z hz => f z fun h => hz ?_) ?_
  · have h1 := Collect_P_le hu.le e₁
    have h2 := Collect_P_le hu.le e₂
    have h3 := Collect_P_le hu.le e₃
    have h4 := Collect_P_le hu.le e₄
    push_cast [add_mul] at h1 h2 h3 h4
    unfold Collect_frame
    exact Collect_closed_sub (by linarith) (by linarith) (by linarith) (by linarith) h
  · filter_upwards [a] with z hz
    rw [hz]
    simp only [Collect_grid, Nat.cast_add, Nat.cast_zero, add_zero, zero_mul, add_mul, add_assoc]

/-- Item 2: Lemma 2.2(a) on the dyadic sub-square `(p₁, p₂)` of side `2^j` tiles. -/
theorem Collect_Good_sub (h2a : lemma_2_2_a_statement) : ∃ Ca > (0 : ℝ), ∀ {x y S : ℝ}
    {n p₁ p₂ j : ℕ} (σ : Equiv.Perm (Collect_Idx n)), 0 < S → S ≤ 1 → p₁ + 2 ^ j ≤ 2 ^ n →
    p₂ + 2 ^ j ≤ 2 ^ n → (∀ ι, ¬ Collect_inSq p₁ p₂ (2 ^ j) ι → σ ι = ι) →
    Collect_Good x y S n p₁ p₂ (2 ^ j) (Ca * (j : ℝ) ^ 2 * (((2 ^ j : ℕ) : ℝ) * (S / 2 ^ n)) ^ 2)
      σ := by
  obtain ⟨Ca, hCa, hA⟩ := h2a
  refine ⟨Ca, hCa, ?_⟩
  intro x y S n p₁ p₂ j σ hS hS1 hp₁ hp₂ hfix
  have hmap : ∀ ι, Collect_inSq p₁ p₂ (2 ^ j) ι → Collect_inSq p₁ p₂ (2 ^ j) (σ ι) := by
    intro ι hι
    by_contra h
    exact h (by rw [σ.injective (hfix (σ ι) h)]; exact hι)
  have hc0 : 0 ≤ Ca * (j : ℝ) ^ 2 * (((2 ^ j : ℕ) : ℝ) * (S / 2 ^ n)) ^ 2 :=
    mul_nonneg (mul_nonneg hCa.le (sq_nonneg _)) (sq_nonneg _)
  rcases Nat.eq_zero_or_pos j with hj | hj
  · have h1 : (2 : ℕ) ^ j = 1 := by rw [hj, pow_zero]
    have hσ : σ = 1 := Equiv.ext fun ι => by
      show σ ι = ι
      by_cases hι : Collect_inSq p₁ p₂ (2 ^ j) ι
      · have h' := hmap ι hι
        unfold Collect_inSq at hι h'
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · exact hfix ι hι
    rw [hσ]
    exact Collect_Good_mono hS (Collect_Good_one (p₁ := p₁) (p₂ := p₂) (L := 2 ^ j) hS hS1)
      le_rfl le_rfl le_rfl le_rfl hc0
  have hS' : 0 < ((2 ^ j : ℕ) : ℝ) * (S / 2 ^ n) := by positivity
  have hS1' : ((2 ^ j : ℕ) : ℝ) * (S / 2 ^ n) ≤ 1 := (Collect_le_S hS (by omega)).trans hS1
  have hu' : ((2 ^ j : ℕ) : ℝ) * (S / 2 ^ n) / 2 ^ j = S / 2 ^ n := by
    push_cast
    exact mul_div_cancel_left₀ _ (by positivity)
  let e : Fin (2 ^ j) × Fin (2 ^ j) → Collect_Idx n := fun i =>
    (⟨p₁ + i.1.val, by have := i.1.isLt; omega⟩, ⟨p₂ + i.2.val, by have := i.2.isLt; omega⟩)
  have hin : ∀ i, Collect_inSq p₁ p₂ (2 ^ j) (σ (e i)) := fun i => hmap _ (by
    have := i.1.isLt
    have := i.2.isLt
    show p₁ ≤ p₁ + i.1.val ∧ p₁ + i.1.val < p₁ + 2 ^ j ∧ p₂ ≤ p₂ + i.2.val ∧
      p₂ + i.2.val < p₂ + 2 ^ j
    omega)
  let f : Fin (2 ^ j) × Fin (2 ^ j) → Fin (2 ^ j) × Fin (2 ^ j) := fun i =>
    (⟨(σ (e i)).1.val - p₁, by have := hin i; unfold Collect_inSq at this; omega⟩,
      ⟨(σ (e i)).2.val - p₂, by have := hin i; unfold Collect_inSq at this; omega⟩)
  have hinj : Function.Injective f := by
    intro i i' h
    have h1 : (σ (e i)).1.val - p₁ = (σ (e i')).1.val - p₁ := congrArg (fun q => q.1.val) h
    have h2 : (σ (e i)).2.val - p₂ = (σ (e i')).2.val - p₂ := congrArg (fun q => q.2.val) h
    have ha := hin i
    have hb := hin i'
    unfold Collect_inSq at ha hb
    have h3 := σ.injective (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)) :
      σ (e i) = σ (e i'))
    have h4 : p₁ + i.1.val = p₁ + i'.1.val := congrArg (fun q => q.1.val) h3
    have h5 : p₂ + i.2.val = p₂ + i'.2.val := congrArg (fun q => q.2.val) h3
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let σ'' : Equiv.Perm (Fin (2 ^ j) × Fin (2 ^ j)) :=
    Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  have he1 : ∀ i, (((e i).1 : ℕ) : ℝ) = p₁ + (i.1 : ℕ) := fun i => by
    show ((p₁ + (i.1 : ℕ) : ℕ) : ℝ) = _
    exact Nat.cast_add _ _
  have he2 : ∀ i, (((e i).2 : ℕ) : ℝ) = p₂ + (i.2 : ℕ) := fun i => by
    show ((p₂ + (i.2 : ℕ) : ℕ) : ℝ) = _
    exact Nat.cast_add _ _
  have hsub : ∀ i, tile (x + p₁ * (S / 2 ^ n)) (y + p₂ * (S / 2 ^ n))
      (((2 ^ j : ℕ) : ℝ) * (S / 2 ^ n)) j i = tile x y S n (e i) := by
    intro i
    simp only [tile]
    rw [hu', he1, he2]
    congr 1 <;> ring
  have key : ∀ z, permuteTiles (x + p₁ * (S / 2 ^ n)) (y + p₂ * (S / 2 ^ n))
      (((2 ^ j : ℕ) : ℝ) * (S / 2 ^ n)) j σ'' z = permuteTiles x y S n σ z := by
    intro z
    by_cases hz : ∃ i, z ∈ tile (x + p₁ * (S / 2 ^ n)) (y + p₂ * (S / 2 ^ n))
      (((2 ^ j : ℕ) : ℝ) * (S / 2 ^ n)) j i
    · obtain ⟨i, hi⟩ := hz
      have hi' : z ∈ tile x y S n (e i) := by rw [← hsub i]; exact hi
      rw [Collect_pT_mem hS' hS1' σ'' hi, Collect_pT_mem hS hS1 σ hi']
      have h := hin i
      unfold Collect_inSq at h
      have c1 : ((σ'' i).1 : ℕ) + p₁ = (σ (e i)).1 := by
        show (σ (e i)).1.val - p₁ + p₁ = _
        omega
      have c2 : ((σ'' i).2 : ℕ) + p₂ = (σ (e i)).2 := by
        show (σ (e i)).2.val - p₂ + p₂ = _
        omega
      have d1 : (((σ'' i).1 : ℕ) : ℝ) + p₁ = ((σ (e i)).1 : ℕ) := by exact_mod_cast c1
      have d2 : (((σ'' i).2 : ℕ) : ℝ) + p₂ = ((σ (e i)).2 : ℕ) := by exact_mod_cast c2
      simp only [Collect_off]
      rw [hu', he1, he2]
      congr 2
      · linear_combination (S / 2 ^ n) * d1
      · linear_combination (S / 2 ^ n) * d2
    · push_neg at hz
      rw [Collect_pT_none _ hz]
      by_cases hz2 : ∃ ι, z ∈ tile x y S n ι
      · obtain ⟨ι, hι⟩ := hz2
        have hn : ¬ Collect_inSq p₁ p₂ (2 ^ j) ι := by
          intro h
          unfold Collect_inSq at h
          obtain ⟨i, hi⟩ : ∃ i, e i = ι := ⟨(⟨ι.1 - p₁, by omega⟩, ⟨ι.2 - p₂, by omega⟩),
            Prod.ext (Fin.ext (show p₁ + (ι.1.val - p₁) = ι.1.val by omega))
              (Fin.ext (show p₂ + (ι.2.val - p₂) = ι.2.val by omega))⟩
          exact hz i (by rw [hsub, hi]; exact hι)
        rw [Collect_pT_mem hS hS1 σ hι, hfix ι hn, Collect_off_self, add_zero]
      · push_neg at hz2
        rw [Collect_pT_none _ hz2]
  obtain ⟨ms, v, k, fx, a⟩ := hA j (x + p₁ * (S / 2 ^ n)) (y + p₂ * (S / 2 ^ n))
    (((2 ^ j : ℕ) : ℝ) * (S / 2 ^ n)) σ'' (by omega) hS' hS1'
  exact ⟨hfix, ms, v, k, fx, a.mono fun z hz => hz.trans (key z)⟩

instance Collect_inSq_dec {p₁ p₂ L : ℕ} : DecidablePred (Collect_inSq (n := n) p₁ p₂ L) :=
  fun ι => by unfold Collect_inSq; infer_instance

/-- Item 3: the square of side `A` tiles has `A²` tiles. -/
theorem Collect_card_square {p₁ p₂ A : ℕ} (h₁ : p₁ + A ≤ 2 ^ n) (h₂ : p₂ + A ≤ 2 ^ n) :
    (Finset.univ.filter fun ι : Collect_Idx n => Collect_inSq p₁ p₂ A ι).card = A ^ 2 := by
  let e : Fin A × Fin A ↪ Collect_Idx n :=
    ⟨fun i => (⟨p₁ + i.1.val, by have := i.1.isLt; omega⟩, ⟨p₂ + i.2.val, by have := i.2.isLt; omega⟩),
      fun i i' h => by
        have h1 : p₁ + i.1.val = p₁ + i'.1.val := congrArg (fun q => q.1.val) h
        have h2 : p₂ + i.2.val = p₂ + i'.2.val := congrArg (fun q => q.2.val) h
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
  have : (Finset.univ.filter fun ι : Collect_Idx n => Collect_inSq p₁ p₂ A ι) =
      Finset.univ.map e := by
    ext ι
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨-, h⟩
      unfold Collect_inSq at h
      exact ⟨(⟨ι.1 - p₁, by omega⟩, ⟨ι.2 - p₂, by omega⟩), Finset.mem_univ _,
        Prod.ext (Fin.ext (show p₁ + (ι.1.val - p₁) = ι.1.val by omega))
          (Fin.ext (show p₂ + (ι.2.val - p₂) = ι.2.val by omega))⟩
    · rintro ⟨i, -, rfl⟩
      have := i.1.isLt
      have := i.2.isLt
      exact ⟨Finset.mem_univ _, show p₁ ≤ p₁ + i.1.val ∧ p₁ + i.1.val < p₁ + A ∧
        p₂ ≤ p₂ + i.2.val ∧ p₂ + i.2.val < p₂ + A by omega⟩
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]

/-- Item 3: if `A, C ⊆ B` and `|A| ≤ |C|`, a permutation fixing everything outside `B` maps `A`
into `C`; one transposition per element of `A \ C`. -/
theorem Collect_exists_perm_into {α : Type*} [DecidableEq α] (B : Finset α) (m : ℕ) :
    ∀ A C : Finset α, (A \ C).card = m → A ⊆ B → C ⊆ B → A.card ≤ C.card →
      ∃ π : Equiv.Perm α, (∀ i ∉ B, π i = i) ∧ ∀ a ∈ A, π a ∈ C := by
  induction m with
  | zero =>
    intro A C h0 _ _ _
    refine ⟨1, fun _ _ => rfl, fun a ha => ?_⟩
    by_contra hc
    exact (Finset.card_pos.2 ⟨a, Finset.mem_sdiff.2 ⟨ha, hc⟩⟩).ne' h0
  | succ m ih =>
    intro A C hm hA hC hAC
    obtain ⟨a, ha⟩ : (A \ C).Nonempty := Finset.card_pos.1 (by omega)
    have e1 := Finset.card_sdiff_add_card_inter A C
    have e2 := Finset.card_sdiff_add_card_inter C A
    rw [Finset.inter_comm] at e2
    obtain ⟨c, hc⟩ : (C \ A).Nonempty := Finset.card_pos.1 (by omega)
    rw [Finset.mem_sdiff] at ha hc
    have s1 : insert c (A.erase a) \ C = (A \ C).erase a := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨h | ⟨h1, h2⟩, h3⟩
        · exact (h3 (h ▸ hc.1)).elim
        · exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
    have s2 : (insert c (A.erase a) \ C).card = m := by
      rw [s1, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ha)]
      omega
    have s3 : insert c (A.erase a) ⊆ B := by
      intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h]; exact hC hc.1
      · exact hA (Finset.mem_of_mem_erase h)
    have s4 : (insert c (A.erase a)).card ≤ C.card := by
      rw [Finset.card_insert_of_notMem (fun h => hc.2 (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem ha.1]
      have : 0 < A.card := Finset.card_pos.2 ⟨a, ha.1⟩
      omega
    obtain ⟨π, h1, h2⟩ := ih _ C s2 s3 hC s4
    refine ⟨π * Equiv.swap a c, fun i hi => ?_, fun x hx => ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
        (fun h => hi (by rw [h]; exact hA ha.1)) (fun h => hi (by rw [h]; exact hC hc.1)), h1 i hi]
    · rw [Equiv.Perm.mul_apply]
      by_cases hxa : x = a
      · rw [hxa, Equiv.swap_apply_left]
        exact h2 c (Finset.mem_insert_self _ _)
      · have hxc : x ≠ c := fun h => hc.2 (h ▸ hx)
        rw [Equiv.swap_apply_of_ne_of_ne hxa hxc]
        exact h2 x (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxa, hx⟩))

end TwoThirds
