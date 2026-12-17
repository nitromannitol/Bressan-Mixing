import TwoThirds.Edge5

/-! # Lemma 3.1, Step 1: one pair of squares of `exchange_squares` (tex 280). -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)
/-- The exchange of `R` and `R' = R + d` is an involution. -/
theorem Edge_exchange_invol {R R' : Set TwoTorus} {d : TwoTorus} (hd : ∀ z ∈ R, z + d ∈ R')
    (hd' : ∀ z ∈ R', z - d ∈ R) (hdis : Disjoint R R') (z : TwoTorus) :
    exchange R R' d (exchange R R' d z) = z := by
  have E1 : ∀ w ∈ R, exchange R R' d w = w + d := fun w hw => by unfold exchange; rw [if_pos hw]
  have E2 : ∀ w ∉ R, w ∈ R' → exchange R R' d w = w - d := fun w hw hw' => by
    unfold exchange; rw [if_neg hw, if_pos hw']
  have E3 : ∀ w ∉ R, w ∉ R' → exchange R R' d w = w := fun w hw hw' => by
    unfold exchange; rw [if_neg hw, if_neg hw']
  by_cases h1 : z ∈ R
  · have h2 := hd z h1
    rw [E1 z h1, E2 _ (fun h => disjoint_left.1 hdis h h2) h2, add_sub_cancel_right]
  · by_cases h2 : z ∈ R'
    · rw [E2 z h1 h2, E1 _ (hd' z h2), sub_add_cancel]
    · rw [E3 z h1 h2, E3 z h1 h2]
theorem Edge_rect_sub {x y w h x' y' w' h' : ℝ} (h1 : x' ≤ x) (h2 : x + w ≤ x' + w') (h3 : y' ≤ y)
    (h4 : y + h ≤ y' + h') : rect x y w h ⊆ rect x' y' w' h' :=
  Set.image_mono (prod_mono (Ioo_subset_Ioo h1 h2) (Ioo_subset_Ioo h3 h4))
/--Tile `(a, b)`, `a < h`, `b < h`, `b ≡ s (2)`, is exchanged with tile `(a + h, b ± 1)`. -/
def Edge_pair (h s a b : ℕ) : ℕ × ℕ :=
  if b < h ∧ a < 2 * h ∧ (a < h ↔ b % 2 = s) then
    (if a < h then a + h else a - h, b + 1 - 2 * (b % 2)) else (a, b)
theorem Edge_pair_invol {h : ℕ} (hh : h % 2 = 0) {s : ℕ} (hs : s < 2) (a b : ℕ) :
    Edge_pair h s (Edge_pair h s a b).1 (Edge_pair h s a b).2 = (a, b) := by
  by_cases hm : b < h ∧ a < 2 * h ∧ (a < h ↔ b % 2 = s)
  · have hm' : b + 1 - 2 * (b % 2) < h ∧ (if a < h then a + h else a - h) < 2 * h ∧
        ((if a < h then a + h else a - h) < h ↔ (b + 1 - 2 * (b % 2)) % 2 = s) := by
      split_ifs <;> omega
    simp only [Edge_pair, if_pos hm, if_pos hm', Prod.mk.injEq]
    constructor <;> (try split_ifs) <;> omega
  · simp only [Edge_pair, if_neg hm]
theorem Edge_pair_lt {h : ℕ} (hh : h % 2 = 0) (s : ℕ) {a b : ℕ} (ha : a < 2 * h)
    (hb : b < 2 * h) : (Edge_pair h s a b).1 < 2 * h ∧ (Edge_pair h s a b).2 < 2 * h := by
  unfold Edge_pair
  split_ifs <;> dsimp only <;> omega
/-- The permutation of Lemma 2.2(a) for one pair. -/
def Edge_pairPerm (n h s : ℕ) (hh : h % 2 = 0) (hs : s < 2) (h2 : 2 * h = 2 ^ n) :
    Equiv.Perm (Fin (2 ^ n) × Fin (2 ^ n)) :=
  Function.Involutive.toPerm
    (fun ι => (⟨(Edge_pair h s ι.1 ι.2).1, lt_of_lt_of_eq (Edge_pair_lt hh s
        (lt_of_lt_of_eq ι.1.isLt h2.symm) (lt_of_lt_of_eq ι.2.isLt h2.symm)).1 h2⟩,
      ⟨(Edge_pair h s ι.1 ι.2).2, lt_of_lt_of_eq (Edge_pair_lt hh s
        (lt_of_lt_of_eq ι.1.isLt h2.symm) (lt_of_lt_of_eq ι.2.isLt h2.symm)).2 h2⟩))
    fun ι => Prod.ext (Fin.ext (congrArg Prod.fst (Edge_pair_invol hh hs ι.1 ι.2)))
      (Fin.ext (congrArg Prod.snd (Edge_pair_invol hh hs ι.1 ι.2)))
theorem Edge_pairPerm_val (n h s : ℕ) (hh : h % 2 = 0) (hs : s < 2) (h2 : 2 * h = 2 ^ n)
    (ι : Fin (2 ^ n) × Fin (2 ^ n)) :
    (((Edge_pairPerm n h s hh hs h2 ι).1 : ℕ), ((Edge_pairPerm n h s hh hs h2 ι).2 : ℕ)) =
      Edge_pair h s ι.1 ι.2 := rfl
theorem Edge_pairPerm_inv (n h s : ℕ) (hh : h % 2 = 0) (hs : s < 2) (h2 : 2 * h = 2 ^ n) :
    (Edge_pairPerm n h s hh hs h2)⁻¹ = Edge_pairPerm n h s hh hs h2 := rfl
theorem Edge_pairPerm_fix {n h s : ℕ} {hh : h % 2 = 0} {hs : s < 2} {h2 : 2 * h = 2 ^ n}
    {ι : Fin (2 ^ n) × Fin (2 ^ n)}
    (hι : ¬ ((ι.2 : ℕ) < h ∧ (ι.1 : ℕ) < 2 * h ∧ ((ι.1 : ℕ) < h ↔ (ι.2 : ℕ) % 2 = s))) :
    Edge_pairPerm n h s hh hs h2 ι = ι := by
  have e := Edge_pairPerm_val n h s hh hs h2 ι
  rw [Edge_pair, if_neg hι, Prod.mk.injEq] at e
  exact Prod.ext (Fin.ext e.1) (Fin.ext e.2)
theorem Edge_pairPerm_move {n h s : ℕ} {hh : h % 2 = 0} {hs : s < 2} {h2 : 2 * h = 2 ^ n}
    {ι : Fin (2 ^ n) × Fin (2 ^ n)}
    (hι : (ι.2 : ℕ) < h ∧ (ι.1 : ℕ) < 2 * h ∧ ((ι.1 : ℕ) < h ↔ (ι.2 : ℕ) % 2 = s)) :
    ((Edge_pairPerm n h s hh hs h2 ι).1 : ℕ) = (if (ι.1 : ℕ) < h then ι.1 + h else ι.1 - h) ∧
      ((Edge_pairPerm n h s hh hs h2 ι).2 : ℕ) = ι.2 + 1 - 2 * (ι.2 % 2) := by
  have e := Edge_pairPerm_val n h s hh hs h2 ι
  rw [Edge_pair, if_pos hι, Prod.mk.injEq] at e
  exact e
theorem Edge_cell_sub {x y u X W Hh : ℝ} {a b : ℕ} (hu : 0 < u) (h1 : X ≤ x + a * u)
    (h2 : x + (a + 1) * u ≤ X + W) (h3 : (b + 1) * u ≤ Hh) :
    rect (x + a * u) (y + b * u) u u ⊆ rect X y W Hh :=
  Edge_rect_sub h1 (by linarith) (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hu.le])
    (by linarith)
theorem Edge_pt_neg (a b : ℝ) : -(pt a b) = pt (-a) (-b) := by simp [pt]
/-- The exchange of `R = [l + p, l + 2p] × [y, y + p]` and `B = R + (r - p, 0)` (Lemma 2.1). -/
def Edge_ex (l y r p : ℝ) : TwoTorus → TwoTorus :=
  exchange (rect (l + p) y p p) (rect (l + r) y p p) (pt (r - p) 0)
/--One pair (tex 280), `A = [l, l + p] × [y, y + p]`, `B = A + (r, 0)`: exchange, permutation,
exchange back. It fixes every point outside `A ∪ B` and moves tiles between `A` and `B`. -/
theorem Edge_pair_map {l y r p u : ℝ} {n h s : ℕ} (hh : h % 2 = 0) (hs : s < 2)
    (hh2 : 2 * h = 2 ^ n) (hu : 0 < u) (hpu : p = h * u) (hpr : 2 * p ≤ r) (hl : 0 ≤ l)
    (hlr : l + r + p ≤ 1) (hy : 0 ≤ y) (hy1 : y + 2 * p ≤ 1) :
    (∀ w, w ∉ rect l y p p → w ∉ rect (l + r) y p p → Edge_ex l y r p
      (permuteTiles l y (2 * p) n (Edge_pairPerm n h s hh hs hh2) (Edge_ex l y r p w)) = w) ∧
    (∀ (w : TwoTorus) (a b : ℕ), a < h → b < h → w ∈ rect (l + a * u) (y + b * u) u u →
      Edge_ex l y r p (permuteTiles l y (2 * p) n (Edge_pairPerm n h s hh hs hh2)
        (Edge_ex l y r p w)) = if b % 2 = s then
          w + pt r ((((b + 1 - 2 * (b % 2) : ℕ) : ℝ) - b) * u) else w) ∧
    (∀ (w : TwoTorus) (a b : ℕ), a < h → b < h → w ∈ rect (l + r + a * u) (y + b * u) u u →
      Edge_ex l y r p (permuteTiles l y (2 * p) n (Edge_pairPerm n h s hh hs hh2)
        (Edge_ex l y r p w)) = if b % 2 = s then w else
          w + pt (-r) ((((b + 1 - 2 * (b % 2) : ℕ) : ℝ) - b) * u)) ∧
    (∀ z, Edge_ex l y r p (permuteTiles l y (2 * p) n (Edge_pairPerm n h s hh hs hh2)
      (Edge_ex l y r p (Edge_ex l y r p (permuteTiles l y (2 * p) n
        (Edge_pairPerm n h s hh hs hh2) (Edge_ex l y r p z))))) = z) := by
  have h0 : 0 < h := by have := Nat.one_le_two_pow (n := n); omega
  have h0' : (0 : ℝ) < h := Nat.cast_pos.2 h0
  have hp : 0 < p := by rw [hpu]; positivity
  have h2n : (2 : ℝ) ^ n = 2 * h := by exact_mod_cast hh2.symm
  have hS : 2 * p / 2 ^ n = u := by rw [h2n, hpu]; field_simp
  have hb : Edge_SqBox l y (2 * p) := ⟨by linarith, hl, by linarith, hy, hy1⟩
  have htile : ∀ κ : Fin (2 ^ n) × Fin (2 ^ n),
      tile l y (2 * p) n κ = rect (l + ((κ.1 : ℕ) : ℝ) * u) (y + ((κ.2 : ℕ) : ℝ) * u) u u := by
    intro κ; unfold tile; rw [hS]
  set σ := Edge_pairPerm n h s hh hs hh2 with hσ
  have mA := fun z => Edge_mem_rect_box (x := l) (y := y) (w := p) (h := p) hl (by linarith) hy
    (by linarith) z
  have mR := fun z => Edge_mem_rect_box (x := l + p) (y := y) (w := p) (h := p) (by linarith)
    (by linarith) hy (by linarith) z
  have mB := fun z => Edge_mem_rect_box (x := l + r) (y := y) (w := p) (h := p) (by linarith)
    (by linarith) hy (by linarith) z
  have mQ := fun z => Edge_mem_rect_box (x := l) (y := y) (w := 2 * p) (h := 2 * p) hl (by linarith)
    hy (by linarith) z
  have hAR : ∀ z, z ∈ rect l y p p → z ∉ rect (l + p) y p p := fun z h1 h2 => by
    have := ((mA z).1 h1).1.2; have := ((mR z).1 h2).1.1; linarith
  have hAB : ∀ z, z ∈ rect l y p p → z ∉ rect (l + r) y p p := fun z h1 h2 => by
    have := ((mA z).1 h1).1.2; have := ((mB z).1 h2).1.1; linarith
  have hRB : ∀ z, z ∈ rect (l + p) y p p → z ∉ rect (l + r) y p p := fun z h1 h2 => by
    have := ((mR z).1 h1).1.2; have := ((mB z).1 h2).1.1; linarith
  have hQB : ∀ z, z ∈ rect l y (2 * p) (2 * p) → z ∉ rect (l + r) y p p := fun z h1 h2 => by
    have := ((mQ z).1 h1).1.2; have := ((mB z).1 h2).1.1; linarith
  have hRd : ∀ z ∈ rect (l + p) y p p, z + pt (r - p) 0 ∈ rect (l + r) y p p := fun z hz => by
    have := Edge_translate_mem_rect (r - p) 0 hz
    rwa [show l + p + (r - p) = l + r by ring, add_zero] at this
  have hBd : ∀ z ∈ rect (l + r) y p p, z - pt (r - p) 0 ∈ rect (l + p) y p p := fun z hz => by
    rw [sub_eq_add_neg, Edge_pt_neg, neg_zero]
    have := Edge_translate_mem_rect (-(r - p)) 0 hz
    rwa [show l + r + -(r - p) = l + p by ring, add_zero] at this
  have EA : ∀ z ∈ rect (l + p) y p p, Edge_ex l y r p z = z + pt (r - p) 0 := fun z hz => by
    unfold Edge_ex exchange; rw [if_pos hz]
  have EB : ∀ z, z ∉ rect (l + p) y p p → z ∈ rect (l + r) y p p →
      Edge_ex l y r p z = z - pt (r - p) 0 := fun z h1 h2 => by
    unfold Edge_ex exchange; rw [if_neg h1, if_pos h2]
  have E0 : ∀ z, z ∉ rect (l + p) y p p → z ∉ rect (l + r) y p p → Edge_ex l y r p z = z :=
    fun z h1 h2 => by unfold Edge_ex exchange; rw [if_neg h1, if_neg h2]
  have hcast : ∀ a : ℕ, a < h → ((a : ℝ) + 1) * u ≤ p := fun a ha => by
    rw [hpu]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hu.le
  have hcast2 : ∀ a : ℕ, a < 2 * h → ((a : ℝ) + 1) * u ≤ p + p := fun a ha => by
    have : ((a : ℝ) + 1) ≤ 2 * h := by exact_mod_cast ha
    nlinarith
  have hnn : ∀ a : ℕ, 0 ≤ (a : ℝ) * u := fun a => mul_nonneg (Nat.cast_nonneg a) hu.le
  have hge : ∀ a : ℕ, h ≤ a → p ≤ (a : ℝ) * u := fun a ha => by
    rw [hpu]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hu.le
  have hE : ∀ z, Edge_ex l y r p (Edge_ex l y r p z) = z := fun z =>
    Edge_exchange_invol hRd hBd (Set.disjoint_left.2 hRB) z
  have hPP : ∀ z, permuteTiles l y (2 * p) n σ (permuteTiles l y (2 * p) n σ z) = z := fun z => by
    have := Edge_permute_inv hb σ z; rwa [hσ, Edge_pairPerm_inv] at this
  refine ⟨fun w hA hB => ?_, fun w a b ha hb' hw => ?_, fun w a b ha hb' hw => ?_,
    fun z => by rw [hE, hPP, hE]⟩
  · by_cases hR : w ∈ rect (l + p) y p p
    · rw [EA w hR, (Edge_permute_maps hb σ _).2 (fun hq => hQB _ hq (hRd w hR)),
        EB _ (fun h' => hRB _ h' (hRd w hR)) (hRd w hR), add_sub_cancel_right]
    · rw [E0 w hR hB]
      have hP : permuteTiles l y (2 * p) n σ w = w := by
        by_cases hk : ∃ κ, w ∈ tile l y (2 * p) n κ
        · obtain ⟨κ, hκ⟩ := hk
          rw [Edge_permute_tile hb σ hκ, hσ, Edge_pairPerm_fix ?_, Edge_tileOff_self, add_zero]
          rintro ⟨c1, c2, -⟩
          rw [htile] at hκ
          by_cases ha : (κ.1 : ℕ) < h
          · exact hA (Edge_cell_sub hu (by linarith [hnn κ.1]) (by linarith [hcast _ ha])
              (hcast _ c1) hκ)
          · exact hR (Edge_cell_sub hu (by linarith [hge _ (not_lt.1 ha)])
              (by linarith [hcast2 _ c2]) (hcast _ c1) hκ)
        · push_neg at hk; exact Edge_permute_none σ hk
      rw [hP, E0 w hR hB]
  · obtain ⟨κ, hκ1, hκ2⟩ : ∃ κ : Fin (2 ^ n) × Fin (2 ^ n), (κ.1 : ℕ) = a ∧ (κ.2 : ℕ) = b :=
      ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), rfl, rfl⟩
    have hκ : w ∈ tile l y (2 * p) n κ := by rw [htile, hκ1, hκ2]; exact hw
    have hwA : w ∈ rect l y p p := Edge_cell_sub hu (by linarith [hnn a])
      (by linarith [hcast _ ha]) (hcast _ hb') hw
    rw [E0 w (hAR w hwA) (hAB w hwA), Edge_permute_tile hb σ hκ]
    split_ifs with hbs
    · obtain ⟨m1, m2⟩ := Edge_pairPerm_move (hh := hh) (hs := hs) (h2 := hh2) (ι := κ)
        ⟨by omega, by omega, by rw [hκ1, hκ2]; exact iff_of_true ha hbs⟩
      rw [hκ1, if_pos ha] at m1
      rw [hκ2] at m2
      have hv := Edge_tile_translate (κ := σ κ) hκ
      rw [htile, m1, m2] at hv
      have hf : b + 1 - 2 * (b % 2) < h := by omega
      have hvR : w + Edge_tileOff (2 * p) n κ (σ κ) ∈ rect (l + p) y p p :=
        Edge_cell_sub hu (by push_cast; linarith [hnn a]) (by
          have := hcast2 (a + h) (by omega); push_cast at this ⊢; linarith) (hcast _ hf) hv
      rw [EA _ hvR, Edge_tileOff, hS, m1, m2, hκ1, hκ2, add_assoc, ← pt_add]
      congr 2
      · push_cast; rw [hpu]; ring
      · ring
    · rw [Edge_pairPerm_fix (fun hc => hbs (by rw [hκ1, hκ2] at hc; exact hc.2.2.1 ha)),
        Edge_tileOff_self, add_zero, E0 w (hAR w hwA) (hAB w hwA)]
  · obtain ⟨κ, hκ1, hκ2⟩ : ∃ κ : Fin (2 ^ n) × Fin (2 ^ n), (κ.1 : ℕ) = a + h ∧
        (κ.2 : ℕ) = b := ⟨(⟨a + h, by omega⟩, ⟨b, by omega⟩), rfl, rfl⟩
    have hwB : w ∈ rect (l + r) y p p := Edge_cell_sub hu (by linarith [hnn a])
      (by linarith [hcast _ ha]) (hcast _ hb') hw
    have hwR : w ∉ rect (l + p) y p p := fun h' => hRB w h' hwB
    have hκ : w - pt (r - p) 0 ∈ tile l y (2 * p) n κ := by
      rw [htile, hκ1, hκ2, sub_eq_add_neg, Edge_pt_neg, neg_zero]
      have := Edge_translate_mem_rect (-(r - p)) 0 hw
      rwa [show l + r + a * u + -(r - p) = l + ((a + h : ℕ) : ℝ) * u by push_cast; rw [hpu]; ring,
        add_zero] at this
    rw [EB w hwR hwB, Edge_permute_tile hb σ hκ]
    split_ifs with hbs
    · rw [Edge_pairPerm_fix (fun hc => by rw [hκ1, hκ2] at hc; omega), Edge_tileOff_self, add_zero,
        EA _ (hBd w hwB), sub_add_cancel]
    · obtain ⟨m1, m2⟩ := Edge_pairPerm_move (hh := hh) (hs := hs) (h2 := hh2) (ι := κ)
        ⟨by omega, by omega, by rw [hκ1, hκ2]; omega⟩
      rw [hκ1, if_neg (by omega), show a + h - h = a by omega] at m1
      rw [hκ2] at m2
      have hv := Edge_tile_translate (κ := σ κ) hκ
      rw [htile, m1, m2] at hv
      have hf : b + 1 - 2 * (b % 2) < h := by omega
      have hvA : w - pt (r - p) 0 + Edge_tileOff (2 * p) n κ (σ κ) ∈ rect l y p p :=
        Edge_cell_sub hu (by linarith [hnn a]) (by linarith [hcast _ ha]) (hcast _ hf) hv
      rw [E0 _ (hAR _ hvA) (hAB _ hvA), Edge_tileOff, hS, m1, m2, hκ1, hκ2, sub_eq_add_neg,
        Edge_pt_neg, add_assoc, ← pt_add]
      congr 2
      · push_cast; rw [hpu]; ring
      · ring
/-- The image under an a.e. bijection a.e. equal to an involution `g` is the preimage under `g`. -/
theorem Edge_agree_invol {F g : TwoTorus → TwoTorus} (hF : AeBij F) (hFg : F =ᵐ[volume] g)
    (hg : ∀ z, g (g z) = z) (Y : Set TwoTorus) : AgreeOn (F '' Y) {w | g w ∈ Y} univ := by
  have hBad : volume {z | ¬ F z = g z} = 0 := ae_iff.1 hFg
  refine measure_mono_null (fun w hw => ?_) (measure_union_null (measure_union_null
    (hF.2 _ hBad) hBad) (hF.1.quasiMeasurePreserving.preimage_null hBad))
  rw [inter_univ, mem_symmDiff] at hw
  rcases hw with ⟨⟨z, hz, rfl⟩, hn⟩ | ⟨hw1, hn⟩
  · exact Or.inl (Or.inl ⟨z, fun h => hn (by show g (F z) ∈ Y; rw [h, hg]; exact hz), rfl⟩)
  · by_cases hwB : F w = g w
    · exact Or.inr (show F w ∈ {z | ¬ F z = g z} by
        rw [hwB]; exact fun h => hn ⟨g w, hw1, by rw [h, hg]⟩)
    · exact Or.inl (Or.inr hwB)
/--A point of `[x, x + hu] × [y, y + hu]` off the lines of the grid of side `u` lies in a cell. -/
theorem Edge_find_cell {x y u : ℝ} {h : ℕ} (hu : 0 < u) (hx : 0 ≤ x) (hx1 : x + h * u ≤ 1)
    (hy : 0 ≤ y) (hy1 : y + h * u ≤ 1) {w : TwoTorus} (hw : w ∈ rect x y (h * u) (h * u))
    (h1 : ∀ a : ℕ, a ≤ h → ((x + a * u : ℝ) : UnitAddCircle) ≠ w.1)
    (h2 : ∀ b : ℕ, b ≤ h → ((y + b * u : ℝ) : UnitAddCircle) ≠ w.2) :
    ∃ a b : ℕ, a < h ∧ b < h ∧ y + b * u < rep w.2 ∧ rep w.2 < y + b * u + u ∧
      w ∈ rect (x + a * u) (y + b * u) u u := by
  obtain ⟨⟨c1, c2⟩, d1, d2⟩ := (Edge_mem_rect_box hx hx1 hy hy1 w).1 hw
  obtain ⟨a, ha, a1, a2⟩ := Edge_exists_cell u (rep w.1 - x) hu h (by linarith) (by linarith)
    fun k hk he => h1 k hk (by rw [show x + (k : ℝ) * u = rep w.1 by linarith, coe_rep])
  obtain ⟨b, hb, b1, b2⟩ := Edge_exists_cell u (rep w.2 - y) hu h (by linarith) (by linarith)
    fun k hk he => h2 k hk (by rw [show y + (k : ℝ) * u = rep w.2 by linarith, coe_rep])
  refine ⟨a, b, ha, hb, by linarith, by linarith, ?_⟩
  rw [show w = pt (rep w.1) (rep w.2) by simp [pt, coe_rep]]
  exact pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)
/--One pair of tex 280: if the set is full on `A` and empty on `B = A + (r, 0)` (`s = 1`), or the
reverse (`s = 0`), Lemmas 2.1 and 2.2(a) make both prepared (`A_e`, `e = 2u`). -/
theorem Edge_pair_spec (h21 : lemma_2_1_statement) (h22a : lemma_2_2_a_statement) :
    ∃ C > (0 : ℝ), ∀ (n h s Ky : ℕ) (hh : h % 2 = 0) (hs : s < 2) (hh2 : 2 * h = 2 ^ n)
    (l y r p u : ℝ) (Y : Set TwoTorus), 0 < u → p = h * u → 2 * p ≤ r → 0 ≤ l →
    l + r + p ≤ 1 → y = Ky * (2 * u) → y + 2 * p ≤ 1 →
    AgreeOn Y {_z | s = 1} (rect l y p p) → AgreeOn Y {_z | s = 0} (rect (l + r) y p p) →
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ 40 * p * r + C * n ^ 2 * (2 * p) ^ 2 ∧
      (∀ z, z ∉ column l (l + r + p) → compose ms z = z) ∧
      AgreeOn (compose ms '' Y) (stripes (2 * u)) (rect l y p p) ∧
      AgreeOn (compose ms '' Y) (stripes (2 * u)) (rect (l + r) y p p) ∧
      AgreeOn (compose ms '' Y) Y (rect l y p p ∪ rect (l + r) y p p)ᶜ := by
  obtain ⟨C, hC, hP⟩ := h22a
  refine ⟨C, hC, fun n h s Ky hh hs hh2 l y r p u Y hu hpu hpr hl hlr hyK hy1 hYA hYB => ?_⟩
  have h0 : 0 < h := by have := Nat.one_le_two_pow (n := n); omega
  have hp : 0 < p := by rw [hpu]; have : (0 : ℝ) < h := Nat.cast_pos.2 h0; positivity
  have hy : 0 ≤ y := by rw [hyK]; positivity
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h' => by subst h'; rw [pow_zero] at hh2; omega
  set σ := Edge_pairPerm n h s hh hs hh2
  obtain ⟨m1, hv1, hc1, hf1, ha1⟩ :=
    (h21 (l + p) y p p (r - p) hp hp le_rfl (by linarith) (by linarith)).1
  rw [show l + p + (r - p) = l + r by ring] at ha1
  obtain ⟨m2, hv2, hc2, hf2, ha2⟩ := hP n l y (2 * p) σ hn (by linarith) (by linarith)
  obtain ⟨HM0, HMA, HMB, HMinv⟩ := Edge_pair_map hh hs hh2 hu hpu hpr hl hlr hy hy1
  have hval : ∀ μ ∈ m1 ++ m2 ++ m1, μ.IsHalf ∧ μ.Valid := fun μ hμ => by
    simp only [List.mem_append] at hμ
    rcases hμ with (hμ | hμ) | hμ
    exacts [hv1 μ hμ, hv2 μ hμ, hv1 μ hμ]
  have hF := Edge_compose_aeBij_half _ fun μ hμ => (hval μ hμ).1
  have hm1 := measurePreserving_compose fun μ hμ => (hv1 μ hμ).1
  have hm2 := measurePreserving_compose fun μ hμ => (hv2 μ hμ).1
  have hae : compose (m1 ++ m2 ++ m1) =ᵐ[volume] fun z => Edge_ex l y r p
      (permuteTiles l y (2 * p) n σ (Edge_ex l y r p z)) := by
    rw [show compose (m1 ++ m2 ++ m1) = compose m1 ∘ (compose m2 ∘ compose m1) from
      funext fun z => by simp only [compose_append, Function.comp]]
    exact ((hm2.comp hm1).quasiMeasurePreserving.ae_eq_comp ha1).trans
      (Filter.EventuallyEq.fun_comp ((hm1.quasiMeasurePreserving.ae_eq_comp ha2).trans
        (Filter.EventuallyEq.fun_comp ha1 _)) _)
  set A := rect l y p p with hAdef
  set B := rect (l + r) y p p with hBdef
  have hAB : ∀ z ∈ B, z ∉ A := fun z h1 h2 => by
    have := ((Edge_mem_rect_box (x := l + r) (y := y) (w := p) (h := p) (by linarith) hlr hy
      (by linarith) z).1 h1).1.1
    have := ((Edge_mem_rect_box (x := l) (y := y) (w := p) (h := p) hl (by linarith) hy
      (by linarith) z).1 h2).1.2
    linarith
  let Y' : Set TwoTorus := {z | (z ∉ A ∧ z ∉ B ∧ z ∈ Y) ∨ (z ∈ A ∧ s = 1) ∨ (z ∈ B ∧ s = 0)}
  have hY'A : ∀ z ∈ A, (z ∈ Y' ↔ s = 1) := fun z hz => ⟨fun h => h.elim (fun h => absurd hz h.1)
    (fun h => h.elim (fun h => h.2) (fun h => absurd hz (hAB z h.1))), fun h => Or.inr (Or.inl ⟨hz, h⟩)⟩
  have hY'B : ∀ z ∈ B, (z ∈ Y' ↔ s = 0) := fun z hz => ⟨fun h => h.elim (fun h => absurd hz h.2.1)
    (fun h => h.elim (fun h => absurd h.1 (hAB z hz)) (fun h => h.2)), fun h => Or.inr (Or.inr ⟨hz, h⟩)⟩
  have hY'0 : ∀ z, z ∉ A → z ∉ B → (z ∈ Y' ↔ z ∈ Y) := fun z h1 h2 => ⟨fun h => h.elim
    (fun h => h.2.2) (fun h => h.elim (fun h => absurd h.1 h1) (fun h => absurd h.1 h2)),
    fun h => Or.inl ⟨h1, h2, h⟩⟩
  have hYY' : AgreeOn Y Y' univ := by
    refine measure_mono_null (fun z hz => ?_) (measure_union_null hYA hYB)
    have hz1 := hz.1
    rw [mem_symmDiff] at hz1
    by_cases zA : z ∈ A
    · rw [hY'A z zA] at hz1; exact Or.inl ⟨by rw [mem_symmDiff]; exact hz1, zA⟩
    · by_cases zB : z ∈ B
      · rw [hY'B z zB] at hz1; exact Or.inr ⟨by rw [mem_symmDiff]; exact hz1, zB⟩
      · rw [hY'0 z zA zB] at hz1; exact (hz1.elim (fun h => h.2 h.1) (fun h => h.2 h.1)).elim
  have hI := Edge_agree_trans (Edge_agree_image hF (fun z hz => absurd (mem_univ z) hz) hYY')
    (Edge_agree_invol hF hae HMinv Y')
  have hst : ∀ (w : TwoTorus) (b : ℕ), y + b * u < rep w.2 → rep w.2 < y + b * u + u →
      (w ∈ stripes (2 * u) ↔ b % 2 = 0) := fun w b h1 h2 => by
    rw [hyK] at h1 h2
    have := Edge_stripes_band hu (2 * Ky + b) 1 one_pos w (by push_cast; linarith)
      (by push_cast; linarith)
    rw [Nat.cast_one, mul_one, Nat.div_one] at this
    rw [this]; omega
  have hc : ∀ a : ℕ, a < h → ((a : ℝ) + 1) * u ≤ p := fun a ha => by
    rw [hpu]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hu.le
  have hnn : ∀ a : ℕ, 0 ≤ (a : ℝ) * u := fun a => mul_nonneg (Nat.cast_nonneg a) hu.le
  have hlines := volume_lines
    (F := ((fun a : ℕ => ((l + a * u : ℝ) : UnitAddCircle)) '' Iic h) ∪
      ((fun a : ℕ => ((l + r + a * u : ℝ) : UnitAddCircle)) '' Iic h))
    (G := (fun b : ℕ => ((y + b * u : ℝ) : UnitAddCircle)) '' Iic h)
    (((finite_Iic _).image _).union ((finite_Iic _).image _)) ((finite_Iic _).image _)
  have hlA : AgreeOn {w | Edge_ex l y r p (permuteTiles l y (2 * p) n σ (Edge_ex l y r p w)) ∈ Y'}
      (stripes (2 * u)) A := by
    refine measure_mono_null (fun w hw => ?_) hlines
    by_contra hlin
    simp only [mem_union, mem_setOf_eq, not_or] at hlin
    obtain ⟨a, b, ha, hb, b1, b2, hwc⟩ := Edge_find_cell hu hl (by rw [← hpu]; linarith) hy
      (by rw [← hpu]; linarith) (by rw [← hpu]; exact hw.2)
      (fun a ha he => hlin.1.1 ⟨a, ha, he⟩) (fun b hb he => hlin.2 ⟨b, hb, he⟩)
    have hf : b + 1 - 2 * (b % 2) < h := by omega
    have k : Edge_ex l y r p (permuteTiles l y (2 * p) n σ (Edge_ex l y r p w)) ∈ Y' ↔
        w ∈ stripes (2 * u) := by
      rw [HMA w a b ha hb hwc, hst w b b1 b2]
      split_ifs with hbs
      · have := Edge_translate_mem_rect r ((((b + 1 - 2 * (b % 2) : ℕ) : ℝ) - b) * u) hwc
        rw [show l + a * u + r = l + r + a * u by ring, show y + b * u + ((((b + 1 - 2 * (b % 2) :
          ℕ) : ℝ) - b) * u) = y + ((b + 1 - 2 * (b % 2) : ℕ) : ℝ) * u by ring] at this
        rw [hY'B _ (Edge_cell_sub hu (by linarith [hnn a]) (by linarith [hc a ha]) (hc _ hf) this)]
        omega
      · rw [hY'A w hw.2]; omega
    rcases hw.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [h2 (k.1 h1), h2 (k.2 h1)]
  have hlB : AgreeOn {w | Edge_ex l y r p (permuteTiles l y (2 * p) n σ (Edge_ex l y r p w)) ∈ Y'}
      (stripes (2 * u)) B := by
    refine measure_mono_null (fun w hw => ?_) hlines
    by_contra hlin
    simp only [mem_union, mem_setOf_eq, not_or] at hlin
    obtain ⟨a, b, ha, hb, b1, b2, hwc⟩ := Edge_find_cell (x := l + r) hu (by linarith)
      (by rw [← hpu]; linarith) hy (by rw [← hpu]; linarith) (by rw [← hpu]; exact hw.2)
      (fun a ha he => hlin.1.2 ⟨a, ha, he⟩) (fun b hb he => hlin.2 ⟨b, hb, he⟩)
    have hf : b + 1 - 2 * (b % 2) < h := by omega
    have k : Edge_ex l y r p (permuteTiles l y (2 * p) n σ (Edge_ex l y r p w)) ∈ Y' ↔
        w ∈ stripes (2 * u) := by
      rw [HMB w a b ha hb hwc, hst w b b1 b2]
      split_ifs with hbs
      · rw [hY'B w hw.2]; omega
      · have := Edge_translate_mem_rect (-r) ((((b + 1 - 2 * (b % 2) : ℕ) : ℝ) - b) * u) hwc
        rw [show l + r + a * u + -r = l + a * u by ring, show y + b * u + ((((b + 1 - 2 * (b % 2) :
          ℕ) : ℝ) - b) * u) = y + ((b + 1 - 2 * (b % 2) : ℕ) : ℝ) * u by ring] at this
        rw [hY'A _ (Edge_cell_sub hu (by linarith [hnn a]) (by linarith [hc a ha]) (hc _ hf) this)]
        omega
    rcases hw.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [h2 (k.1 h1), h2 (k.2 h1)]
  have hO : AgreeOn {w | Edge_ex l y r p (permuteTiles l y (2 * p) n σ (Edge_ex l y r p w)) ∈ Y'}
      Y (A ∪ B)ᶜ := by
    refine measure_mono_null (fun w hw => ?_) measure_empty
    have hn : w ∉ A ∧ w ∉ B := by simpa only [mem_compl_iff, mem_union, not_or] using hw.2
    have h1 := hw.1
    rw [mem_symmDiff, mem_setOf_eq, HM0 w hn.1 hn.2, hY'0 w hn.1 hn.2] at h1
    exact (h1.elim (fun h => h.2 h.1) (fun h => h.2 h.1)).elim
  have hcol : ∀ z, z ∉ column l (l + r + p) → ∀ x' w' : ℝ, x' + w' ≤ l + r + p → l ≤ x' →
      ∀ y' h', z ∉ closedRect x' y' w' h' := fun z hz x' w' h1 h2 y' h' hc => hz (by
    obtain ⟨a, b, ha, -, rfl⟩ := exists_of_mem_closedRect hc
    exact ⟨a, ⟨by linarith [ha.1], by linarith [ha.2]⟩, rfl⟩)
  refine ⟨m1 ++ m2 ++ m1, hval, ?_, fun z hz => ?_,
    Edge_agree_trans (Edge_agree_mono hI (subset_univ _)) hlA,
    Edge_agree_trans (Edge_agree_mono hI (subset_univ _)) hlB,
    Edge_agree_trans (Edge_agree_mono hI (subset_univ _)) hO⟩
  · rw [totalCost_append, totalCost_append]; linarith [show p * (r - p) ≤ p * r by nlinarith]
  · have k1 := hcol z hz (l + p) (r - p + p) (by linarith) (by linarith) y p
    have k2 := hcol z hz l (2 * p) (by linarith) le_rfl y (2 * p)
    rw [compose_append, compose_append, hf1 z k1, hf2 z k2, hf1 z k1]
end TwoThirds
