import TwoThirds.CompressBlocks

/-!
# Lemma 3.2 (`l.compress`), part 1

* The parameters of Section 3.4 as powers of two times `w' = w/2` (`Compress_H`, `Compress_rho`,
  `Compress_g_le`, `Compress_s_sq`, `Compress_four_g`).
* Vertical translates of sequences of half turns, and their repetition at a list of heights
  (`Compress_rep`): its cost (`Compress_rep_cost`) and its map almost everywhere
  (`Compress_rep_ae`, `Compress_fold_in`, `Compress_fold_out`). Moves made periodically with period
  `H` (`.tex` line 347) are `Compress_rep ms ((List.range N).map (· * H))`.
* The vertical exchange (`.tex` line 355) is, up to a multiple of `H`, the conjugate of its inner
  moves by the shift of the part of the torus to the right of `Y` (`Compress_vexch`).
* The direct case `B ≥ s` of the proof of Lemma 3.2 (`.tex` line 364): the columns are exchanged
  on `ℛ` by Lemma 2.1 (`Compress_swapcol`, `lemma_3_2_direct`).
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

/-! ## Vertical translates -/

theorem Compress_up_down (c : ℝ) (z : TwoTorus) : up c (down c z) = z := by
  simp [up, down]

theorem Compress_down_up (c : ℝ) (z : TwoTorus) : down c (up c z) = z := by
  simp [up, down]

theorem Compress_up_add (c : ℝ) (z w : TwoTorus) : up c (down c z + w) = z + w := by
  refine Prod.ext rfl ?_
  simp only [up, down, Prod.snd_add]
  abel

theorem Compress_up_sub (c : ℝ) (z w : TwoTorus) : up c (down c z - w) = z - w := by
  refine Prod.ext rfl ?_
  simp only [up, down, Prod.snd_sub]
  abel

theorem Compress_down_mp (c : ℝ) : MeasurePreserving (down c) volume volume :=
  (MeasurePreserving.id volume).prod (measurePreserving_sub_right volume (c : UnitAddCircle))

theorem Compress_mem_down {x y w h c : ℝ} {z : TwoTorus} :
    down c z ∈ rect x y w h ↔ z ∈ rect x (y + c) w h := by
  constructor
  · intro hz
    obtain ⟨p, q, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, e⟩ := exists_of_mem_rect hz
    have : z = pt p (q + c) := by rw [← Compress_up_down c z, e]; simp [up, pt]
    rw [this]
    exact pt_mem_rect h₁ h₂ (by linarith) (by linarith)
  · intro hz
    obtain ⟨p, q, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, rfl⟩ := exists_of_mem_rect hz
    have : down c (pt p q) = pt p (q - c) := by simp [down, pt]
    rw [this]
    exact pt_mem_rect h₁ h₂ (by linarith) (by linarith)

/-- The half turn moved up by `c`; other moves are unchanged. -/
def Compress_vtr (c : ℝ) : Move → Move
  | .half x y w h => .half x (y + c) w h
  | μ => μ

theorem Compress_vtr_map {μ : Move} (hμ : μ.IsHalf) (c : ℝ) (z : TwoTorus) :
    (Compress_vtr c μ).map z = up c (μ.map (down c z)) := by
  rcases μ with _ | ⟨x, y, w, h⟩ | _
  · exact (hμ : False).elim
  · show (Move.half x (y + c) w h).map z = _
    by_cases hz : z ∈ rect x (y + c) w h
    · simp only [Move.map, if_pos hz, if_pos (Compress_mem_down.2 hz)]
      have e : (2 * (y + c) + h : ℝ) = (2 * y + h) + c + c := by ring
      refine Prod.ext rfl ?_
      simp only [pt, up, down, e, AddCircle.coe_add, Prod.snd_sub]
      abel
    · simp only [Move.map, if_neg hz, if_neg (mt Compress_mem_down.1 hz)]
      exact (Compress_up_down c z).symm
  · exact (hμ : False).elim

theorem Compress_vtr_hv {μ : Move} (c : ℝ) (h : μ.IsHalf ∧ μ.Valid) :
    (Compress_vtr c μ).IsHalf ∧ (Compress_vtr c μ).Valid := by
  rcases μ with _ | ⟨x, y, w, h'⟩ | _
  · exact h.1.elim
  · exact h
  · exact h.1.elim

theorem Compress_vtr_half {μ : Move} (c : ℝ) (h : μ.IsHalf) : (Compress_vtr c μ).IsHalf := by
  rcases μ with _ | ⟨x, y, w, h'⟩ | _
  · exact h.elim
  · exact h
  · exact h.elim

theorem Compress_vtr_cost (c : ℝ) (μ : Move) : (Compress_vtr c μ).cost = μ.cost := by
  rcases μ <;> rfl

theorem Compress_compose_vtr {ms : List Move} (hh : ∀ μ ∈ ms, μ.IsHalf) (c : ℝ) (z : TwoTorus) :
    compose (ms.map (Compress_vtr c)) z = up c (compose ms (down c z)) := by
  induction ms generalizing z with
  | nil => exact (Compress_up_down c z).symm
  | cons μ ms ih =>
    rw [List.map_cons, compose_cons, compose_cons, Compress_vtr_map (hh μ List.mem_cons_self),
      ih (fun ν hν => hh ν (List.mem_cons_of_mem _ hν)), Compress_down_up]

/-! ## Repetition at a list of heights -/

/-- The sequence `ms` made at each of the heights `cs`, in order. -/
def Compress_rep (ms : List Move) (cs : List ℝ) : List Move :=
  cs.flatMap fun c => ms.map (Compress_vtr c)

theorem Compress_rep_local {ms : List Move} {x y w h b : ℝ}
    (hv : ∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) (hf : ∀ z ∉ closedRect x y w h, compose ms z = z)
    (hb : x + w ≤ b) (cs : List ℝ) : Compress_Local x b (Compress_rep ms cs) := by
  induction cs with
  | nil => exact fun _ _ => rfl
  | cons c cs ih =>
    apply Compress_Local.append _ ih
    intro z hz
    rw [Compress_compose_vtr (fun μ hμ => (hv μ hμ).1), hf, Compress_up_down]
    intro hm
    obtain ⟨u, v, ⟨hu, hu'⟩, _, he⟩ := exists_of_mem_closedRect hm
    exact hz ⟨u, ⟨hu, hu'.trans hb⟩, congrArg Prod.fst he.symm⟩

theorem Compress_rep_cost (ms : List Move) (cs : List ℝ) :
    totalCost (Compress_rep ms cs) = cs.length * totalCost ms := by
  induction cs with
  | nil => simp [Compress_rep, totalCost_nil]
  | cons c cs ih =>
    show totalCost (ms.map (Compress_vtr c) ++ Compress_rep ms cs) = _
    have e : Move.cost ∘ Compress_vtr c = Move.cost := funext (Compress_vtr_cost c)
    rw [totalCost_append, ih, List.length_cons]
    simp only [totalCost, List.map_map, e]
    push_cast
    ring

theorem Compress_rep_hv {ms : List Move} (hv : ∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) (cs : List ℝ) :
    ∀ μ ∈ Compress_rep ms cs, μ.IsHalf ∧ μ.Valid := by
  intro μ hμ
  obtain ⟨c, -, hμ'⟩ := List.mem_flatMap.1 hμ
  obtain ⟨ν, hν, rfl⟩ := List.mem_map.1 hμ'
  exact Compress_vtr_hv c (hv ν hν)

/-- The map `g` made at each of the heights `cs`, in order. -/
def Compress_fold (g : TwoTorus → TwoTorus) : List ℝ → TwoTorus → TwoTorus
  | [], z => z
  | c :: cs, z => Compress_fold g cs (up c (g (down c z)))

theorem Compress_rep_ae {ms : List Move} (hh : ∀ μ ∈ ms, μ.IsHalf) {g : TwoTorus → TwoTorus}
    (hg : ∀ᵐ z, compose ms z = g z) (cs : List ℝ) :
    ∀ᵐ z, compose (Compress_rep ms cs) z = Compress_fold g cs z := by
  induction cs with
  | nil => exact ae_of_all _ fun _ => rfl
  | cons c cs ih =>
    have hv : ∀ μ ∈ ms.map (Compress_vtr c), μ.IsHalf := by
      intro μ hμ
      obtain ⟨ν, hν, rfl⟩ := List.mem_map.1 hμ
      exact Compress_vtr_half c (hh ν hν)
    have hr : ∀ μ ∈ Compress_rep ms cs, μ.IsHalf := by
      intro μ hμ
      obtain ⟨c', -, hμ'⟩ := List.mem_flatMap.1 hμ
      obtain ⟨ν, hν, rfl⟩ := List.mem_map.1 hμ'
      exact Compress_vtr_half c' (hh ν hν)
    have h₁ : compose (ms.map (Compress_vtr c)) =ᵐ[volume] fun z => up c (g (down c z)) := by
      have := (Compress_down_mp c).quasiMeasurePreserving.ae_eq_comp hg
      filter_upwards [this] with z hz
      simp only [Function.comp_apply] at hz
      rw [Compress_compose_vtr hh, hz]
    have key := ae_comp3 (f₃ := id) (g₃ := id) (measurePreserving_compose hv)
      (measurePreserving_compose hr) h₁ ih Filter.EventuallyEq.rfl
    filter_upwards [key] with z hz
    simp only [Function.comp_apply, id_eq] at hz
    show compose (ms.map (Compress_vtr c) ++ Compress_rep ms cs) z = _
    rw [compose_append, hz]
    rfl

theorem Compress_fold_out {g : TwoTorus → TwoTorus} {U : Set TwoTorus}
    (hfix : ∀ z ∉ U, g z = z) (cs : List ℝ) (z : TwoTorus) (hz : ∀ c ∈ cs, down c z ∉ U) :
    Compress_fold g cs z = z := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show Compress_fold g cs (up c (g (down c z))) = z
    rw [hfix _ (hz c List.mem_cons_self), Compress_up_down]
    exact ih fun c' h => hz c' (List.mem_cons_of_mem _ h)

theorem Compress_fold_in {g : TwoTorus → TwoTorus} {U : Set TwoTorus}
    (hfix : ∀ z ∉ U, g z = z) (hmap : ∀ z ∈ U, g z ∈ U) {cs : List ℝ}
    (hp : cs.Pairwise fun c c' => ∀ z, down c z ∈ U → down c' z ∉ U) {c : ℝ} (hc : c ∈ cs)
    {z : TwoTorus} (hz : down c z ∈ U) : Compress_fold g cs z = up c (g (down c z)) := by
  induction cs with
  | nil => simp at hc
  | cons c₀ cs ih =>
    rw [List.pairwise_cons] at hp
    show Compress_fold g cs (up c₀ (g (down c₀ z))) = _
    rcases List.mem_cons.1 hc with rfl | hc'
    · refine Compress_fold_out hfix cs _ fun c' hc' => ?_
      exact hp.1 c' hc' _ (by rw [Compress_down_up]; exact hmap _ hz)
    · have h0 : down c₀ z ∉ U := fun h => hp.1 c hc' z h hz
      rw [hfix _ h0, Compress_up_down]
      exact ih hp.2 hc'

/-! ## The vertical exchange -/

theorem Compress_down_down (s s' : ℝ) (z : TwoTorus) : down s (down s' z) = down (s + s') z := by
  refine Prod.ext rfl ?_
  simp only [down, AddCircle.coe_add]
  abel

theorem Compress_shift_shift (α β s s' : ℝ) (z : TwoTorus) :
    (Move.shift α β s).map ((Move.shift α β s').map z) = (Move.shift α β (s + s')).map z := by
  by_cases hz : z ∈ column α β
  · have h' : down s' z ∈ column α β := hz
    simp only [Move.map, hz, h', ↓reduceIte, Compress_down_down]
  · simp only [Move.map, hz, ↓reduceIte]

/-- A vertical exchange across `Y_i` at offset `θ` is, up to a multiple of `H`, the conjugate of its
inner moves by the move of the part of the torus to the right of `Y_i` down by `θ`. -/
theorem Compress_vexch (H θ : ℝ) (edge : Fin 2 → ℝ) (i : Fin 2) (inner : List Move)
    (z : TwoTorus) : ∃ j : ℤ, compose (VStep.moves H edge (.vexch i θ inner)) z =
      up (j * H) ((Move.shift (edge i) 1 (-θ)).map
        (compose inner ((Move.shift (edge i) 1 θ).map z))) := by
  have e : compose (VStep.moves H edge (.vexch i θ inner)) z =
      (Move.shift (edge i) 1 (H - θ)).map (compose inner ((Move.shift (edge i) 1 θ).map z)) := by
    simp only [VStep.moves, compose_cons, compose_append]
    rfl
  rw [e, sub_eq_add_neg, ← Compress_shift_shift]
  generalize (Move.shift (edge i) 1 (-θ)).map (compose inner ((Move.shift (edge i) 1 θ).map z)) = v
  by_cases hv : v ∈ column (edge i) 1
  · refine ⟨-1, ?_⟩
    simp only [Move.map, if_pos hv]
    refine Prod.ext rfl ?_
    simp [up, down, sub_eq_add_neg]
  · refine ⟨0, ?_⟩
    simp only [Move.map, if_neg hv]
    simp [up]

/-! ## The parameters of Section 3.4 -/

section Par

variable (k t : ℕ)

theorem Compress_w_pos : 0 < Par.w k t / 2 := by
  simp only [Par.w, Par.rho, Par.H, Par.K, Par.m]
  positivity

theorem Compress_H : Par.H k t = 2 ^ (2 * k + 25) * (Par.w k t / 2) := by
  simp only [Par.w, Par.rho, Par.H, Par.K, Par.m]
  field_simp
  ring

theorem Compress_rho : Par.rho k t = 2 ^ (k + 25) * (Par.w k t / 2) := by
  simp only [Par.w, Par.rho, Par.H, Par.K, Par.m]
  field_simp
  ring

theorem Compress_N : ((2 ^ t * 2 ^ k : ℕ) : ℝ) * Par.H k t = 1 := by
  simp only [Par.H, Par.m]
  push_cast
  field_simp
  rw [← mul_pow]
  norm_num

theorem Compress_clog_le {k : ℕ} (hk : 2 ≤ k) : Nat.clog 2 (400 * Par.Lambda k) ≤ k + 12 := by
  rw [Nat.clog_le_iff_le_pow (by norm_num), Par.Lambda]
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih => rw [pow_succ]; omega

/-- `g ≤ r / 4096`. -/
theorem Compress_g_le {k : ℕ} (hk : 2 ≤ k) : Par.g k t ≤ Par.rho k t / 2 / 4096 := by
  rw [Compress_rho, Par.g]
  have h₁ : (2 : ℝ) ^ Nat.clog 2 (400 * Par.Lambda k) ≤ 2 ^ (k + 12) :=
    pow_le_pow_right₀ (by norm_num) (Compress_clog_le hk)
  have h₂ := Compress_w_pos k t
  have h₃ : (2 : ℝ) ^ (k + 25) = 2 ^ (k + 12) * 2 ^ 13 := by rw [← pow_add]
  rw [h₃]
  nlinarith

/-- `2 s² / h = 2^15 w'`, with `s = r/32` and `h = H/2`. -/
theorem Compress_s_sq : 2 * (Par.rho k t / 2 / 32) ^ 2 / (Par.H k t / 2) =
    2 ^ 15 * (Par.w k t / 2) := by
  rw [Compress_rho, Compress_H]
  have := Compress_w_pos k t
  field_simp
  ring

/-- `2^15 w' ≤ 4 g`. -/
theorem Compress_four_g : 2 ^ 15 * (Par.w k t / 2) ≤ 4 * Par.g k t := by
  rw [Par.g]
  have h₁ : 13 ≤ Nat.clog 2 (400 * Par.Lambda k) := by
    by_contra h
    have := (Nat.clog_le_iff_le_pow (b := 2) (by norm_num)).1 (by omega : Nat.clog 2 (400 * Par.Lambda k) ≤ 12)
    simp only [Par.Lambda] at this
    omega
  have h₂ : (2 : ℝ) ^ 13 ≤ 2 ^ Nat.clog 2 (400 * Par.Lambda k) := pow_le_pow_right₀ (by norm_num) h₁
  have := Compress_w_pos k t
  nlinarith

end Par

/-! ## The direct case: exchanging two columns on `ℛ` by Lemma 2.1 -/

theorem Compress_mem_rect {x y w h : ℝ} (hx : 0 ≤ x) (hxw : x + w ≤ 1) (hy : 0 ≤ y)
    (hyh : y + h ≤ 1) {z : TwoTorus} :
    z ∈ rect x y w h ↔ (x < rep z.1 ∧ rep z.1 < x + w) ∧ y < rep z.2 ∧ rep z.2 < y + h := by
  constructor
  · intro hz
    obtain ⟨p, q, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, rfl⟩ := exists_of_mem_rect hz
    simp only [pt]
    rw [rep_coe_of_mem ⟨by linarith, by linarith⟩, rep_coe_of_mem ⟨by linarith, by linarith⟩]
    exact ⟨⟨h₁, h₂⟩, h₃, h₄⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    rw [show z = pt (rep z.1) (rep z.2) from Prod.ext (coe_rep _).symm (coe_rep _).symm]
    exact pt_mem_rect h₁ h₂ h₃ h₄

/-- The `k`-th band `(H/4 + k e, H/4 + (k + 1) e)`, `k mod 2M < M`, lies in `ℛ`. -/
theorem Compress_piece_R {H e v : ℝ} {M k : ℕ} (he : 0 < e) (hM : 1 ≤ M) (hHe : H = 2 * M * e)
    (hk : k % (2 * M) < M) (h₁ : H / 4 + k * e < v) (h₂ : v < H / 4 + k * e + e) :
    1 / 4 ≤ Int.fract (v / H) ∧ Int.fract (v / H) < 3 / 4 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hH : 0 < H := by rw [hHe]; positivity
  obtain ⟨q, rr, hkq, hrr⟩ : ∃ q rr : ℕ, k = rr + 2 * M * q ∧ rr < M :=
    ⟨k / (2 * M), k % (2 * M), (Nat.mod_add_div k (2 * M)).symm, hk⟩
  have hkR : (k : ℝ) = rr + 2 * M * q := by rw [hkq]; push_cast; ring
  have hrrR : (rr : ℝ) + 1 ≤ M := by exact_mod_cast hrr
  have l₁ : ((q : ℝ) + 1 / 4) * H < v := by
    rw [hkR, hHe] at h₁; rw [hHe]; nlinarith [mul_nonneg (Nat.cast_nonneg rr) he.le]
  have l₂ : v < ((q : ℝ) + 3 / 4) * H := by
    rw [hkR, hHe] at h₂; rw [hHe]; nlinarith [mul_le_mul_of_nonneg_right hrrR he.le]
  have hf : Int.fract (v / H) = v / H - q := by
    rw [Int.fract_eq_iff]
    refine ⟨?_, ?_, (q : ℤ), by push_cast; ring⟩
    · rw [sub_nonneg, le_div_iff₀ hH]; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hH]; linarith
  rw [hf]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hH]; linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hH]; linarith

theorem Compress_piece_top {H e : ℝ} {M N k : ℕ} (he : 0 < e) (hHe : H = 2 * M * e)
    (hN : (N : ℝ) * H = 1) (hk : k < 2 * M * N) (hkm : k % (2 * M) < M) :
    H / 4 + k * e + e ≤ 1 := by
  obtain ⟨q, rr, hkq, hrr⟩ : ∃ q rr : ℕ, k = rr + 2 * M * q ∧ rr < M :=
    ⟨k / (2 * M), k % (2 * M), (Nat.mod_add_div k (2 * M)).symm, hkm⟩
  have hq : q + 1 ≤ N := by
    by_contra h
    have := Nat.mul_le_mul_left (2 * M) (show N ≤ q by omega)
    omega
  have hkR : (k : ℝ) = rr + 2 * M * q := by rw [hkq]; push_cast; ring
  have hrrR : (rr : ℝ) + 1 ≤ M := by exact_mod_cast hrr
  have hqR : (q : ℝ) + 1 ≤ N := by exact_mod_cast hq
  have hMe : 0 ≤ (M : ℝ) * e := by positivity
  rw [hkR]
  rw [hHe] at hN ⊢
  nlinarith [mul_le_mul_of_nonneg_right hrrR he.le, mul_le_mul_of_nonneg_left hqR hMe]

/-- A height in `ℛ` off the lines `H/4 + k e` lies in a band `k` with `k mod 2M < M`. -/
theorem Compress_cover {H e v : ℝ} {M N : ℕ} (he : 0 < e) (hM : 1 ≤ M) (hHe : H = 2 * M * e)
    (hN : (N : ℝ) * H = 1) (hv₀ : 0 ≤ v) (hv₁ : v < 1)
    (hR : 1 / 4 ≤ Int.fract (v / H) ∧ Int.fract (v / H) < 3 / 4)
    (hL : ∀ k : ℕ, k ≤ 2 * M * N → v ≠ H / 4 + k * e) :
    ∃ k : ℕ, k < 2 * M * N ∧ k % (2 * M) < M ∧ H / 4 + k * e < v ∧ v < H / 4 + k * e + e := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hH : 0 < H := by rw [hHe]; positivity
  have hJ0 : 0 ≤ ⌊v / H⌋ := Int.floor_nonneg.2 (div_nonneg hv₀ hH.le)
  have hJN : ⌊v / H⌋ < (N : ℤ) :=
    Int.floor_lt.2 (by push_cast; rw [div_lt_iff₀ hH]; linarith)
  obtain ⟨jn, hjnZ⟩ : ∃ jn : ℕ, (jn : ℤ) = ⌊v / H⌋ := ⟨_, Int.toNat_of_nonneg hJ0⟩
  have hjnR : (jn : ℝ) = (⌊v / H⌋ : ℝ) := by exact_mod_cast hjnZ
  have hjnN : jn + 1 ≤ N := by omega
  have hvj : v = H * (jn + Int.fract (v / H)) := by
    rw [hjnR, ← Int.self_sub_floor]
    field_simp
    ring
  obtain ⟨y, hy⟩ : ∃ y, y = 2 * M * (Int.fract (v / H) - 1 / 4) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; exact mul_nonneg (by positivity) (by linarith [hR.1])
  have hyM : y < M := by rw [hy]; nlinarith [hR.2]
  have hrr : ⌊y⌋₊ < M := (Nat.floor_lt hy0).2 (by exact_mod_cast hyM)
  have hr₁ : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have hr₂ : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have hk : ⌊y⌋₊ + 2 * M * jn < 2 * M * N := by
    have := Nat.mul_le_mul_left (2 * M) hjnN
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have key : v - (H / 4 + ((⌊y⌋₊ + 2 * M * jn : ℕ) : ℝ) * e) = e * (y - ⌊y⌋₊) := by
    push_cast
    linear_combination hvj - e * hy + ((jn : ℝ) + Int.fract (v / H) - 1 / 4) * hHe
  have k₁ : 0 ≤ e * (y - ⌊y⌋₊) := mul_nonneg he.le (by linarith)
  have k₂ : e * (y - ⌊y⌋₊) < e := by nlinarith
  refine ⟨⌊y⌋₊ + 2 * M * jn, hk, ?_, ?_, by linarith⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact hrr
  · exact lt_of_le_of_ne (by linarith) fun h => hL _ hk.le h.symm

theorem Compress_swap_symm {E : Set TwoTorus} {a b d : ℝ} (h : b + d ≤ a) (z : TwoTorus) :
    swapColumns E a b d z = swapColumns E b a d z := by
  unfold swapColumns
  by_cases h₁ : z ∈ E ∧ a < rep z.1 ∧ rep z.1 < a + d
  · have h₂ : ¬ (z ∈ E ∧ b < rep z.1 ∧ rep z.1 < b + d) := fun h₂ => by linarith [h₁.2.1, h₂.2.2]
    rw [if_pos h₁, if_neg h₂, if_pos h₁, ← neg_sub a b, AddCircle.coe_neg, ← sub_eq_add_neg]
  · rw [if_neg h₁]
    by_cases h₂ : z ∈ E ∧ b < rep z.1 ∧ rep z.1 < b + d
    · rw [if_pos h₂, if_pos h₂, ← neg_sub a b, AddCircle.coe_neg, sub_neg_eq_add]
    · rw [if_neg h₂, if_neg h₂, if_neg h₁]

/-- The columns `(b, b + d)` and `(a, a + d)` are exchanged on `ℛ` by Lemma 2.1, applied to the
rectangles of height `e` of the bands of `ℛ`, at cost `2MN · 20 d (a - b)`. -/
theorem Compress_swapcol {H e b a d : ℝ} {M N : ℕ} (he : 0 < e) (hed : e ≤ d) (hdX : d ≤ a - b)
    (hb : 0 ≤ b) (ha : a + d ≤ 1) (hM : 1 ≤ M) (hHe : H = 2 * M * e) (hN : (N : ℝ) * H = 1) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧
      totalCost ms ≤ 2 * M * N * (20 * d * (a - b)) ∧
      Compress_Local b (a + d) ms ∧
      ∀ᵐ z, compose ms z = swapColumns (rowsR H) b a d z := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hH : 0 < H := by rw [hHe]; positivity
  obtain ⟨ms₀, hv, hc, hf, hae⟩ :=
    (lemma_2_1 b (H / 4) d e (a - b) (by linarith) he hed hdX (by linarith)).1
  rw [show b + (a - b) = a by ring] at hae
  set R₀ := rect b (H / 4) d e
  set R₁ := rect a (H / 4) d e
  set ks := (List.range (2 * M * N)).filter fun k => k % (2 * M) < M
  have hks : ∀ k ∈ ks, k < 2 * M * N ∧ k % (2 * M) < M := by
    intro k hk
    simpa [ks] using hk
  have hpiece : ∀ x, 0 ≤ x → x + d ≤ 1 → ∀ k ∈ ks, ∀ z, down ((k : ℝ) * e) z ∈ rect x (H / 4) d e ↔
      (x < rep z.1 ∧ rep z.1 < x + d) ∧ H / 4 + k * e < rep z.2 ∧ rep z.2 < H / 4 + k * e + e :=
    fun x hx hxd k hk z => Compress_mem_down.trans (Compress_mem_rect hx hxd
      (add_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg k) he.le))
      (Compress_piece_top he hHe hN (hks k hk).1 (hks k hk).2))
  have hfix : ∀ z ∉ R₀ ∪ R₁, exchange R₀ R₁ (pt (a - b) 0) z = z :=
    fun z h => ex_none (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h'))
  have hmap : ∀ z ∈ R₀ ∪ R₁, exchange R₀ R₁ (pt (a - b) 0) z ∈ R₀ ∪ R₁ := by
    intro z hz
    by_cases h0 : z ∈ R₀
    · rw [ex_left h0]
      right
      have := add_mem_rect (a - b) h0
      rwa [show b + (a - b) = a by ring] at this
    · rw [ex_right h0 (hz.resolve_left h0)]
      left
      have := sub_mem_rect (a - b) (hz.resolve_left h0)
      rwa [show a - (a - b) = b by ring] at this
  have hpair : (ks.map fun k : ℕ => (k : ℝ) * e).Pairwise
      fun c c' => ∀ z, down c z ∈ R₀ ∪ R₁ → down c' z ∉ R₀ ∪ R₁ := by
    refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ (List.nodup_range.filter _))
    intro k k' hk hk' hne z h h'
    have yb : ∀ j ∈ ks, down ((j : ℝ) * e) z ∈ R₀ ∪ R₁ →
        H / 4 + j * e < rep z.2 ∧ rep z.2 < H / 4 + j * e + e := by
      intro j hj hz'
      rcases hz' with hz' | hz'
      · exact ((hpiece b hb (by linarith) j hj z).1 hz').2
      · exact ((hpiece a (by linarith) ha j hj z).1 hz').2
    obtain ⟨y₁, y₂⟩ := yb k hk h
    obtain ⟨y₃, y₄⟩ := yb k' hk' h'
    have c₁ : (k : ℝ) < k' + 1 :=
      lt_of_mul_lt_mul_right (by linarith : (k : ℝ) * e < (k' + 1) * e) he.le
    have c₂ : (k' : ℝ) < k + 1 :=
      lt_of_mul_lt_mul_right (by linarith : (k' : ℝ) * e < (k + 1) * e) he.le
    have : k < k' + 1 := by exact_mod_cast c₁
    have : k' < k + 1 := by exact_mod_cast c₂
    exact hne (by omega)
  refine ⟨Compress_rep ms₀ (ks.map fun k : ℕ => (k : ℝ) * e), Compress_rep_hv hv _, ?_,
    Compress_rep_local hv hf (by linarith) _, ?_⟩
  · rw [Compress_rep_cost, List.length_map]
    have hl : (ks.length : ℝ) ≤ 2 * M * N := by
      have : ks.length ≤ 2 * M * N := (List.length_filter_le _ _).trans (by simp)
      exact_mod_cast this
    have hX : 0 ≤ 20 * d * (a - b) := by nlinarith
    calc (ks.length : ℝ) * totalCost ms₀ ≤ ks.length * (20 * d * (a - b)) :=
          mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
      _ ≤ 2 * M * N * (20 * d * (a - b)) := mul_le_mul_of_nonneg_right hl hX
  · have hg := Compress_rep_ae (fun μ h => (hv μ h).1) hae (ks.map fun k : ℕ => (k : ℝ) * e)
    have hL : ∀ᵐ z : TwoTorus, ∀ k : ℕ, k ≤ 2 * M * N → rep z.2 ≠ H / 4 + k * e := by
      refine ae_iff.2 (measure_mono_null ?_ (volume_lines Set.finite_empty
        ((Set.finite_Iic (2 * M * N)).image fun k : ℕ => ((H / 4 + k * e : ℝ) : UnitAddCircle))))
      intro z hz
      simp only [mem_setOf_eq] at hz
      push Not at hz
      obtain ⟨k, hk, e'⟩ := hz
      exact Or.inr ⟨k, hk, show ((H / 4 + k * e : ℝ) : UnitAddCircle) = z.2 by rw [← e', coe_rep]⟩
    filter_upwards [hg, hL] with z hz hzL
    rw [hz]
    have hv₀ := rep_mem z.2
    by_cases h1 : z ∈ rowsR H ∧ b < rep z.1 ∧ rep z.1 < b + d
    · obtain ⟨k, hk₁, hk₂, hk₃, hk₄⟩ := Compress_cover he hM hHe hN hv₀.1 hv₀.2 h1.1 hzL
      have hk : k ∈ ks := by simp [ks, hk₁, hk₂]
      have hd0 : down ((k : ℝ) * e) z ∈ R₀ := (hpiece b hb (by linarith) k hk z).2 ⟨h1.2, hk₃, hk₄⟩
      rw [Compress_fold_in hfix hmap hpair (List.mem_map_of_mem hk) (Or.inl hd0), ex_left hd0,
        Compress_up_add]
      unfold swapColumns
      rw [if_pos h1]
      exact Prod.ext rfl (by simp [pt])
    by_cases h2 : z ∈ rowsR H ∧ a < rep z.1 ∧ rep z.1 < a + d
    · obtain ⟨k, hk₁, hk₂, hk₃, hk₄⟩ := Compress_cover he hM hHe hN hv₀.1 hv₀.2 h2.1 hzL
      have hk : k ∈ ks := by simp [ks, hk₁, hk₂]
      have hd1 : down ((k : ℝ) * e) z ∈ R₁ := (hpiece a (by linarith) ha k hk z).2 ⟨h2.2, hk₃, hk₄⟩
      have hn0 : down ((k : ℝ) * e) z ∉ R₀ := fun h => by
        have := ((hpiece b hb (by linarith) k hk z).1 h).1
        linarith [h2.2.1]
      rw [Compress_fold_in hfix hmap hpair (List.mem_map_of_mem hk) (Or.inr hd1), ex_right hn0 hd1,
        Compress_up_sub]
      unfold swapColumns
      rw [if_neg h1, if_pos h2]
      exact Prod.ext rfl (by simp [pt])
    rw [Compress_fold_out hfix _ z ?_]
    · unfold swapColumns
      rw [if_neg h1, if_neg h2]
    · intro c hc hU
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
      rcases hU with hU | hU
      · obtain ⟨hx, hy₁, hy₂⟩ := (hpiece b hb (by linarith) k hk z).1 hU
        exact h1 ⟨Compress_piece_R he hM hHe (hks k hk).2 hy₁ hy₂, hx⟩
      · obtain ⟨hx, hy₁, hy₂⟩ := (hpiece a (by linarith) ha k hk z).1 hU
        exact h2 ⟨Compress_piece_R he hM hHe (hks k hk).2 hy₁ hy₂, hx⟩

end TwoThirds
