import TwoThirds.CompressPack

/-!
# Lemma 3.2, the packing by vertical exchanges (`.tex` lines 355, 366)

* The shift of a column preserves area (`Compress_shift_mp`), so a vertical exchange realizes,
  modulo `H` and almost everywhere, the conjugate of the map of its inner moves by the shift of
  the part of the torus to the right of `Y` (`Compress_vexch_EqH`).
* The conjugate of an exchange across `Y` by that shift is again an exchange, of the left tiles at
  height `y` with the right tiles at height `y - θ` (`Compress_conj_ex`); this is the reading of the
  vertical exchange of `.tex` line 355.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column)

theorem Compress_column_meas (α β : ℝ) : MeasurableSet (column α β) := by
  have h : column α β = Prod.fst ⁻¹' ((fun t : ℝ => (t : UnitAddCircle)) '' Icc α β) := by
    ext z
    simp only [column, mem_setOf_eq, mem_preimage, mem_image]
  have hc : Continuous (fun t : ℝ => (t : UnitAddCircle)) := AddCircle.continuous_mk' 1
  rw [h]
  exact measurable_fst (isCompact_Icc.image hc).isClosed.measurableSet

open scoped Classical in
/-- The shift of a column preserves area. -/
theorem Compress_shift_mp (α β θ : ℝ) : MeasurePreserving (Move.shift α β θ).map volume volume := by
  have hC := Compress_column_meas α β
  have hmeas : Measurable (Move.shift α β θ).map :=
    Measurable.ite hC (Compress_down_mp θ).measurable measurable_id'
  refine ⟨hmeas, ?_⟩
  ext A hA
  have e : (Move.shift α β θ).map ⁻¹' A = down θ ⁻¹' (A ∩ column α β) ∪ A \ column α β := by
    ext z
    have hd : down θ z ∈ column α β ↔ z ∈ column α β := Iff.rfl
    by_cases hz : z ∈ column α β
    · have h1 : (Move.shift α β θ).map z = down θ z := if_pos hz
      simp only [mem_preimage, h1, mem_union, mem_inter_iff, mem_sdiff, hd, hz, and_true,
        not_true_eq_false, and_false, or_false]
    · have h1 : (Move.shift α β θ).map z = z := if_neg hz
      simp only [mem_preimage, h1, mem_union, mem_inter_iff, mem_sdiff, hd, hz, and_false,
        not_false_eq_true, and_true, false_or]
  rw [Measure.map_apply hmeas hA, e,
    measure_union (Set.disjoint_left.2 fun z h1 h2 => h2.2 h1.2) (hA.diff hC),
    (Compress_down_mp θ).measure_preimage (hA.inter hC).nullMeasurableSet,
    measure_inter_add_sdiff A hC]

/-- A vertical exchange realizes, modulo `H` and almost everywhere, the conjugate of the map of its
inner moves by the shift of the part of the torus to the right of `Y_i`. -/
theorem Compress_vexch_EqH (H θ : ℝ) (edge : Fin 2 → ℝ) (i : Fin 2) {inner : List Move}
    {f : TwoTorus → TwoTorus} (hf : ∀ᵐ z, compose inner z = f z) :
    Compress_EqH H (compose (VStep.moves H edge (.vexch i θ inner)))
      (fun z => (Move.shift (edge i) 1 (-θ)).map (f ((Move.shift (edge i) 1 θ).map z))) := by
  filter_upwards [(Compress_shift_mp (edge i) 1 θ).quasiMeasurePreserving.ae hf] with z hz
  obtain ⟨j, hj⟩ := Compress_vexch H θ edge i inner z
  exact ⟨j, by rw [hj, hz]⟩

/-- The conjugate by the shift of an exchange of tiles `A` left of the column `[α, 1]` with tiles
`A'` in it is the exchange of `A` with the tiles `A'` moved up by `θ` (`.tex` line 355). -/
theorem Compress_conj_ex {α θ : ℝ} {A A' : Set TwoTorus} {v : TwoTorus}
    (hA : ∀ z ∈ A, z ∉ column α 1) (hA' : ∀ z ∈ A', z ∈ column α 1)
    (hv : ∀ z ∈ A, z + v ∈ A') (hv' : ∀ z ∈ A', z - v ∈ A) (z : TwoTorus) :
    (Move.shift α 1 (-θ)).map (exchange A A' v ((Move.shift α 1 θ).map z)) =
      exchange A {w | down θ w ∈ A'} (v + ((0 : UnitAddCircle), (θ : UnitAddCircle))) z := by
  by_cases h1 : z ∈ A
  · have hz : z ∉ column α 1 := hA z h1
    have e1 : (Move.shift α 1 θ).map z = z := if_neg hz
    have e2 : (Move.shift α 1 (-θ)).map (z + v) = down (-θ) (z + v) := if_pos (hA' _ (hv z h1))
    rw [e1, ex_left h1, e2, ex_left h1]
    refine Prod.ext ?_ ?_ <;> simp [down]
    abel
  by_cases h2 : down θ z ∈ A'
  · have hz : z ∈ column α 1 := hA' (down θ z) h2
    have e1 : (Move.shift α 1 θ).map z = down θ z := if_pos hz
    have hn : down θ z ∉ A := fun h => hA _ h hz
    have e2 : (Move.shift α 1 (-θ)).map (down θ z - v) = down θ z - v :=
      if_neg (hA _ (hv' _ h2))
    rw [e1, ex_right hn h2, e2, ex_right h1 (show z ∈ {w | down θ w ∈ A'} from h2)]
    refine Prod.ext ?_ ?_ <;> simp [down]
    abel
  · rw [ex_none h1 (show z ∉ {w | down θ w ∈ A'} from h2)]
    by_cases hz : z ∈ column α 1
    · have e1 : (Move.shift α 1 θ).map z = down θ z := if_pos hz
      have hn : down θ z ∉ A := fun h => hA _ h hz
      have e2 : (Move.shift α 1 (-θ)).map (down θ z) = down (-θ) (down θ z) := if_pos hz
      rw [e1, ex_none hn h2, e2, Compress_down_down]
      simp [down]
    · have e1 : (Move.shift α 1 θ).map z = z := if_neg hz
      have e2 : (Move.shift α 1 (-θ)).map z = z := if_neg hz
      rw [e1, ex_none h1 (fun h => hz (hA' _ h)), e2]

/-! ## Rows of exchanges by Lemma 2.1 -/

/-- The rectangles `rect b (y₀ + k t) w t`, `k ∈ ks`. -/
def Compress_rows (b w y₀ t : ℝ) (ks : List ℕ) : Set TwoTorus :=
  {z | ∃ k ∈ ks, z ∈ rect b (y₀ + k * t) w t}

/-- The rows `Compress_rows b w y₀ t ks` and their translates by `X` are exchanged by Lemma 2.1,
applied at each height `k t`, at cost `|ks| · 20 w X`. -/
theorem Compress_rows_ex {b X w t y₀ : ℝ} {ks : List ℕ} (hnd : ks.Nodup) (ht : 0 < t)
    (htw : t ≤ w) (hwX : w ≤ X) (hb : 0 ≤ b) (hX : b + X + w ≤ 1) (hy₀ : 0 ≤ y₀)
    (htop : ∀ k ∈ ks, y₀ + k * t + t ≤ 1) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ ks.length * (20 * w * X) ∧
      Compress_Local b (b + X + w) ms ∧
      ∀ᵐ z, compose ms z = exchange (Compress_rows b w y₀ t ks) (Compress_rows (b + X) w y₀ t ks)
        (pt X 0) z := by
  obtain ⟨ms₀, hv, hc, hf, hae⟩ := (lemma_2_1 b y₀ w t X (by linarith) ht htw hwX (by linarith)).1
  set R₀ := rect b y₀ w t
  set R₁ := rect (b + X) y₀ w t
  have hpiece : ∀ x, 0 ≤ x → x + w ≤ 1 → ∀ k ∈ ks, ∀ z,
      (down ((k : ℝ) * t) z ∈ rect x y₀ w t ↔ z ∈ rect x (y₀ + k * t) w t) ∧
      (z ∈ rect x (y₀ + k * t) w t ↔
        (x < rep z.1 ∧ rep z.1 < x + w) ∧ y₀ + k * t < rep z.2 ∧ rep z.2 < y₀ + k * t + t) :=
    fun x hx hxw k hk z => ⟨Compress_mem_down, Compress_mem_rect hx hxw
      (add_nonneg hy₀ (mul_nonneg (Nat.cast_nonneg k) ht.le)) (htop k hk)⟩
  have p₀ := hpiece b hb (by linarith)
  have p₁ := hpiece (b + X) (by linarith) hX
  have hfix : ∀ z ∉ R₀ ∪ R₁, exchange R₀ R₁ (pt X 0) z = z :=
    fun z h => ex_none (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h'))
  have hmap : ∀ z ∈ R₀ ∪ R₁, exchange R₀ R₁ (pt X 0) z ∈ R₀ ∪ R₁ := by
    intro z hz
    by_cases h0 : z ∈ R₀
    · rw [ex_left h0]
      exact Or.inr (add_mem_rect X h0)
    · rw [ex_right h0 (hz.resolve_left h0)]
      left
      have := sub_mem_rect X (hz.resolve_left h0)
      rwa [show b + X - X = b by ring] at this
  have yb : ∀ z, ∀ j ∈ ks, down ((j : ℝ) * t) z ∈ R₀ ∪ R₁ →
      y₀ + j * t < rep z.2 ∧ rep z.2 < y₀ + j * t + t := by
    intro z j hj hz
    rcases hz with hz | hz
    · exact ((p₀ j hj z).2.1 ((p₀ j hj z).1.1 hz)).2
    · exact ((p₁ j hj z).2.1 ((p₁ j hj z).1.1 hz)).2
  have hpair : (ks.map fun k : ℕ => (k : ℝ) * t).Pairwise
      fun c c' => ∀ z, down c z ∈ R₀ ∪ R₁ → down c' z ∉ R₀ ∪ R₁ := by
    refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ hnd)
    intro k k' hk hk' hne z h h'
    obtain ⟨y₁, y₂⟩ := yb z k hk h
    obtain ⟨y₃, y₄⟩ := yb z k' hk' h'
    have c₁ : (k : ℝ) < k' + 1 :=
      lt_of_mul_lt_mul_right (by linarith : (k : ℝ) * t < (k' + 1) * t) ht.le
    have c₂ : (k' : ℝ) < k + 1 :=
      lt_of_mul_lt_mul_right (by linarith : (k' : ℝ) * t < (k + 1) * t) ht.le
    have : k < k' + 1 := by exact_mod_cast c₁
    have : k' < k + 1 := by exact_mod_cast c₂
    exact hne (by omega)
  have hg := Compress_rep_ae (fun μ h => (hv μ h).1) hae (ks.map fun k : ℕ => (k : ℝ) * t)
  refine ⟨Compress_rep ms₀ (ks.map fun k : ℕ => (k : ℝ) * t), Compress_rep_hv hv _, ?_,
    Compress_rep_local hv hf (by linarith) _, ?_⟩
  · rw [Compress_rep_cost, List.length_map]
    exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  · filter_upwards [hg] with z hz
    rw [hz]
    by_cases h1 : z ∈ Compress_rows b w y₀ t ks
    · obtain ⟨k, hk, hzk⟩ := id h1
      have hd0 : down ((k : ℝ) * t) z ∈ R₀ := (p₀ k hk z).1.2 hzk
      rw [Compress_fold_in hfix hmap hpair (List.mem_map_of_mem hk) (Or.inl hd0), ex_left hd0,
        Compress_up_add, ex_left h1]
    by_cases h2 : z ∈ Compress_rows (b + X) w y₀ t ks
    · obtain ⟨k, hk, hzk⟩ := id h2
      have hd1 : down ((k : ℝ) * t) z ∈ R₁ := (p₁ k hk z).1.2 hzk
      have hn0 : down ((k : ℝ) * t) z ∉ R₀ := fun h' => by
        have a1 := ((p₀ k hk z).2.1 ((p₀ k hk z).1.1 h')).1
        have a2 := ((p₁ k hk z).2.1 hzk).1
        linarith [a1.2, a2.1]
      rw [Compress_fold_in hfix hmap hpair (List.mem_map_of_mem hk) (Or.inr hd1), ex_right hn0 hd1,
        Compress_up_sub, ex_right h1 h2]
    rw [Compress_fold_out hfix _ z ?_, ex_none h1 h2]
    intro c hc hU
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
    rcases hU with hU | hU
    · exact h1 ⟨k, hk, (p₀ k hk z).1.1 hU⟩
    · exact h2 ⟨k, hk, (p₁ k hk z).1.1 hU⟩

/-- An exchange of sets invariant under `up c` commutes with `up c`. -/
theorem Compress_ex_up {P Q : Set TwoTorus} {c : ℝ} (hP : ∀ w, up c w ∈ P ↔ w ∈ P)
    (hQ : ∀ w, up c w ∈ Q ↔ w ∈ Q) (v w : TwoTorus) :
    exchange P Q v (up c w) = up c (exchange P Q v w) := by
  by_cases h1 : w ∈ P
  · rw [ex_left ((hP w).2 h1), ex_left h1]
    refine Prod.ext rfl ?_
    simp only [up, Prod.snd_add]
    abel
  by_cases h2 : w ∈ Q
  · rw [ex_right (mt (hP w).1 h1) ((hQ w).2 h2), ex_right h1 h2]
    refine Prod.ext rfl ?_
    simp only [up, Prod.snd_sub]
    abel
  · rw [ex_none (mt (hP w).1 h1) (mt (hQ w).1 h2), ex_none h1 h2]

/-! ## One round of the packing -/

/-- One packing round (`.tex` line 366) next to the column `Y = [α - g, α]`, on pieces of side
`u`: the vertical exchange at offset `θ` exchanges the upper left pieces, at the heights
`y₀ + d + k u` (`k ∈ ks`), with the right pieces at the same heights in the coordinates moved down
by `θ`; then Lemma 2.1 exchanges the right pieces at the heights `y₀ + k u` with the left pieces at
distance `2u + g`. With `θ = H - d` and `H`-periodic rows, the first exchange brings the upper left
pieces to the right pieces at the heights `y₀ + k u`, modulo `H`. -/
def Compress_packStep (α g u y₀ d θ : ℝ) (ks : List ℕ) : TwoTorus → TwoTorus :=
  exchange (Compress_rows (α - g - 2 * u) u y₀ u ks) (Compress_rows α u y₀ u ks)
      (pt (2 * u + g) 0) ∘
    exchange (Compress_rows (α - g - u) u (y₀ + d) u ks)
      {w | down θ w ∈ Compress_rows α u (y₀ + d) u ks}
      (pt (u + g) 0 + ((0 : UnitAddCircle), (θ : UnitAddCircle)))

/-- One packing round: one vertical exchange across `Y_i` at offset `H - d`, with inner moves
Lemma 2.1 exchanges of squares of side `u`, then Lemma 2.1 exchanges. Modulo `H`, it realizes
`Compress_packStep`, at cost `|ks| · 20 u (3u + 2g)`. -/
theorem Compress_halving {H V e g u y₀ d : ℝ} (edge : Fin 2 → ℝ) (i : Fin 2) {ks : List ℕ}
    (hnd : ks.Nodup) (hu : 0 < u) (hg : 0 ≤ g) (hd : 0 < d) (hdH : d < H)
    (hα₀ : 0 ≤ edge i - g - 2 * u) (hα₁ : edge i + u ≤ 1) (hy₀ : 0 ≤ y₀)
    (htop : ∀ k ∈ ks, y₀ + d + k * u + u ≤ 1)
    (hdV : ∃ j : ℤ, 2 * d / V = j * e) (hHV : ∃ j : ℤ, 2 * H / V = j * e)
    (hL : ∀ (j : ℤ) w, up (j * H) w ∈ Compress_rows (edge i - g - 2 * u) u y₀ u ks ↔
      w ∈ Compress_rows (edge i - g - 2 * u) u y₀ u ks)
    (hR : ∀ (j : ℤ) w, up (j * H) w ∈ Compress_rows (edge i) u y₀ u ks ↔
      w ∈ Compress_rows (edge i) u y₀ u ks) :
    ∃ vs : List VStep, (∀ s ∈ vs, s.Valid) ∧ (∀ s ∈ vs, s.OffsetOk H V e) ∧
      (vs.map VStep.cost).sum ≤ ks.length * (20 * u * (3 * u + 2 * g)) ∧
      (∀ j, vs.countP (VStep.across j) ≤ 1) ∧
      Compress_EqH H (compose (vs.flatMap (VStep.moves H edge)))
        (Compress_packStep (edge i) g u y₀ d (H - d) ks) := by
  obtain ⟨ms₁, v₁, c₁, -, a₁⟩ := Compress_rows_ex (b := edge i - g - u) (X := u + g) (w := u)
    (t := u) (y₀ := y₀ + d) hnd hu le_rfl (by linarith) (by linarith) (by linarith)
    (by linarith) htop
  obtain ⟨ms₂, v₂, c₂, -, a₂⟩ := Compress_rows_ex (b := edge i - g - 2 * u) (X := 2 * u + g)
    (w := u) (t := u) (y₀ := y₀) hnd hu le_rfl (by linarith) hα₀ (by linarith) hy₀
    (fun k hk => by have := htop k hk; linarith)
  rw [show edge i - g - u + (u + g) = edge i by ring] at a₁
  rw [show edge i - g - 2 * u + (2 * u + g) = edge i by ring] at a₂
  have hA : ∀ z ∈ Compress_rows (edge i - g - u) u (y₀ + d) u ks, z ∉ column (edge i) 1 := by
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
  have hA' : ∀ z ∈ Compress_rows (edge i) u (y₀ + d) u ks, z ∈ column (edge i) 1 := by
    rintro z ⟨k, -, hz⟩
    obtain ⟨p, q, ⟨p₁, p₂⟩, -, rfl⟩ := exists_of_mem_rect hz
    exact ⟨p, ⟨p₁.le, by linarith⟩, rfl⟩
  have hv : ∀ z ∈ Compress_rows (edge i - g - u) u (y₀ + d) u ks,
      z + pt (u + g) 0 ∈ Compress_rows (edge i) u (y₀ + d) u ks := by
    rintro z ⟨k, hk, hz⟩
    refine ⟨k, hk, ?_⟩
    have := add_mem_rect (u + g) hz
    rwa [show edge i - g - u + (u + g) = edge i by ring] at this
  have hv' : ∀ z ∈ Compress_rows (edge i) u (y₀ + d) u ks,
      z - pt (u + g) 0 ∈ Compress_rows (edge i - g - u) u (y₀ + d) u ks := by
    rintro z ⟨k, hk, hz⟩
    refine ⟨k, hk, ?_⟩
    have := sub_mem_rect (u + g) hz
    rwa [show edge i - (u + g) = edge i - g - u by ring] at this
  have h₁ : Compress_EqH H (compose (VStep.moves H edge (.vexch i (H - d) ms₁)))
      (exchange (Compress_rows (edge i - g - u) u (y₀ + d) u ks)
        {w | down (H - d) w ∈ Compress_rows (edge i) u (y₀ + d) u ks}
        (pt (u + g) 0 + ((0 : UnitAddCircle), ((H - d : ℝ) : UnitAddCircle)))) := by
    filter_upwards [Compress_vexch_EqH H (H - d) edge i a₁] with z ⟨j, hj⟩
    exact ⟨j, by rw [hj, Compress_conj_ex hA hA' hv hv']⟩
  have hmp : MeasurePreserving (compose (VStep.moves H edge (.vexch i (H - d) ms₁)))
      volume volume := by
    have e : compose (VStep.moves H edge (.vexch i (H - d) ms₁)) =
        (Move.shift (edge i) 1 (H - (H - d))).map ∘ compose ms₁ ∘
          (Move.shift (edge i) 1 (H - d)).map := by
      funext z
      simp only [VStep.moves, compose_cons, compose_append]
      rfl
    rw [e]
    exact (Compress_shift_mp _ _ _).comp
      ((measurePreserving_compose fun μ h => (v₁ μ h).1).comp (Compress_shift_mp _ _ _))
  have hc0 : ∀ j : Fin 2, (ms₂.map VStep.move).countP (VStep.across j) = 0 := fun j =>
    List.countP_eq_zero.2 fun s hs => by
      obtain ⟨μ, -, rfl⟩ := List.mem_map.1 hs
      simp [VStep.across]
  refine ⟨VStep.vexch i (H - d) ms₁ :: ms₂.map VStep.move, ?_, ?_, ?_, ?_, ?_⟩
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
  · rw [List.map_cons, List.sum_cons, List.map_map,
      show VStep.cost ∘ VStep.move = Move.cost from rfl]
    change totalCost ms₁ + totalCost ms₂ ≤ _
    have : (ks.length : ℝ) * (20 * u * (3 * u + 2 * g)) =
        ks.length * (20 * u * (u + g)) + ks.length * (20 * u * (2 * u + g)) := by ring
    linarith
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
    exact Compress_EqH_comp hmp h₁ (Compress_EqH_of_ae a₂)
      (fun j w => Compress_ex_up (hL j) (hR j) _ w)

end TwoThirds
