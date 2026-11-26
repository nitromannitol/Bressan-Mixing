import Bressan.SpeedTiles

/-! # Quarter turns of many squares at the same time

The smooth quarter turns of disjoint open squares of the unit square run at the same time. Their
concurrent flow has speed at most `8 s` for squares of side `s`, and its cost is at most the sum of
the costs of the turns. Its time-one map is the clockwise quarter turn of each square, up to a set of
small area: its inverse agrees with the counterclockwise quarter turn of each square.

Realized flows are recorded with the map that their inverse time-one map approximates, since this
is how the smooth quarter turns are given, and these maps compose when the flows are concatenated. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Bressan.Speed.Refinement
open Bressan.Repair Bressan.Smooth

/-- A realized flow whose inverse time-one map agrees with `g` off a measurable set of area at
most `ε`. -/
structure Approx (g : Torus → Torus) (ε : ℝ) where
  R : Realized
  exception : Set Torus
  measurableException : MeasurableSet exception
  area : volume.real exception ≤ ε
  agrees : ∀ x ∉ exception, R.map.symm x = g x

/-- Running `A` and then `B`; the inverse time-one map approximates `g ∘ h`. -/
def Approx.append {g h : Torus → Torus} {ε δ : ℝ} (A : Approx g ε) (B : Approx h δ) :
    Approx (g ∘ h) (ε + δ) where
  R := A.R.append B.R
  exception := B.exception ∪ B.R.map.symm ⁻¹' A.exception
  measurableException :=
    B.measurableException.union (B.R.map.symm.measurable A.measurableException)
  area := by
    calc volume.real (B.exception ∪ B.R.map.symm ⁻¹' A.exception)
        ≤ volume.real B.exception + volume.real (B.R.map.symm ⁻¹' A.exception) :=
          measureReal_union_le _ _
      _ = volume.real B.exception + volume.real A.exception := by
          simp only [Measure.real,
            (MeasurePreserving.symm _ B.R.preserving).measure_preimage_equiv]
      _ ≤ δ + ε := add_le_add B.area A.area
      _ = ε + δ := add_comm _ _
  agrees := by
    intro x hx
    have hB : x ∉ B.exception := fun h => hx (Or.inl h)
    have hA : B.R.map.symm x ∉ A.exception := fun h => hx (Or.inr h)
    change A.R.map.symm (B.R.map.symm x) = g (h x)
    rw [A.agrees _ hA, B.agrees x hB]

theorem Approx.flow_append {g h : Torus → Torus} {ε δ : ℝ} (A : Approx g ε) (B : Approx h δ) :
    (A.append B).R.flow = Concatenation.append A.R.flow B.R.flow := rfl

/-- A speed bound that is constant in time bounds the integral of the speed. -/
theorem speedIntegral_const {X : IncompressibleFlow} {c : ℝ} (hc : 0 ≤ c)
    (h : SpeedBound X (fun _ => c)) : SpeedIntegralBound X c :=
  ⟨fun _ => c, contDiff_const, fun _ => hc, h, by simp⟩

theorem speedIntegral_mono {X : IncompressibleFlow} {V W : ℝ} (h : SpeedIntegralBound X V)
    (hVW : V ≤ W) : SpeedIntegralBound X W := by
  obtain ⟨σ, hσ, h0, hb, hi⟩ := h
  exact ⟨σ, hσ, h0, hb, hi.trans hVW⟩

/-- The open square with lower left corner `q` and side `s`. -/
def openSquare (s : ℝ) (q : ℝ × ℝ) : Set (ℝ × ℝ) := rect q.1 (q.1 + s) q.2 (q.2 + s)

/-- The counterclockwise quarter turn of that square, on the torus. -/
def turnSquare (s : ℝ) (q : ℝ × ℝ) (x : Torus) : Torus :=
  wrap (quarterTurn q.1 q.2 s (representative x))

/-- The square lies in the closed unit square. -/
def InUnit (s : ℝ) (q : ℝ × ℝ) : Prop := 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + s ≤ 1 ∧ q.2 + s ≤ 1

theorem square_subset {s : ℝ} {q : ℝ × ℝ} (hq : InUnit s q) : openSquare s q ⊆ unitRoot.region := by
  intro z hz
  obtain ⟨h1, h2, h3, h4⟩ := mem_rect.1 hz
  obtain ⟨q1, q2, q3, q4⟩ := hq
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [unitRoot] <;> linarith

theorem representative_turn {s : ℝ} {q : ℝ × ℝ} (hq : InUnit s q) {x : Torus}
    (hx : representative x ∈ openSquare s q) : representative (turnSquare s q x) ∈ openSquare s q := by
  unfold turnSquare
  rw [representative_wrap (square_subset hq (quarterTurn_mem hx))]
  exact quarterTurn_mem hx

theorem turn_of_not_mem {s : ℝ} {q : ℝ × ℝ} {x : Torus} (hx : representative x ∉ openSquare s q) :
    turnSquare s q x = x := by
  unfold turnSquare
  rw [quarterTurn_of_not_mem hx, wrap_representative]

theorem disjoint_wrap {A B : Set (ℝ × ℝ)} (hA : A ⊆ unitRoot.region) (hB : B ⊆ unitRoot.region)
    (h : Disjoint A B) : Disjoint (wrap '' A) (wrap '' B) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
  have : b = a := by
    rw [← representative_wrap (hA ha), ← representative_wrap (hB hb), e]
  exact Set.disjoint_left.1 h ha (this ▸ hb)

/-- The periodic copies of the open squares with corners in `L`. -/
def region (s : ℝ) : List (ℝ × ℝ) → Set Plane
  | [] => ∅
  | q :: L => project ⁻¹' (wrap '' openSquare s q) ∪ region s L

theorem disjoint_region {s : ℝ} {q : ℝ × ℝ} (hq : InUnit s q) :
    ∀ L : List (ℝ × ℝ), (∀ q' ∈ L, InUnit s q' ∧ Disjoint (openSquare s q) (openSquare s q')) →
      Disjoint (project ⁻¹' (wrap '' openSquare s q)) (region s L)
  | [], _ => by simp [region]
  | q' :: L, h => by
    refine Disjoint.union_right ?_ (disjoint_region hq L (fun q'' h'' => h q'' (by simp [h''])))
    have h' := h q' List.mem_cons_self
    exact (disjoint_wrap (square_subset hq) (square_subset h'.1) h'.2).preimage _

/-- Smooth quarter turns of disjoint squares of side `s`, all at the same time. The inverse of the
time-one map turns each square counterclockwise and fixes the points outside the squares, off a set
of area at most `ε` for each square. -/
theorem concurrent_turns {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) : ∀ L : List (ℝ × ℝ),
    (∀ q ∈ L, InUnit s q) → L.Pairwise (fun q q' => Disjoint (openSquare s q) (openSquare s q')) →
    ∃ (R : Realized) (E : Set Torus), MeasurableSet E ∧ volume.real E ≤ L.length * ε ∧
      Localized R.flow (region s L) ∧ cost R.flow ≤ L.length * ((128*Real.pi)*s^2) ∧
      SpeedBound R.flow (fun _ => 8*s) ∧
      ∀ x ∉ E, (∀ q ∈ L, representative x ∈ openSquare s q → R.map.symm x = turnSquare s q x) ∧
        ((∀ q ∈ L, representative x ∉ openSquare s q) → R.map.symm x = x)
  | [], _, _ => by
    refine ⟨⟨Concatenation.stationary, MeasurableEquiv.refl _, MeasurePreserving.id _,
      fun _ => rfl⟩, ∅, MeasurableSet.empty, by simp, stationary_localized isOpen_empty,
      by simp [Concatenation.stationary_cost], ?_, fun x _ => ⟨fun q hq => by simp at hq,
      fun _ => rfl⟩⟩
    intro t _ p
    simp only [Concatenation.stationary, norm_zero]
    linarith
  | q :: L, hbox, hpair => by
    have hq : InUnit s q := hbox q List.mem_cons_self
    have hpq := (List.pairwise_cons.1 hpair).1
    obtain ⟨R, E, mE, aE, loc, cR, sR, agR⟩ :=
      concurrent_turns hs hε L (fun q' h => hbox q' (List.mem_cons_of_mem _ h))
        (List.pairwise_cons.1 hpair).2
    obtain ⟨I, locI, sI⟩ := quarter_turn_speed hq.1 hq.2.1 hs hq.2.2.1 hq.2.2.2 hε
    have hdisj : Disjoint (project ⁻¹' (wrap '' openSquare s q)) (region s L) :=
      disjoint_region hq L (fun q' h => ⟨hbox q' (List.mem_cons_of_mem _ h), hpq q' h⟩)
    obtain ⟨Z, locZ, velZ, trajZ, costZ⟩ := concurrent I.backward R.flow locI loc hdisj
    refine ⟨⟨Z, R.map.trans I.forward.symm, (MeasurePreserving.symm _ I.preserves).comp
      R.preserving, fun p => by rw [trajZ, I.projects, R.projects]; rfl⟩,
      I.exception ∪ I.forward ⁻¹' E, I.measurableException.union (I.forward.measurable mE),
      ?_, locZ, ?_, ?_, ?_⟩
    · calc volume.real (I.exception ∪ I.forward ⁻¹' E)
          ≤ volume.real I.exception + volume.real (I.forward ⁻¹' E) := measureReal_union_le _ _
        _ = volume.real I.exception + volume.real E := by
          simp only [Measure.real, I.preserves.measure_preimage_equiv]
        _ ≤ ε + L.length * ε := add_le_add I.area aE
        _ = (q :: L).length * ε := by simp; ring
    · calc cost Z ≤ cost I.backward + cost R.flow := costZ
        _ ≤ (128*Real.pi)*s^2 + L.length * ((128*Real.pi)*s^2) := add_le_add I.paid cR
        _ = (q :: L).length * ((128*Real.pi)*s^2) := by simp; ring
    · intro t ht p
      rw [velZ]
      exact speed_sum locI loc hdisj sI sR t ht p
    · intro x hx
      have h1 : x ∉ I.exception := fun h => hx (Or.inl h)
      have h2 : I.forward x ∉ E := fun h => hx (Or.inr h)
      have hI : I.forward x = turnSquare s q x := I.agrees x h1
      change (∀ q' ∈ q :: L, representative x ∈ openSquare s q' → R.map.symm (I.forward x) =
          turnSquare s q' x) ∧ ((∀ q' ∈ q :: L, representative x ∉ openSquare s q') →
          R.map.symm (I.forward x) = x)
      rw [hI]
      rw [hI] at h2
      constructor
      · intro q' hq' hx'
        rcases List.mem_cons.1 hq' with rfl | hq'
        · have hin := representative_turn hq hx'
          refine (agR _ h2).2 (fun q'' hq'' hin'' => ?_)
          exact Set.disjoint_left.1 (hpq q'' hq'') hin hin''
        · have hnot : representative x ∉ openSquare s q :=
            fun h => Set.disjoint_left.1 (hpq q' hq') h hx'
          rw [turn_of_not_mem hnot] at h2 ⊢
          exact (agR x h2).1 q' hq' hx'
      · intro hnone
        have hnot : representative x ∉ openSquare s q := hnone q List.mem_cons_self
        rw [turn_of_not_mem hnot] at h2 ⊢
        exact (agR x h2).2 (fun q' hq' => hnone q' (List.mem_cons_of_mem _ hq'))

/-! ## The squares of side `1/n` -/

/-- The lower left corners of the squares of side `1/n` in the rows `j < n` with `P j`. -/
def gridSquares (n : ℕ) (P : ℕ → Bool) : List (ℝ × ℝ) :=
  ((List.range n) ×ˢ ((List.range n).filter P)).map (fun kj => ((kj.1:ℝ)/n, (kj.2:ℝ)/n))

/-- The point with coordinates `(k/n + u, j/n + v)` on the torus. -/
def pt (n k j : ℕ) (u v : ℝ) : Torus := wrap ((k:ℝ)/n + u, (j:ℝ)/n + v)

/-- The lower left corner of the square of side `1/n` whose closure contains the representative
of `x`. -/
def corner (n : ℕ) (x : Torus) : ℝ × ℝ :=
  ((⌊n * (representative x).1⌋₊ : ℝ)/n, (⌊n * (representative x).2⌋₊ : ℝ)/n)

/-- The counterclockwise quarter turn of the squares of side `1/n` in the rows `j` with `P j`. -/
def gridTurn (n : ℕ) (P : ℕ → Bool) (x : Torus) : Torus :=
  if P ⌊n * (representative x).2⌋₊ = true ∧ representative x ∈ openSquare (1/n) (corner n x) then
    turnSquare (1/n) (corner n x) x else x

theorem floor_of_mem {n : ℕ} (hn : 0 < n) {k : ℕ} {a : ℝ} (h1 : (k:ℝ)/n < a)
    (h2 : a < (k:ℝ)/n + 1/n) : ⌊(n:ℝ) * a⌋₊ = k := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ hn'] at h1
  rw [← add_div, lt_div_iff₀ hn'] at h2
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  rw [Nat.floor_eq_iff (by nlinarith)]
  constructor <;> nlinarith

theorem corner_inUnit {n : ℕ} (hn : 0 < n) {k j : ℕ} (hk : k < n) (hj : j < n) :
    InUnit (1/n) ((k:ℝ)/n, (j:ℝ)/n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (k:ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hj' : (j:ℝ) + 1 ≤ n := by exact_mod_cast hj
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only
  · positivity
  · positivity
  · rw [← add_div, div_le_one hn']; exact hk'
  · rw [← add_div, div_le_one hn']; exact hj'

theorem disjoint_grid {n : ℕ} (hn : 0 < n) {a b : ℕ × ℕ} (hab : a ≠ b) :
    Disjoint (openSquare (1/n) ((a.1:ℝ)/n, (a.2:ℝ)/n)) (openSquare (1/n) ((b.1:ℝ)/n, (b.2:ℝ)/n)) := by
  rw [Set.disjoint_left]
  intro z hza hzb
  obtain ⟨a1, a2, a3, a4⟩ := mem_rect.1 hza
  obtain ⟨b1, b2, b3, b4⟩ := mem_rect.1 hzb
  apply hab
  have e1 := (floor_of_mem hn a1 a2).symm.trans (floor_of_mem hn b1 b2)
  have e2 := (floor_of_mem hn a3 a4).symm.trans (floor_of_mem hn b3 b4)
  exact Prod.ext e1 e2

theorem mem_gridSquares {n : ℕ} {P : ℕ → Bool} {q : ℝ × ℝ} :
    q ∈ gridSquares n P ↔ ∃ k j : ℕ, k < n ∧ j < n ∧ P j = true ∧ q = ((k:ℝ)/n, (j:ℝ)/n) := by
  unfold gridSquares
  simp only [List.mem_map, Prod.exists, List.mem_product, List.mem_range, List.mem_filter]
  constructor
  · rintro ⟨k, j, ⟨hk, hj, hP⟩, rfl⟩
    exact ⟨k, j, hk, hj, hP, rfl⟩
  · rintro ⟨k, j, hk, hj, hP, rfl⟩
    exact ⟨k, j, ⟨hk, hj, hP⟩, rfl⟩

theorem gridSquares_length (n : ℕ) (P : ℕ → Bool) : (gridSquares n P).length ≤ n^2 := by
  unfold gridSquares
  rw [List.length_map, List.length_product, List.length_range, sq]
  exact Nat.mul_le_mul_left _ ((List.length_filter_le _ _).trans (List.length_range).le)

theorem gridSquares_pairwise {n : ℕ} (hn : 0 < n) (P : ℕ → Bool) :
    (gridSquares n P).Pairwise (fun q q' => Disjoint (openSquare (1/n) q) (openSquare (1/n) q')) := by
  unfold gridSquares
  rw [List.pairwise_map]
  exact ((List.nodup_range).product ((List.nodup_range).filter _)).imp
    (fun hab => disjoint_grid hn hab)

/-- The concurrent quarter turns of the squares of side `1/n` in the rows `j` with `P j`. -/
theorem grid_turns {n : ℕ} (hn : 0 < n) (P : ℕ → Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Approx (gridTurn n P) (n^2 * ε), cost A.R.flow ≤ 128 * Real.pi ∧
      SpeedBound A.R.flow (fun _ => 8 * (1/(n:ℝ))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : (0:ℝ) < 1/n := by positivity
  obtain ⟨R, E, mE, aE, -, cR, sR, agR⟩ := concurrent_turns hs hε (gridSquares n P)
    (fun q hq => by
      obtain ⟨k, j, hk, hj, -, rfl⟩ := mem_gridSquares.1 hq
      exact corner_inUnit hn hk hj)
    (gridSquares_pairwise hn P)
  have hlen : ((gridSquares n P).length : ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast gridSquares_length n P
  refine ⟨⟨R, E, mE, aE.trans (mul_le_mul_of_nonneg_right hlen hε.le), ?_⟩, ?_, sR⟩
  · intro x hx
    obtain ⟨c1, c2⟩ := agR x hx
    have hmem := representative_mem x
    unfold gridTurn
    split_ifs with h
    · apply c1 _ _ h.2
      obtain ⟨m1, -, m3, -⟩ := mem_rect.1 h.2
      have hx1 : (representative x).1 ≤ 1 := by simpa [unitRoot] using hmem.1.2
      have hx2 : (representative x).2 ≤ 1 := by simpa [unitRoot] using hmem.2.2
      refine mem_gridSquares.2 ⟨⌊n * (representative x).1⌋₊, ⌊n * (representative x).2⌋₊,
        ?_, ?_, h.1, rfl⟩
      · have : ((⌊n * (representative x).1⌋₊ : ℕ) : ℝ)/n < 1 := by
          simp only [corner] at m1; linarith
        rw [div_lt_one hn'] at this
        exact_mod_cast this
      · have : ((⌊n * (representative x).2⌋₊ : ℕ) : ℝ)/n < 1 := by
          simp only [corner] at m3; linarith
        rw [div_lt_one hn'] at this
        exact_mod_cast this
    · apply c2
      intro q hq hxq
      obtain ⟨k, j, hk, hj, hP, rfl⟩ := mem_gridSquares.1 hq
      obtain ⟨m1, m2, m3, m4⟩ := mem_rect.1 hxq
      have fk := floor_of_mem hn m1 m2
      have fj := floor_of_mem hn m3 m4
      apply h
      have hc : corner n x = ((k:ℝ)/n, (j:ℝ)/n) := by simp only [corner, fk, fj]
      rw [fj, hc]
      exact ⟨hP, hxq⟩
  · calc cost R.flow ≤ (gridSquares n P).length * ((128*Real.pi)*(1/(n:ℝ))^2) := cR
      _ ≤ (n:ℝ)^2 * ((128*Real.pi)*(1/(n:ℝ))^2) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = 128 * Real.pi := by field_simp

theorem representative_pt {n k j : ℕ} (hn : 0 < n) (hk : k < n) (hj : j < n) {u v : ℝ}
    (hu : u ∈ Ioo 0 (1/(n:ℝ))) (hv : v ∈ Ioo 0 (1/(n:ℝ))) :
    representative (pt n k j u v) = ((k:ℝ)/n + u, (j:ℝ)/n + v) := by
  obtain ⟨k0, j0, hk1, hj1⟩ := corner_inUnit hn hk hj
  dsimp only at k0 j0 hk1 hj1
  apply representative_wrap
  simp only [SquareCell.region, unitRoot, Set.mem_prod, Set.mem_Ioc, zero_add]
  exact ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, by linarith [hv.1], by linarith [hv.2]⟩

/-- The quarter turns of the squares of side `1/n`, in local coordinates `(u, v)` of a square. -/
theorem gridTurn_pt {n k j : ℕ} (hn : 0 < n) (hk : k < n) (hj : j < n) (P : ℕ → Bool) {u v : ℝ}
    (hu : u ∈ Ioo 0 (1/(n:ℝ))) (hv : v ∈ Ioo 0 (1/(n:ℝ))) :
    gridTurn n P (pt n k j u v) = if P j then pt n k j (1/n - v) u else pt n k j u v := by
  have hr := representative_pt hn hk hj hu hv
  have fk : ⌊(n:ℝ) * ((k:ℝ)/n + u)⌋₊ = k := floor_of_mem hn (by linarith [hu.1]) (by linarith [hu.2])
  have fj : ⌊(n:ℝ) * ((j:ℝ)/n + v)⌋₊ = j := floor_of_mem hn (by linarith [hv.1]) (by linarith [hv.2])
  have hc : corner n (pt n k j u v) = ((k:ℝ)/n, (j:ℝ)/n) := by simp only [corner, hr, fk, fj]
  have hfj : ⌊(n:ℝ) * (representative (pt n k j u v)).2⌋₊ = j := by rw [hr]; exact fj
  have hmem : representative (pt n k j u v) ∈
      rect ((k:ℝ)/n) ((k:ℝ)/n + 1/n) ((j:ℝ)/n) ((j:ℝ)/n + 1/n) := by
    rw [hr]
    exact mem_rect.2 ⟨by linarith [hu.1], by linarith [hu.2], by linarith [hv.1],
      by linarith [hv.2]⟩
  unfold gridTurn
  rw [hc, hfj]
  by_cases hP : P j = true
  · rw [if_pos ⟨hP, hmem⟩, if_pos hP]
    show wrap (quarterTurn ((k:ℝ)/n) ((j:ℝ)/n) (1/n) (representative (pt n k j u v))) = _
    rw [quarterTurn_of_mem hmem, hr]
    unfold pt
    congr 1
    ext <;> dsimp only <;> ring
  · rw [if_neg (fun h => hP h.1), if_neg hP]

end Bressan.Speed.Refinement
