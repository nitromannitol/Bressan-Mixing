import TwoThirds.EdgeScales
import TwoThirds.Discrete

/-!
# Lemma 3.1, first sub-lemmas: a.e. bijections and parallel composition

(P1) Valid moves are a.e. bijections (measure preserving, and null sets have null images), with
the slide as a hypothesis `SlideAeBij`; then the image of a set away from a column is read from
the description of the map there (`image_outside`), which is what tex 259 uses: "By (a)_{t+Q} and
(b)_{t+Q}, finish_t(P) … fixes every point to the left of P, and moves every point to the right of
P down by VB/2".

(P3) Sequences of moves supported in disjoint regions compose to the union of their maps
(`compose_parallel`), as in "in each square" (tex 193, 259, 274, 280, 298).

(P2a) The single segment with no finished columns, the input of a call in `finish_t`.
-/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-! ## (P1) a.e. bijections -/

/-- A map is an a.e. bijection: measure preserving, and the image of a null set is null. -/
def AeBij (f : TwoTorus → TwoTorus) : Prop :=
  MeasurePreserving f volume volume ∧ ∀ N : Set TwoTorus, volume N = 0 → volume (f '' N) = 0

/-- The slides are a.e. bijections (proved by br-p2). -/
def SlideAeBij : Prop :=
  ∀ x y W h a cw, (Move.slide x y W h a cw).Valid → AeBij (Move.slide x y W h a cw).map

theorem up_down (d : ℝ) (z : TwoTorus) : up d (down d z) = z := by simp [up, down]

theorem down_up (d : ℝ) (z : TwoTorus) : down d (up d z) = z := by simp [up, down]

theorem measurableSet_column (α β : ℝ) : MeasurableSet (column α β) := by
  have hc : IsClosed (((↑) : ℝ → UnitAddCircle) '' Icc α β) :=
    (isCompact_Icc.image QuotientAddGroup.continuous_mk).isClosed
  exact measurable_fst hc.measurableSet

theorem shift_aeBij (α β s : ℝ) : AeBij (Move.shift α β s).map := by
  classical
  refine ⟨?_, fun N hN => volume_image_null (s := s) (fun z => ?_) hN⟩
  · have hd : MeasurePreserving (down s) volume volume :=
      (MeasurePreserving.id volume).prod (measurePreserving_sub_right volume (s : UnitAddCircle))
    have e : (Move.shift α β s).map = (column α β).piecewise (down s) id := by
      funext z
      by_cases hz : z ∈ column α β <;>
        simp only [Move.map, Set.piecewise, hz, if_true, if_false, id_eq]
    rw [e]
    exact Bressan.Pairs.localize_preserving hd (measurableSet_column α β) (by ext z; exact Iff.rfl)
  · by_cases hz : z ∈ column α β
    · right; simp only [Move.map, if_pos hz]
    · left; simp only [Move.map, if_neg hz]

theorem half_aeBij (x y w h : ℝ) : AeBij (Move.half x y w h).map := by
  refine ⟨half_measurePreserving x y w h, fun N hN => ?_⟩
  rw [Set.image_eq_preimage_of_inverse (half_half x y w h) (half_half x y w h)]
  exact (half_measurePreserving x y w h).quasiMeasurePreserving.preimage_null hN

theorem move_aeBij (hS : SlideAeBij) (μ : Move) (hμ : μ.Valid) : AeBij μ.map := by
  rcases μ with ⟨α, β, s⟩ | ⟨x, y, w, h⟩ | ⟨x, y, W, h, a, cw⟩
  · exact shift_aeBij α β s
  · exact half_aeBij x y w h
  · exact hS x y W h a cw hμ

theorem compose_aeBij (hS : SlideAeBij) :
    ∀ ms : List Move, (∀ μ ∈ ms, μ.Valid) → AeBij (compose ms)
  | [], _ => by
    have e : compose [] = id := rfl
    rw [e]
    exact ⟨MeasurePreserving.id volume, fun N hN => by rw [Set.image_id]; exact hN⟩
  | μ :: ms, h => by
    have e : compose (μ :: ms) = compose ms ∘ μ.map := rfl
    have h1 := move_aeBij hS μ (h μ List.mem_cons_self)
    have h2 := compose_aeBij hS ms (fun ν hν => h ν (List.mem_cons_of_mem _ hν))
    rw [e]
    exact ⟨h2.1.comp h1.1, fun N hN => by rw [Set.image_comp]; exact h2.2 _ (h1.2 N hN)⟩

theorem measurable_rep : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

theorem null_preimage_diff {f : TwoTorus → TwoTorus} (hf : MeasurePreserving f volume volume)
    {E : Set TwoTorus} (hE : MeasurableSet E) (hsub : E ⊆ f ⁻¹' E) :
    volume (f ⁻¹' E \ E) = 0 := by
  rw [measure_diff hsub hE.nullMeasurableSet (measure_ne_top _ _),
    hf.measure_preimage hE.nullMeasurableSet, tsub_self]

/-- The image of a set away from a region, from the map there: fixed on the left of `x`, moved
down by `d` on the right of `y` (tex 259). -/
theorem image_outside {f : TwoTorus → TwoTorus} (hf : AeBij f) {x y d : ℝ}
    (hL : ∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < x → f z = z)
    (hR : ∀ z : TwoTorus, y < rep z.1 → f z = down d z) (X : Set TwoTorus) :
    AgreeOn (f '' X) X {z | 0 < rep z.1 ∧ rep z.1 < x} ∧
      AgreeOn (f '' X) {z | up d z ∈ X} {z | y < rep z.1} := by
  constructor
  · have hLm : MeasurableSet {z : TwoTorus | 0 < rep z.1 ∧ rep z.1 < x} :=
      (measurable_rep.comp measurable_fst) measurableSet_Ioo
    have hsub : {z : TwoTorus | 0 < rep z.1 ∧ rep z.1 < x} ⊆
        f ⁻¹' {z : TwoTorus | 0 < rep z.1 ∧ rep z.1 < x} := fun z hz =>
      Set.mem_preimage.2 (by rw [hL z hz.1 hz.2]; exact hz)
    refine measure_mono_null ?_ (hf.2 _ (null_preimage_diff hf.1 hLm hsub))
    intro z hz
    obtain ⟨hz, hzL⟩ := hz
    rw [Set.mem_symmDiff] at hz
    rcases hz with ⟨⟨y', hy', rfl⟩, hzX⟩ | ⟨hzX, hzi⟩
    · refine ⟨y', ⟨hzL, fun hy'L => hzX ?_⟩, rfl⟩
      rw [hL y' hy'L.1 hy'L.2]; exact hy'
    · exact absurd ⟨z, hzX, hL z hzL.1 hzL.2⟩ hzi
  · have hRm : MeasurableSet {z : TwoTorus | y < rep z.1} :=
      (measurable_rep.comp measurable_fst) measurableSet_Ioi
    have hsub : {z : TwoTorus | y < rep z.1} ⊆ f ⁻¹' {z : TwoTorus | y < rep z.1} :=
      fun z hz => Set.mem_preimage.2 (by rw [hR z hz]; exact hz)
    refine measure_mono_null ?_ (hf.2 _ (null_preimage_diff hf.1 hRm hsub))
    intro z hz
    obtain ⟨hz, hzR⟩ := hz
    rw [Set.mem_symmDiff] at hz
    rcases hz with ⟨⟨y', hy', rfl⟩, hzX⟩ | ⟨hzX, hzi⟩
    · refine ⟨y', ⟨hzR, fun hy'R => hzX ?_⟩, rfl⟩
      show up d (f y') ∈ X
      rw [hR y' hy'R, up_down]; exact hy'
    · have hu : up d z ∈ {z : TwoTorus | y < rep z.1} := hzR
      exact absurd ⟨up d z, hzX, by rw [hR _ hu, down_up]⟩ hzi

/-! ## (P3) Parallel composition -/

theorem totalCost_flatMap {ι : Type*} (ms : ι → List Move) :
    ∀ L : List ι, totalCost (L.flatMap ms) = (L.map fun i => totalCost (ms i)).sum
  | [] => rfl
  | i :: L => by
    rw [List.flatMap_cons, totalCost_append, totalCost_flatMap ms L, List.map_cons, List.sum_cons]

/-- Sequences supported in pairwise disjoint regions, each mapping its region into itself: off
the regions the concatenation fixes every point, and on the region of `i` it acts as `ms i`. -/
theorem compose_flatMap {ι : Type*} (E : ι → Set TwoTorus) (ms : ι → List Move) :
    ∀ L : List ι, L.Pairwise (fun i j => Disjoint (E i) (E j)) →
      (∀ i ∈ L, ∀ z ∉ E i, compose (ms i) z = z) →
      (∀ i ∈ L, ∀ z ∈ E i, compose (ms i) z ∈ E i) →
      (∀ z, (∀ i ∈ L, z ∉ E i) → compose (L.flatMap ms) z = z) ∧
        (∀ i ∈ L, ∀ z ∈ E i, compose (L.flatMap ms) z = compose (ms i) z)
  | [], _, _, _ => ⟨fun _ _ => rfl, fun _ hi => absurd hi List.not_mem_nil⟩
  | i :: L, hp, hfix, hin => by
    rw [List.pairwise_cons] at hp
    have ih := compose_flatMap E ms L hp.2 (fun j hj => hfix j (List.mem_cons_of_mem _ hj))
      (fun j hj => hin j (List.mem_cons_of_mem _ hj))
    refine ⟨fun z hz => ?_, fun j hj z hzj => ?_⟩
    · rw [List.flatMap_cons, compose_append, hfix i List.mem_cons_self z (hz i List.mem_cons_self)]
      exact ih.1 z fun l hl => hz l (List.mem_cons_of_mem _ hl)
    · rw [List.flatMap_cons, compose_append]
      rcases List.mem_cons.1 hj with rfl | hj
      · exact ih.1 _ fun l hl hl' =>
          Set.disjoint_left.1 (hp.1 l hl) (hin j List.mem_cons_self z hzj) hl'
      · rw [hfix i List.mem_cons_self z (fun hzi => Set.disjoint_left.1 (hp.1 j hj) hzi hzj)]
        exact ih.2 j hj z hzj

open scoped Classical in
/-- (P3) Parallel composition, up to null sets: if each `ms i` acts as `G` on its region `E i`
a.e., the concatenation acts as `G` on the union of the regions and fixes every other point. -/
theorem compose_parallel {ι : Type*} (L : List ι) (E : ι → Set TwoTorus) (ms : ι → List Move)
    (G : TwoTorus → TwoTorus) (hp : L.Pairwise fun i j => Disjoint (E i) (E j))
    (hfix : ∀ i ∈ L, ∀ z ∉ E i, compose (ms i) z = z)
    (hin : ∀ i ∈ L, ∀ z ∈ E i, compose (ms i) z ∈ E i)
    (hG : ∀ i ∈ L, ∀ᵐ z, z ∈ E i → compose (ms i) z = G z) :
    totalCost (L.flatMap ms) = (L.map fun i => totalCost (ms i)).sum ∧
      (∀ z, (∀ i ∈ L, z ∉ E i) → compose (L.flatMap ms) z = z) ∧
      ∀ᵐ z, compose (L.flatMap ms) z = if z ∈ ⋃ i ∈ L, E i then G z else z := by
  have hc := compose_flatMap E ms L hp hfix hin
  refine ⟨totalCost_flatMap ms L, hc.1, ?_⟩
  have hall : ∀ L' : List ι, (∀ i ∈ L', ∀ᵐ z, z ∈ E i → compose (ms i) z = G z) →
      ∀ᵐ z, ∀ i ∈ L', z ∈ E i → compose (ms i) z = G z := by
    intro L'
    induction L' with
    | nil => intro _; exact Filter.Eventually.of_forall fun _ i hi => absurd hi List.not_mem_nil
    | cons i L' ih =>
      intro h
      filter_upwards [h i List.mem_cons_self, ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
        with z h1 h2 j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · exact h1
      · exact h2 j hj
  filter_upwards [hall L hG] with z hz
  split_ifs with h
  · obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.1 h
    rw [hc.2 i hi z hzi, hz i hi hzi]
  · exact hc.1 z fun i hi hzi => h (Set.mem_iUnion₂.2 ⟨i, hi, hzi⟩)

theorem flatMap_valid {ι : Type*} (L : List ι) (ms : ι → List Move)
    (h : ∀ i ∈ L, ∀ μ ∈ ms i, μ.IsHalf ∧ μ.Valid) : ∀ μ ∈ L.flatMap ms, μ.IsHalf ∧ μ.Valid := by
  intro μ hμ
  obtain ⟨i, hi, hμi⟩ := List.mem_flatMap.1 hμ
  exact h i hi μ hμi

/-! ## (P2a) The input of a call in `finish_t` -/

/-- The single segment `[x, x + nρ]` with no finished columns. -/
def bareSegment (x : ℝ) (n : ℕ) : Segment := ⟨x, n, fun _ => 0⟩

theorem bare_isInput (k t : ℕ) (x : ℝ) (n : ℕ) (hn : 1 ≤ n) (hx : 0 ≤ x)
    (hr : x + n * Par.rho k t ≤ 1) : IsInput k t [bareSegment x n] := by
  refine ⟨List.cons_ne_nil _ _, ?_, List.pairwise_singleton _ _⟩
  intro D hD
  rw [List.mem_singleton] at hD
  subst hD
  refine ⟨hn, hx, hr, fun j _ => ⟨⟨0, by simp [bareSegment]⟩, le_rfl, ?_⟩⟩
  show (0 : ℝ) ≤ Par.rho k t / 16
  simp only [Par.rho, Par.H, Par.m]
  positivity

theorem bare_activeWidth (k t : ℕ) (x : ℝ) (n : ℕ) :
    activeWidth k t [bareSegment x n] = n * Par.rho k t := by
  simp [activeWidth, bareSegment]

theorem bare_span (k t : ℕ) (x : ℝ) (n : ℕ) :
    spanLeft [bareSegment x n] = x ∧ spanRight k t [bareSegment x n] = x + n * Par.rho k t :=
  ⟨rfl, rfl⟩

/-- A set that agrees a.e. with the checkerboard of the segment agrees with the input. -/
theorem bare_agrees (k J t : ℕ) (x : ℝ) (n : ℕ) (X : Set TwoTorus)
    (hX : AgreeOn X (checker (Par.H k t) (Par.rho k t) x) (column x (x + n * Par.rho k t))) :
    Agrees k J t [bareSegment x n] X := by
  refine ⟨?_, ?_, Or.inl ?_⟩
  · intro D hD j _
    rw [List.mem_singleton] at hD
    subst hD
    exact measure_mono_null inter_subset_right (volume_column_of_le (by simp [bareSegment]))
  · intro p hp
    simp at hp
  · intro D hD
    rw [List.mem_singleton] at hD
    subst hD
    exact measure_mono_null (inter_subset_inter_right _ sdiff_subset) hX

/-- (P2b) The call of `refine_{t'}` on the bare segment `[x, x + nρ']` (tex 259): by (a)_{t'} and
(b)_{t'} it finishes the segment, fixes every point to its left and moves every point to its right
down by `V n ρ'/2`; by (P1) the image of the set is then known on both sides. -/
theorem call_spec (hS : SlideAeBij) (k J t' : ℕ) (R : Input → Set TwoTorus → List Move)
    (hR : IsRefine k J t' R) (x : ℝ) (n : ℕ) (hn : 1 ≤ n) (hx : 0 ≤ x)
    (hr : x + n * Par.rho k t' ≤ 1) (Y : Set TwoTorus)
    (hY : AgreeOn Y (checker (Par.H k t') (Par.rho k t') x) (column x (x + n * Par.rho k t'))) :
    (∀ μ ∈ R [bareSegment x n] Y, μ.Valid) ∧
    AgreeOn (compose (R [bareSegment x n] Y) '' Y) (Par.F k J) (column x (x + n * Par.rho k t')) ∧
    (∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < x → compose (R [bareSegment x n] Y) z = z) ∧
    (∀ z : TwoTorus, x + n * Par.rho k t' < rep z.1 →
      compose (R [bareSegment x n] Y) z = down (Par.V k * (n * Par.rho k t') / 2) z) ∧
    AgreeOn (compose (R [bareSegment x n] Y) '' Y) Y {z | 0 < rep z.1 ∧ rep z.1 < x} ∧
    AgreeOn (compose (R [bareSegment x n] Y) '' Y)
      {z | up (Par.V k * (n * Par.rho k t') / 2) z ∈ Y} {z | x + n * Par.rho k t' < rep z.1} := by
  obtain ⟨hv, hA, hB⟩ :=
    hR [bareSegment x n] Y (bare_isInput k t' x n hn hx hr) (bare_agrees k J t' x n Y hY)
  unfold PropB at hB
  rw [bare_activeWidth] at hB
  have hO := image_outside (compose_aeBij hS _ hv) hB.1 hB.2 Y
  exact ⟨hv, hA, hB.1, hB.2, hO.1, hO.2⟩

end TwoThirds
