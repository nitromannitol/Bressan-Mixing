import TwoThirds.Slide

/-!
# Lemma 2.4, item 1: the slide maps null sets to null sets

A map `f` is `SlidePW` if at every point it agrees with one of countably many differentiable maps.
Such maps send null sets of `ℝ²` to null sets (`slidePW_null`), by
`addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`. The class is closed under
`if`, `min`, sums, products, composition and `σ ↦ Int.fract (σ / P) * P`; so `slideLocal` is
`SlidePW` (`slide_pw`): the pieces are indexed by the branches of `min` and of the `if`s and by
the wrap number `⌊σ / P⌋ ∈ ℤ`.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

section PW
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `f` agrees at each point with one of countably many differentiable maps. -/
def SlidePW (f : E → F) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (g : ι → E → F), (∀ i, Differentiable ℝ (g i)) ∧
    ∀ p, ∃ i, f p = g i p

theorem slidePW_diff {f : E → F} (hf : Differentiable ℝ f) : SlidePW f :=
  ⟨Unit, inferInstance, fun _ => f, fun _ => hf, fun _ => ⟨(), rfl⟩⟩

theorem slidePW_ite {C : E → Prop} [DecidablePred C] {f g : E → F} (hf : SlidePW f)
    (hg : SlidePW g) : SlidePW (fun p => if C p then f p else g p) := by
  obtain ⟨ι, _, f', hf', hf''⟩ := hf
  obtain ⟨κ, _, g', hg', hg''⟩ := hg
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim f' g', fun i => ?_, fun p => ?_⟩
  · cases i
    · exact hf' _
    · exact hg' _
  · by_cases hC : C p
    · obtain ⟨i, hi⟩ := hf'' p; exact ⟨.inl i, by simp [hC, hi]⟩
    · obtain ⟨i, hi⟩ := hg'' p; exact ⟨.inr i, by simp [hC, hi]⟩

theorem slidePW_comp {Φ : F → G} {f : E → F} (hΦ : SlidePW Φ) (hf : SlidePW f) :
    SlidePW (fun p => Φ (f p)) := by
  obtain ⟨ι, _, Φ', hΦ', hΦ''⟩ := hΦ
  obtain ⟨κ, _, f', hf', hf''⟩ := hf
  refine ⟨ι × κ, inferInstance, fun i => Φ' i.1 ∘ f' i.2, fun i => (hΦ' _).comp (hf' _),
    fun p => ?_⟩
  obtain ⟨j, hj⟩ := hf'' p
  obtain ⟨i, hi⟩ := hΦ'' (f p)
  exact ⟨(i, j), by show Φ (f p) = Φ' i (f' j p); rw [hi, hj]⟩

theorem slidePW_prod {f : E → F} {g : E → G} (hf : SlidePW f) (hg : SlidePW g) :
    SlidePW (fun p => (f p, g p)) := by
  obtain ⟨ι, _, f', hf', hf''⟩ := hf
  obtain ⟨κ, _, g', hg', hg''⟩ := hg
  refine ⟨ι × κ, inferInstance, fun i p => (f' i.1 p, g' i.2 p),
    fun i => (hf' _).prodMk (hg' _), fun p => ?_⟩
  obtain ⟨i, hi⟩ := hf'' p
  obtain ⟨j, hj⟩ := hg'' p
  exact ⟨(i, j), by show (f p, g p) = (f' i p, g' j p); rw [hi, hj]⟩

theorem slidePW_add {f g : E → ℝ} (hf : SlidePW f) (hg : SlidePW g) :
    SlidePW (fun p => f p + g p) :=
  slidePW_comp (Φ := fun q : ℝ × ℝ => q.1 + q.2) (slidePW_diff (by fun_prop)) (slidePW_prod hf hg)

theorem slidePW_sub {f g : E → ℝ} (hf : SlidePW f) (hg : SlidePW g) :
    SlidePW (fun p => f p - g p) :=
  slidePW_comp (Φ := fun q : ℝ × ℝ => q.1 - q.2) (slidePW_diff (by fun_prop)) (slidePW_prod hf hg)

theorem slidePW_mul {f g : E → ℝ} (hf : SlidePW f) (hg : SlidePW g) :
    SlidePW (fun p => f p * g p) :=
  slidePW_comp (Φ := fun q : ℝ × ℝ => q.1 * q.2) (slidePW_diff (by fun_prop)) (slidePW_prod hf hg)

theorem slidePW_neg {f : E → ℝ} (hf : SlidePW f) : SlidePW (fun p => -f p) :=
  slidePW_comp (Φ := fun x : ℝ => -x) (slidePW_diff (by fun_prop)) hf

theorem slidePW_div_const {f : E → ℝ} (d : ℝ) (hf : SlidePW f) : SlidePW (fun p => f p / d) :=
  slidePW_comp (Φ := fun x : ℝ => x / d) (slidePW_diff (by fun_prop)) hf

theorem slidePW_fract {s P : E → ℝ} (hs : SlidePW s) (hP : SlidePW P) :
    SlidePW (fun p => if P p = 0 then 0 else Int.fract (s p / P p) * P p) := by
  obtain ⟨ι, _, s', hs', hs''⟩ := hs
  obtain ⟨κ, _, P', hP', hP''⟩ := hP
  refine ⟨Option (ι × κ × ℤ), inferInstance,
    fun o => o.elim (fun _ => 0) (fun i p => s' i.1 p - i.2.2 * P' i.2.1 p), ?_, fun p => ?_⟩
  · rintro (_ | ⟨i, j, k⟩)
    · exact differentiable_const 0
    · exact (hs' i).sub ((hP' j).const_mul _)
  · by_cases h0 : P p = 0
    · exact ⟨none, by simp [h0]⟩
    · obtain ⟨i, hi⟩ := hs'' p
      obtain ⟨j, hj⟩ := hP'' p
      refine ⟨some (i, j, ⌊s p / P p⌋), ?_⟩
      simp only [h0, if_false, Option.elim, ← hi, ← hj, Int.fract, sub_mul,
        div_mul_cancel₀ _ h0]

/-- A `SlidePW` map of `ℝ²` maps null sets to null sets. -/
theorem slidePW_null {f : ℝ × ℝ → ℝ × ℝ} (hf : SlidePW f) {M : Set (ℝ × ℝ)}
    (hM : volume M = 0) : volume (f '' M) = 0 := by
  obtain ⟨ι, _, g, hg, hfg⟩ := hf
  refine measure_mono_null (t := ⋃ i, g i '' M) ?_ (measure_iUnion_null fun i =>
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume)
      (hg i).differentiableOn hM)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨i, hi⟩ := hfg p
  exact mem_iUnion.2 ⟨i, p, hp, hi.symm⟩

end PW

/-- Splits a goal `SlidePW f` along the `if`s, `min`s, arithmetic and `Int.fract` of `f`. -/
macro "slide_pw_tac" : tactic => `(tactic| repeat' first
  | exact slidePW_diff (by fun_prop)
  | with_reducible assumption
  | apply slidePW_fract
  | apply slidePW_ite
  | apply slidePW_prod
  | apply slidePW_add
  | apply slidePW_sub
  | apply slidePW_mul
  | apply slidePW_neg
  | apply slidePW_div_const)

theorem slide_pw_lev (W h a : ℝ) : SlidePW (fun p : ℝ × ℝ => slideLev W h a p.1 p.2) := by
  simp only [slideLev, min_def]; slide_pw_tac

theorem slide_pw_pos (W h a : ℝ) : SlidePW (fun q : ℝ × ℝ => slidePos W h a q.1 q.2) := by
  simp only [slidePos, slideTh, slideTv]; slide_pw_tac

theorem slide_pw_phase (W h a : ℝ) :
    SlidePW (fun p : ℝ × ℝ => slidePhase W h a (slideLev W h a p.1 p.2) p.1 p.2) := by
  have hlev := slide_pw_lev W h a
  simp only [slidePhase, slideTh, slideTv]; slide_pw_tac

theorem slide_pw_time (W h a : ℝ) (b : Bool) :
    SlidePW (fun p : ℝ × ℝ => if slidePer W h a (slideLev W h a p.1 p.2) = 0 then 0 else
      Int.fract ((if b then slidePhase W h a (slideLev W h a p.1 p.2) p.1 p.2 + 1
        else slidePhase W h a (slideLev W h a p.1 p.2) p.1 p.2 - 1) /
          slidePer W h a (slideLev W h a p.1 p.2)) * slidePer W h a (slideLev W h a p.1 p.2)) := by
  have hper : SlidePW (fun p : ℝ × ℝ => slidePer W h a (slideLev W h a p.1 p.2)) :=
    slidePW_comp (Φ := slidePer W h a)
      (slidePW_diff (by unfold slidePer slideTh slideTv; fun_prop)) (slide_pw_lev W h a)
  refine slidePW_fract (slidePW_ite ?_ ?_) hper
  · exact slidePW_add (slide_pw_phase W h a) (slidePW_diff (differentiable_const 1))
  · exact slidePW_sub (slide_pw_phase W h a) (slidePW_diff (differentiable_const 1))

/-- The slide is `SlidePW`. -/
theorem slide_pw (W h a : ℝ) (b : Bool) :
    SlidePW (fun p : ℝ × ℝ => slideLocal W h a b p.1 p.2) := by
  have := slidePW_comp (slide_pw_pos W h a)
    (slidePW_prod (slide_pw_lev W h a) (slide_pw_time W h a b))
  simp only [slideLocal_eq]
  exact this

/-- The slide, in the coordinates of the plane, of the rectangle with lower left corner `(α, β)`. -/
def slideG (α β W h a : ℝ) (b : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (α + (slideLocal W h a b (p.1 - α) (p.2 - β)).1, β + (slideLocal W h a b (p.1 - α) (p.2 - β)).2)

/-- The slide maps null sets of the plane to null sets. -/
theorem slideG_null (α β W h a : ℝ) (b : Bool) {M : Set (ℝ × ℝ)} (hM : volume M = 0) :
    volume (slideG α β W h a b '' M) = 0 := by
  refine slidePW_null ?_ hM
  have h1 := slidePW_comp (slide_pw W h a b)
    (slidePW_diff (f := fun p : ℝ × ℝ => (p.1 - α, p.2 - β)) (by fun_prop))
  exact slidePW_comp (Φ := fun q : ℝ × ℝ => (α + q.1, β + q.2)) (slidePW_diff (by fun_prop)) h1

end TwoThirds
