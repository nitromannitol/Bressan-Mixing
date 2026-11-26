import Bressan.SpeedConcurrent
import Bressan.BandsRealization

/-! # Realizations run one after another or at the same time, with bounds on the speed

If the speeds of two flows are at most `σ` and `τ`, their concatenation has speed at most
`first'(t) σ(first t) + second'(t) τ(second t)`, where `first` and `second` are the two clocks of
the concatenation. The integral of this bound is the sum of the integrals of `σ` and `τ`.
Two signed implementations whose backward flows are localized in disjoint open sets run at the same
time; the result realizes the composition of their maps, at the sum of the prices and errors, and
with every common bound on their speeds. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace Bressan.Speed
open Bressan.Repair Bressan.Bands Bressan.Concatenation

/-! ## The speed of a concatenation -/

/-- A bound on the speed of the concatenation of two flows whose speeds are bounded by `σ` and
`τ`. -/
def appendSpeed (σ τ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv first t * σ (first t) + deriv second t * τ (second t)

theorem first_monotone : Monotone first := fun a b h => by
  unfold first; exact Real.smoothTransition.monotone (by linarith)

theorem second_monotone : Monotone second := fun a b h => by
  unfold second; exact Real.smoothTransition.monotone (by linarith)

theorem first_zero : first 0 = 0 := by simp [first]
theorem first_one : first 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
theorem second_zero : second 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
theorem second_one : second 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)

theorem deriv_first_smooth : ContDiff ℝ ∞ (deriv first) :=
  ContDiff.deriv' (n := ∞) (by simpa using first_smooth)

theorem deriv_second_smooth : ContDiff ℝ ∞ (deriv second) :=
  ContDiff.deriv' (n := ∞) (by simpa using second_smooth)

/-- `σ` is a smooth nonnegative function of time whose integral over `[0,1]` is at most `V`. -/
def SpeedProfile (σ : ℝ → ℝ) (V : ℝ) : Prop :=
  ContDiff ℝ ∞ σ ∧ (∀ t, 0 ≤ σ t) ∧ ∫ t in (0:ℝ)..1, σ t ≤ V

theorem SpeedProfile.const {c : ℝ} (hc : 0 ≤ c) : SpeedProfile (fun _ => c) c :=
  ⟨contDiff_const, fun _ => hc, by simp⟩

theorem SpeedProfile.mono {σ : ℝ → ℝ} {V W : ℝ} (h : SpeedProfile σ V) (hVW : V ≤ W) :
    SpeedProfile σ W :=
  ⟨h.1, h.2.1, h.2.2.trans hVW⟩

/-- Change of variables along a clock running from `0` to `1`. -/
theorem integral_clock {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    {σ : ℝ → ℝ} (hσ : Continuous σ) :
    ∫ t in (0:ℝ)..1, deriv φ t * σ (φ t) = ∫ t in (0:ℝ)..1, σ t := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1) (f := φ) (f' := deriv φ)
    (g := σ) (fun x _ => ((hφ.differentiable (by decide)) x).hasDerivAt)
    ((hφ.continuous_deriv (by decide)).continuousOn) hσ
  rw [h0, h1] at h
  rw [← h]
  congr 1
  ext t
  simp [Function.comp, mul_comm]

theorem SpeedProfile.append {σ τ : ℝ → ℝ} {V W : ℝ} (hσ : SpeedProfile σ V)
    (hτ : SpeedProfile τ W) :
    SpeedProfile (appendSpeed σ τ) (V + W) := by
  obtain ⟨sσ, nσ, iσ⟩ := hσ
  obtain ⟨sτ, nτ, iτ⟩ := hτ
  have c₁ : Continuous (fun t => deriv first t * σ (first t)) :=
    deriv_first_smooth.continuous.mul (sσ.continuous.comp first_smooth.continuous)
  have c₂ : Continuous (fun t => deriv second t * τ (second t)) :=
    deriv_second_smooth.continuous.mul (sτ.continuous.comp second_smooth.continuous)
  refine ⟨?_, ?_, ?_⟩
  · exact (deriv_first_smooth.mul (sσ.comp first_smooth)).add
      (deriv_second_smooth.mul (sτ.comp second_smooth))
  · intro t
    exact add_nonneg (mul_nonneg first_monotone.deriv_nonneg (nσ _))
      (mul_nonneg second_monotone.deriv_nonneg (nτ _))
  · unfold appendSpeed
    rw [intervalIntegral.integral_add (c₁.intervalIntegrable _ _) (c₂.intervalIntegrable _ _),
      integral_clock first_smooth first_zero first_one sσ.continuous,
      integral_clock second_smooth second_zero second_one sτ.continuous]
    linarith

theorem SpeedBound.mono {X : IncompressibleFlow} {σ τ : ℝ → ℝ} (h : SpeedBound X σ)
    (hle : ∀ t ∈ Icc (0:ℝ) 1, σ t ≤ τ t) : SpeedBound X τ :=
  fun t ht p => (h t ht p).trans (hle t ht)

theorem speedBound_stationary {σ : ℝ → ℝ} (hσ : ∀ t, 0 ≤ σ t) : SpeedBound stationary σ := by
  intro t _ p
  change ‖(0:Plane)‖ ≤ σ t
  simpa using hσ t

/-- The speed of a concatenation is bounded in terms of the bounds on the speeds of its parts. -/
theorem SpeedBound.append {X Y : IncompressibleFlow} {σ τ : ℝ → ℝ} (hX : SpeedBound X σ)
    (hY : SpeedBound Y τ) : SpeedBound (append X Y) (appendSpeed σ τ) := by
  intro t _ p
  change ‖deriv first t • X.velocity (first t) p + deriv second t • Y.velocity (second t) p‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  have d₁ : 0 ≤ deriv first t := first_monotone.deriv_nonneg
  have d₂ : 0 ≤ deriv second t := second_monotone.deriv_nonneg
  rw [norm_smul, norm_smul, Real.norm_of_nonneg d₁, Real.norm_of_nonneg d₂]
  exact add_le_add (mul_le_mul_of_nonneg_left (hX _ (first_range t) p) d₁)
    (mul_le_mul_of_nonneg_left (hY _ (second_range t) p) d₂)

theorem speedIntegralBound_of_profile {X : IncompressibleFlow} {σ : ℝ → ℝ} {V : ℝ}
    (hσ : SpeedProfile σ V) (h : SpeedBound X σ) : SpeedIntegralBound X V :=
  ⟨σ, hσ.1, hσ.2.1, h, hσ.2.2⟩

theorem SpeedIntegralBound.mono {X : IncompressibleFlow} {V W : ℝ} (h : SpeedIntegralBound X V)
    (hVW : V ≤ W) : SpeedIntegralBound X W := by
  obtain ⟨σ, s, n, b, i⟩ := h
  exact ⟨σ, s, n, b, i.trans hVW⟩

/-- Running two flows one after the other adds the integrals of their speeds. -/
theorem speedIntegralBound_append {X Y : IncompressibleFlow} {V W : ℝ}
    (hX : SpeedIntegralBound X V) (hY : SpeedIntegralBound Y W) :
    SpeedIntegralBound (append X Y) (V + W) := by
  obtain ⟨σ, s, n, b, i⟩ := hX
  obtain ⟨τ, s', n', b', i'⟩ := hY
  exact speedIntegralBound_of_profile (SpeedProfile.append ⟨s, n, i⟩ ⟨s', n', i'⟩)
    (b.append b')

theorem speedIntegralBound_stationary : SpeedIntegralBound stationary 0 :=
  speedIntegralBound_of_profile (SpeedProfile.const le_rfl)
    (speedBound_stationary (fun _ => le_rfl))

/-! ## Implementations with bounds on the speed -/

/-- A signed implementation whose backward flow is localized in `U` and has speed at most `σ`. -/
structure LocalImplementation (f : Torus → Torus) (price error : ℝ) (U : Set Plane)
    (σ : ℝ → ℝ) extends SignedImplementation f price error where
  localized : Localized backward U
  bounded : SpeedBound backward σ

/-- A signed implementation whose backward flow has integral of the speed at most `V`. -/
structure SpeedImplementation (f : Torus → Torus) (price error V : ℝ)
    extends SignedImplementation f price error where
  speed : SpeedIntegralBound backward V

/-- For every positive error, `f` has a signed implementation at the given price, localized in
`U`, with speed at most `σ`. -/
def LocallyRealizable (f : Torus → Torus) (price : ℝ) (U : Set Plane) (σ : ℝ → ℝ) : Prop :=
  ∀ ε > 0, Nonempty (LocalImplementation f price ε U σ)

/-- For every positive error, `f` has a signed implementation at the given price whose integral of
the speed is at most `V`. -/
def SpeedRealizable (f : Torus → Torus) (price V : ℝ) : Prop :=
  ∀ ε > 0, Nonempty (SpeedImplementation f price ε V)

variable {f g : Torus → Torus} {p q e e' : ℝ}

/-- Two signed implementations compose, given a flow whose time-one map is the composition of
their backward time-one maps. -/
def _root_.Bressan.Bands.SignedImplementation.compose (A : SignedImplementation f p e)
    (W : SignedImplementation g q e') (Z : IncompressibleFlow)
    (hZ : ∀ x, Z.trajectory 1 x = A.backward.trajectory 1 (W.backward.trajectory 1 x))
    (hc : cost Z ≤ cost A.backward + cost W.backward) :
    SignedImplementation (fun x => g (f x)) (p + q) (e + e') where
  forward := A.forward.trans W.forward
  preserves := W.preserves.comp A.preserves
  backward := Z
  projects := by intro x; rw [hZ, A.projects, W.projects]; rfl
  paid := hc.trans (add_le_add A.paid W.paid)
  exception := A.exception ∪ A.forward ⁻¹' W.exception
  measurableException := A.measurableException.union (A.forward.measurable W.measurableException)
  area := by
    calc
      _ ≤ volume.real A.exception + volume.real (A.forward ⁻¹' W.exception) :=
        measureReal_union_le _ _
      _ = volume.real A.exception + volume.real W.exception := by
        simp only [Measure.real, A.preserves.measure_preimage_equiv]
      _ ≤ e + e' := add_le_add A.area W.area
  agrees := by
    intro x hx
    have ha : x ∉ A.exception := fun h => hx (Or.inl h)
    have hw : A.forward x ∉ W.exception := fun h => hx (Or.inr h)
    change W.forward (A.forward x) = g (f x)
    rw [W.agrees _ hw, A.agrees _ ha]

def _root_.Bressan.Bands.SignedImplementation.weaken {p' e' : ℝ} (A : SignedImplementation f p e)
    (hf : ∀ x, f x = g x) (hp : p ≤ p') (he : e ≤ e') : SignedImplementation g p' e' :=
  { A with
    paid := A.paid.trans hp
    area := A.area.trans he
    agrees := fun x hx => (A.agrees x hx).trans (hf x) }

/-- The stationary flow implements the identity. -/
def _root_.Bressan.Bands.SignedImplementation.identity {e : ℝ} (he : 0 ≤ e) :
    SignedImplementation (fun x => x) 0 e where
  forward := MeasurableEquiv.refl _
  preserves := MeasurePreserving.id _
  backward := stationary
  projects := fun _ => rfl
  paid := stationary_cost.le
  exception := ∅
  measurableException := MeasurableSet.empty
  area := by simpa using he
  agrees := fun _ _ => rfl

def LocalImplementation.weaken {p' e' : ℝ} {U U' : Set Plane} {σ σ' : ℝ → ℝ}
    (A : LocalImplementation f p e U σ) (hf : ∀ x, f x = g x) (hp : p ≤ p') (he : e ≤ e')
    (hU : U ⊆ U') (hU' : IsOpen U') (hσ : ∀ t ∈ Icc (0:ℝ) 1, σ t ≤ σ' t) :
    LocalImplementation g p' e' U' σ' :=
  ⟨A.toSignedImplementation.weaken hf hp he, A.localized.mono hU hU', A.bounded.mono hσ⟩

/-- Sequential composition of localized implementations. -/
def LocalImplementation.seq {U : Set Plane} {σ τ : ℝ → ℝ} (A : LocalImplementation f p e U σ)
    (W : LocalImplementation g q e' U τ) :
    LocalImplementation (fun x => g (f x)) (p + q) (e + e') U (appendSpeed τ σ) :=
  ⟨A.toSignedImplementation.compose W.toSignedImplementation (append W.backward A.backward)
      (fun x => endpoint_motion _ _ x) (le_of_eq (by rw [cost_append, add_comm])),
    W.localized.append A.localized, W.bounded.append A.bounded⟩

/-- Concurrent composition of implementations localized in disjoint sets. -/
theorem LocalImplementation.par {U V : Set Plane} {σ : ℝ → ℝ} (A : LocalImplementation f p e U σ)
    (W : LocalImplementation g q e' V σ) (hUV : Disjoint U V) :
    Nonempty (LocalImplementation (fun x => g (f x)) (p + q) (e + e') (U ∪ V) σ) := by
  obtain ⟨Z, hZ, vel, traj, cZ⟩ :=
    concurrent A.backward W.backward A.localized W.localized hUV
  exact ⟨⟨A.toSignedImplementation.compose W.toSignedImplementation Z traj cZ, hZ,
    fun t ht x => by
      change ‖Z.velocity t x‖ ≤ σ t
      rw [vel]
      exact speed_sum A.localized W.localized hUV A.bounded W.bounded t ht x⟩⟩

def SpeedImplementation.weaken {p' e' V V' : ℝ} (A : SpeedImplementation f p e V)
    (hf : ∀ x, f x = g x) (hp : p ≤ p') (he : e ≤ e') (hV : V ≤ V') :
    SpeedImplementation g p' e' V' :=
  ⟨A.toSignedImplementation.weaken hf hp he, A.speed.mono hV⟩

/-- Sequential composition of implementations adds the integrals of the speeds. -/
def SpeedImplementation.seq {V W : ℝ} (A : SpeedImplementation f p e V)
    (B : SpeedImplementation g q e' W) :
    SpeedImplementation (fun x => g (f x)) (p + q) (e + e') (V + W) :=
  ⟨A.toSignedImplementation.compose B.toSignedImplementation (append B.backward A.backward)
      (fun x => endpoint_motion _ _ x) (le_of_eq (by rw [cost_append, add_comm])),
    by rw [add_comm V W]; exact speedIntegralBound_append B.speed A.speed⟩

/-! ## The same statements for every positive error -/

theorem LocallyRealizable.weaken {p' : ℝ} {U U' : Set Plane} {σ σ' : ℝ → ℝ}
    (h : LocallyRealizable f p U σ) (hf : ∀ x, f x = g x) (hp : p ≤ p') (hU : U ⊆ U')
    (hU' : IsOpen U') (hσ : ∀ t ∈ Icc (0:ℝ) 1, σ t ≤ σ' t) : LocallyRealizable g p' U' σ' := by
  intro ε hε
  obtain ⟨A⟩ := h ε hε
  exact ⟨A.weaken hf hp le_rfl hU hU' hσ⟩

theorem LocallyRealizable.isOpen {U : Set Plane} {σ : ℝ → ℝ} (h : LocallyRealizable f p U σ) :
    IsOpen U := by
  obtain ⟨A⟩ := h 1 one_pos
  exact A.localized.isOpen

theorem LocallyRealizable.seq {U : Set Plane} {σ τ : ℝ → ℝ} (hA : LocallyRealizable f p U σ)
    (hW : LocallyRealizable g q U τ) :
    LocallyRealizable (fun x => g (f x)) (p + q) U (appendSpeed τ σ) := by
  intro ε hε
  obtain ⟨A⟩ := hA (ε/2) (half_pos hε)
  obtain ⟨W⟩ := hW (ε/2) (half_pos hε)
  exact ⟨(A.seq W).weaken (fun _ => rfl) le_rfl (by linarith) subset_rfl hA.isOpen
    (fun _ _ => le_rfl)⟩

theorem LocallyRealizable.par {U V : Set Plane} {σ : ℝ → ℝ} (hA : LocallyRealizable f p U σ)
    (hW : LocallyRealizable g q V σ) (hUV : Disjoint U V) :
    LocallyRealizable (fun x => g (f x)) (p + q) (U ∪ V) σ := by
  intro ε hε
  obtain ⟨A⟩ := hA (ε/2) (half_pos hε)
  obtain ⟨W⟩ := hW (ε/2) (half_pos hε)
  obtain ⟨Z⟩ := A.par W hUV
  exact ⟨Z.weaken (fun _ => rfl) le_rfl (by linarith) subset_rfl Z.localized.isOpen
    (fun _ _ => le_rfl)⟩

theorem locallyRealizable_id {U : Set Plane} {σ : ℝ → ℝ} (hU : IsOpen U) (hσ : ∀ t, 0 ≤ σ t) :
    LocallyRealizable (fun x => x) 0 U σ := fun _ hε =>
  ⟨⟨SignedImplementation.identity hε.le, stationary_localized hU, speedBound_stationary hσ⟩⟩

theorem LocallyRealizable.toSpeed {U : Set Plane} {σ : ℝ → ℝ} {V : ℝ}
    (h : LocallyRealizable f p U σ) (hσ : SpeedProfile σ V) : SpeedRealizable f p V := by
  intro ε hε
  obtain ⟨A⟩ := h ε hε
  exact ⟨⟨A.toSignedImplementation, speedIntegralBound_of_profile hσ A.bounded⟩⟩

theorem SpeedRealizable.weaken {p' V V' : ℝ} (h : SpeedRealizable f p V) (hf : ∀ x, f x = g x)
    (hp : p ≤ p') (hV : V ≤ V') : SpeedRealizable g p' V' := by
  intro ε hε
  obtain ⟨A⟩ := h ε hε
  exact ⟨A.weaken hf hp le_rfl hV⟩

theorem SpeedRealizable.seq {V W : ℝ} (hA : SpeedRealizable f p V) (hB : SpeedRealizable g q W) :
    SpeedRealizable (fun x => g (f x)) (p + q) (V + W) := by
  intro ε hε
  obtain ⟨A⟩ := hA (ε/2) (half_pos hε)
  obtain ⟨B⟩ := hB (ε/2) (half_pos hε)
  exact ⟨(A.seq B).weaken (fun _ => rfl) le_rfl (by linarith) le_rfl⟩

theorem speedRealizable_id : SpeedRealizable (fun x => x) 0 0 := fun _ hε =>
  ⟨⟨SignedImplementation.identity hε.le, speedIntegralBound_stationary⟩⟩

/-! ## Words -/

section Words
variable {ι α : Type*} (ideal : α → Torus → Torus) (price : α → ℝ) (words : ι → List α)

theorem forwardWord_flatMap_cons (a : ι) (l : List ι) (x : Torus) :
    forwardWord ideal ((a :: l).flatMap words) x =
      forwardWord ideal (l.flatMap words) (forwardWord ideal (words a) x) := by
  simp [forwardWord, List.flatMap_cons, List.foldl_append]

theorem price_flatMap_cons (a : ι) (l : List ι) :
    (((a :: l).flatMap words).map price).sum =
      ((words a).map price).sum + ((l.flatMap words).map price).sum := by
  simp [List.flatMap_cons, List.map_append, List.sum_append]

/-- The union of the sets `U i` over the members of a list. -/
def listUnion (U : ι → Set Plane) : List ι → Set Plane
  | [] => ∅
  | a :: l => U a ∪ listUnion U l

theorem disjoint_listUnion {U : ι → Set Plane} {a : ι} {l : List ι}
    (h : ∀ b ∈ l, Disjoint (U a) (U b)) : Disjoint (U a) (listUnion U l) := by
  induction l with
  | nil => exact disjoint_bot_right
  | cons b l ih =>
    exact Disjoint.union_right (h b List.mem_cons_self)
      (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)))

/-- The words of a list of indices, localized in pairwise disjoint sets with a common bound on
the speed, run at the same time. -/
theorem LocallyRealizable.parList (U : ι → Set Plane) {σ : ℝ → ℝ} (hσ : ∀ t, 0 ≤ σ t)
    (l : List ι) (hl : l.Pairwise (fun i j => Disjoint (U i) (U j)))
    (H : ∀ j ∈ l, LocallyRealizable (forwardWord ideal (words j)) (((words j).map price).sum)
      (U j) σ) :
    LocallyRealizable (forwardWord ideal (l.flatMap words)) (((l.flatMap words).map price).sum)
      (listUnion U l) σ := by
  induction l with
  | nil => exact locallyRealizable_id isOpen_empty hσ
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hl
    have T := ih hl (fun j hj => H j (List.mem_cons_of_mem _ hj))
    have Z := (H a List.mem_cons_self).par T (disjoint_listUnion ha)
    exact Z.weaken (fun x => (forwardWord_flatMap_cons ideal words a l x).symm)
      (price_flatMap_cons price words a l).symm.le subset_rfl Z.isOpen (fun _ _ => le_rfl)

/-- The words of a list of indices run one after another. -/
theorem SpeedRealizable.seqList (V : ι → ℝ) (l : List ι)
    (H : ∀ j ∈ l, SpeedRealizable (forwardWord ideal (words j)) (((words j).map price).sum) (V j)) :
    SpeedRealizable (forwardWord ideal (l.flatMap words)) (((l.flatMap words).map price).sum)
      ((l.map V).sum) := by
  induction l with
  | nil => exact speedRealizable_id
  | cons a l ih =>
    have T := ih (fun j hj => H j (List.mem_cons_of_mem _ hj))
    exact ((H a List.mem_cons_self).seq T).weaken
      (fun x => (forwardWord_flatMap_cons ideal words a l x).symm)
      (price_flatMap_cons price words a l).symm.le (by simp)

end Words

end Bressan.Speed
