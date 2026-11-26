import Bressan.TurnsBasic

/-! # The objects of the proof of Lemma 4 of the paper *Mixing by turns and shears*

For a composition `ms = [φ_1, …, φ_N]`, a point `z` and a step `0 ≤ k ≤ N`, `traj ms k z` is
`z_k = φ_k ∘ ⋯ ∘ φ_1 (z)`. `turnSteps ms z` is the set `Λ(z)` of steps `k` at which `φ_k` is a turn
and `z_{k-1}` lies in its rectangle, and `nextStep ms z a` is the least element of
`Λ(z) ∪ {N + 1}` larger than `a`. The family `𝒟` of arcs (`arcs ε`) consists of the circle and, for
every `j ≥ 1` with `2^{-j} > 2ε`, of the dyadic arcs `[i 2^{-j}, (i+1) 2^{-j})` and their
translates by `2^{-j-1}`; an arc `[α, α + ℓ)` is the pair `(α, ℓ)`. `omega ms a₁ a₂ Γ` is
`ω(a₁, a₂; Γ)`, the sum over the steps strictly between `a₁` and `a₂` of the variation of the shear
functions on `Γ`, `omegaStar` is the maximal function `ω*`, and `bigOmega ε ms z` is `Ω(z)`. The
variation on an arc is the variation `eVariationOn` of the `1`-periodic function on the interval
`[α, α + ℓ)` of the real line. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Bressan.Turns

/-- The set turned by a move: its rectangle for a turn, the empty set for a shear. -/
def Move.region : Move → Set TwoTorus
  | .turn a₁ a₂ s₁ s₂ _ => rect a₁ a₂ s₁ s₂
  | .shear _ => ∅

/-- The function of a move: `g` for the vertical shear by `g`, zero for a turn. -/
def Move.profile : Move → ℝ → ℝ
  | .turn _ _ _ _ _ => 0
  | .shear g => g

/-- Whether a move is a turn. -/
def Move.isTurn : Move → Bool
  | .turn _ _ _ _ _ => true
  | .shear _ => false

/-- The move `φ_k` at step `k`, for `1 ≤ k ≤ N`; the shear by `0`, which is the identity, for `k = 0`
and for `k > N`. -/
def stepMove (ms : List Move) (k : ℕ) : Move :=
  if k = 0 then .shear 0 else ms.getD (k - 1) (.shear 0)

/-- The point `z_k = φ_k ∘ ⋯ ∘ φ_1 (z)` after the first `k` steps. -/
def traj (ms : List Move) (k : ℕ) (z : TwoTorus) : TwoTorus := compose (ms.take k) z

open scoped Classical in
/-- The steps `Λ(z)`: the `k` with `1 ≤ k ≤ N` such that `φ_k` is a turn and `z_{k-1}` lies in its
rectangle. -/
def turnSteps (ms : List Move) (z : TwoTorus) : Finset ℕ :=
  (Finset.Icc 1 ms.length).filter (fun k => traj ms (k - 1) z ∈ (stepMove ms k).region)

open scoped Classical in
/-- The least `k > a` that lies in `Λ(z)` or exceeds `N`; for `a ≤ N` it is the least element of
`Λ(z) ∪ {N + 1}` larger than `a`. -/
def nextStep (ms : List Move) (z : TwoTorus) (a : ℕ) : ℕ :=
  Nat.find (p := fun k => a < k ∧ (k ∈ turnSteps ms z ∨ ms.length < k))
    ⟨max a ms.length + 1, by omega, Or.inr (by omega)⟩

open scoped Classical in
/-- The integers `j ≥ 1` with `2^{-j} > 2ε`. -/
def scales (ε : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil (Real.logb 2 (1/ε)) + 1)).filter (fun j => 1 ≤ j ∧ 2 * ε < (2:ℝ)⁻¹ ^ j)

open scoped Classical in
/-- The family `𝒟` of arcs `[α, α + ℓ)`, given as pairs `(α, ℓ)`: the circle `[0, 1)` and, for every
`j` in `scales ε` and `0 ≤ i < 2^j`, the arcs `[i 2^{-j}, (i + 1) 2^{-j})` and
`[(i + 1/2) 2^{-j}, (i + 3/2) 2^{-j})`. -/
def arcs (ε : ℝ) : Finset (ℝ × ℝ) :=
  insert (0, 1) ((scales ε).biUnion fun j =>
    (Finset.range (2 ^ j)).image (fun i : ℕ => ((i : ℝ) * (2:ℝ)⁻¹ ^ j, (2:ℝ)⁻¹ ^ j)) ∪
    (Finset.range (2 ^ j)).image (fun i : ℕ => (((i : ℝ) + 1/2) * (2:ℝ)⁻¹ ^ j, (2:ℝ)⁻¹ ^ j)))

/-- A point of the circle lies in the arc `[α, α + ℓ)`. -/
def inArc (x : UnitAddCircle) (Γ : ℝ × ℝ) : Prop :=
  ∃ y ∈ Ico Γ.1 (Γ.1 + Γ.2), (y : UnitAddCircle) = x

/-- `ω(a₁, a₂; Γ)`: the sum over the steps `a₁ < k < a₂` of the variation of the shear function of
`φ_k` on the arc `Γ`. -/
def omega (ms : List Move) (a₁ a₂ : ℕ) (Γ : ℝ × ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioo a₁ a₂, (eVariationOn (stepMove ms k).profile (Ico Γ.1 (Γ.1 + Γ.2))).toReal

open scoped Classical in
/-- The maximal function `ω*(a₁, a₂; x)`: the largest ratio `ω(a₁, a₂; Γ)/|Γ|` over the arcs `Γ` of
`𝒟` that contain `x` (and `0` for the others). -/
def omegaStar (ε : ℝ) (ms : List Move) (a₁ a₂ : ℕ) (x : UnitAddCircle) : ℝ :=
  (arcs ε).sup' ⟨(0, 1), Finset.mem_insert_self _ _⟩
    (fun Γ => if inArc x Γ then omega ms a₁ a₂ Γ / Γ.2 else 0)

/-- `Ω(z)`: the sum of `log (1 + 4 ω*(a₁, a₃; x(z_{a₁})))` over the consecutive elements `a₁ < a₃`
of `{0} ∪ Λ(z) ∪ {N + 1}`. -/
def bigOmega (ε : ℝ) (ms : List Move) (z : TwoTorus) : ℝ :=
  ∑ a ∈ insert 0 (turnSteps ms z),
    Real.log (1 + 4 * omegaStar ε ms a (nextStep ms z a) (traj ms a z).1)

/-- The increase `log (d_ε(z_k, w_k) / d_ε(z_{k-1}, w_{k-1}))` of the truncated distance at step
`k`. -/
def stepIncrease (ε : ℝ) (ms : List Move) (k : ℕ) (z w : TwoTorus) : ℝ :=
  Real.log (truncDist ε (traj ms k z) (traj ms k w) /
    truncDist ε (traj ms (k - 1) z) (traj ms (k - 1) w))

theorem traj_zero (ms : List Move) (z : TwoTorus) : traj ms 0 z = z := by
  simp [traj, compose]

theorem stepMove_succ (ms : List Move) (k : ℕ) : stepMove ms (k + 1) = ms.getD k (.shear 0) := by
  simp [stepMove]

/-- The shear by `0` is the identity. -/
theorem shear_zero_map (z : TwoTorus) : (Move.shear 0).map z = z := by
  simp [Move.map]

/-- `z_{k+1} = φ_{k+1}(z_k)`. -/
theorem traj_succ (ms : List Move) (k : ℕ) (z : TwoTorus) :
    traj ms (k + 1) z = (stepMove ms (k + 1)).map (traj ms k z) := by
  rw [stepMove_succ]
  unfold traj
  rw [List.take_succ, compose_append]
  rcases lt_or_ge k ms.length with h | h
  · rw [List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
    rfl
  · rw [List.getElem?_eq_none h, List.getD_eq_default _ _ h]
    simp [compose, shear_zero_map]

/-- After all the steps, `z_N = Φ(z)`. -/
theorem traj_length (ms : List Move) (z : TwoTorus) : traj ms ms.length z = compose ms z := by
  simp [traj]

end Bressan.Turns
