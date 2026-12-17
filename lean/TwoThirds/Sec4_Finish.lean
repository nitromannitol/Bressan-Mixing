import TwoThirds.Prepared
import TwoThirds.Sec4_Execute
import TwoThirds.Sec4_Exterior

/-!
# The finish subprogram in the refinement tree

The prelude on a prepared column runs its row and cell moves, followed by exactly one
call at index `t + Q` on a bare segment. The input is aligned, the active width is the
width of the part being finished, and the image at the call agrees with that input.
-/

noncomputable section

open Set

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

/-- View a sequence of ordinary moves as a refinement program with no child calls. -/
def Sec4_movesProgram (ms : List Move) : List RStep := ms.map RStep.move

theorem Sec4_runR_prepend (R : ℕ → Input → Set TwoTorus → List Move) (ss : List RStep) :
    ∀ ms X, runR R (Sec4_movesProgram ms ++ ss) X =
      ms ++ runR R ss (compose ms '' X)
  | [], X => by simp [Sec4_movesProgram, compose]
  | μ :: ms, X => by
    have himg : compose ms '' (μ.map '' X) = compose (μ :: ms) '' X := by
      rw [← image_comp]
      rfl
    simp only [Sec4_movesProgram, List.map_cons, List.cons_append, runR]
    change μ :: runR R (Sec4_movesProgram ms ++ ss) (μ.map '' X) = _
    rw [Sec4_runR_prepend R ss ms, himg]

theorem Sec4_callsAgree_prepend (k J : ℕ) (R : ℕ → Input → Set TwoTorus → List Move)
    (ss : List RStep) : ∀ ms X,
    Sec4_callsAgree k J R (Sec4_movesProgram ms ++ ss) X ↔
      Sec4_callsAgree k J R ss (compose ms '' X)
  | [], X => by simp [Sec4_movesProgram, compose]
  | μ :: ms, X => by
    have himg : compose ms '' (μ.map '' X) = compose (μ :: ms) '' X := by
      rw [← image_comp]
      rfl
    change Sec4_callsAgree k J R (Sec4_movesProgram ms ++ ss) (μ.map '' X) ↔ _
    rw [Sec4_callsAgree_prepend k J R ss ms, himg]

theorem Sec4_movesProgram_width (k : ℕ) (ms : List Move) :
    ((Sec4_movesProgram ms).map (RStep.width k)).sum = 0 := by
  induction ms with
  | nil => rfl
  | cons μ ms ih => simpa [Sec4_movesProgram, RStep.width] using ih

theorem Sec4_movesProgram_cost (ms : List Move) :
    ((Sec4_movesProgram ms).map Sec4_stepCost).sum = totalCost ms := by
  simp [Sec4_movesProgram, Sec4_stepCost, totalCost, List.map_map, Function.comp_def]

theorem Sec4_compose_append_image (a b : List Move) (X : Set TwoTorus) :
    compose (a ++ b) '' X = compose b '' (compose a '' X) := by
  rw [← Set.image_comp]
  congr 1
  exact funext fun z => compose_append a b z

theorem Sec4_runR_append (R : ℕ → Input → Set TwoTorus → List Move) (ss ts : List RStep)
    (X : Set TwoTorus) :
    runR R (ss ++ ts) X = runR R ss X ++ runR R ts (compose (runR R ss X) '' X) := by
  induction ss generalizing X with
  | nil => simp [runR, compose]
  | cons s ss ih =>
    cases s with
    | move μ =>
      rw [List.cons_append, runR, runR, ih, List.cons_append]
      have h := Sec4_compose_append_image [μ] (runR R ss (μ.map '' X)) X
      simpa only [List.singleton_append, compose_cons, compose_nil] using
        congrArg (fun Y => μ :: (runR R ss (μ.map '' X) ++ runR R ts Y)) h.symm
    | call t S =>
      rw [List.cons_append, runR, runR, ih, List.append_assoc, Sec4_compose_append_image]

theorem Sec4_callsAgree_append (k J : ℕ) (R : ℕ → Input → Set TwoTorus → List Move)
    (ss ts : List RStep) (X : Set TwoTorus) :
    Sec4_callsAgree k J R (ss ++ ts) X ↔
      Sec4_callsAgree k J R ss X ∧ Sec4_callsAgree k J R ts (compose (runR R ss X) '' X) := by
  induction ss generalizing X with
  | nil => simp [Sec4_callsAgree, runR, compose]
  | cons s ss ih =>
    cases s with
    | move μ =>
      change Sec4_callsAgree k J R (ss ++ ts) (μ.map '' X) ↔
        Sec4_callsAgree k J R ss (μ.map '' X) ∧
          Sec4_callsAgree k J R ts (compose (μ :: runR R ss (μ.map '' X)) '' X)
      have h := Sec4_compose_append_image [μ] (runR R ss (μ.map '' X)) X
      rw [ih, show compose (μ :: runR R ss (μ.map '' X)) '' X =
         compose (runR R ss (μ.map '' X)) '' (μ.map '' X) by
           simpa only [List.singleton_append, compose_cons, compose_nil] using h]
    | call t S =>
      simp only [List.cons_append, Sec4_callsAgree, ih, runR, Sec4_compose_append_image, and_assoc]

/-- A prepared column contributes exactly one aligned child of the given active width. -/
theorem Sec4_finishPrepared :
    ∃ C > (0 : ℝ), ∀ {k J t : ℕ} {x B : ℝ}, 2 ≤ k → 0 < B →
      0 ≤ x → x + B ≤ 1 → Sec4_Mul (Par.e k t) B →
      Sec4_Mul (Par.rho k (t + Par.Q k)) x →
      ∃ ms : List Move, ∃ S : Input,
        (∀ μ ∈ ms, μ.Valid) ∧
        totalCost ms ≤ C * (Par.Lambda k : ℝ) * B ∧
        IsInput k (t + Par.Q k) S ∧ Sec4_Aligned k (t + Par.Q k) S ∧ S.length = 1 ∧
        (∀ D ∈ S, ∀ j < D.n, D.b j = 0) ∧
        activeWidth k (t + Par.Q k) S = B ∧ Par.e k t ≤ B ∧
        spanLeft S = x ∧ spanRight k (t + Par.Q k) S = x + B ∧
        Sec4_Exterior x (x + B) 0 ms ∧
        ∀ (R : ℕ → Input → Set TwoTorus → List Move) (X : Set TwoTorus),
          Sec4_IsRefineAl k J (t + Par.Q k) (R (t + Par.Q k)) →
          AgreeOn X (stripes (Par.e k t)) (column x (x + B)) →
          let ss := Sec4_movesProgram ms ++ [RStep.call (t + Par.Q k) S]
          Sec4_callsAgree k J R ss X ∧
          (∀ μ ∈ runR R ss X, μ.Valid) ∧
          AgreeOn (compose (runR R ss X) '' X) (Par.F k J) (column x (x + B)) ∧
          Sec4_Exterior x (x + B) (Par.V k * B / 2) (runR R ss X) := by
  obtain ⟨C, hC, hpre⟩ := prepared_prelude
  refine ⟨C, hC, ?_⟩
  intro k J t x B hk hB hx hxB hBgrid hxgrid
  obtain ⟨i, hi⟩ := hBgrid
  have hei := Sec4_e_pos k t
  have hip : 0 < (i : ℝ) := pos_of_mul_pos_left (hi ▸ hB) hei.le
  have hin : (0 : ℤ) ≤ i := by exact_mod_cast hip.le
  lift i to ℕ using hin with n
  have hBn : B = Par.e k t * n := by simpa [Int.cast_natCast, mul_comm] using hi
  have hn : 1 ≤ n := by
    by_contra hn
    have hn0 : n = 0 := by omega
    rw [hn0] at hBn
    simp at hBn
    linarith
  have hmin : Par.e k t ≤ B := by
    rw [hBn]
    exact le_mul_of_one_le_right hei.le (by exact_mod_cast hn)
  obtain ⟨ms, nc, hv, hc, hf, hS, hw, ha, hcall⟩ := hpre k J t x n hk hn hx (by rwa [← hBn])
  rw [← hBn] at hc hf hw hcall
  have hv' : ∀ μ ∈ ms, μ.Valid := fun μ hμ => (hv μ hμ).2
  have he := Sec4_Exterior.of_fix hx hxB hf
  have ⟨hsL, hsR⟩ := bare_span k (t + Par.Q k) x nc
  have hright : spanRight k (t + Par.Q k) [bareSegment x nc] = x + B := by
    rw [hsR, ← bare_activeWidth]
    exact congrArg (x + ·) hw
  have hbare : ∀ D ∈ [bareSegment x nc], ∀ j < D.n, D.b j = 0 := by
    intro D hD _ _
    obtain rfl := List.mem_singleton.mp hD
    rfl
  refine ⟨ms, [bareSegment x nc], hv', hc, hS, ha hxgrid, rfl, hbare, hw, hmin, hsL, hright,
    he, ?_⟩
  intro R X hR hX
  have hY := hcall X hX
  obtain ⟨hV, hA, hB⟩ := hR _ _ hS (ha hxgrid) hY
  unfold PropA at hA
  unfold PropB at hB
  rw [hsL, hright] at hA hB
  rw [hw] at hB
  have hss : runR R (Sec4_movesProgram ms ++ [RStep.call (t + Par.Q k) [bareSegment x nc]]) X =
      ms ++ R (t + Par.Q k) [bareSegment x nc] (compose ms '' X) := by
    simp [Sec4_runR_prepend, runR]
  simp only [Sec4_callsAgree_prepend, Sec4_callsAgree, and_true, hss]
  refine ⟨⟨hS, ha hxgrid, hY⟩, ?_, ?_, ?_⟩
  · intro μ hμ
    exact (List.mem_append.mp hμ).elim (hv' μ) (hV μ)
  · rwa [← Set.image_comp, show compose (R (t + Par.Q k) [bareSegment x nc] (compose ms '' X)) ∘
      compose ms = compose (ms ++ R (t + Par.Q k) [bareSegment x nc] (compose ms '' X)) from
      funext fun z => (compose_append _ _ z).symm] at hA
  · simpa only [zero_add] using he.append hB

end TwoThirds
