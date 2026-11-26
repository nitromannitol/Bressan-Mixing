import Bressan.PlaneODE

/-! # Products of planar flows with a cube

Auxiliary results for the end of Section 3 of the companion paper. The space `ℝ^(k+2)` is
identified with `ℝ² × ℝ^k` by a linear equivalence that preserves volume. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal NNReal Topology
namespace Bressan.Separation.Dimension

/-- The splitting of a point of `ℝ^(k+2)` into its first two and its last `k` coordinates. -/
def splitLinear (k : ℕ) : Space (k+2) ≃ₗ[ℝ] Plane × Space k where
  toFun x := (WithLp.toLp 2 ![x 0, x 1], WithLp.toLp 2 (fun i => x (i.addNat 2)))
  invFun p := WithLp.toLp 2
    (fun i : Fin (k+2) => if h : (i : ℕ) < 2 then p.1 ⟨i, h⟩ else p.2 ⟨i - 2, by omega⟩)
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> simp
    · ext i; simp
  map_smul' c x := by
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> simp
    · ext i; simp
  left_inv x := by
    ext ⟨i, hi⟩
    dsimp only [WithLp.ofLp_toLp]
    split_ifs with h
    · interval_cases i <;> rfl
    · exact congrArg x.ofLp (Fin.ext (by simp; omega))
  right_inv p := by
    rcases p with ⟨z, w⟩
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> simp
    · ext i
      simp

/-- The splitting as a continuous linear equivalence. -/
def split (k : ℕ) : Space (k+2) ≃L[ℝ] Plane × Space k :=
  (splitLinear k).toContinuousLinearEquiv

theorem split_apply_fst {k : ℕ} (x : Space (k+2)) :
    (split k x).1 = WithLp.toLp 2 ![x 0, x 1] := rfl

theorem split_apply_snd {k : ℕ} (x : Space (k+2)) :
    (split k x).2 = WithLp.toLp 2 (fun i => x (i.addNat 2)) := rfl

/-- The splitting preserves volume. -/
theorem measurePreserving_split (k : ℕ) : MeasurePreserving (split k) := by
  let σ : Fin 2 ⊕ Fin k ≃ Fin (k+2) := finSumFinEquiv.trans (finCongr (by omega))
  have h := ((PiLp.volume_preserving_toLp (Fin 2)).prod
    (PiLp.volume_preserving_toLp (Fin k))).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin k => ℝ)).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin (k+2) => ℝ) σ).symm.comp
    (PiLp.volume_preserving_ofLp (Fin (k+2)))))
  have e : ⇑(split k) = Prod.map (WithLp.toLp 2) (WithLp.toLp 2) ∘
      ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : Fin 2 ⊕ Fin k => ℝ) ∘
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (k+2) => ℝ) σ).symm ∘ WithLp.ofLp := by
    have hs : ∀ (y : Fin (k+2) → ℝ) a,
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ).symm y a = y (σ a) :=
      fun y a => Equiv.piCongrLeft_symm_apply (fun _ => ℝ) σ y a
    funext x
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> simp [split_apply_fst, MeasurableEquiv.coe_sumPiEquivProdPi, σ] <;> rfl
    · ext i
      simp only [split_apply_snd, Function.comp_apply, MeasurableEquiv.coe_sumPiEquivProdPi,
        Prod.map, Equiv.sumPiEquivProdPi_apply, PiLp.toLp_apply, hs]
      exact congrArg x.ofLp (Fin.ext (by simp [σ]))
  rw [e]
  exact h

end Bressan.Separation.Dimension
