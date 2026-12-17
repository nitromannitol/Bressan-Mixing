import TwoThirds.ReserveRunPair
import TwoThirds.CompressRound

/-! ## Replace all the artificial shifts and account for their children -/

noncomputable section
open Set MeasureTheory
namespace TwoThirds
open Superexponential (TwoTorus column)

theorem ReserveUsed.append (k t : ℕ) (vs ws : List VStep) (i : Fin 2) :
    ReserveUsed k t (vs ++ ws) i = ReserveUsed k t vs i + ReserveUsed k t ws i := by
  simp only [ReserveUsed, List.countP_append, Nat.cast_add, add_mul]

theorem ReserveUsed.nonneg (k t : ℕ) (vs : List VStep) (i : Fin 2) :
    0 ≤ ReserveUsed k t vs i :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Sec4_w_pos k t).le)

theorem ReserveCursor.used {k t : ℕ} {edge p : Fin 2 → ℝ} (hp : ReserveCursor k t edge p)
    (vs : List VStep) (hmax : ∀ i, p i + ReserveUsed k t vs i ≤ edge i) :
    ReserveCursor k t edge (fun i => p i + ReserveUsed k t vs i) := by
  intro i
  refine ⟨(hp i).1.trans (le_add_of_nonneg_right (ReserveUsed.nonneg k t vs i)),
    hmax i, (hp i).2.2.add (reserve_grid ?_)⟩
  have hw := Sec4_e_w k t
  have h2 : Sec4_Mul (Par.e k t) (2 * Par.w k t) := by rw [two_mul]; exact hw.add hw
  simpa only [ReserveUsed, Int.cast_natCast] using h2.zmul (vs.countP (VStep.across i))

theorem ReserveTotal.append (k t : ℕ) (vs ws : List VStep) :
    ReserveTotal k t (vs ++ ws) = ReserveTotal k t vs + ReserveTotal k t ws := by
  simp only [ReserveTotal, ReserveUsed.append]
  ring

theorem reserve_substitution : ReserveSubstitution := by
  obtain ⟨C, hC, single⟩ := reserve_single
  refine ⟨C, hC, ?_⟩
  intro k J t lo hi edge vs hk ht layout blocks
  induction blocks with
  | @moves ms loc safe =>
    intro hv _ p hp _
    have hv' : ∀ μ ∈ ms, μ.Valid := fun μ hμ =>
      hv (.move μ) (List.mem_map_of_mem hμ)
    have zero : ∀ i, ReserveUsed k t (ms.map VStep.move) i = 0 := by
      intro i
      have e : (ms.map VStep.move).countP (VStep.across i) = 0 := List.countP_eq_zero.mpr
        fun s hs => by
          obtain ⟨μ, _, rfl⟩ := List.mem_map.mp hs
          simp [VStep.across]
      simp [ReserveUsed, e]
    simp only [ReserveTotal, zero, add_zero, mul_zero, Compress_cost_moves, Compress_flatMap_move]
    exact ReserveProgram.ordinary layout hp hv' loc safe
  | @vexch ms i θ loc safe =>
    intro hv ho p hp hmax
    have max := hmax i
    simp [ReserveUsed, VStep.across] at max
    have tot : ReserveTotal k t [.vexch i θ ms] = 2 * Par.w k t := by
      fin_cases i <;> simp [ReserveTotal, ReserveUsed, VStep.across]
    have eq : (fun j => p j + ReserveUsed k t [.vexch i θ ms] j) =
        ReserveAdvance p i (2 * Par.w k t) := by
      funext j
      by_cases h : j = i
      · subst j
        simp [ReserveAdvance, ReserveUsed, VStep.across]
      · simp [ReserveAdvance, ReserveUsed, VStep.across, h, Ne.symm h]
    rw [eq, tot, List.flatMap_singleton, List.map_singleton, List.sum_singleton]
    exact reserve_pair single hk ht layout hp i (hv _ List.mem_cons_self) (ho _ List.mem_cons_self)
      loc safe max
  | @append vs ws _ _ ih ih' =>
    intro hv ho p hp hmax
    have first : ∀ i, p i + ReserveUsed k t vs i ≤ edge i := by
      intro i
      have h := hmax i
      rw [ReserveUsed.append] at h
      linarith [ReserveUsed.nonneg k t ws i]
    have h1 := ih (fun s h => hv s (List.mem_append_left _ h))
      (fun s h => ho s (List.mem_append_left _ h)) p hp first
    have h2 := ih' (fun s h => hv s (List.mem_append_right _ h))
      (fun s h => ho s (List.mem_append_right _ h)) _ (hp.used vs first)
      (fun i => by simpa only [ReserveUsed.append, add_assoc] using hmax i)
    have h := h1.append h2
    have e : (fun i => p i + ReserveUsed k t (vs ++ ws) i) =
        (fun i => p i + ReserveUsed k t vs i + ReserveUsed k t ws i) := by
      funext i
      rw [ReserveUsed.append, add_assoc]
    rw [e, ReserveTotal.append, List.map_append, List.sum_append, List.flatMap_append, mul_add,
      add_add_add_comm ((vs.map VStep.cost).sum)]
    exact h

end TwoThirds
