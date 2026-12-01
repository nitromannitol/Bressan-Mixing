import Superexponential.Smoothing.Action

/-! Realize a chronological finite list by one smooth velocity at the sum of the costs.

Adapted from `lean/Bressan/FlowList.lean`,
in the formalization of the earlier papers in this repository.
-/
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology
namespace Superexponential.Smoothing.Concatenation

def stationary : IncompressibleFlow where
  velocity := fun _ _ => 0
  trajectory := fun _ p => p
  smoothVelocity := contDiff_const
  smoothTrajectory := contDiff_snd
  periodic := by simp
  equivariant := by simp
  initial := rfl
  solves := by intro t _ p; exact hasDerivAt_const t p
  jacobian := by intro t _ p; simp
  preservesArea := fun _ _ => MeasurePreserving.id _

theorem stationary_cost : cost stationary = 0 := by
  simp [cost,stationary,gradientSize]

def run : List IncompressibleFlow → IncompressibleFlow
  | [] => stationary
  | head :: tail => append head (run tail)

theorem endpoint_run (word : List IncompressibleFlow) (p : Plane) :
    (run word).trajectory 1 p = word.foldl (fun x X => X.trajectory 1 x) p := by
  induction word generalizing p with
  | nil => rfl
  | cons hd tl ih => exact (endpoint_motion hd (run tl) p).trans (ih _)

theorem cost_run (word : List IncompressibleFlow) :
    cost (run word) = (word.map cost).sum := by
  induction word with
  | nil => exact stationary_cost
  | cons x xs ih => simp only [run,List.map_cons,List.sum_cons,cost_append,ih]

end Superexponential.Smoothing.Concatenation
