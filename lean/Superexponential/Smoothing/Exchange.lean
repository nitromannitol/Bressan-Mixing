import Mathlib

/-! Adapted from `lean/Bressan/Exchange.lean`,
in the formalization of the earlier papers in this repository. -/

namespace Superexponential.Smoothing.StripExchange

variable {X : Type} (exchange correction : X → X)

inductive Event (X : Type) where
  | shear (f : X → X)
  | other (f : X → X)

def Event.map : Event X → X → X
  | .shear f | .other f => f

def run (events : List (Event X)) (x : X) : X :=
  events.foldl (fun y event => event.map y) x

def corrected (events : List (Event X)) (x : X) : X :=
  events.foldl (fun y event => match event with
    | .shear f => f (correction y)
    | .other f => f y) x

def LocalIdentity (event : Event X) : Prop :=
  match event with
  | .shear f => ∀ x, exchange (f (exchange x)) = f (correction x)
  | .other f => ∀ x, exchange (f (exchange x)) = f x

theorem exchange_run (inv : ∀ x, exchange (exchange x) = x)
    (events : List (Event X))
    (valid : ∀ event ∈ events, LocalIdentity exchange correction event) (x : X) :
    exchange (run events (exchange x)) = corrected correction events x := by
  induction events generalizing x with
  | nil => exact inv x
  | cons e tail ih =>
    have h := valid e (by simp)
    have ht : ∀ a ∈ tail, LocalIdentity exchange correction a :=
      fun a ha => valid a (List.mem_cons_of_mem e ha)
    cases e with
    | shear f =>
      change exchange (run tail (f (exchange x))) = corrected correction tail (f (correction x))
      rw [← h x, ← ih ht, inv]
    | other f =>
      change exchange (run tail (f (exchange x))) = corrected correction tail (f x)
      rw [← h x, ← ih ht, inv]

end Superexponential.Smoothing.StripExchange
