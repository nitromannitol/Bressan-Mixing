import TwoThirds.MovesMeasure
import TwoThirds.Path
import TwoThirds.Refine
import TwoThirds.Edge1

/-!
The group mends act on disjoint pairs of open rectangles. The intermediate half turns can use
the space between a pair. The composed map acts on its pair almost everywhere and the sequence
fixes points outside the closed spans.
-/

noncomputable section

open Set Filter MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus)

theorem GroupMend_parallel {ι : Type*} (L : List ι) (B : ι → Set TwoTorus)
    (f : ι → TwoTorus → TwoTorus) (ms : ι → List Move)
    (hB : L.Pairwise fun i j => Disjoint (B i) (B j))
    (hv : ∀ i ∈ L, ∀ μ ∈ ms i, μ.Valid)
    (hmap : ∀ i ∈ L, MapsTo (f i) (B i) (B i))
    (hfix : ∀ i ∈ L, ∀ z ∉ B i, f i z = z)
    (hae : ∀ i ∈ L, compose (ms i) =ᵐ[volume] f i) :
    ∀ᵐ z : TwoTorus,
      (∀ i ∈ L, z ∈ B i → compose (L.flatMap ms) z = f i z) ∧
      ((∀ i ∈ L, z ∉ B i) → compose (L.flatMap ms) z = z) := by
  induction L with
  | nil => exact Eventually.of_forall fun _ => ⟨by simp, fun _ => rfl⟩
  | cons i L ih =>
    have hi : i ∈ i :: L := List.mem_cons_self
    have hm (j) (hj : j ∈ L) : j ∈ i :: L := List.mem_cons_of_mem _ hj
    obtain ⟨hdis, htail⟩ := List.pairwise_cons.1 hB
    have ht := ih htail (fun j hj => hv j (hm j hj)) (fun j hj => hmap j (hm j hj))
      (fun j hj => hfix j (hm j hj)) (fun j hj => hae j (hm j hj))
    have hmp := MovesM_compose_mp (ms i) (hv i hi)
    filter_upwards [hae i hi, hmp.quasiMeasurePreserving.ae ht] with z he hz
    change compose (ms i) z = f i z at he
    change (∀ j ∈ L, compose (ms i) z ∈ B j →
      compose (L.flatMap ms) (compose (ms i) z) = f j (compose (ms i) z)) ∧
      ((∀ j ∈ L, compose (ms i) z ∉ B j) →
        compose (L.flatMap ms) (compose (ms i) z) = compose (ms i) z) at hz
    rw [he] at hz
    simp only [List.flatMap_cons, compose_append, he]
    constructor
    · intro j hj hzj
      rcases List.mem_cons.1 hj with hji | hj
      · subst j
        exact hz.2 fun l hl => disjoint_left.1 (hdis l hl) (hmap i hi hzj)
      · have hzi : z ∉ B i := fun h => disjoint_left.1 (hdis j hj) h hzj
        have hzi' := hfix i hi z hzi
        rw [hzi'] at hz ⊢
        exact hz.1 j hj hzj
    · intro hzout
      have hzi := hfix i hi z (hzout i hi)
      rw [hzi] at hz ⊢
      exact hz.2 fun j hj => hzout j (hm j hj)

theorem GroupMend_fixed {ι : Type*} (L : List ι) (ms : ι → List Move) (z : TwoTorus)
    (hz : ∀ i ∈ L, compose (ms i) z = z) : compose (L.flatMap ms) z = z := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.flatMap_cons, compose_append, hz i List.mem_cons_self]
    exact ih fun j hj => hz j (List.mem_cons_of_mem _ hj)

theorem GroupMend_exchange_map {R R' : Set TwoTorus} {d : TwoTorus}
    (hr : ∀ z ∈ R, z + d ∈ R') (hr' : ∀ z ∈ R', z - d ∈ R) :
    MapsTo (exchange R R' d) (R ∪ R') (R ∪ R') := by
  intro z hz
  by_cases h : z ∈ R
  · rw [ex_left h]; exact Or.inr (hr z h)
  · have hrz := hz.resolve_left h
    rw [ex_right h hrz]; exact Or.inl (hr' z hrz)

theorem GroupMend_exchange_fix {R R' : Set TwoTorus} (d : TwoTorus) {z : TwoTorus}
    (hz : z ∉ R ∪ R') : exchange R R' d z = z :=
  ex_none (fun hz' => hz (Or.inl hz')) (fun hz' => hz (Or.inr hz'))

theorem GroupMend_assemble {n : ℕ} (R R' C : Fin n → Set TwoTorus) (d : TwoTorus) (cost : ℝ)
    (hpair : ∀ i j, i ≠ j → Disjoint (R i ∪ R' i) (R j ∪ R' j))
    (hR : ∀ i, ∀ z ∈ R i, z + d ∈ R' i) (hR' : ∀ i, ∀ z ∈ R' i, z - d ∈ R i)
    (hmoves : ∀ i, ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ cost ∧
      (∀ z ∉ C i, compose ms z = z) ∧
      compose ms =ᵐ[volume] exchange (R i) (R' i) d) :
    ∃ ms : List Move, (∀ μ ∈ ms, μ.IsHalf ∧ μ.Valid) ∧ totalCost ms ≤ n * cost ∧
      (∀ z, (∀ i, z ∉ C i) → compose ms z = z) ∧
      ∀ᵐ z : TwoTorus, (∀ i, z ∈ R i ∪ R' i → compose ms z = exchange (R i) (R' i) d z) ∧
        ((∀ i, z ∉ R i ∪ R' i) → compose ms z = z) := by
  choose ms hv hc hfix hae using hmoves
  let L := List.finRange n
  have hd : L.Pairwise fun i j => Disjoint (R i ∪ R' i) (R j ∪ R' j) :=
    (List.nodup_finRange n).imp (fun hne => hpair _ _ hne)
  refine ⟨L.flatMap ms, flatMap_valid _ _ (fun i _ => hv i), ?_, ?_, ?_⟩
  · rw [totalCost_flatMap, ← List.sum_toFinset _ (List.nodup_finRange n)]
    calc
      ∑ i ∈ L.toFinset, totalCost (ms i) ≤ ∑ _i ∈ L.toFinset, cost := Finset.sum_le_sum fun i _ => hc i
      _ = (n : ℝ) * cost := by simp [L]
  · intro z hz
    exact GroupMend_fixed L ms z fun i _ => hfix i z (hz i)
  · have h := GroupMend_parallel L (fun i => R i ∪ R' i) (fun i => exchange (R i) (R' i) d) ms hd
      (fun i _ μ hμ => (hv i μ hμ).2) (fun i _ => GroupMend_exchange_map (hR i) (hR' i))
      (fun _ _ _ hz => GroupMend_exchange_fix d hz) (fun i _ => hae i)
    filter_upwards [h] with z hz
    exact ⟨fun i => hz.1 i (List.mem_finRange i), fun hn => hz.2 fun i _ => hn i⟩

end TwoThirds
