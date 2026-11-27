import Bressan.TwoDirectionsStretchDefs


/-! # Refinement of a shear word on a dyadic time grid -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Bressan.TwoDirections.Stretch

/-- Multiply every displacement of a step profile by the same real factor. -/
def scaleProfile (c : ℝ) (f : StepProfile) : StepProfile where
  base := c * f.base
  cuts := f.cuts
  jump p := c * f.jump p
  cuts_mem := f.cuts_mem
  sum_jump := by rw [← Finset.mul_sum, f.sum_jump, mul_zero]

theorem value_scaleProfile (c : ℝ) (f : StepProfile) (x : ℝ) :
    (scaleProfile c f).value x = c * f.value x := by
  simp only [StepProfile.value, scaleProfile, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

theorem variation_scaleProfile (c : ℝ) (f : StepProfile) :
    (scaleProfile c f).variation = |c| * f.variation := by
  simp only [StepProfile.variation, scaleProfile, Finset.mul_sum, abs_mul]

def splitMove (m : StepMove) (k : ℕ) : List StepMove :=
  match m with
  | .shear (.vertical f) => List.replicate k (.shear (.vertical (scaleProfile (k:ℝ)⁻¹ f)))
  | .shear (.horizontal f) => List.replicate k (.shear (.horizontal (scaleProfile (k:ℝ)⁻¹ f)))
  | m => [m]

theorem variation_nonneg (m : StepMove) : 0 ≤ m.variation := by
  rcases m with ⟨a,b,u,v,k⟩ | (f|f) | _ <;> simp [StepMove.variation, StepProfile.variation] <;> positivity

private theorem iter_vertical (f : StepProfile) (k : ℕ) (z : Turns.TwoTorus) :
    compose ((List.replicate k (.shear (.vertical f) : StepMove)).map StepMove.toMove) z =
      (z.1, z.2 + k • (f.value (AddCircle.equivIco 1 0 z.1 : ℝ) : UnitAddCircle)) := by
  induction k generalizing z with
  | zero => simp [compose]
  | succ k ih =>
    rw [List.replicate_succ, List.map_cons]
    change compose ((List.replicate k (.shear (.vertical f) : StepMove)).map StepMove.toMove)
      (z.1, z.2 + (f.value (AddCircle.equivIco 1 0 z.1 : ℝ) : UnitAddCircle)) = _
    rw [ih]
    congr 1
    simp only [succ_nsmul, add_assoc]
    abel

private theorem iter_horizontal (f : StepProfile) (k : ℕ) (z : Turns.TwoTorus) :
    compose ((List.replicate k (.shear (.horizontal f) : StepMove)).map StepMove.toMove) z =
      (z.1 + k • (f.value (AddCircle.equivIco 1 0 z.2 : ℝ) : UnitAddCircle), z.2) := by
  induction k generalizing z with
  | zero => simp [compose]
  | succ k ih =>
    rw [List.replicate_succ, List.map_cons]
    change compose ((List.replicate k (.shear (.horizontal f) : StepMove)).map StepMove.toMove)
      (z.1 + (f.value (AddCircle.equivIco 1 0 z.2 : ℝ) : UnitAddCircle), z.2) = _
    rw [ih]
    congr 1
    simp only [succ_nsmul, add_assoc]
    abel

theorem compose_splitMove (m : StepMove) {k : ℕ} (hk : 0 < k) (z : Turns.TwoTorus) :
    compose ((splitMove m k).map StepMove.toMove) z = m.toMove.map z := by
  have hcancel (v : ℝ) : k • (((k:ℝ)⁻¹ * v : ℝ) : UnitAddCircle) = (v : UnitAddCircle) := by
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_inv_cancel_left₀ (by exact_mod_cast hk.ne')]
  rcases m with ⟨a,b,u,v,t⟩ | (f|f) | _
  · rfl
  · rw [splitMove, iter_vertical, value_scaleProfile, hcancel]; rfl
  · rw [splitMove, iter_horizontal, value_scaleProfile, hcancel]; rfl
  · rfl

theorem total_splitMove (m : StepMove) {k : ℕ} (hk : 0 < k) :
    totalVariation (splitMove m k) = m.variation ∧
    totalTurnCost (splitMove m k) = m.toMove.turnCost := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rcases m with ⟨a,b,u,v,t⟩ | (f|f) | _ <;>
    simp [totalVariation, totalTurnCost, turnCost, splitMove,
      StepMove.variation, StepMove.toMove, Move.turnCost, Turns.Move.turnCost,
      variation_scaleProfile, abs_of_pos (inv_pos.2 hk'), hk'.ne', nsmul_eq_mul]

def slotCount (t : ℝ) (m : StepMove) : ℕ := ⌊t*m.variation⌋₊ + 1

theorem length_splitMove (t : ℝ) (m : StepMove) :
    (splitMove m (slotCount t m)).length = slotCount t m := by
  rcases m with ⟨a,b,u,v,k⟩ | (f|f) | _ <;> simp [slotCount, splitMove, StepMove.variation]

private theorem compose_append' (u v : List Move) (z : Turns.TwoTorus) :
    compose (u++v) z = compose v (compose u z) := List.foldl_append ..

private theorem totalVariation_flat (w : List StepMove) (t : ℝ) :
    totalVariation (w.flatMap fun m => splitMove m (slotCount t m)) = totalVariation w ∧
    totalTurnCost (w.flatMap fun m => splitMove m (slotCount t m)) = totalTurnCost w ∧
    compose ((w.flatMap fun m => splitMove m (slotCount t m)).map StepMove.toMove) =
      compose (w.map StepMove.toMove) := by
  induction w with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons m w ih =>
    obtain ⟨hvar,hturn,hmap⟩ := ih
    have hk : 0 < slotCount t m := Nat.zero_lt_succ _
    obtain ⟨hv,ht⟩ := total_splitMove m hk
    simp only [List.flatMap_cons, List.map_append, List.map_cons]
    refine ⟨?_, ?_, ?_⟩
    · simpa [totalVariation, List.map_append, List.sum_append] using congrArg₂ (·+·) hv hvar
    · simpa [totalTurnCost, turnCost, List.map_append, List.sum_append] using congrArg₂ (·+·) ht hturn
    · funext z
      rw [compose_append', compose_splitMove _ hk, hmap]
      rfl

private theorem length_flat_le (w : List StepMove) (t : ℝ) (ht : 0 ≤ t) :
    ((w.flatMap fun m => splitMove m (slotCount t m)).length : ℝ) ≤ w.length+t*totalVariation w := by
  induction w with
  | nil => simp [totalVariation]
  | cons m w ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.cast_add, Nat.cast_add_one,
      length_splitMove t, slotCount, Nat.cast_add_one]
    change _ ≤ _ + t * (m.variation + totalVariation w)
    linarith [Nat.floor_le (mul_nonneg ht (variation_nonneg m))]


theorem totalVariation_nonneg (w : List StepMove) : 0 ≤ totalVariation w := by
  apply List.sum_nonneg
  intro y hy
  obtain ⟨m,_,rfl⟩ := List.mem_map.1 hy
  exact variation_nonneg m

private theorem le_totalVariation {m : StepMove} {w : List StepMove} (hm : m ∈ w) :
    m.variation ≤ totalVariation w := by
  induction w with
  | nil => simp at hm
  | cons b w ih =>
    change _ ≤ b.variation + totalVariation w
    rcases List.mem_cons.1 hm with rfl | hm
    · linarith [totalVariation_nonneg w]
    · linarith [ih hm, variation_nonneg b]

private theorem split_slot {m v : StepMove} {k : ℕ} (hv : v ∈ splitMove m k) :
    v.variation = m.variation / k := by
  rcases m with ⟨a,b,u,v',t⟩ | (f|f) | _
  all_goals simp only [splitMove, List.mem_singleton, List.mem_replicate] at hv
  all_goals first
    | subst v; simp [StepMove.variation]
    | obtain ⟨_,rfl⟩ := hv; simp [StepMove.variation, variation_scaleProfile, div_eq_inv_mul]

private theorem split_valid {m v : StepMove} {k : ℕ} (hm : m.Valid) (hv : v ∈ splitMove m k) :
    v.Valid := by
  rcases m with ⟨a,b,u,v',t⟩ | (f|f) | _
  all_goals simp only [splitMove, List.mem_singleton, List.mem_replicate] at hv
  all_goals first | subst v; exact hm | rcases hv with ⟨_,rfl⟩; trivial

theorem grid_refinement (w : List StepMove) (hw : ∀ m ∈ w, m.Valid)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℕ) (v : List StepMove), v.length = 2^a ∧ (∀ m ∈ v, m.Valid) ∧
      compose (v.map StepMove.toMove) = compose (w.map StepMove.toMove) ∧
      totalVariation v = totalVariation w ∧ totalTurnCost v = totalTurnCost w ∧
      ∀ m ∈ v, m.variation ≤ min ε (2 * totalVariation v / (2:ℝ)^a) := by
  let σ := totalVariation w
  have hσ : 0 ≤ σ := totalVariation_nonneg w
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (max (2 * (w.length:ℝ)) (2*σ/ε)) (by norm_num : 1 < (2:ℝ))
  let M : ℝ := 2^a
  have hM : 0 < M := pow_pos (by norm_num) _
  have hlen : 2*(w.length:ℝ) ≤ M := (le_max_left _ _).trans ha.le
  have hεM : 2*σ / M ≤ ε := (div_le_iff₀ hM).2 (by
    have h := (div_le_iff₀ hε).1 ((le_max_right _ _).trans ha.le)
    linarith)
  let t := M / (2*σ)
  have ht : 0 ≤ t := div_nonneg hM.le (by positivity)
  have hts : t*σ ≤ M/2 := by
    dsimp [t]
    by_cases hz : σ = 0
    · simp [hz]; positivity
    · field_simp; linarith
  let u := w.flatMap fun m => splitMove m (slotCount t m)
  have hu : u.length ≤ 2^a := by
    have h := length_flat_le w t ht
    change (u.length:ℝ) ≤ (w.length:ℝ) + t*σ at h
    have hh : (u.length:ℝ) ≤ (2:ℝ)^a := by linarith
    exact_mod_cast hh
  let d := 2^a - u.length
  let v := u ++ List.replicate d .idle
  obtain ⟨hv,hr,hc⟩ := totalVariation_flat w t
  have hv' : totalVariation v = σ := by
    simpa [v,u,σ,totalVariation,StepMove.variation,List.map_append] using hv
  have hr' : totalTurnCost v = totalTurnCost w := by
    simpa [v,u,totalTurnCost,turnCost,StepMove.toMove,Move.turnCost,Turns.Move.turnCost,List.map_append] using hr
  have hid (d : ℕ) (z : Turns.TwoTorus) :
      compose ((List.replicate d StepMove.idle).map StepMove.toMove) z = z := by
    induction d generalizing z with
    | zero => rfl
    | succ d ih =>
      rw [List.replicate_succ, List.map_cons]
      change compose _ (z.1,z.2 + ((0:ℝ) : UnitAddCircle)) = _
      rw [ih]
      simp
  refine ⟨a,v,by simp [v,d,hu],?_,?_,hv',hr',?_⟩
  · intro m hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨j,hj,hm⟩ := List.mem_flatMap.1 hm
      exact split_valid (hw _ hj) hm
    · obtain ⟨_,rfl⟩ := List.mem_replicate.1 hm
      trivial
  · funext z
    change compose ((u ++ _).map _) z = _
    rw [List.map_append, compose_append', hid]
    exact congrFun hc z
  · intro m hm
    rw [hv']
    suffices m.variation ≤ 2*σ/M from le_min (this.trans hεM) this
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨j,hj,hm⟩ := List.mem_flatMap.1 hm
      let k := slotCount t j
      have hk : 0 < k := Nat.zero_lt_succ _
      rw [split_slot hm]
      by_cases hz : σ = 0
      · have hzj : j.variation = 0 := le_antisymm ((le_totalVariation hj).trans_eq hz) (variation_nonneg j)
        simp [hz,hzj]
      · have hp : 0 < 2*σ := by positivity
        have h := Nat.lt_floor_add_one (t*j.variation)
        change t*j.variation < (⌊t*j.variation⌋₊:ℝ)+1 at h
        have h' : t*j.variation ≤ (k:ℝ) := by simpa [k,slotCount] using h.le
        have hm' : M*j.variation ≤ (k:ℝ)*(2*σ) := by
          have h'' := mul_le_mul_of_nonneg_right h' hp.le
          dsimp [t] at h''
          field_simp at h'' ⊢
          nlinarith
        apply (div_le_div_iff₀ (by exact_mod_cast hk) hM).2
        linarith
    · obtain ⟨_,rfl⟩ := List.mem_replicate.1 hm
      exact div_nonneg (by positivity) hM.le

end Bressan.TwoDirections.Stretch
