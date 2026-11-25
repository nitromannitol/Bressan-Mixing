import Bressan.ScheduleDomino

noncomputable section
open scoped Classical
namespace Bressan.Schedule.Ticket

def inspect (B : ℤ) (top i : ℕ) (n : ℤ) : List Ticket :=
  (diary B top).takeWhile (fun a => decide (a ≠ opening i n))

theorem range_split {i top : ℕ} (h : i ≤ top) :
    ∃ tail, List.range (top+1) = List.range i ++ i :: tail := by
  induction top, h using Nat.le_induction with
  | base => exact ⟨[],by simp [List.range_succ]⟩
  | succ t _ ih =>
    obtain ⟨tail,ht⟩ := ih
    exact ⟨tail ++ [t+1], by rw [List.range_succ (n:=t+1),ht]; simp⟩

theorem inspect_owners {B : ℤ} (bp : 0 < B) (ev : 2 ∣ B) (top : ℕ) (i : ℕ)
    (hit : i ≤ top) {x : ℝ} (hx0 : 0 ≤ x) (hx : x < (stop B top:ℝ)) :
    (inspect B top i (homeIndex B i x)).filterMap (owner? B x) =
      (List.range i).map (fun j => (j,homeIndex B j x)) := by
  let f := fun j => (j,homeIndex B j x)
  let p := fun (v : ℕ × ℤ) => decide (v ≠ f i)
  have heq : (fun a => (owner? B x a).all p) = (fun a => decide (a ≠ opening i (homeIndex B i x))) := by
    funext a
    cases e : owner? B x a with
    | none =>
      have hn : a ≠ opening i (homeIndex B i x) := by
        rintro rfl
        have h := (owner_some.mpr ⟨rfl,home_contains bp i x⟩ :
          owner? B x (opening i (homeIndex B i x)) = some (f i))
        rw [h] at e; contradiction
      simp [hn]
    | some c =>
      rcases c with ⟨j,n⟩
      obtain ⟨rfl,h⟩ := owner_some.mp e
      simp [p,f]
  change ((diary B top).takeWhile _).filterMap _ = _
  rw [← heq,← List.takeWhile_filterMap,owner_list bp ev top hx0 hx]
  obtain ⟨tail,eq⟩ := range_split hit
  rw [eq,List.map_append,List.map_cons]
  have h (v) (hv : v ∈ (List.range i).map f) : p v := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    have hji : j < i := List.mem_range.mp hj
    simp [p,f,hji.ne]
  rw [List.takeWhile_append_of_pos h]
  simp [p,f]

variable {B : ℤ} (bp : 0 < B) {Y : Type} [AddCommGroup Y] (rot : Rotations B Y)
  (hcrot : ∀ i n, Confined (Prod.fst ⁻¹' sourceColumn B i n) (rot.turn i n))
  (d : Y)

def stagesFrom (x : ℝ) (p : ℝ × Y) (i : ℕ) : ℝ × Y :=
  (List.range i).foldl (fun q j => ownedStep bp rot d (j,homeIndex B j x) q) p

@[simp] theorem stagesFrom_zero (x : ℝ) (p : ℝ × Y) : stagesFrom bp rot d x p 0 = p := rfl

theorem stagesFrom_succ (x : ℝ) (p : ℝ × Y) (i : ℕ) :
    stagesFrom bp rot d x p (i+1) =
      ownedStep bp rot d (i,homeIndex B i x) (stagesFrom bp rot d x p i) := by
  simp [stagesFrom,List.range_succ]

include hcrot in
/-- For every active domino a single initial height realizes *all* actual
column inspections and the actual endpoint by the same deterministic
ancestral recurrence, for both particles. -/
theorem domino_snapshots {top : ℕ} (hB : 64 ≤ B) (ev : 2 ∣ B) (k : ℤ) (hk : 0 ≤ k)
    (x : ℝ) (lo : (2*k:ℤ) < x) (hi : x < (2*k+1:ℤ)) (active : x < (stop B top:ℝ)) (y : Y) :
    ∃ y₀ : Y,
      (∀ i ≤ top, let pre := inspect B top i (homeIndex B i x)
        let run := execute bp rot d top (columns B top) pre
        run (x,y) = stagesFrom bp rot d x (x,y₀) i ∧
        run (x+1,y) = stagesFrom bp rot d x (x+1,y₀+d) i) ∧
      (let run := execute bp rot d top ∅ (diary B top)
       run (x,y) = stagesFrom bp rot d x (x,y₀) (top+1) ∧
       run (x+1,y) = stagesFrom bp rot d x (x+1,y₀+d) (top+1)) := by
  obtain ⟨pre,post,y₀,split,first,second,empty,adv⟩ := leaf_history bp rot hcrot d ev k hk x lo hi active y
  have x0 : 0 ≤ x := by
    have hh : (0 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at lo
    linarith
  refine ⟨y₀,?_,?_⟩
  · intro i hit
    let c := opening i (homeIndex B i x)
    let pred := fun a => decide (a ≠ c)
    have allpre (a) (ha : a ∈ pre) : pred a := by
      apply decide_eq_true
      rintro rfl
      have h := owner_mem.mpr ⟨ha,home_contains bp i x⟩
      rw [empty] at h
      exact List.not_mem_nil h
    have cut : inspect B top i (homeIndex B i x) =
        pre ++ (opening 0 (homeIndex B 0 x) :: post).takeWhile pred := by
      unfold inspect
      rw [split,List.takeWhile_append_of_pos allpre]
    dsimp only
    cases i with
    | zero =>
      simp [c,pred] at cut
      simpa [cut] using And.intro first second
    | succ i =>
      let w := post.takeWhile pred
      have keep : pred (opening 0 (homeIndex B 0 x)) = true := by simp [pred,c]
      rw [List.takeWhile_cons,if_pos keep] at cut
      have move := adv w (post.dropWhile pred) List.takeWhile_append_dropWhile.symm
      have chain := inspect_owners bp ev top (i+1) hit x0 active
      rw [cut,List.filterMap_append,empty,List.nil_append] at chain
      change (opening 0 (homeIndex B 0 x) :: w).filterMap (owner? B x) = _ at chain
      rw [cut]
      simpa only [projected,chain,List.foldl_map,stagesFrom] using move
  · have chain := owner_list bp ev top x0 active
    rw [split,List.filterMap_append,empty,List.nil_append] at chain
    specialize adv post [] (by simp)
    simp only [← split,projected,chain,List.foldl_map] at adv
    exact ⟨(full_endpoint bp rot d hB ev _).trans adv.1,(full_endpoint bp rot d hB ev _).trans adv.2⟩

end Bressan.Schedule.Ticket
