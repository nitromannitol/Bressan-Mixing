import Bressan.ScheduleLeaves
import Bressan.ScheduleOwners

noncomputable section
open scoped Classical
namespace Bressan.Schedule
open Bressan.StripExchange

theorem source_even_domino {B : ℤ} (i : ℕ) (n k : ℤ) {x : ℝ} (lo : (2*k:ℤ) < x)
    (hi : x < (2*k+1:ℤ)) : x ∈ sourceColumn B i n ↔ x+1 ∈ sourceColumn B i n :=
  even_interval (show Even (edge B i n-4*radius B i) from
      ⟨2*radius B i*n-2*radius B i,by unfold edge; ring⟩)
    (show Even (edge B i n) from ⟨2*radius B i*n,by unfold edge; ring⟩) lo hi

namespace Ticket
variable {B : ℤ} (bp : 0 < B) {Y : Type} [AddCommGroup Y] (rot : Rotations B Y)
  (hcrot : ∀ i n, Confined (Prod.fst ⁻¹' sourceColumn B i n) (rot.turn i n))
  (d : Y)

def projected (anchor : ℝ) (w : List Ticket) (p : ℝ × Y) : ℝ × Y :=
  (w.filterMap (owner? B anchor)).foldl (fun q c => ownedStep bp rot d c q) p

include hcrot in
/-- This split gives the two actual leaf particles immediately before their
first rotation and after every subsequent prefix, using the same vertical
basepoint for both particles and the same ancestral list. -/
theorem leaf_history {top : ℕ} (evenB : 2 ∣ B) (k : ℤ) (hk : 0 ≤ k) (x : ℝ)
    (lo : (2*k:ℤ) < x) (hi : x < (2*k+1:ℤ)) (active : x < (stop B top:ℝ)) (y : Y) :
    let n := homeIndex B 0 x
    let exec := execute bp rot d top (columns B top)
    ∃ (pre post : List Ticket) (y₀ : Y),
      diary B top = pre ++ opening 0 n :: post ∧
      exec pre (x,y) = (x,y₀) ∧ exec pre (x+1,y) = (x+1,y₀+d) ∧
      pre.filterMap (owner? B x) = [] ∧
      ∀ (w rest : List Ticket), post = w ++ rest →
        exec (pre ++ opening 0 n :: w) (x,y) = projected bp rot d x (opening 0 n :: w) (x,y₀) ∧
        exec (pre ++ opening 0 n :: w) (x+1,y) =
          projected bp rot d x (opening 0 n :: w) (x+1,y₀+d) := by
  dsimp only
  let n := homeIndex B 0 x
  have x0 : 0 ≤ x := by
    push_cast at lo
    have h : (0:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hsrc : x ∈ sourceColumn B 0 n := home_contains bp _ _
  have hqsrc := (source_even_domino 0 n k lo hi).mp hsrc
  have hcol : (0,n) ∈ columns B top := home_scheduled bp (Nat.zero_le _) x0 active
  have hopp := (mem_opening ..).mpr hcol
  have ⟨pre,post,split⟩ := List.append_of_mem ((mem_diary ..).mpr hopp)
  have hh := (diary_strict bp evenB top)
  rw [split] at hh
  have ⟨_,hrest,hcross⟩ := List.pairwise_append.mp hh
  have ⟨hafter,postOrd⟩ := List.pairwise_cons.mp hrest
  have hbefore (a) (ha : a ∈ pre) := hcross a ha (.opening 0 n) (by simp)
  have popPre (a) (ha : a ∈ pre) : a ∈ population B top := (mem_diary ..).mp (by rw [split]; simp [ha])
  have popPost (a) (ha : a ∈ post) : a ∈ population B top := (mem_diary ..).mp (by rw [split]; simp [ha])
  have hstop := ((mem_columns bp top 0 n).mp hcol).2.2
  have hxe : x+1 < (edge B 0 n:ℝ) := hqsrc.2
  have hret : x+1 < (back B top:ℝ) := by
    have hr := radius_pos bp top
    have h' : edge B 0 n ≤ back B top := by unfold stop at hstop; unfold back; omega
    exact hxe.trans_le (by exact_mod_cast h')
  have marker : 2*k+1 < opens B 0 n := by
    have h : ((2*k+1:ℤ):ℝ) < x+1 := by push_cast at *; linarith
    have h' : 2*k+1 < edge B 0 n := by exact_mod_cast (h.trans hxe)
    have hd := delay_nonneg bp 0
    unfold opens
    omega
  have horizon : opens B 0 n ≤ lastTime B top := by
    have hd := delay_mono bp (Nat.zero_le top)
    have hr := radius_pos bp top
    unfold lastTime closes opens
    simp only [edge,mul_zero,zero_add]
    unfold edge at hstop
    omega
  have hmark : shear (2*k+1) ∈ population B top := (mem_shear ..).mpr
    ⟨⟨by omega,by omega⟩,⟨k,rfl⟩⟩
  have hm : shear (2*k+1) ∈ pre := by
    have h := (mem_diary ..).mpr hmark
    rw [split] at h
    simp only [List.mem_append,List.mem_cons] at h
    rcases h with h|h|h
    · exact h
    · cases h
    · have := time_mono bp hopp hmark (hafter _ h).le
      change opens B 0 n ≤ 2*k+1 at this
      omega
  have nd := diary_nodup B top
  rw [split] at nd
  have count := List.count_eq_one_of_mem (List.nodup_append.mp nd).1 hm
  let y₀ := y + (pre.map (preShift bp d top x)).sum
  have pexec := execute_leaf_prefix bp rot hcrot d x y hsrc pre popPre hbefore
  have qexec := execute_leaf_prefix bp rot hcrot d (x+1) y hqsrc pre popPre hbefore
  have gap := word_shift_gap bp d top k lo hi hret pre
  rw [count,one_nsmul] at gap
  have qexact : execute bp rot d top (columns B top) pre (x+1,y) = (x+1,y₀+d) := by
    rw [qexec,gap]
    simp [y₀,add_assoc]
  have empty : pre.filterMap (owner? B x) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨j,m⟩ hm
    obtain ⟨hma,hmx⟩ := owner_mem.mp hm
    exact Nat.not_lt_zero _ (later_column bp (hbefore _ hma) hmx hsrc).1
  refine ⟨pre,post,y₀,split,pexec,qexact,empty,?_⟩
  intro w rest hw
  have wpop (a) (ha : a ∈ w) := popPost a (by rw [hw]; simp [ha])
  have wl (a) (ha : a ∈ w) := hafter a (by rw [hw]; simp [ha])
  have ordw := (List.pairwise_append.mp (hw ▸ postOrd)).1
  have advance (p : ℝ × Y) (hp : p.1 ∈ sourceColumn B 0 n) :
      execute bp rot d top (columns B top) (opening 0 n :: w) p =
        projected bp rot d x (opening 0 n :: w) p := by
    rw [own_opening bp rot hcrot d hcol w hp]
    simp only [projected,List.filterMap_cons,owner?,if_pos hsrc,List.foldl_cons]
    exact execute_ancestry bp rot hcrot d w hopp wpop ordw wl hsrc _
      (ownedStep_source bp rot hcrot d hp)
  rw [execute_append,execute_append,pexec,qexact]
  exact ⟨advance _ hsrc,advance _ hqsrc⟩

include hcrot in
/-- Starting at a genuine horizontal unit domino, the endpoint of the
original parking word is the same as applying one owned rotation-and-kick
at each scale after the first shear separates the two members. -/
theorem domino_endpoints {top : ℕ} (hB : 64 ≤ B) (evenB : 2 ∣ B) (k : ℤ) (hk : 0 ≤ k)
    (x : ℝ) (lo : (2*k:ℤ) < x) (hi : x < (2*k+1:ℤ)) (active : x < (stop B top:ℝ)) (y : Y) :
    let runOwned := fun (p : ℝ × Y) => (List.range (top+1)).foldl
      (fun q i => ownedStep bp rot d (i,homeIndex B i x) q) p
    let realWord := execute bp rot d top ∅ (diary B top)
    ∃ y₀ : Y, realWord (x,y) = runOwned (x,y₀) ∧ realWord (x+1,y) = runOwned (x+1,y₀+d) := by
  dsimp only
  obtain ⟨pre,post,y₀,split,_,_,empty,adv⟩ := leaf_history bp rot hcrot d evenB k hk x lo hi active y
  have x0 : 0 ≤ x := by
    push_cast at lo
    have h : (0:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have chain := owner_list bp evenB top x0 active
  rw [split,List.filterMap_append,empty,List.nil_append] at chain
  specialize adv post [] (by simp)
  simp only [← split,projected,chain,List.foldl_map] at adv
  exact ⟨y₀,(full_endpoint bp rot d hB evenB _).trans adv.1,(full_endpoint bp rot d hB evenB _).trans adv.2⟩

end Ticket
end Bressan.Schedule
