import Superexponential.Smoothing.BandsOperations

/-! Adapted from `lean/Bressan/BandsSweep.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open scoped Classical
namespace Superexponential.Smoothing.Bands
open Superexponential.Smoothing.StripExchange
open Superexponential.Smoothing.Schedule (Strips)
open Superexponential.Smoothing.Schedule.Ticket (shear opening restore Section pulseProjection)

theorem eliminate_middle {B : ℤ} (hB : 8 ≤ B) (mult : 4 ∣ B) {top j : ℕ} {m : ℤ}
    (ph : (j,m) ∈ parked B top)
    (s : Section Ticket (time B) (diary B top) (opening j m) (restore j m))
    (A : Finset (ℕ × ℤ)) (p : Pt) :
    let D := exchange B (by omega) j m
    D (exec B (by omega) top A s.mid (D p)) = exec B (by omega) top A s.mid (both B (by omega) j m p) := by
  dsimp only
  have bp : 0 < B := by omega
  let st := strips B bp j m
  let d : ℝ := ((2*B:ℤ):ℝ)
  let C := Strips.vertical (st.adjustment d)
  let word := s.mid.flatMap (render B bp top A)
  have h (e : Event Pt) (he : e ∈ word) :
      LocalIdentity st.exchange C e ∧ Function.Commute C e.map := by
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp he
    have ⟨hlo,hhi⟩ := bracket_inside bp mult ph s ha
    have loc {i n} (sp : Spatial i n a) :
        LocalIdentity st.exchange C e ∧ Function.Commute C e.map := by
      obtain ⟨f,rfl,hf⟩ := spatial_render bp top A sp mem
      have dx := Disjoint.preimage (Prod.fst (β:=ℝ)) (disjoint_middle hB mult hlo hhi (spatial_time sp))
      have comm := Superexponential.Smoothing.Schedule.commute_disjoint (st.exchange_confined (Y:=ℝ)) hf dx
      exact ⟨fun x => (comm (st.exchange x)).trans (congrArg f (st.exchange_involution x)),
        Superexponential.Smoothing.Schedule.commute_disjoint (st.adjustment_confined d) hf dx⟩
    cases a with
    | opening i n => exact loc (Or.inl rfl)
    | restore i n => exact loc (Or.inr rfl)
    | shear t =>
      simp only [render,List.mem_singleton] at mem
      subst e
      refine ⟨?_,fun x => Strips.vertical_commute _ _ x⟩
      apply st.local_shear
      · change ((edge B j m-fine B j:ℤ):ℝ)+(fine B j:ℝ) ≤ (t:ℝ)
        change u B j m < t at hlo
        have := rpos bp j; unfold u at hlo
        exact_mod_cast (show edge B j m-fine B j+fine B j ≤ t by omega)
      · change (t:ℝ) < ((edge B j m+width B j:ℤ):ℝ)
        change t < v B j m at hhi
        have := rpos bp j; unfold v at hhi
        exact_mod_cast (show t < edge B j m+width B j by unfold width; omega)
      · change ((edge B j m+width B j:ℤ):ℝ)+(fine B j:ℝ) ≤ (P B top:ℝ)
        have hp := ((mem_park ..).mp ph).2
        unfold park width at hp
        have := rpos bp j
        exact_mod_cast (show edge B j m+width B j+fine B j ≤ P B top by unfold width fine; omega)
  have pulses := bracket_pulses bp mult ph s
  have nc : Superexponential.Smoothing.Schedule.shearCount word = (2*r B j).toNat := by
    change Superexponential.Smoothing.Schedule.shearCount (s.mid.flatMap _) = _
    rw [render_count,pulses.length_eq]
    simp [midpoints]
  have height : (2*r B j).toNat • d = (kick B j : ℝ) := by
    rw [nsmul_eq_mul]
    have hc : ((2*r B j).toNat:ℝ) = ((2*r B j:ℤ):ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ 2*r B j by have := rpos bp j; omega))
    rw [hc]
    unfold d kick fine; push_cast; ring
  change st.exchange (run word (st.exchange p)) = run word _
  rw [exchange_run st.exchange C st.exchange_involution word (fun e he => (h e he).1),
    Superexponential.Smoothing.Schedule.corrected_at_opening C _ (fun e he => (h e he).2),nc,
    Superexponential.Smoothing.Schedule.iter_adjustment st d,height]
  rfl

theorem render_away {B : ℤ} (bp : 0 < B) (top : ℕ) (A : Finset (ℕ × ℤ)) (j : ℕ) (m : ℤ)
    {a : Ticket} (ho : a ≠ opening j m) (hr : a ≠ restore j m) :
    render B bp top (insert (j,m) A) a = render B bp top A a := by
  cases a with
  | shear t => rfl
  | opening i n =>
    have hn : (i,n) ≠ (j,m) := by rintro ⟨⟩; exact ho rfl
    simp [render,hn]
  | restore i n =>
    have hn : (i,n) ≠ (j,m) := by rintro ⟨⟩; exact hr rfl
    simp [render,hn]

theorem exec_away {B : ℤ} (bp : 0 < B) (top : ℕ) (A : Finset (ℕ × ℤ)) (j : ℕ) (m : ℤ)
    (w : List Ticket) (h : ∀ a ∈ w, a ≠ opening j m ∧ a ≠ restore j m) (p : Pt) :
    exec B bp top (insert (j,m) A) w p = exec B bp top A w p := by
  have eq : w.flatMap (render B bp top (insert (j,m) A)) = w.flatMap (render B bp top A) :=
    List.flatMap_congr (fun a ha => render_away bp top A j m (h a ha).1 (h a ha).2)
  simp only [exec,eq]

theorem exec_open {B : ℤ} (bp : 0 < B) (top : ℕ) (A : Finset (ℕ × ℤ)) (i : ℕ) (n : ℤ)
    (h : park B top i n) (w : List Ticket) (p : Pt) :
    exec B bp top A (opening i n::w) p = exec B bp top A w
      ((if (i,n) ∈ A then both B bp i n else exchange B bp i n) (quarter B i n p)) := by
  simp [exec,render,h,run,Event.map]
theorem exec_restore {B : ℤ} (bp : 0 < B) (top : ℕ) (A : Finset (ℕ × ℤ)) (i : ℕ) (n : ℤ)
    (w : List Ticket) (p : Pt) :
    exec B bp top A (restore i n::w) p = exec B bp top A w (if (i,n) ∈ A then p else exchange B bp i n p) := by
  by_cases h : (i,n) ∈ A <;> simp [exec,render,h,run,Event.map]

theorem eliminate_at {B : ℤ} (hB : 8 ≤ B) (mult : 4 ∣ B) {top j : ℕ} {m : ℤ}
    (ph : (j,m) ∈ parked B top) (A : Finset (ℕ × ℤ)) (fresh : (j,m) ∉ A) (p : Pt) :
    exec B (by omega) top A (diary B top) p = exec B (by omega) top (insert (j,m) A) (diary B top) p := by
  have bp : 0<B := by omega
  obtain ⟨s⟩ := bracket bp ph
  have ho := ((mem_park ..).mp ph).2
  have pp := exec_away bp top A j m s.pre (fun a ha => s.outside a (by simp [ha]))
  have mm := exec_away bp top A j m s.mid (fun a ha => s.outside a (by simp [ha]))
  have ee := exec_away bp top A j m s.post (fun a ha => s.outside a (by simp [ha]))
  rw [s.split]
  simp only [exec_append,exec_open _ _ _ _ _ ho,exec_restore,Finset.mem_insert_self,if_true,
    fresh,if_false,pp,mm,ee]
  exact congrArg (exec B bp top A s.post) (eliminate_middle hB mult ph s A _)

theorem all_exchanges {B : ℤ} (hB : 8 ≤ B) (mult : 4 ∣ B) (top : ℕ) (p : Pt) :
    exec B (by omega) top ∅ (diary B top) p =
      exec B (by omega) top (parked B top) (diary B top) p := by
  suffices h : ∀ A ⊆ parked B top, exec B (by omega) top ∅ (diary B top) p =
      exec B (by omega) top A (diary B top) p from h _ (by rfl)
  intro A
  induction A using Finset.induction_on with
  | empty => exact fun _ => rfl
  | insert c A fresh ih =>
    intro hs
    rcases c with ⟨j,m⟩
    have h := Finset.insert_subset_iff.mp hs
    exact (ih h.2).trans (eliminate_at hB mult h.1 A fresh p)

end Superexponential.Smoothing.Bands
