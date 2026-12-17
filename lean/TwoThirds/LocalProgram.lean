import TwoThirds.LastSteps
import TwoThirds.Edge5
import TwoThirds.Sec4_Input

/-!
# Local programs with exact accounting for child widths

For the unrestricted induction step we can finish ordinary strips independently.
There is no bound on the cost of this general decomposition. The Section 4
estimate needs the specific trim, edge and reassembly construction on aligned
inputs, and does not follow from the existential statement alone.

Programs execute from right to left. Thus each child sees the original input on
its own interval. Finished intervals further right are preserved since all
exterior displacements are periods of the final rows.
-/

noncomputable section
open Set MeasureTheory
namespace TwoThirds.LocalProgram
open Superexponential (TwoTorus column stripes)

abbrev Family := ℕ → Input → Set TwoTorus → List Move

theorem append (R : Family) (ss us : List RStep) (X : Set TwoTorus) :
    runR R (ss ++ us) X = runR R ss X ++ runR R us (compose (runR R ss X) '' X) := by
  induction ss generalizing X with
  | nil => rw [List.nil_append, show compose (runR R [] X) = id from rfl, Set.image_id]; rfl
  | cons s ss ih =>
    cases s with
    | move μ =>
      simp only [List.cons_append,runR]
      rw [ih, ← Set.image_comp]
      rfl
    | call t S =>
      simp only [List.cons_append,runR,List.append_assoc]
      rw [ih, Last.image_append]

theorem moves (R : Family) (ms : List Move) (X : Set TwoTorus) :
    runR R (ms.map RStep.move) X = ms := by
  induction ms generalizing X with
  | nil => rfl
  | cons μ ms ih => simp only [List.map_cons,runR,ih]

variable {k J t : ℕ} {a b c p q : ℝ} {X Y : Set TwoTorus}

def Interior (a b : ℝ) (z : TwoTorus) : Prop := a < rep z.1 ∧ rep z.1 < b

theorem eq_open (ha : 0 ≤ a) (hb : b ≤ 1)
    (h : ∀ᵐ z, Interior a b z → (z ∈ X ↔ z ∈ Y)) : AgreeOn X Y (column a b) := by
  apply Last.ae_iff_agree.mp
  filter_upwards [Last.interior ha hb,h] with z hz he hz'
  exact he (hz hz')

theorem agree_sub {u v : ℝ} (hua : u ≤ a) (hbv : b ≤ v)
    (h : AgreeOn X Y (column u v)) : AgreeOn X Y (column a b) := by
  apply Edge_agree_mono h
  exact fun _ ⟨s,hs,e⟩ => ⟨s,⟨hua.trans hs.1,hs.2.trans hbv⟩,e⟩

theorem F_period (h : Sec4_Mul (Par.tau k J) p) (z : TwoTorus) :
    up p z ∈ Par.F k J ↔ z ∈ Par.F k J := by
  obtain ⟨i,rfl⟩ := h
  have hM : Par.tau k J * ((2 ^ (J + Par.Q k + 2 * k + 11 * (24 + k)) : ℕ) : ℝ) = 1 := by
    rw [tau_eq,one_div,inv_mul_cancel₀ (by positivity)]
  exact Edge_up_stripes hM i z

def Solves (k J : ℕ) (a b p : ℝ) (Y : Set TwoTorus) (ms : List Move) : Prop :=
  (∀ μ ∈ ms, μ.Valid) ∧ AgreeOn (compose ms '' Y) (Par.F k J) (column a b) ∧
    (∀ z : TwoTorus, 0 < rep z.1 → rep z.1 < a → compose ms z = z) ∧
    (∀ z : TwoTorus, b < rep z.1 → compose ms z = down (Par.V k * p / 2) z)

def Program (k J t : ℕ) (a b p : ℝ) (X : Set TwoTorus) : Prop :=
  Sec4_Mul (Par.tau k J) (Par.V k * p / 2) ∧
    ∃ ss : List RStep,
      (∀ μ, RStep.move μ ∈ ss → μ.Valid ∧ ∀ z ∉ column a b, μ.map z = z) ∧
      (∀ u S, RStep.call u S ∈ ss → u = t + Par.Q k ∧ IsInput k u S) ∧
      (ss.map (RStep.width k)).sum = p ∧
      ∀ R : Family, IsRefine k J (t + Par.Q k) (R (t + Par.Q k)) →
        ∀ Y, AgreeOn Y X (column a b) → Solves k J a b p Y (runR R ss Y)

theorem empty (h : AgreeOn X (Par.F k J) (column a b)) : Program k J t a b 0 X := by
  refine ⟨by simpa using Sec4_Mul.zero (Par.tau k J), [], by simp, by simp, rfl, ?_⟩
  intro R _ Y hY
  refine ⟨by simp [runR], ?_, fun _ _ _ => rfl, ?_⟩
  · rw [show compose (runR R [] Y) = id from rfl,Set.image_id]
    exact agree_trans hY h
  · intro z _
    simp [runR,compose_nil,down]

theorem join (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1)
    (L : Program k J t a b p X) (U : Program k J t b c q X) :
    Program k J t a c (p + q) X := by
  obtain ⟨hP,l,vl,cl,wl,sl⟩ := L
  obtain ⟨hQ,u,vu,cu,wu,su⟩ := U
  have hb := ha.trans hab
  have hb' := hbc.trans hc
  refine ⟨by rw [mul_add,add_div]; exact hP.add hQ, u ++ l, ?_, ?_, ?_, ?_⟩
  · intro μ hμ
    rcases List.mem_append.mp hμ with h | h
    · obtain ⟨v,f⟩ := vu μ h
      exact ⟨v,fun z hz => f z fun ⟨s,hs,e⟩ => hz ⟨s,⟨hab.trans hs.1,hs.2⟩,e⟩⟩
    · obtain ⟨v,f⟩ := vl μ h
      exact ⟨v,fun z hz => f z fun ⟨s,hs,e⟩ => hz ⟨s,⟨hs.1,hs.2.trans hbc⟩,e⟩⟩
  · exact fun j S h => (List.mem_append.mp h).elim (cu j S) (cl j S)
  · rw [List.map_append,List.sum_append,wl,wu,add_comm]
  intro R hR Y hY
  rw [append]
  obtain ⟨hv,hu,fu,gu⟩ := su R hR Y (agree_sub hab le_rfl hY)
  have hleft := (image_outside (compose_aeBij' _ hv) fu gu Y).1
  have hY' := agree_trans (Edge_agree_lines ((finite_singleton _).insert _) hleft
    (fun z hz => Edge_column_left ha le_rfl hb' hz)) (agree_sub le_rfl hbc hY)
  obtain ⟨hv',hl,fl,gl⟩ := sl R hR _ hY'
  refine ⟨fun μ h => (List.mem_append.mp h).elim (hv μ) (hv' μ), ?_, ?_, ?_⟩
  · rw [Last.image_append]
    have hright := (image_outside (compose_aeBij' _ hv') fl gl (compose (runR R u Y) '' Y)).2
    have hshift := Edge_agree_up (Par.V k * p / 2) (E := column b c) (fun _ => Iff.rfl) hu
    rw [show {z | up (Par.V k * p / 2) z ∈ Par.F k J} = Par.F k J from Set.ext (F_period hP)] at hshift
    have hr := agree_trans (Edge_agree_lines ((finite_singleton _).insert _) hright
      (fun z hz => Edge_column_right hb le_rfl hc hz)) hshift
    apply Last.ae_iff_agree.mp
    filter_upwards [Last.ae_iff_agree.mpr hl,Last.ae_iff_agree.mpr hr] with z h₁ h₂ hz
    obtain ⟨s,hs,e⟩ := hz
    rcases le_total s b with h | h
    · exact h₁ ⟨s,⟨hs.1,h⟩,e⟩
    · exact h₂ ⟨s,⟨h,hs.2⟩,e⟩
  · intro z hz hz'
    rw [compose_append,fu z hz (hz'.trans_le hab),fl z hz hz']
  · intro z hz
    rw [compose_append,gu z hz,gl (down (Par.V k * q / 2) z) (hbc.trans_lt hz),mul_add,add_div,add_comm]
    simp [down,sub_sub]


theorem fix_all {ms : List Move} (h : ∀ μ ∈ ms, ∀ z ∉ column a b, μ.map z = z) :
    ∀ z ∉ column a b, compose ms z = z := by
  intro z hz
  induction ms with
  | nil => rfl
  | cons μ ms ih =>
    rw [compose_cons,h μ List.mem_cons_self z hz]
    exact ih fun ν hν => h ν (List.mem_cons_of_mem μ hν)

theorem prepend (ha : 0 ≤ a) (hb : b ≤ 1) {ms : List Move}
    (hv : ∀ μ ∈ ms, μ.Valid) (hf : ∀ μ ∈ ms, ∀ z ∉ column a b, μ.map z = z)
    (h : AgreeOn (compose ms '' X) Y (column a b)) (P : Program k J t a b p Y) :
    Program k J t a b p X := by
  obtain ⟨hp,ss,vs,cs,ws,hs⟩ := P
  refine ⟨hp,ms.map RStep.move ++ ss,?_,?_,?_,?_⟩
  · intro μ hμ
    rcases List.mem_append.mp hμ with hm | hm
    · have hh : μ ∈ ms := by simpa using hm
      exact ⟨hv μ hh,hf μ hh⟩
    · exact vs μ hm
  · intro u S hS
    exact cs u S ((List.mem_append.mp hS).resolve_left (by simp))
  · rw [List.map_append,List.sum_append,ws]
    simp [List.map_map,Function.comp_def,RStep.width]
  intro R hr Z hZ
  have f := fix_all hf
  obtain ⟨v,hm,l,r⟩ := hs R hr _ (agree_trans (Last.transport (compose_aeBij' ms hv) f hZ) h)
  rw [append,moves]
  exact ⟨fun μ hμ => (List.mem_append.mp hμ).elim (hv μ) (v μ),
    by rw [Last.image_append]; exact hm,
    fun z hz hz' => by rw [compose_append, f z (Last.outside ha hb (.inl ⟨hz,hz'⟩)),l z hz hz'],
    fun z hz => by rw [compose_append, f z (Last.outside ha hb (.inr hz)),r z hz]⟩

theorem call {n : ℕ} (hn : 1 ≤ n) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hw : b = a + n * Par.rho k (t + Par.Q k))
    (hper : Sec4_Mul (Par.tau k J) (Par.V k * (b-a) / 2)) :
    Program k J t a b (b-a) (checker (Par.H k (t + Par.Q k)) (Par.rho k (t + Par.Q k)) a) := by
  let T := [bareSegment a n]
  have hi : IsInput k (t + Par.Q k) T := bare_isInput _ _ _ _ hn ha (hw ▸ hb)
  have hw' : activeWidth k (t + Par.Q k) T = b-a := by
    unfold T
    rw [bare_activeWidth, hw]
    ring
  refine ⟨hper,[.call (t + Par.Q k) T],by simp,?_,by simp [RStep.width,hw'],?_⟩
  · simp only [List.mem_singleton,RStep.call.injEq]
    rintro u S ⟨rfl,rfl⟩
    exact ⟨rfl,hi⟩
  intro R hr Z hZ
  rw [hw] at hZ
  have h := hr T Z hi (bare_agrees _ _ _ _ _ _ hZ)
  unfold PropA PropB at h
  have hl : spanLeft T = a := rfl
  have he : spanRight k (t + Par.Q k) T = b := hw.symm
  rw [hl,he,hw'] at h
  simpa only [Solves,runR,List.append_nil] using h

end TwoThirds.LocalProgram
