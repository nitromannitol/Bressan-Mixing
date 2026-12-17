import TwoThirds.GroupEdgeRead
import TwoThirds.Sec4_GroupProgram

/-! Execute the edge programs in order, preserving the input colors of later pairs. -/

noncomputable section

open Set Filter MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

theorem GroupEdge_run_valid {u k : ℕ} {R : ℕ → Input → Set TwoTorus → List Move}
    (hR : ∀ T Y, IsInput k u T → Sec4_Aligned k u T → ∀ μ ∈ R u T Y, μ.Valid) :
    ∀ (ss : List RStep) (X : Set TwoTorus),
      (∀ μ, RStep.move μ ∈ ss → μ.Valid) →
      (∀ v T, RStep.call v T ∈ ss → v = u ∧ IsInput k v T ∧ Sec4_Aligned k v T) →
      ∀ μ ∈ runR R ss X, μ.Valid
  | [], _, _, _ => by simp [runR]
  | .move μ :: ss, X, hv, hc => by
    rw [runR]
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hv m List.mem_cons_self
    · exact GroupEdge_run_valid hR ss (μ.map '' X) (fun ν hν => hv ν (List.mem_cons_of_mem _ hν))
        (fun v T hT => hc v T (List.mem_cons_of_mem _ hT)) m hm
  | .call v T :: ss, X, hv, hc => by
    obtain ⟨rfl, hT, ha⟩ := hc v T List.mem_cons_self
    rw [runR]
    intro m hm
    exact (List.mem_append.1 hm).elim (hR T X hT ha m)
      (GroupEdge_run_valid hR ss _ (fun ν hν => hv ν (List.mem_cons_of_mem _ hν))
        (fun v' T' hT' => hc v' T' (List.mem_cons_of_mem _ hT')) m)

theorem GroupEdge_later_ready {k t : ℕ} {c d : ℝ} {ms : List Move} {X : Set TwoTorus}
    (hV : ∀ μ ∈ ms, μ.Valid)
    (he : Sec4_Exterior (c - Par.rho k t / 4) (c + Par.rho k t + Par.rho k t / 4)
      (3 * Par.H k t) ms)
    (hc : 0 ≤ c - Par.rho k t / 4)
    (hd : d + Par.rho k t + Par.rho k t / 4 ≤ 1)
    (hcd : c + Par.rho k t + Par.rho k t / 4 < d - Par.rho k t / 4)
    (hX : Sec4_edgeReady k t d X) :
    Sec4_edgeReady k t d (compose ms '' X) := by
  let H := Par.H k t
  let ρ := Par.rho k t
  have hρ : 0 < ρ := Sec4_rho_pos k t
  change 0 ≤ c - ρ / 4 at hc
  change d + ρ + ρ / 4 ≤ 1 at hd
  change c + ρ + ρ / 4 < d - ρ / 4 at hcd
  have hH : H * (↑(2 ^ (t + k) : ℕ) : ℝ) = 1 := by
    dsimp [H]
    rw [Sec4_H_pow, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have hp : {z : TwoTorus | up (3 * H) z ∈ stripes H} = stripes H := by
    ext z
    exact Edge_up_stripes hH 3 z
  have hp' : {z : TwoTorus | up (3 * H) z ∈ (stripes H)ᶜ} = (stripes H)ᶜ := by
    ext z
    exact not_congr (Edge_up_stripes hH 3 z)
  have hf {a b : ℝ} (ha : c + ρ + ρ / 4 ≤ a) (hb : b ≤ 1) :
      ∀ {P : Set TwoTorus}, {z : TwoTorus | up (3 * H) z ∈ P} = P →
        AgreeOn X P (column a b) → AgreeOn (compose ms '' X) P (column a b) := by
    intro P hP h
    have h' := he.agreeRight hV (by linarith) ha hb h
    rwa [hP] at h'
  rcases hX with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · exact Or.inl ⟨hf hcd.le (by linarith) hp hL, hf (by linarith) hd hp' hR⟩
  · exact Or.inr ⟨hf hcd.le (by linarith) hp' hL, hf (by linarith) hd hp hR⟩

theorem GroupEdge_schedule (h31 : Sec4_lemma_3_1_strong) :
    ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ {k J t : ℕ} {G : Input}
      {R : ℕ → Input → Set TwoTorus → List Move},
      k₀ ≤ k → t < J → Sec4_GroupInput k t G →
      Sec4_IsRefineAl k J (t + Par.Q k) (R (t + Par.Q k)) →
      (∀ T Y, IsInput k (t + Par.Q k) T → Sec4_Aligned k (t + Par.Q k) T →
        ∀ μ ∈ R (t + Par.Q k) T Y, μ.Valid) →
      ∀ (cs : List ℝ) (X : Set TwoTorus),
        cs.Pairwise (fun c d => c + Par.rho k t + Par.rho k t / 4 < d - Par.rho k t / 4) →
        (∀ c ∈ cs, spanLeft G ≤ c - Par.rho k t / 4 ∧
          c + Par.rho k t + Par.rho k t / 4 ≤ spanRight k t G ∧
          Sec4_Mul (Par.w k t / 2) c) →
        (∀ c ∈ cs, Sec4_edgeReady k t c X) →
        ∃ ss, Sec4_FinishPhase k t G R X ((cs.length : ℝ) * (6 * Par.w k t))
          (C * Par.w k t * (Par.Lambda k : ℝ) ^ 3 * cs.length) ss ∧
          ∀ᵐ z, z ∈ compose (runR R ss X) '' X ↔
            z ∈ GroupEdge_read (Par.rho k t) (Par.w k t) (Par.H k t) cs (Par.F k J) X := by
  obtain ⟨C, hC, k₀, hPair⟩ := Sec4_edgePair_program h31
  refine ⟨C, hC, k₀, ?_⟩
  intro k J t G R hk ht hG hR hRV
  let ρ := Par.rho k t
  let w := Par.w k t
  let H := Par.H k t
  let B := C * w * (Par.Lambda k : ℝ) ^ 3
  have hw : 0 < w := Sec4_w_pos k t
  have hwρ : 3 * w < ρ := by
    have h := GroupEdge_halfWidth_lt k t
    change 3 * w / 2 < ρ / 4 at h
    linarith
  have ⟨hl, hr, _⟩ := GroupMend_span_bounds hG.1
  intro cs
  induction cs with
  | nil =>
    intro X _ _ _
    refine ⟨[], ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp
    · simp
    · simp
    · simp [runR]
    · refine ⟨fun _ _ _ => rfl, fun z _ => ?_⟩
      simp [runR, compose, down]
    · simp [GroupEdge_read_nil, runR, compose]
  | cons c cs ih =>
    intro X ho hb hready
    have hs := List.pairwise_cons.1 ho
    obtain ⟨hc0, hc1, hc⟩ := hb c List.mem_cons_self
    obtain ⟨sc, hcMove, hcChild, hcCost, hcWidth, hcSpec⟩ :=
      hPair hk ht hc (hl.trans hc0) (hc1.trans hr) (hready c List.mem_cons_self)
    obtain ⟨hcF, hcRead, hcExt⟩ := hcSpec R hR
    have hcValid := GroupEdge_run_valid hRV sc X hcMove
      (fun u S hS => let ⟨hu, hI, ha, _, _⟩ := hcChild u S hS; ⟨hu, hI, ha⟩)
    let Y := compose (runR R sc X) '' X
    have hy : ∀ d ∈ cs, Sec4_edgeReady k t d Y := by
      intro d hd
      have hd' := List.mem_cons_of_mem c hd
      exact GroupEdge_later_ready hcValid hcExt (hl.trans hc0) ((hb d hd').2.1.trans hr)
        (hs.1 d hd) (hready d hd')
    obtain ⟨ss, hss, hsRead⟩ := ih Y hs.2 (fun d hd => hb d (List.mem_cons_of_mem c hd)) hy
    have hRun : runR R (sc ++ ss) X = runR R sc X ++ runR R ss Y := Sec4_runR_append _ _ _ _
    refine ⟨sc ++ ss, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro u S hu
      exact (List.mem_append.1 hu).elim (hcChild u S) (hss.child u S)
    · rw [List.map_append, List.sum_append, hcWidth, hss.width, List.length_cons]
      push_cast
      ring
    · rw [List.map_append, List.sum_append, List.length_cons]
      push_cast
      change _ + _ ≤ B * ((cs.length : ℝ) + 1)
      exact (add_le_add hcCost hss.own).trans_eq (by ring)
    · rw [hRun]
      exact fun μ hμ => (List.mem_append.1 hμ).elim (hcValid μ) (hss.valid μ)
    · rw [hRun]
      have he := (hcExt.enlarge hc0 hc1).append hss.exterior
      convert he using 1
      rw [List.length_cons, Nat.cast_succ, add_mul, one_mul]
      have hV := Sec4_Vw k t
      nlinarith
    · rw [hRun, Sec4_compose_append_image]
      have hsingle : ∀ᵐ z, z ∈ Y ↔ z ∈ GroupEdge_read ρ w H [c] (Par.F k J) X :=
        GroupEdge_read_pair hw hwρ hcF hcRead
      have hrec := GroupEdge_read_AE (ρ := ρ) (w := w) (H := H) (cs := cs) (F := Par.F k J) hsingle
      rw [GroupEdge_read_cons _ _ _ _ _ _ _ (GroupEdge_F_period ht)] at hrec
      filter_upwards [hsRead, hrec] with z h1 h2
      exact h1.trans h2

end TwoThirds
