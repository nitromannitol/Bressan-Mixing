import TwoThirds.Sec4_Finish
import TwoThirds.Sec4_TrimCell
import TwoThirds.Sec4_TrimData

/-!
# Finishing a retired cell

The cell prelude prepares both ordinary halves. Finish the left half and then the right
half. Their widths add to the active width of the cell, and the intermediate shifts
preserve its middle finished column and the right prepared half.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

theorem Sec4_column_join {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    column x y ∪ column y z = column x z := by
  ext a
  constructor
  · rintro (⟨u, hu, he⟩ | ⟨u, hu, he⟩)
    · exact ⟨u, ⟨hu.1, hu.2.trans hyz⟩, he⟩
    · exact ⟨u, ⟨hxy.trans hu.1, hu.2⟩, he⟩
  · rintro ⟨u, hu, he⟩
    by_cases h : u ≤ y
    · exact Or.inl ⟨u, ⟨hu.1, h⟩, he⟩
    · exact Or.inr ⟨u, ⟨(lt_of_not_ge h).le, hu.2⟩, he⟩

theorem Sec4_agree_union {X P A B : Set TwoTorus}
    (hA : AgreeOn X P A) (hB : AgreeOn X P B) : AgreeOn X P (A ∪ B) := by
  unfold AgreeOn at *
  rw [Set.inter_union_distrib_left]
  exact measure_union_null hA hB

theorem Sec4_move_mem_program {μ : Move} {ms : List Move}
    (h : RStep.move μ ∈ Sec4_movesProgram ms) : μ ∈ ms := by
  obtain ⟨ν, hν, he⟩ := List.mem_map.mp h
  cases he
  exact hν

/-- The program for a trimmed cell and its two actual child calls. -/
theorem Sec4_finishRetiredCell (h22a : lemma_2_2_a_statement) :
    ∃ C > (0 : ℝ), ∀ {k J t : ℕ} {x b : ℝ} {flip : Bool} {X : Set TwoTorus},
      2 ≤ k → t < J → 0 ≤ x → x + Par.rho k t ≤ 1 →
      Sec4_Mul (Par.rho k t) x → Sec4_Mul (Par.w k t) b →
      0 ≤ b → b ≤ Par.rho k t / 16 →
      let B := Par.rho k t / 2 - b
      let x' := x + Par.rho k t / 2 + b
      let P := Sec4_orient flip (stripes (Par.H k t))
      AgreeOn X P (column x (x + B)) →
      AgreeOn X Pᶜ (column x' (x + Par.rho k t)) →
      AgreeOn X (Par.F k J) (column (x + B) x') →
      ∃ ss : List RStep,
        (∀ μ, RStep.move μ ∈ ss → μ.Valid) ∧
        (∀ u S, RStep.call u S ∈ ss → u = t + Par.Q k ∧ IsInput k u S ∧
          Sec4_Aligned k u S ∧ S.length = 1 ∧ (∀ D ∈ S, ∀ j < D.n, D.b j = 0) ∧
          Par.e k t ≤ activeWidth k u S) ∧
        (ss.map Sec4_stepCost).sum ≤ C * (Par.Lambda k : ℝ) ^ 2 * Par.rho k t ∧
        (ss.map (RStep.width k)).sum = Par.rho k t - 2 * b ∧
        ∀ R, Sec4_IsRefineAl k J (t + Par.Q k) (R (t + Par.Q k)) →
          Sec4_callsAgree k J R ss X ∧
          (∀ μ ∈ runR R ss X, μ.Valid) ∧
          AgreeOn (compose (runR R ss X) '' X) (Par.F k J) (column x (x + Par.rho k t)) ∧
          Sec4_Exterior x (x + Par.rho k t) (Par.V k * (Par.rho k t - 2 * b) / 2) (runR R ss X) := by
  obtain ⟨C₀, hC₀, hprep⟩ := Sec4_prepareTrimCell h22a
  obtain ⟨C₁, hC₁, hfinish⟩ := Sec4_finishPrepared
  refine ⟨C₀ + C₁, by linarith, ?_⟩
  intro k J t x b flip X hk ht hx hx₁ hxgrid hb hb₀ hb₁ B x' P hL hR hF
  let y := x + Par.rho k t
  have hρ := Sec4_rho_pos k t
  have hB : 0 < B := by dsimp [B]; linarith
  have hL₀ : 0 ≤ x + B := by linarith
  have hxy : x ≤ x + B := by linarith
  have hxx' : x ≤ x' := by dsimp [x']; linarith
  have hx'₀ : 0 ≤ x' := hx.trans hxx'
  have hL' : x + B ≤ x' := by dsimp [B, x']; linarith
  have hx'y : x' + B = y := by dsimp [x', B, y]; ring
  have hR' : x' ≤ y := by linarith
  obtain ⟨he, hxl, hxr⟩ := Sec4_trimHalves_grid hxgrid hb
  obtain ⟨a, hva, hca, hea, haL, haR, haO⟩ :=
    hprep k t x b X flip hx hx₁ hb hb₀ hb₁ hL hR
  obtain ⟨ml, SL, hml, hcl, hSL, hSLal, hSLlen, hSLbare, hSLw, hSLmin, _, _, _, hl⟩ :=
    hfinish (J := J) hk hB hx ((hL'.trans hR').trans hx₁) he hxl
  obtain ⟨mr, SR, hmr, hcr, hSR, hSRal, hSRlen, hSRbare, hSRw, hSRmin, _, _, _, hr⟩ :=
    hfinish (J := J) hk hB hx'₀ (by rw [hx'y]; exact hx₁) he hxr
  let u := t + Par.Q k
  let sa := Sec4_movesProgram a
  let sl := Sec4_movesProgram ml ++ [RStep.call u SL]
  let sr := Sec4_movesProgram mr ++ [RStep.call u SR]
  refine ⟨(sa ++ sl) ++ sr, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ hμ
    rcases List.mem_append.mp hμ with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hva μ (Sec4_move_mem_program h)
      · have h' : RStep.move μ ∈ Sec4_movesProgram ml := by simpa [sl] using h
        exact hml μ (Sec4_move_mem_program h')
    · have h' : RStep.move μ ∈ Sec4_movesProgram mr := by simpa [sr] using h
      exact hmr μ (Sec4_move_mem_program h')
  · intro v S hS
    simp [sa, sl, sr, Sec4_movesProgram] at hS
    rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, hSL, hSLal, hSLlen, hSLbare, by rwa [hSLw]⟩
    · exact ⟨rfl, hSR, hSRal, hSRlen, hSRbare, by rwa [hSRw]⟩
  · simp only [sa, sl, sr, List.map_append, List.sum_append, Sec4_movesProgram_cost,
      List.map_cons, List.map_nil, Sec4_stepCost, List.sum_cons, List.sum_nil, add_zero]
    have hΛ := Cost_one_le_Lambda k
    have hBρ : 2 * B ≤ Par.rho k t := by dsimp [B]; linarith
    have hmul := mul_le_mul_of_nonneg_left hBρ (mul_nonneg hC₁.le (by linarith : 0 ≤ (Par.Lambda k : ℝ)))
    have hΛsq : (Par.Lambda k : ℝ) ≤ (Par.Lambda k : ℝ) ^ 2 := le_self_pow₀ hΛ (by norm_num)
    have hmul' := mul_le_mul_of_nonneg_right hΛsq (mul_nonneg hC₁.le hρ.le)
    nlinarith
  · simp only [sa, sl, sr, List.map_append, List.sum_append, Sec4_movesProgram_width,
      RStep.width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, zero_add]
    rw [hSLw, hSRw]
    dsimp [B]
    ring
  · intro R hR
    let Y₀ := compose a '' X
    obtain ⟨hAl, hVl, hFl, hBl⟩ := hl R Y₀ hR haL
    let Y₁ := compose (runR R sl Y₀) '' Y₀
    have hRprep : AgreeOn Y₁ (stripes (Par.e k t)) (column x' y) := by
      exact hBl.agreeRight_of_period hVl hL₀ hL' hx₁ (Sec4_preserve_e (Sec4_prepared_shift_e he)) haR
    have hRprep' : AgreeOn Y₁ (stripes (Par.e k t)) (column x' (x' + B)) := by
      rwa [hx'y]
    obtain ⟨hAr, hVr, hFr, hBr⟩ := hr R Y₁ hR hRprep'
    have hFa : AgreeOn Y₀ (Par.F k J) (column (x + B) x') := by
      refine Edge_agree_trans (Edge_agree_lines
        ((finite_singleton ((x + B : ℝ) : UnitAddCircle)).insert (x' : UnitAddCircle)) haO ?_) hF
      intro z hz
      by_cases hzN : z.1 ∈ ({(x' : UnitAddCircle), ((x + B : ℝ) : UnitAddCircle)} : Set UnitAddCircle)
      · exact Or.inr hzN
      refine Or.inl ?_
      have hz₁ : z.1 ≠ ((x + B : ℝ) : UnitAddCircle) := by
        intro he
        exact hzN (by simp [he])
      have hz₂ : z.1 ≠ (x' : UnitAddCircle) := by
        intro he
        exact hzN (by simp [he])
      have ⟨hzL, hzR⟩ := Edge_col_rep hL₀ (hR'.trans hx₁) hz hz₁ hz₂
      rintro (hL | hR)
      · exact Edge_not_mem_column hx ((hL'.trans hR').trans hx₁) (Or.inr hzL) hL
      · exact Edge_not_mem_column hx'₀ hx₁ (Or.inl ⟨lt_of_le_of_lt hL₀ hzL, hzR⟩) hR
    have hF₁ : AgreeOn Y₁ (Par.F k J) (column (x + B) x') :=
      hBl.agreeRight_of_period hVl hL₀ le_rfl (hR'.trans hx₁)
        (Sec4_preserve_F (Sec4_prepared_shift_tau ht.le he)) hFa
    have hfinalL := hBr.agreeLeft hVr hx hL' (hR'.trans hx₁) hFl
    have hfinalM := hBr.agreeLeft hVr hL₀ le_rfl (hR'.trans hx₁) hF₁
    have hfinal := Sec4_agree_union (Sec4_agree_union hfinalL hfinalM) hFr
    rw [Sec4_column_join hxy hL', hx'y, Sec4_column_join hxx' hR'] at hfinal
    have ha_run : runR R sa X = a := by
      simpa only [sa, List.append_nil, runR] using Sec4_runR_prepend R [] a X
    have ha_calls : Sec4_callsAgree k J R sa X := by
      have h := Sec4_callsAgree_prepend k J R [] a X
      simpa only [sa, List.append_nil, Sec4_callsAgree] using h.mpr trivial
    simp only [Sec4_callsAgree_append, Sec4_runR_append, ha_run,
      Sec4_compose_append_image, ha_calls, true_and]
    change (Sec4_callsAgree k J R sl Y₀ ∧ Sec4_callsAgree k J R sr Y₁) ∧ _
    refine ⟨⟨hAl, hAr⟩, ?_, hfinal, ?_⟩
    · intro μ hμ
      rcases List.mem_append.mp hμ with h | h
      · rcases List.mem_append.mp h with h | h
        · exact hva μ h
        · exact hVl μ h
      · exact hVr μ h
    · have hes := (hea.append (hBl.enlarge le_rfl (hL'.trans hR'))).append
        (hBr.enlarge hxx' (le_of_eq hx'y))
      have hd : 0 + Par.V k * B / 2 + Par.V k * B / 2 =
          Par.V k * (Par.rho k t - 2 * b) / 2 := by
        dsimp [B]
        ring
      rwa [hd] at hes

end TwoThirds
