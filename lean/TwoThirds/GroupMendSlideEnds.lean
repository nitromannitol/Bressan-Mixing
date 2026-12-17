import TwoThirds.Sec4_Slide
import TwoThirds.Sec4_GroupPattern
import TwoThirds.GroupMendGrid

/-!
The first and last strips of every segment have uniform color in each slide band. The edge
columns are far enough from these strips, and the half-width at either endpoint is zero.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped Classical

namespace TwoThirds

open Superexponential (TwoTorus column)

/-- The horizontal set between two coordinates, with the vertical boundary lines removed. -/
def GroupMend_band (x y : ℝ) : Set TwoTorus :=
  {z | x < rep z.1 ∧ rep z.1 < y}

/-- The phase of the pre-slide horizontal stripes, in the same integer coordinates as middle. -/
def GroupMend_base (H : ℝ) : Set TwoTorus :=
  {z | Even ⌊2 * rep z.2 / H⌋}

theorem GroupMend_spanEnds {G : Input} (hG : G ≠ []) (k t : ℕ) :
    ∃ L ∈ G, ∃ R ∈ G, L.left = spanLeft G ∧ R.right k t = spanRight k t G := by
  refine ⟨G.head hG, List.head_mem hG, G.getLast hG, List.getLast_mem hG, ?_, ?_⟩
  · cases G with
    | nil => exact (hG rfl).elim
    | cons D Ds => rfl
  · simp [spanRight, List.getLast?_eq_getLast_of_ne_nil hG]

theorem GroupMend_mem_column_bounds {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1)
    {z : TwoTorus} (hz : z ∈ column l r) (hz0 : 0 < rep z.1) :
    l ≤ rep z.1 ∧ rep z.1 ≤ r := by
  obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ := hz
  have hu' : u < 1 := by
    refine lt_of_le_of_ne (hu1.trans hr) ?_
    intro he
    subst u
    have eq : rep z.1 = 0 := by
      rw [← hu, AddCircle.coe_period, ← AddCircle.coe_zero]
      exact rep_coe_of_mem ⟨le_rfl, zero_lt_one⟩
    linarith
  rw [← hu, rep_coe_of_mem ⟨hl.trans hu0, hu'⟩]
  exact ⟨hu0, hu1⟩

theorem GroupMend_band_column {l r : ℝ} : GroupMend_band l r ⊆ column l r :=
  fun z hz => ⟨rep z.1, ⟨hz.1.le, hz.2.le⟩, coe_rep _⟩

theorem GroupMend_edge_column {k t : ℕ} {D : Segment} (hD : 1 ≤ D.n)
    (hsmall : ∀ j < D.n, Sec4_Mul (Par.w k t) (D.b j) ∧ 0 ≤ D.b j ∧ D.b j ≤ Par.rho k t / 1024)
    {i : ℕ} (hi : i ≤ 2 * D.n) :
    let c := D.left + i * (Par.rho k t / 2)
    let d := dHalf (Par.w k t) D.n D.b i
    0 ≤ d ∧ d ≤ Par.rho k t / 512 ∧ D.left ≤ c - d ∧ c + d ≤ D.right k t := by
  let ρ := Par.rho k t
  let d := dHalf (Par.w k t) D.n D.b i
  let c := D.left + i * (ρ / 2)
  have hρ : 0 < ρ := Sec4_rho_pos k t
  obtain ⟨_, hd0, hd1⟩ := Sec4_dHalf_bounds hsmall hi
  change 0 ≤ d ∧ d ≤ ρ / 512 ∧ D.left ≤ c - d ∧ c + d ≤ D.right k t
  refine ⟨hd0, by dsimp [d, ρ] at *; linarith, ?_⟩
  have hρn : D.left ≤ D.right k t := by
    unfold Segment.right
    exact le_add_of_nonneg_right (by positivity)
  by_cases hi0 : i = 0
  · subst i
    simp [d, c, dHalf, hρn]
  by_cases hi1 : i = 2 * D.n
  · subst i
    have hc : c = D.right k t := by dsimp [c, Segment.right, ρ]; push_cast; ring
    simp [d, dHalf, hc, hρn]
  · have hi0' : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi0
    have hi1' : (i : ℝ) + 1 ≤ 2 * D.n := by exact_mod_cast (show i + 1 ≤ 2 * D.n by omega)
    constructor <;> dsimp [c, Segment.right] <;> nlinarith

theorem GroupMend_edge_end_pattern {k J t : ℕ} {G : Input} {D : Segment} {X : Set TwoTorus}
    {flip : Bool} (hG : Sec4_GroupInput k t G) (hX : Sec4_AfterEdges k J t G flip X) (hD : D ∈ G) :
    AgreeOn X (Sec4_orient flip (GroupMend_base (Par.H k t)))
      (GroupMend_band D.left (D.left + 3 * Par.rho k t / 8)) ∧
    AgreeOn X (Sec4_orient flip (GroupMend_base (Par.H k t))ᶜ)
      (GroupMend_band (D.right k t - 3 * Par.rho k t / 8) (D.right k t)) := by
  obtain ⟨hn, hx, hright, hb⟩ := hG.1.2.1 D hD
  have hsmall (j : ℕ) (hj : j < D.n) : Sec4_Mul (Par.w k t) (D.b j) ∧
      0 ≤ D.b j ∧ D.b j ≤ Par.rho k t / 1024 :=
    ⟨(hb j hj).1, (hb j hj).2.1, (hG.2.2.1 D hD).2 j hj⟩
  let ρ := Par.rho k t
  let r := ρ / 2
  let H := Par.H k t
  let ordinary := column D.left (D.right k t) \
    ⋃ (i : ℕ) (_ : i ≤ 2 * D.n), Sec4_edgeFinished k t D i
  have hρ : 0 < ρ := Sec4_rho_pos k t
  have hr : 0 < r := by dsimp [r]; positivity
  have hn1 : (1 : ℝ) ≤ D.n := by exact_mod_cast hn
  have hwidth : D.left + ρ ≤ D.right k t := by
    dsimp [Segment.right, ρ] at *
    nlinarith [mul_le_mul_of_nonneg_right hn1 hρ.le]
  have hsub {z : TwoTorus} (hL : D.left < rep z.1) (hR : rep z.1 < D.right k t)
      (hside : rep z.1 < D.left + 3 * ρ / 8 ∨ D.right k t - 3 * ρ / 8 < rep z.1) :
      z ∈ ordinary := by
    refine ⟨GroupMend_band_column ⟨hL, hR⟩, ?_⟩
    intro hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨hi', hz'⟩ := mem_iUnion.1 hi
    obtain ⟨hd0, hd1, hc0, hc1⟩ := GroupMend_edge_column hn hsmall hi'
    have hx' : 0 < rep z.1 := hx.trans_lt hL
    have hh := GroupMend_mem_column_bounds (hx.trans hc0) (hc1.trans hright) hz' hx'
    change D.left + (i : ℝ) * r - _ ≤ rep z.1 ∧ rep z.1 ≤ D.left + (i : ℝ) * r + _ at hh
    by_cases h0 : i = 0
    · subst i
      simp [dHalf] at hh
      linarith [hh.2]
    by_cases h1 : i = 2 * D.n
    · subst i
      simp only [dHalf, or_true, if_true, sub_zero, add_zero, Nat.cast_mul, Nat.cast_ofNat] at hh
      dsimp [r, ρ, Segment.right] at hh hR
      linarith [hh.1]
    have h0' : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    have h1' : (i : ℝ) + 1 ≤ 2 * D.n := by exact_mod_cast (show i + 1 ≤ 2 * D.n by omega)
    rcases hside with hs | hs
    · dsimp [r] at hh
      nlinarith [hh.1, hd1, mul_le_mul_of_nonneg_right h0' hρ.le]
    · dsimp [r, Segment.right, ρ] at hh hs hd1
      nlinarith [hh.2, hd1, mul_le_mul_of_nonneg_right h1' hρ.le]
  have hR (z : TwoTorus) (hz : z ∈ GroupMend_band (D.right k t - 3 * ρ / 8) (D.right k t)) :
      ⌊(rep z.1 - D.left) / r⌋ = 2 * (D.n : ℤ) - 1 := by
    refine Int.floor_eq_iff.2 ?_
    push_cast
    have hleft := hz.1
    have hright := hz.2
    rw [le_div_iff₀ hr, div_lt_iff₀ hr]
    dsimp [r, ρ, Segment.right] at *
    constructor <;> linarith
  have hL (z : TwoTorus) (hz : z ∈ GroupMend_band D.left (D.left + 3 * ρ / 8)) :
      ⌊(rep z.1 - D.left) / r⌋ = 0 := by
    refine Int.floor_eq_iff.2 ?_
    push_cast
    have hleft := hz.1
    have hright := hz.2
    rw [le_div_iff₀ hr, div_lt_iff₀ hr]
    dsimp [r] at *
    constructor <;> linarith
  constructor
  · refine grp_agree_trans (grp_agree_mono ?_ (hX.2 D hD).2) (grp_agree_of_eq ?_)
    · intro z hz
      exact hsub hz.1 (by linarith [hz.2]) (Or.inl hz.2)
    · intro z hz
      have hm : z ∈ middle H r D.left ↔ z ∈ GroupMend_base H := by
        change Even (⌊2 * rep z.2 / H⌋ + ⌊(rep z.1 - D.left) / r⌋) ↔ Even ⌊2 * rep z.2 / H⌋
        rw [hL z hz, add_zero]
      cases flip <;> simp [Sec4_orient, hm, H, r, ρ]
  · refine grp_agree_trans (grp_agree_mono ?_ (hX.2 D hD).2) (grp_agree_of_eq ?_)
    · intro z hz
      exact hsub (by linarith [hz.1]) hz.2 (Or.inr hz.1)
    · intro z hz
      have hm : z ∈ middle H r D.left ↔ z ∉ GroupMend_base H := by
        change Even (⌊2 * rep z.2 / H⌋ + ⌊(rep z.1 - D.left) / r⌋) ↔ ¬ Even ⌊2 * rep z.2 / H⌋
        rw [hR z hz]
        simp only [Int.even_iff]
        omega
      cases flip
      · exact hm
      · simpa only [Sec4_orient, Bool.true_eq, if_true, mem_compl_iff] using not_congr hm

/-- The color of the jth slide rectangle at one end of a segment. -/
def GroupMend_endColor (flip right : Bool) (j : ℕ) : Prop :=
  if flip = right then Even (j : ℤ) else ¬ Even (j : ℤ)

theorem GroupMend_base_band {H : ℝ} (hH : 0 < H) {j : ℕ} {z : TwoTorus}
    (hy0 : (j : ℝ) * (H / 2) ≤ rep z.2)
    (hy1 : rep z.2 < (j + 1 : ℝ) * (H / 2)) :
    z ∈ GroupMend_base H ↔ Even (j : ℤ) := by
  have hfloor : ⌊2 * rep z.2 / H⌋ = (j : ℤ) := by
    refine Int.floor_eq_iff.2 ?_
    push_cast
    rw [le_div_iff₀ hH, div_lt_iff₀ hH]
    constructor <;> nlinarith
  simp [GroupMend_base, hfloor]

theorem GroupMend_rect_fill {R X P : Set TwoTorus} {c : Prop}
    (hX : AgreeOn X P R) (hR : volume R ≠ 0) (hP : ∀ z ∈ R, z ∈ P ↔ c) :
    (volume (R \ X) = 0 ↔ c) ∧ (volume (R ∩ X) = 0 ↔ ¬ c) := by
  have hsub : R ⊆ (R \ X) ∪ (R ∩ X) := by
    intro z hz
    by_cases h : z ∈ X
    · exact Or.inr ⟨hz, h⟩
    · exact Or.inl ⟨hz, h⟩
  have hn (h1 : volume (R \ X) = 0) (h2 : volume (R ∩ X) = 0) : False :=
    hR (measure_mono_null hsub (measure_union_null h1 h2))
  by_cases hc : c
  · have hv : volume (R \ X) = 0 := by
      refine measure_mono_null ?_ hX
      rintro z ⟨hzR, hzX⟩
      exact ⟨mem_symmDiff.2 (Or.inr ⟨(hP z hzR).2 hc, hzX⟩), hzR⟩
    exact ⟨iff_of_true hv hc, iff_of_false (hn hv) (not_not.2 hc)⟩
  · have hv : volume (R ∩ X) = 0 := by
      refine measure_mono_null ?_ hX
      rintro z ⟨hzR, hzX⟩
      exact ⟨mem_symmDiff.2 (Or.inl ⟨hzX, mt (hP z hzR).1 hc⟩), hzR⟩
    exact ⟨iff_of_false (fun h => hn h hv) hc, iff_of_true hv hc⟩

theorem GroupMend_segment_end_fill {k J t : ℕ} {G : Input} {D : Segment} {X : Set TwoTorus}
    {flip : Bool} (hG : Sec4_GroupInput k t G) (hX : Sec4_AfterEdges k J t G flip X) (hD : D ∈ G)
    {j : ℕ} (hj : j < Sec4_slideBands k t) (right : Bool) :
    let H := Par.H k t
    let h := H / 2
    let s := 3 * Par.rho k t / 8
    let R := rect (if right then D.right k t - s else D.left) (j * h) s h
    (volume (R \ X) = 0 ↔ GroupMend_endColor flip right j) ∧
      (volume (R ∩ X) = 0 ↔ ¬ GroupMend_endColor flip right j) := by
  let H := Par.H k t
  let h := H / 2
  let ρ := Par.rho k t
  let s := 3 * ρ / 8
  let x := if right then D.right k t - s else D.left
  let P := Sec4_orient flip (if right then (GroupMend_base H)ᶜ else GroupMend_base H)
  let R := rect x (j * h) s h
  change (volume (R \ X) = 0 ↔ _) ∧ (volume (R ∩ X) = 0 ↔ _)
  obtain ⟨hn, hx, hDright, _⟩ := hG.1.2.1 D hD
  have hH : 0 < H := Sec4_H_pos k t
  have hh : 0 < h := by dsimp [h]; positivity
  have hρ : 0 < ρ := Sec4_rho_pos k t
  have hs : 0 < s := by dsimp [s]; positivity
  have hn1 : (1 : ℝ) ≤ D.n := by exact_mod_cast hn
  have hwidth : D.left + ρ ≤ D.right k t := by dsimp [Segment.right, ρ] at *; nlinarith
  have hx0 : 0 ≤ x := by
    dsimp [x]
    split_ifs <;> dsimp [s] at * <;> linarith
  have hx1 : x + s ≤ 1 := by
    dsimp [x]
    split_ifs <;> dsimp [s] at * <;> linarith
  have hj1 : (j : ℝ) + 1 ≤ Sec4_slideBands k t := by exact_mod_cast hj
  have hheight : (j : ℝ) * h + h ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right hj1 hh.le
    change ((j : ℝ) + 1) * h ≤ (Sec4_slideBands k t : ℝ) * (Par.H k t / 2) at hm
    rw [Sec4_slideBands_height] at hm
    linarith
  have hy0 : 0 ≤ (j : ℝ) * h := by positivity
  have hr (z : TwoTorus) (hz : z ∈ R) :
      (x < rep z.1 ∧ rep z.1 < x + s) ∧ j * h < rep z.2 ∧ rep z.2 < j * h + h :=
    (grp_rect_rep hx0 hx1 hy0 hheight).1 hz
  have ⟨hleft, hright⟩ := GroupMend_edge_end_pattern hG hX hD
  have hX' : AgreeOn X P R := by
    cases right
    · exact grp_agree_mono (fun z hz => (hr z hz).1) hleft
    · apply grp_agree_mono _ hright
      intro z hz
      have hb := (hr z hz).1
      change D.right k t - s < rep z.1 ∧ rep z.1 < D.right k t
      exact ⟨hb.1, by dsimp [x] at hb; linarith [hb.2]⟩
  have hRpos : 0 < volume R := (isOpen_rect _ _ _ _).measure_pos volume
    ⟨pt (x + s / 2) (j * h + h / 2), pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)⟩
  refine GroupMend_rect_fill hX' hRpos.ne' ?_
  intro z hz
  have hb := (hr z hz).2
  have hbase := GroupMend_base_band hH (j := j) (z := z) hb.1.le (by dsimp [h] at hb; linarith [hb.2])
  cases flip <;> cases right <;> simp [P, Sec4_orient, GroupMend_endColor, hbase]

theorem GroupMend_slide_endData {k J t : ℕ} {G : Input} {X : Set TwoTorus} {flip : Bool}
    (hG : Sec4_GroupInput k t G) (hX : Sec4_AfterEdges k J t G flip X)
    {j : ℕ} (hj : j < Sec4_slideBands k t) :
    let x := spanLeft G
    let W := spanRight k t G - x
    let h := Par.H k t / 2
    let a := Par.rho k t / 4
    (volume (rect x (j * h) (3 * a / 2) h \ X) = 0 ↔ GroupMend_endColor flip false j) ∧
      (volume (rect (x + W - 3 * a / 2) (j * h) (3 * a / 2) h \ X) = 0 ↔
        GroupMend_endColor flip true j) ∧
      EndsOK x (j * h) W h a X := by
  obtain ⟨D, hD, E, hE, eD, eE⟩ := GroupMend_spanEnds hG.1.1 k t
  dsimp only
  have hw₀ : 3 * (Par.rho k t / 4) / 2 = 3 * Par.rho k t / 8 := by ring
  have hw₁ : spanLeft G + (spanRight k t G - spanLeft G) = spanRight k t G := by ring
  obtain ⟨hleft, hleft'⟩ := GroupMend_segment_end_fill hG hX hD hj false
  obtain ⟨hright, hright'⟩ := GroupMend_segment_end_fill hG hX hE hj true
  rw [hw₀, hw₁]
  refine ⟨by simpa [eD] using hleft, by simpa [eE] using hright, ?_⟩
  unfold EndsOK
  rw [hw₀, hw₁]
  constructor
  · by_cases hc : GroupMend_endColor flip false j
    · exact Or.inl (by simpa [eD] using hleft.2 hc)
    · exact Or.inr (by simpa [eD] using hleft'.2 hc)
  · by_cases hc : GroupMend_endColor flip true j
    · exact Or.inl (by simpa [eE] using hright.2 hc)
    · exact Or.inr (by simpa [eE] using hright'.2 hc)

end TwoThirds
