import TwoThirds.Sec4_GatherData
import TwoThirds.Sec4_Exterior

/-!
# The reserve columns lie in ordinary material

The reserves of a recut cell sit close to its center, on opposite sides and beyond the
finished half-columns. The checkerboard consequently gives opposite row patterns on
the reserves. These are the hypotheses of the row preparation.
-/

noncomputable section

open Set MeasureTheory

namespace TwoThirds

open Superexponential (TwoTorus column stripes)

theorem Sec4_agree_closed_column {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1)
    {X P : Set TwoTorus}
    (h : AgreeOn X P {z | x < rep z.1 ∧ rep z.1 < y}) :
    AgreeOn X P (column x y) := by
  apply Edge_agree_lines ((finite_singleton ((x : ℝ) : UnitAddCircle)).insert (y : UnitAddCircle)) h
  intro z hz
  by_cases he : z.1 ∈ ({(y : UnitAddCircle), (x : UnitAddCircle)} : Set UnitAddCircle)
  · exact Or.inr he
  refine Or.inl (Edge_col_rep hx hy hz ?_ ?_)
  · intro h
    exact he (by simp [h])
  · intro h
    exact he (by simp [h])

/-- The reserve endpoints lie strictly within the recut cell. -/
theorem Sec4_reserve_inside {k t : ℕ} (hk : 5 ≤ k) {D : Segment}
    (hD : ∀ j < D.n,
      Sec4_Mul (Par.w k t) (D.b j) ∧ 0 ≤ D.b j ∧ D.b j ≤ Par.rho k t / 1024)
    {j : ℕ} (hj : j < 2 * D.n) :
    D.left + j * (Par.rho k t / 2) < Sec4_reserveLeft k t D j ∧
      Sec4_reserveRight k t D j + Par.g k t < D.left + (j + 1) * (Par.rho k t / 2) := by
  have h := (Sec4_reserve_distance_bounds hk hD hj).2.2
  have hr := Sec4_rho_pos k t
  unfold Sec4_reserveLeft Sec4_reserveRight Sec4_recutCenter
  constructor <;> linarith

/-- Orientation on the left reserve. The orientation on the right is its complement. -/
def Sec4_reserveFlip (flip : Bool) (j : ℕ) : Bool :=
  if Even j then flip else !flip

theorem Sec4_checker_reserve {H r α : ℝ} {j i : ℕ} (flip : Bool) {z : TwoTorus}
    (hi : i = j ∨ i = j + 1)
    (h₁ : (i : ℝ) ≤ (rep z.1 - α) / r + 1 / 2)
    (h₂ : (rep z.1 - α) / r + 1 / 2 < i + 1) :
    z ∈ Sec4_orient flip (checker H r α) ↔
      z ∈ Sec4_orient (if i = j then Sec4_reserveFlip flip j else !Sec4_reserveFlip flip j) (stripes H) := by
  have hf : ⌊(rep z.1 - α) / r + 1 / 2⌋ = (i : ℤ) := by
    apply Int.floor_eq_iff.mpr
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  have hcheck : z ∈ checker H r α ↔ (z ∈ stripes H ↔ Even (i : ℤ)) := by
    change Even (⌊2 * rep z.2 / H⌋ + ⌊(rep z.1 - α) / r + 1 / 2⌋) ↔ _
    rw [hf, mem_stripes_iff, Int.even_add]
  rcases hi with hi | hi
  · subst i
    by_cases he : Even j <;> cases flip <;>
      simp [Sec4_orient, Sec4_reserveFlip, he, hcheck, Int.even_coe_nat]
  · subst i
    have hp : Even ((j + 1 : ℕ) : ℤ) ↔ ¬ Even j := by
      rw [Int.even_coe_nat, Nat.even_add_one]
    rw [hp] at hcheck
    by_cases he : Even j <;> cases flip <;> simp [Sec4_orient, Sec4_reserveFlip, he, hcheck]

/-- In either reserve a point lies in the ordinary part of the post-mend pattern. -/
theorem Sec4_reserve_ordinary {k t : ℕ} (hk : 5 ≤ k) {D : Segment}
    (hx : 0 ≤ D.left) (hx₁ : D.right k t ≤ 1)
    (hD : ∀ j < D.n,
      Sec4_Mul (Par.w k t) (D.b j) ∧ 0 ≤ D.b j ∧ D.b j ≤ Par.rho k t / 1024)
    {j : ℕ} (hj : j < 2 * D.n) {z : TwoTorus}
    (hz : (Sec4_reserveLeft k t D j ≤ rep z.1 ∧
             rep z.1 ≤ Sec4_reserveLeft k t D j + Par.g k t) ∨
           (Sec4_reserveRight k t D j ≤ rep z.1 ∧
             rep z.1 ≤ Sec4_reserveRight k t D j + Par.g k t)) :
    z ∈ column D.left (D.right k t) \ ⋃ (i : ℕ) (_ : i < 2 * D.n), Sec4_splitFinished k t D i := by
  let r := Par.rho k t / 2
  have hr : 0 < r := by dsimp [r]; linarith [Sec4_rho_pos k t]
  have hcell := Sec4_reserve_inside hk hD hj
  have hcount : (j : ℝ) + 1 ≤ 2 * D.n := by exact_mod_cast hj
  have hq := Sec4_reserve_distance_bounds hk hD hj
  have hq₀ : 0 < Sec4_reserveDistance k t D j :=
    lt_of_le_of_lt (Sec4_dHalf_bounds hD hj.le).2.1 hq.1
  have hg := Sec4_g_pos k t
  have hlow : D.left + j * r < rep z.1 := by
    rcases hz with h | h
    · exact hcell.1.trans_le h.1
    · dsimp [Sec4_reserveRight, Sec4_recutCenter, r] at h ⊢
      linarith [Sec4_rho_pos k t]
  have hhigh : rep z.1 < D.left + (j + 1) * r := by
    rcases hz with h | h
    · dsimp [Sec4_reserveLeft, Sec4_recutCenter, r] at h ⊢
      linarith [Sec4_rho_pos k t]
    · exact h.2.trans_lt hcell.2
  have hD₀ : D.left < rep z.1 := by linarith [mul_nonneg (Nat.cast_nonneg j) hr.le]
  have hrho : Par.rho k t = 2 * r := by dsimp [r]; ring
  have hD₁ : rep z.1 < D.right k t := by
    rw [Segment.right, hrho]
    nlinarith [mul_le_mul_of_nonneg_right hcount hr.le]
  refine ⟨⟨rep z.1, ⟨hD₀.le, hD₁.le⟩, coe_rep _⟩, ?_⟩
  intro hzF
  obtain ⟨i, hi, hzF⟩ := mem_iUnion₂.mp hzF
  have hnot {d : ℝ} (hd₁ : d ≤ r / 512)
      (hmid : i = j → d < Sec4_reserveDistance k t D j) :
      z ∉ column (Sec4_recutCenter k t D i - d) (Sec4_recutCenter k t D i + d) := by
    have hc₀ : D.left ≤ Sec4_recutCenter k t D i - d := by
      unfold Sec4_recutCenter
      change D.left ≤ D.left + ((i : ℝ) + 1 / 2) * r - d
      nlinarith [mul_nonneg (Nat.cast_nonneg i) hr.le]
    have hc₁ : Sec4_recutCenter k t D i + d ≤ D.right k t := by
      have hiN : (i : ℝ) + 1 ≤ 2 * D.n := by exact_mod_cast hi
      change D.left + ((i : ℝ) + 1 / 2) * r + d ≤ D.right k t
      rw [Segment.right, hrho]
      nlinarith [mul_le_mul_of_nonneg_right hiN hr.le]
    apply Edge_not_mem_column (hx.trans hc₀) (hc₁.trans hx₁)
    rcases lt_trichotomy i j with hij | hij | hji
    · right
      have hcast : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      change D.left + ((i : ℝ) + 1 / 2) * r + d < rep z.1
      nlinarith [mul_le_mul_of_nonneg_right hcast hr.le]
    · have hmid' := hmid hij
      subst i
      rcases hz with h | h
      · left
        exact ⟨hx.trans_lt hD₀, by dsimp [Sec4_reserveLeft] at h; linarith [h.2]⟩
      · right
        dsimp [Sec4_reserveRight] at h
        linarith [h.1]
    · left
      refine ⟨hx.trans_lt hD₀, ?_⟩
      have hcast : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
      change rep z.1 < D.left + ((i : ℝ) + 1 / 2) * r - d
      nlinarith [mul_le_mul_of_nonneg_right hcast hr.le]
  rcases hzF with h | h
  · have hd := Sec4_dHalf_bounds hD (by omega : i + 1 ≤ 2 * D.n)
    exact hnot hd.2.2 (by intro he; subst i; exact hq.2.1) h.1
  · have hd := Sec4_dHalf_bounds hD hi.le
    exact hnot hd.2.2 (by intro he; subst i; exact hq.1) h.1

theorem Sec4_orient_not (b : Bool) (P : Set TwoTorus) :
    Sec4_orient (!b) P = (Sec4_orient b P)ᶜ := by
  cases b <;> simp [Sec4_orient]

/-- The left and right reserves agree with opposite patterns after mending. -/
theorem Sec4_reserve_patterns {k J t : ℕ} (hk : 5 ≤ k) {G : Input} {X : Set TwoTorus}
    {flip : Bool} (hG : Sec4_GroupInput k t G) (hX : Sec4_AfterMends k J t G flip X)
    {D : Segment} (hD : D ∈ G) {j : ℕ} (hj : j < 2 * D.n) :
    let L := column (Sec4_reserveLeft k t D j) (Sec4_reserveLeft k t D j + Par.g k t)
    let R := column (Sec4_reserveRight k t D j) (Sec4_reserveRight k t D j + Par.g k t)
    let P := Sec4_orient (Sec4_reserveFlip flip j) (stripes (Par.H k t / 2))
    AgreeOn X P L ∧ AgreeOn X Pᶜ R := by
  intro L R P
  obtain ⟨_, hD₀, hD₁, hholes⟩ := hG.1.2.1 D hD
  have hsmall (i : ℕ) (hi : i < D.n) :
      Sec4_Mul (Par.w k t) (D.b i) ∧ 0 ≤ D.b i ∧ D.b i ≤ Par.rho k t / 1024 :=
    ⟨(hholes i hi).1, (hholes i hi).2.1, (hG.2.2.1 D hD).2 i hi⟩
  have hcenter := Sec4_reserve_inside hk hsmall hj
  have hq := Sec4_reserve_distance_bounds hk hsmall hj
  have hq₀ := lt_of_le_of_lt (Sec4_dHalf_bounds hsmall hj.le).2.1 hq.1
  have hg := Sec4_g_pos k t
  let r := Par.rho k t / 2
  have hr : 0 < r := by dsimp [r]; linarith [Sec4_rho_pos k t]
  have hjN : (j : ℝ) + 1 ≤ 2 * D.n := by exact_mod_cast hj
  obtain ⟨hcL, hcR⟩ := hcenter
  change D.left + j * r < Sec4_reserveLeft k t D j at hcL
  change Sec4_reserveRight k t D j + Par.g k t < D.left + (j + 1) * r at hcR
  have hR₁ : Sec4_reserveRight k t D j + Par.g k t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hjN hr.le
    unfold Segment.right at hD₁
    have hrho : Par.rho k t = 2 * r := by dsimp [r]; ring
    change D.left + D.n * Par.rho k t ≤ 1 at hD₁
    rw [hrho] at hD₁
    nlinarith
  have hL₀ : 0 ≤ Sec4_reserveLeft k t D j :=
    (add_nonneg hD₀ (mul_nonneg (Nat.cast_nonneg _) hr.le)).trans hcL.le
  have hR₀ : 0 ≤ Sec4_reserveRight k t D j := by
    dsimp [Sec4_reserveRight, Sec4_recutCenter]
    positivity
  have hL₁ : Sec4_reserveLeft k t D j + Par.g k t ≤ 1 := by
    dsimp [Sec4_reserveLeft, Sec4_reserveRight] at *
    linarith
  have hpat := (hX.2 D hD).2
  constructor
  · apply Sec4_agree_closed_column hL₀ hL₁
    refine Edge_agree_trans (Edge_agree_mono hpat (fun z hz =>
      Sec4_reserve_ordinary hk hD₀ hD₁ hsmall hj (Or.inl ⟨hz.1.le, hz.2.le⟩))) (grp_agree_of_eq fun z hz => ?_)
    have hlo : (j : ℝ) < (rep z.1 - D.left) / r := by
      rw [lt_div_iff₀ hr]
      have he := hcL.trans hz.1
      linarith
    have hhi : (rep z.1 - D.left) / r < (j : ℝ) + 1 / 2 := by
      rw [div_lt_iff₀ hr]
      have hzhi := hz.2
      dsimp [Sec4_reserveLeft, Sec4_recutCenter, r] at hzhi ⊢
      linarith
    simpa [P] using Sec4_checker_reserve (H := Par.H k t / 2) (r := r) (j := j) (i := j) (α := D.left) (z := z) flip (Or.inl rfl)
      (by linarith [hlo]) (by linarith [hhi])
  · apply Sec4_agree_closed_column hR₀ hR₁
    refine Edge_agree_trans (Edge_agree_mono hpat (fun z hz =>
      Sec4_reserve_ordinary hk hD₀ hD₁ hsmall hj (Or.inr ⟨hz.1.le, hz.2.le⟩))) (grp_agree_of_eq fun z hz => ?_)
    have hlo : (j : ℝ) + 1 / 2 < (rep z.1 - D.left) / r := by
      rw [lt_div_iff₀ hr]
      have hzlo := hz.1
      dsimp [Sec4_reserveRight, Sec4_recutCenter, r] at hzlo ⊢
      linarith
    have hhi : (rep z.1 - D.left) / r < j + 1 := by
      rw [div_lt_iff₀ hr]
      have he := hz.2.trans hcR
      linarith
    simpa [P, Sec4_orient_not] using Sec4_checker_reserve (H := Par.H k t / 2) (r := r) (j := j) (i := j + 1) (α := D.left) (z := z) flip (Or.inr rfl)
      (by push_cast; linarith [hlo]) (by push_cast; linarith [hhi])

end TwoThirds
