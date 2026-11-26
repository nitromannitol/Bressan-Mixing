import Bressan.SpeedBandsFlows
import Bressan.SpeedTiles
import Bressan.CalendarFit

/-! # The rows of a column run at the same time

The quarter turns of the squares of one column of the construction of Theorem 1 of the paper on
Conjecture 1, one row after another, and likewise the half-turns of the rectangles that exchange two
strips, are realized with all rows running at the same time. Every square and rectangle lies in its
own row, so their realizations are localized in disjoint sets. A row turns its square one or three
times; a row with one turn is padded with two stationary flows, so that all rows have the same
bound on the speed. The speed of each of these motions is a constant times the width of the
column, independently of the number of rows. -/
noncomputable section
open Set MeasureTheory
namespace Bressan.Speed
open Bressan.Repair Bressan.Bands

/-- The periodic copies, in the plane, of the image on the torus of an open rectangle. -/
def cell (x₀ x₁ y₀ y₁ : ℝ) : Set Plane := project ⁻¹' (wrap '' Smooth.rect x₀ x₁ y₀ y₁)

theorem cell_mono {x₀ x₁ y₀ y₁ x₀' x₁' y₀' y₁' : ℝ} (a : x₀ ≤ x₀') (b : x₁' ≤ x₁) (c : y₀ ≤ y₀')
    (d : y₁' ≤ y₁) : cell x₀' x₁' y₀' y₁' ⊆ cell x₀ x₁ y₀ y₁ :=
  preimage_mono (image_mono (prod_mono (Ioo_subset_Ioo a b) (Ioo_subset_Ioo c d)))

theorem rect_subset_region {x₀ x₁ y₀ y₁ : ℝ} (a : 0 ≤ x₀) (b : x₁ ≤ 1) (c : 0 ≤ y₀)
    (d : y₁ ≤ 1) : Smooth.rect x₀ x₁ y₀ y₁ ⊆ unitRoot.region := by
  intro z hz
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Smooth.mem_rect.mp hz
  exact ⟨⟨show (0:ℝ) < z.1 by linarith, show z.1 ≤ 0 + 1 by linarith⟩,
    ⟨show (0:ℝ) < z.2 by linarith, show z.2 ≤ 0 + 1 by linarith⟩⟩

/-- Two rectangles in the unit square, one below the other, have disjoint cells. -/
theorem cell_disjoint {x₀ x₁ y₀ y₁ x₀' x₁' y₀' y₁' : ℝ} (a : 0 ≤ x₀) (b : x₁ ≤ 1) (c : 0 ≤ y₀)
    (d : y₁ ≤ 1) (a' : 0 ≤ x₀') (b' : x₁' ≤ 1) (c' : 0 ≤ y₀') (d' : y₁' ≤ 1) (h : y₁ ≤ y₀') :
    Disjoint (cell x₀ x₁ y₀ y₁) (cell x₀' x₁' y₀' y₁') := by
  refine Disjoint.preimage _ (Set.disjoint_left.mpr ?_)
  rintro z ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
  have hv' := rect_subset_region a' b' c' d' hv
  have hu' := rect_subset_region a b c d hu
  have : v = u := by rw [← representative_wrap hv', e, representative_wrap hu']
  subst this
  have := (Smooth.mem_rect.mp hu).2.2.2
  have := (Smooth.mem_rect.mp hv).2.2.1
  linarith

/-- The constant bound `8 s / D` on the speed of a turn of a rectangle of longest side `s / D`. -/
def turnSpeed (D s : ℤ) : ℝ → ℝ := fun _ => 8 * ((s:ℝ)/D)

/-- The bound on the speed of three flows with speed at most `σ`, run one after another. -/
def threeSpeed (σ : ℝ → ℝ) : ℝ → ℝ := appendSpeed σ (appendSpeed σ σ)

/-- The bound on the speed of four flows with speed at most `σ`, run one after another. -/
def fourSpeed (σ : ℝ → ℝ) : ℝ → ℝ := appendSpeed σ (threeSpeed σ)

theorem turnSpeed_nonneg {D s : ℤ} (hD : 0 < D) (hs : 0 ≤ s) (t : ℝ) : 0 ≤ turnSpeed D s t :=
  mul_nonneg (by norm_num) (div_nonneg (by exact_mod_cast hs) (by exact_mod_cast hD.le))

theorem turnSpeed_profile {D s : ℤ} (hD : 0 < D) (hs : 0 ≤ s) :
    SpeedProfile (turnSpeed D s) (8 * ((s:ℝ)/D)) :=
  SpeedProfile.const (turnSpeed_nonneg hD hs 0)

/-! ## Single tiles -/

theorem quarter_tile {D : ℤ} (hD : 0 < D) {a c s : ℤ} (hv : (Tile.quarter a c s).valid D) :
    LocallyRealizable (Tile.onTorus D (.quarter a c s))
      (Tile.price D (128*Real.pi) (.quarter a c s))
      (cell ((a:ℝ)/D) ((a:ℝ)/D + (s:ℝ)/D) ((c:ℝ)/D) ((c:ℝ)/D + (s:ℝ)/D)) (turnSpeed D s) := by
  have fit := Tile.valid_fits hD _ hv
  intro ε hε
  obtain ⟨I, loc, sp⟩ :=
    quarter_turn_speed fit.1 fit.2.1 fit.2.2.1 fit.2.2.2.1 fit.2.2.2.2 hε
  exact ⟨⟨I, loc, sp⟩⟩

theorem half_tile {D : ℤ} (hD : 0 < D) {a b c d s : ℤ} (hv : (Tile.half a b c d).valid D)
    (hs : b - a ≤ s) (ht : d - c ≤ s) :
    LocallyRealizable (Tile.onTorus D (.half a b c d)) (Tile.price D (128*Real.pi) (.half a b c d))
      (cell ((a:ℝ)/D) ((b:ℝ)/D) ((c:ℝ)/D) ((d:ℝ)/D)) (turnSpeed D s) := by
  have fit := Tile.valid_fits hD _ hv
  have pos : (0:ℝ) < D := by exact_mod_cast hD
  rw [half_price_physical hD]
  intro ε hε
  obtain ⟨I, loc, sp⟩ := half_turn_speed fit.1 fit.2.1 fit.2.2.1 fit.2.2.2.1 fit.2.2.2.2.1
    fit.2.2.2.2.2 hε
  refine ⟨⟨I, loc, sp.mono fun t _ => ?_⟩⟩
  have e₁ : physical D b - physical D a ≤ (s:ℝ)/D := by
    unfold physical
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hs) pos.le
  have e₂ : physical D d - physical D c ≤ (s:ℝ)/D := by
    unfold physical
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast ht) pos.le
  exact mul_le_mul_of_nonneg_left (max_le e₁ e₂) (by norm_num)

theorem shear_tile {D : ℤ} (hD : 0 < D) {a b k : ℤ} (hv : (Tile.shear a b k).valid D) :
    SpeedRealizable (forwardWord (Tile.onTorus D) [.shear a b k])
      (([Tile.shear a b k].map (Tile.price D (128*Real.pi))).sum) |(k:ℝ)/D| := by
  have fit := Tile.valid_fits hD _ hv
  intro ε hε
  obtain ⟨I, sp⟩ := strip_speed (k := (k:ℝ)/D) fit.1 fit.2.1 fit.2.2 hε
  exact ⟨⟨I.weaken (fun _ => rfl) (by simp [Tile.price]) le_rfl,
    speedIntegralBound_of_profile (SpeedProfile.const (abs_nonneg _)) sp⟩⟩

/-! ## Rows -/

/-- One or three quarter turns of a square, padded to three flows. -/
theorem quarter_row {D : ℤ} (hD : 0 < D) {a c s : ℤ} (hv : (Tile.quarter a c s).valid D) (m : ℕ)
    (hm : m = 1 ∨ m = 3) :
    LocallyRealizable (forwardWord (Tile.onTorus D) (List.replicate m (.quarter a c s)))
      (((List.replicate m (Tile.quarter a c s)).map (Tile.price D (128*Real.pi))).sum)
      (cell ((a:ℝ)/D) ((a:ℝ)/D + (s:ℝ)/D) ((c:ℝ)/D) ((c:ℝ)/D + (s:ℝ)/D))
      (threeSpeed (turnSpeed D s)) := by
  have Q := quarter_tile hD hv
  have I := locallyRealizable_id Q.isOpen (turnSpeed_nonneg hD hv.2.2.1.le)
  rcases hm with rfl | rfl
  · exact ((Q.seq I).seq I).weaken (fun _ => rfl) (le_of_eq (by simp)) subset_rfl Q.isOpen
      (fun _ _ => le_rfl)
  · exact ((Q.seq Q).seq Q).weaken (fun _ => rfl)
      (le_of_eq (by rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]; push_cast; ring))
      subset_rfl Q.isOpen (fun _ _ => le_rfl)

/-- The four half-turns that exchange the two end pieces of a rectangle by translation. -/
theorem exchange_row {D : ℤ} (hD : 0 < D) {a b c d f s : ℤ}
    (h₁ : (Tile.half a b c d).valid D) (h₂ : (Tile.half (b-f) b c d).valid D)
    (h₃ : (Tile.half (a+f) (b-f) c d).valid D) (h₄ : (Tile.half a (a+f) c d).valid D)
    (hs : b - a ≤ s) (ht : d - c ≤ s) :
    LocallyRealizable (forwardWord (Tile.onTorus D)
        [.half a b c d, .half (b-f) b c d, .half (a+f) (b-f) c d, .half a (a+f) c d])
      (([Tile.half a b c d, .half (b-f) b c d, .half (a+f) (b-f) c d, .half a (a+f) c d].map
        (Tile.price D (128*Real.pi))).sum)
      (cell ((a:ℝ)/D) ((b:ℝ)/D) ((c:ℝ)/D) ((d:ℝ)/D)) (fourSpeed (turnSpeed D s)) := by
  have pos : (0:ℝ) < D := by exact_mod_cast hD
  have le (x y : ℤ) (h : x ≤ y) : (x:ℝ)/D ≤ (y:ℝ)/D :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) pos.le
  have l₂ := h₂.2.1
  have l₃ := h₃.2.1
  have l₄ := h₄.2.1
  have H₁ := half_tile hD h₁ hs ht
  have H₂ := (half_tile hD h₂ (by omega) ht).weaken (fun _ => rfl) le_rfl
    (cell_mono (le _ _ (by omega)) le_rfl le_rfl le_rfl) H₁.isOpen (fun _ _ => le_rfl)
  have H₃ := (half_tile hD h₃ (by omega) ht).weaken (fun _ => rfl) le_rfl
    (cell_mono (le _ _ (by omega)) (le _ _ (by omega)) le_rfl le_rfl) H₁.isOpen
    (fun _ _ => le_rfl)
  have H₄ := (half_tile hD h₄ (by omega) ht).weaken (fun _ => rfl) le_rfl
    (cell_mono le_rfl (le _ _ (by omega)) le_rfl le_rfl) H₁.isOpen (fun _ _ => le_rfl)
  exact (((H₁.seq H₂).seq H₃).seq H₄).weaken (fun _ => rfl)
    (le_of_eq (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring))
    subset_rfl H₁.isOpen (fun _ _ => le_rfl)

/-! ## All rows of a column -/

/-- The quarter turns of all rows of a column run at the same time. -/
theorem quarter_part {B : ℤ} (bp : 0 < B) {top i : ℕ} {n : ℤ}
    (hv : ∀ t ∈ (rows B top i).flatMap (quarterRow B i n), t.valid (P B top)) :
    SpeedRealizable
      (forwardWord (Tile.onTorus (P B top)) ((rows B top i).flatMap (quarterRow B i n)))
      ((((rows B top i).flatMap (quarterRow B i n)).map
        (Tile.price (P B top) (128*Real.pi))).sum)
      (24 * ((width B i:ℝ)/(P B top:ℝ))) := by
  have hD : 0 < P B top := wpos bp (top+1)
  have hw : 0 < width B i := wpos bp i
  have pos : (0:ℝ) < P B top := by exact_mod_cast hD
  let U : ℕ → Set Plane := fun j =>
    cell ((left B i n:ℝ)/(P B top:ℝ)) ((left B i n:ℝ)/(P B top:ℝ) + (width B i:ℝ)/(P B top:ℝ))
      ((((j:ℤ)*width B i:ℤ):ℝ)/(P B top:ℝ))
      ((((j:ℤ)*width B i:ℤ):ℝ)/(P B top:ℝ) + (width B i:ℝ)/(P B top:ℝ))
  have tile (j : ℕ) (hj : j ∈ rows B top i) :
      (Tile.quarter (left B i n) ((j:ℤ)*width B i) (width B i)).valid (P B top) := by
    refine hv _ (List.mem_flatMap.mpr ⟨j, hj, ?_⟩)
    dsimp only [quarterRow]
    exact List.mem_replicate.mpr ⟨by split <;> omega, rfl⟩
  have row (j : ℕ) (hj : j ∈ rows B top i) :
      LocallyRealizable (forwardWord (Tile.onTorus (P B top)) (quarterRow B i n j))
        (((quarterRow B i n j).map (Tile.price (P B top) (128*Real.pi))).sum) (U j)
        (threeSpeed (turnSpeed (P B top) (width B i))) := by
    dsimp only [quarterRow]
    exact quarter_row hD (tile j hj) _ (by split <;> simp)
  have disj : (rows B top i).Pairwise (fun j j' => Disjoint (U j) (U j')) := by
    refine List.pairwise_lt_range.imp_of_mem ?_
    intro j j' hj hj' hlt
    have f := Tile.valid_fits hD _ (tile j hj)
    have f' := Tile.valid_fits hD _ (tile j' hj')
    refine cell_disjoint f.1 f.2.2.2.1 f.2.1 f.2.2.2.2 f'.1 f'.2.2.2.1 f'.2.1 f'.2.2.2.2 ?_
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ pos.le
    have : (j:ℤ)*width B i + width B i ≤ (j':ℤ)*width B i := by
      have : (j:ℤ) + 1 ≤ j' := by exact_mod_cast hlt
      nlinarith
    exact_mod_cast this
  have prof := turnSpeed_profile hD hw.le
  exact (LocallyRealizable.parList (Tile.onTorus (P B top)) (Tile.price (P B top) (128*Real.pi))
    (quarterRow B i n) U (fun t => (prof.append (prof.append prof)).2.1 t) (rows B top i) disj
    row).toSpeed ((prof.append (prof.append prof)).mono (le_of_eq (by ring)))

/-- The exchanges of strips in all rows of a column run at the same time. -/
theorem exchange_part {B : ℤ} (bp : 0 < B) {top i : ℕ} {n : ℤ}
    (hv : ∀ t ∈ (rows B top i).flatMap (exchangeRow B i n), t.valid (P B top)) :
    SpeedRealizable
      (forwardWord (Tile.onTorus (P B top)) ((rows B top i).flatMap (exchangeRow B i n)))
      ((((rows B top i).flatMap (exchangeRow B i n)).map
        (Tile.price (P B top) (128*Real.pi))).sum)
      (64 * ((width B i:ℝ)/(P B top:ℝ))) := by
  have hD : 0 < P B top := wpos bp (top+1)
  have hw : 0 < width B i := wpos bp i
  have pos : (0:ℝ) < P B top := by exact_mod_cast hD
  let a := edge B i n - fine B i
  let b := edge B i n + 12 * r B i
  let U : ℕ → Set Plane := fun j =>
    cell ((a:ℝ)/(P B top:ℝ)) ((b:ℝ)/(P B top:ℝ)) ((((j:ℤ)*width B i:ℤ):ℝ)/(P B top:ℝ))
      ((((j:ℤ)*width B i + width B i:ℤ):ℝ)/(P B top:ℝ))
  have mem (j : ℕ) (hj : j ∈ rows B top i) (t : Tile) (ht : t ∈ exchangeRow B i n j) :
      t.valid (P B top) :=
    hv t (List.mem_flatMap.mpr ⟨j, hj, ht⟩)
  have row (j : ℕ) (hj : j ∈ rows B top i) :
      LocallyRealizable (forwardWord (Tile.onTorus (P B top)) (exchangeRow B i n j))
        (((exchangeRow B i n j).map (Tile.price (P B top) (128*Real.pi))).sum) (U j)
        (fourSpeed (turnSpeed (P B top) (2 * width B i))) := by
    dsimp only [exchangeRow]
    exact exchange_row (s := 2 * width B i) hD (mem j hj _ (by simp [exchangeRow]))
      (mem j hj _ (by simp [exchangeRow])) (mem j hj _ (by simp [exchangeRow]))
      (mem j hj _ (by simp [exchangeRow])) (by unfold fine width; omega) (by linarith)
  have disj : (rows B top i).Pairwise (fun j j' => Disjoint (U j) (U j')) := by
    refine List.pairwise_lt_range.imp_of_mem ?_
    intro j j' hj hj' hlt
    have f := Tile.valid_fits hD _
      (mem j hj (.half a b ((j:ℤ)*width B i) ((j:ℤ)*width B i + width B i))
        (by simp [exchangeRow, a, b]))
    have f' := Tile.valid_fits hD _
      (mem j' hj' (.half a b ((j':ℤ)*width B i) ((j':ℤ)*width B i + width B i))
        (by simp [exchangeRow, a, b]))
    refine cell_disjoint f.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2.2 f'.1 f'.2.2.1 f'.2.2.2.1 f'.2.2.2.2.2 ?_
    apply div_le_div_of_nonneg_right _ pos.le
    have : (j:ℤ)*width B i + width B i ≤ (j':ℤ)*width B i := by
      have : (j:ℤ) + 1 ≤ j' := by exact_mod_cast hlt
      nlinarith
    exact_mod_cast this
  have prof := turnSpeed_profile hD (show 0 ≤ 2 * width B i by omega)
  exact (LocallyRealizable.parList (Tile.onTorus (P B top)) (Tile.price (P B top) (128*Real.pi))
    (exchangeRow B i n) U (fun t => (prof.append (prof.append (prof.append prof))).2.1 t)
    (rows B top i) disj row).toSpeed
    ((prof.append (prof.append (prof.append prof))).mono (le_of_eq (by push_cast; ring)))

end Bressan.Speed
