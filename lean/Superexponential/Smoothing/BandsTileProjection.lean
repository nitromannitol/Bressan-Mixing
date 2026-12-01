import Superexponential.Smoothing.BandsRowTiles
import Superexponential.Smoothing.BandsTileBounds
import Superexponential.Smoothing.BandsRealization
import Superexponential.Smoothing.BandsTorus

/-! Adapted from `lean/Bressan/BandsTileProjection.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open Set
namespace Superexponential.Smoothing.Bands
open Superexponential.Smoothing.Repair

def toUnit (D : ℤ) (p : Pt) : Pt := (p.1/(D:ℝ),p.2/(D:ℝ))
def rawWrap (D : ℤ) (p : Pt) : Torus := wrap (toUnit D p)
def interior (D : ℤ) (p : Pt) := 0<p.1 ∧ p.1<(D:ℝ) ∧ 0<p.2 ∧ p.2<(D:ℝ)

theorem scaled_tile_raw {D : ℤ} (hd : 0<D) (a : Tile) (p : Pt) :
    a.onPair D (toUnit D p) = toUnit D (a.raw p) := by
  have h : 0 < (D:ℝ) := by exact_mod_cast hd
  have rect (a b c d : ℝ) : toUnit D p ∈ Smooth.rect (a/D) (b/D) (c/D) (d/D) ↔
      p∈Smooth.rect a b c d := by
    simp only [Smooth.mem_rect,toUnit,div_lt_div_iff_of_pos_right h]
  cases a with
  | shear a b k =>
    have mem : (p.1/(D:ℝ)) ∈ Ioo ((a:ℝ)/D) ((b:ℝ)/D) ↔ p.1 ∈ Ioo (a:ℝ) (b:ℝ) := by
      simp only [Set.mem_Ioo,div_lt_div_iff_of_pos_right h]
    by_cases ht : p.1∈Ioo (a:ℝ) (b:ℝ) <;> simp [Tile.onPair,Tile.raw,toUnit,mem,ht,add_div]
  | half a b c d =>
    by_cases ht : p∈Smooth.rect (a:ℝ) (b:ℝ) (c:ℝ) (d:ℝ)
    · simp only [Tile.onPair,Tile.raw,Smooth.halfTurn_of_mem ht,Smooth.halfTurn_of_mem ((rect ..).mpr ht)]
      ext <;> dsimp [toUnit] <;> ring
    · simp [Tile.onPair,Tile.raw,Smooth.halfTurn_of_not_mem ht,Smooth.halfTurn_of_not_mem (mt (rect ..).mp ht)]
  | quarter a c s =>
    let R := Smooth.rect (a:ℝ) ((a:ℝ)+s) (c:ℝ) ((c:ℝ)+s)
    have mem : toUnit D p ∈ Smooth.rect ((a:ℝ)/D) ((a:ℝ)/D+s/D) ((c:ℝ)/D) ((c:ℝ)/D+s/D) ↔ p∈R := by
      rw [←add_div,←add_div]; exact rect ..
    by_cases ht : p∈R
    · simp only [Tile.onPair,Tile.raw,Smooth.quarterTurn_of_mem ht,Smooth.quarterTurn_of_mem (mem.mpr ht)]
      ext <;> dsimp [toUnit] <;> ring
    · simp only [Tile.onPair,Tile.raw,Smooth.quarterTurn_of_not_mem ht,Smooth.quarterTurn_of_not_mem (mt mem.mp ht)]

theorem unit_in_root {D : ℤ} (hd : 0<D) {p : Pt} (hp : interior D p) : toUnit D p∈unitRoot.region := by
  have pos : 0<(D:ℝ) := by exact_mod_cast hd
  change (0<p.1/(D:ℝ) ∧ p.1/(D:ℝ)≤0+1) ∧ (0<p.2/(D:ℝ) ∧ p.2/(D:ℝ)≤0+1)
  simpa using And.intro (And.intro (div_pos hp.1 pos) ((div_le_one pos).mpr hp.2.1.le))
    (And.intro (div_pos hp.2.2.1 pos) ((div_le_one pos).mpr hp.2.2.2.le))

theorem tile_proj {D : ℤ} (hd : 0<D) (a : Tile) {p : Pt} (hp : interior D p) :
    a.onTorus D (rawWrap D p) = rawWrap D (a.raw p) := by
  change wrap (a.onPair D (representative (wrap (toUnit D p)))) = _
  rw [representative_wrap (unit_in_root hd hp),scaled_tile_raw hd]; rfl

def Tile.rotation : Tile → Prop | .shear .. => False | _ => True

theorem rotation_interior {D : ℤ} {a : Tile} (hv : a.valid D) (hr : a.rotation)
    {p : Pt} (hp : interior D p) : interior D (a.raw p) := by
  cases a with
  | shear a b k => exact False.elim hr
  | quarter x y s =>
    by_cases h : p∈Smooth.rect (x:ℝ) ((x:ℝ)+s) (y:ℝ) ((y:ℝ)+s)
    · have mh := Smooth.mem_rect.mp (Smooth.quarterTurn_mem h)
      obtain ⟨x0,y0,_,x1,y1⟩ := hv
      change 0<_ ∧ _<(D:ℝ) ∧ 0<_ ∧ _<(D:ℝ)
      exact ⟨lt_of_le_of_lt (by exact_mod_cast x0) mh.1,mh.2.1.trans_le (by exact_mod_cast x1),
        lt_of_le_of_lt (by exact_mod_cast y0) mh.2.2.1,mh.2.2.2.trans_le (by exact_mod_cast y1)⟩
    · simpa [Tile.raw,Smooth.quarterTurn_of_not_mem h] using hp
  | half a b c d =>
    by_cases h : p∈Smooth.rect (a:ℝ) (b:ℝ) (c:ℝ) (d:ℝ)
    · have mh := Smooth.mem_rect.mp (Smooth.halfTurn_mem h)
      obtain ⟨a0,_,b1,c0,_,d1⟩ := hv
      exact ⟨lt_of_le_of_lt (by exact_mod_cast a0) mh.1,mh.2.1.trans_le (by exact_mod_cast b1),
        lt_of_le_of_lt (by exact_mod_cast c0) mh.2.2.1,mh.2.2.2.trans_le (by exact_mod_cast d1)⟩
    · simpa [Tile.raw,Smooth.halfTurn_of_not_mem h] using hp

theorem rotations_project {D : ℤ} (hd : 0<D) (w : List Tile)
    (all : ∀ a∈w, a.valid D ∧ a.rotation) {p : Pt} (hp : interior D p) :
    forwardWord (Tile.onTorus D) w (rawWrap D p) = rawWrap D (rawWord w p) ∧ interior D (rawWord w p) := by
  induction w generalizing p with
  | nil => exact ⟨rfl,hp⟩
  | cons a l ih =>
    change forwardWord _ l (a.onTorus _ (rawWrap _ p)) = _ ∧ _
    rw [tile_proj hd a hp]
    exact ih (fun b hb => all b (List.mem_cons_of_mem _ hb))
      (rotation_interior (all _ List.mem_cons_self).1 (all _ List.mem_cons_self).2 hp)

theorem coe_add_Z (x : ℝ) (k : ℤ) : ((x+(k:ℝ):ℝ):UnitAddCircle) = (x:UnitAddCircle) := by
  have z : ((k:ℝ):UnitAddCircle)=0 := by
    rw [show (k:ℝ)=k • (1:ℝ) by simp,AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero]
  rw [AddCircle.coe_add,z,add_zero]

def ytranslate (D k : ℤ) (p : Pt) : Pt := (p.1,p.2+((D*k:ℤ):ℝ))

theorem rawWrap_translate {D : ℤ} (hd : 0<D) (p : Pt) (k : ℤ) :
    rawWrap D (ytranslate D k p) = rawWrap D p := by
  have nz : (D:ℝ)≠0 := by exact_mod_cast hd.ne'
  apply Prod.ext
  · rfl
  change (((p.2+((D*k:ℤ):ℝ))/(D:ℝ):ℝ):UnitAddCircle) = _
  rw [Int.cast_mul,add_div,mul_div_cancel_left₀ _ nz,coe_add_Z]; rfl

theorem representative_lift {D : ℤ} (hd : 0<D) {p : Pt} (hp : good p)
    (hx : 0<p.1 ∧ p.1<(D:ℝ)) :
    ∃ (q : Pt) (k : ℤ), interior D q ∧ good q ∧ p=ytranslate D k q := by
  let k := ⌊p.2/(D:ℝ)⌋
  let y := p.2+((-D*k:ℤ):ℝ)
  have pos : 0 < (D:ℝ) := by exact_mod_cast hd
  have yy : y=(D:ℝ)*Int.fract (p.2/(D:ℝ)) := by
    change p.2+((-D*⌊p.2/(D:ℝ)⌋:ℤ):ℝ)=(D:ℝ)*(p.2/(D:ℝ)-(⌊p.2/(D:ℝ)⌋:ℝ))
    rw [Int.cast_mul,Int.cast_neg,mul_sub, ←mul_div_assoc,mul_div_cancel_left₀ _ pos.ne']; ring
  have lo := fract_pos_of_regular hd hp.2
  have hi := Int.fract_lt_one (p.2/(D:ℝ))
  refine ⟨(p.1,y),k,⟨hx.1,hx.2,yy ▸ mul_pos pos lo,yy ▸ (by nlinarith [mul_lt_mul_of_pos_left hi pos])⟩,
    ⟨hp.1,off_add hp.2 _⟩,?_⟩
  ext
  · dsimp [ytranslate,y]
  · dsimp [ytranslate,y]; push_cast; ring

end Superexponential.Smoothing.Bands
