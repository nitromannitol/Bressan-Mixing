import Superexponential.Smoothing.BandsProjectedTicket
import Superexponential.Smoothing.BandsQuotient

/-! Adapted from `lean/Bressan/BandsTileEndpoint.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open MeasureTheory
namespace Superexponential.Smoothing.Bands
open Superexponential.Smoothing.Repair

theorem projected_subword {B : ℤ} (hB : 8≤B) (mult : 4∣B) (top : ℕ) (l : List Ticket)
    (all : ∀ a∈l,a∈diary B top) (p : Pt) (hp : good p) (hx : 0<p.1 ∧ p.1<(P B top:ℝ)) :
    forwardWord (Tile.onTorus (P B top)) (l.flatMap (tilesOf B top)) (rawWrap (P B top) p) =
      rawWrap (P B top) (exec B (by omega) top ∅ l p) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    have h := per_ticket_projection hB mult top a (all _ List.mem_cons_self) hp hx
    rw [List.flatMap_cons,forward_append,h.1]
    rw [ih (fun b hb => all _ (List.mem_cons_of_mem _ hb)) _ h.2.1 h.2.2]
    exact congrArg _ (exec_append (by omega) top ∅ [a] l p).symm

theorem wrap_ints (p : Pt) (k l : ℤ) : wrap (p.1+k,p.2+l) = wrap p := by
  apply Prod.ext
  · exact coe_add_Z _ _
  · exact coe_add_Z _ _

/-- The projected endpoint of the full list of normalized single-tile
primitives is the calendared sweep, including representatives that wrap
vertically during its intermediate shear pulses. -/
theorem tileDiary_projection {b : ℕ} (large : 8≤b) (mult : 4∣(b:ℤ)) (top : ℕ) :
    forwardWord (Tile.onTorus (P b top)) (tileDiary b top) =ᵐ[volume]
      quotientSweep b (by omega) top := by
  have hb : 8≤(b:ℤ) := by exact_mod_cast large
  let D := P b top
  have hd : 0<D := wpos (by omega : 0<(b:ℤ)) (top+1)
  have ae := good_scaled_ae D hd
  have ar := ae_restrict_of_ae (s:=unitRoot.region) ae
  have hh := representative_preserving.quasiMeasurePreserving.tendsto_ae ar
  filter_upwards [hh] with x hx
  let p := representative x
  let z : Pt := ((D:ℝ)*Int.fract p.1,(D:ℝ)*Int.fract p.2)
  have hz : good z := ⟨scaled_fract_off D _ hx.1,scaled_fract_off D _ hx.2⟩
  have pos : 0<(D:ℝ) := by exact_mod_cast hd
  have zx : 0<z.1 ∧ z.1<(D:ℝ) := by
    refine ⟨lt_of_le_of_ne (mul_nonneg pos.le (Int.fract_nonneg _)) ?_,?_⟩
    · simpa using (hz.1 0).symm
    · dsimp [z]; simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one p.1) pos
  have start : rawWrap D z = x := by
    change wrap ((D:ℝ)*Int.fract p.1/D,(D:ℝ)*Int.fract p.2/D)=x
    rw [mul_div_cancel_left₀ _ pos.ne',mul_div_cancel_left₀ _ pos.ne']
    have tr := wrap_ints (Int.fract p.1,Int.fract p.2) ⌊p.1⌋ ⌊p.2⌋
    simp only [Int.fract_add_floor,Prod.mk.eta] at tr
    exact tr.symm.trans (wrap_representative x)
  let q := exec b (by omega : 0<(b:ℤ)) top ∅ (diary b top) z
  change forwardWord _ _ x = wrap (physicalSweep b _ top p)
  rw [←start,show forwardWord (Tile.onTorus D) (tileDiary b top) (rawWrap D z)=rawWrap D q from
      projected_subword hb mult top _ (fun a ha => ha) z hz zx]
  change wrap (toUnit D q) = wrap ((toUnit D q).1+⌊p.1⌋,(toUnit D q).2+⌊p.2⌋)
  exact (wrap_ints _ _ _).symm

end Superexponential.Smoothing.Bands
