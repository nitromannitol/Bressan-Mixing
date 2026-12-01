import Superexponential.Smoothing.BandsColumns
import Superexponential.Smoothing.BandsTilePeriod

/-! Adapted from `lean/Bressan/BandsProjectedTicket.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open scoped Classical
open Set
namespace Superexponential.Smoothing.Bands
open Superexponential.Smoothing.Repair
open Superexponential.Smoothing.Schedule (Strips)

theorem forward_append {α : Type} (f : α → Torus → Torus) (u v : List α) (x : Torus) :
    forwardWord f (u++v) x=forwardWord f v (forwardWord f u x) := List.foldl_append

theorem per_ticket_local {B : ℤ} (hB : 8≤B) (mult : 4∣B) (top : ℕ) (a : Ticket) (ha : a∈diary B top)
    {p : Pt} (hp : good p) (hin : interior (P B top) p) :
    let q := exec B (by omega) top ∅ [a] p
    forwardWord (Tile.onTorus (P B top)) (tilesOf B top a) (rawWrap (P B top) p) =
      rawWrap (P B top) q ∧ good q ∧ 0<q.1 ∧ q.1<(P B top:ℝ) := by
  let bp : 0<B := by omega
  let D := P B top
  have hd : 0<D := wpos bp _
  have valid {t : Tile} (ht : t∈tilesOf B top a) : t.valid D :=
    actual_tile_valid hB top (List.mem_flatMap.mpr ⟨a,ha,ht⟩)
  have qrows (i : ℕ) (n : ℤ) (hi : i≤top) (hs : (rows B top i).flatMap (quarterRow B i n) ⊆ tilesOf B top a) :
      forwardWord (Tile.onTorus D) ((rows B top i).flatMap (quarterRow B i n)) (rawWrap D p) =
        rawWrap D (quarter B i n p) ∧ interior D (quarter B i n p) := by
    have h := rotations_project hd ((rows B top i).flatMap (quarterRow B i n)) (fun t ht => ⟨valid (hs ht),by
      obtain ⟨j,hj,ht⟩ := List.mem_flatMap.mp ht
      have k := List.eq_of_mem_replicate ht
      subst t; trivial⟩) hin
    rwa [allQuarterRows bp mult hi n p hp ⟨hin.2.2.1.le,hin.2.2.2⟩] at h
  have erows (i : ℕ) (n : ℤ) (hi : i≤top) (hs : (rows B top i).flatMap (exchangeRow B i n) ⊆ tilesOf B top a)
      (z : Pt) (hz : good z) (inter : interior D z) :
      forwardWord (Tile.onTorus D) ((rows B top i).flatMap (exchangeRow B i n)) (rawWrap D z) =
        rawWrap D (exchange B bp i n z) ∧ interior D (exchange B bp i n z) := by
    have h := rotations_project hd ((rows B top i).flatMap (exchangeRow B i n)) (fun t ht => ⟨valid (hs ht),by
      obtain ⟨j,hj,ht⟩ := List.mem_flatMap.mp ht
      simp only [exchangeRow,List.mem_cons,List.mem_nil_iff,or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> trivial⟩) inter
    rwa [allExchangeRows bp hi n z hz ⟨inter.2.2.1.le,inter.2.2.2⟩] at h
  have mem := (mem_diary ..).mp ha
  cases a with
  | shear t =>
    let pulseTile := Tile.shear t D (2*B)
    have eqp : pulseTile.raw p=pulse B top t p := rfl
    change pulseTile.onTorus D (rawWrap D p)=rawWrap D (pulse B top t p) ∧ good (pulse B top t p) ∧ _
    refine ⟨(tile_proj hd _ hin).trans (congrArg _ eqp),?_,hin.1,hin.2.1⟩
    change offGrid p.1 ∧ offGrid (p.2+if _ then ((2*B:ℤ):ℝ) else 0)
    refine ⟨hp.1,?_⟩
    split
    · exact off_add hp.2 _
    · simpa using hp.2
  | restore i n =>
    have hc := ((mem_park ..).mp ((mem_restore ..).mp mem)).1
    have hi := ((mem_cols bp ..).mp hc).1
    have h := erows i n hi (by intro _ ht; exact ht) p hp hin
    exact ⟨h.1,exchange_regular bp i n hp,h.2.1,h.2.2.1⟩
  | opening i n =>
    have hi := ((mem_cols bp ..).mp ((mem_open ..).mp mem)).1
    let q := quarter B i n p
    have qr := qrows i n hi (by intro t ht; exact List.mem_append_left _ ht)
    have qg : good q := quarter_good i n hp
    by_cases parkH : park B top i n
    · have er := erows i n hi (by intro t ht; simpa only [tilesOf,if_pos parkH] using
          (List.mem_append_right ((rows B top i).flatMap (quarterRow B i n)) ht)) q qg qr.2
      simp only [tilesOf,if_pos parkH,forward_append]
      simp only [exec,render,if_pos parkH,Finset.notMem_empty,if_false,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact ⟨(congrArg (forwardWord (Tile.onTorus D) ((rows B top i).flatMap (exchangeRow B i n))) qr.1).trans er.1,exchange_regular bp i n qg,er.2.1,er.2.2.1⟩
    · let tile := Tile.shear (edge B i n-fine B i) (edge B i n) (kick B i)
      have leftMem : q.1∈L B i n ↔ q.1 ∈ Ioo ((edge B i n-fine B i:ℤ):ℝ) (edge B i n:ℝ) := by
        change _ ≤ q.1 ∧ q.1<_ ↔ _<q.1 ∧ q.1<_
        exact and_congr_left (fun _ => ⟨fun h => lt_of_le_of_ne h (qg.1 _).symm,le_of_lt⟩)
      have eqf : tile.raw q=F B i n p := by
        change (_,q.2+if _ then _ else _) = (q.1,q.2+if q.1∈L B i n then _ else _)
        by_cases hm : q.1∈L B i n
        · rw [if_pos hm,if_pos (leftMem.mp hm)]
        · rw [if_neg hm,if_neg (mt leftMem.mpr hm)]
      simp only [tilesOf,if_neg parkH,forward_append]
      simp only [exec,render,if_neg parkH,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact ⟨(congrArg (tile.onTorus D) qr.1).trans ((tile_proj hd tile qr.2).trans (congrArg _ eqf)),
        F_good B i n hp,qr.2.1,qr.2.2.1⟩

theorem per_ticket_projection {B : ℤ} (hB : 8≤B) (mult : 4∣B) (top : ℕ) (a : Ticket) (ha : a∈diary B top)
    {p : Pt} (hp : good p) (hx : 0<p.1 ∧ p.1<(P B top:ℝ)) :
    let q := exec B (by omega) top ∅ [a] p
    forwardWord (Tile.onTorus (P B top)) (tilesOf B top a) (rawWrap (P B top) p) =
      rawWrap (P B top) q ∧ good q ∧ 0<q.1 ∧ q.1<(P B top:ℝ) := by
  have bp : 0<B := by omega
  have hd : 0<P B top := wpos bp (top+1)
  obtain ⟨z,k,hz,zg,rfl⟩ := representative_lift hd hp hx
  dsimp only
  rw [rawWrap_translate hd,ticket_translate bp top a ((mem_diary ..).mp ha) k zg,rawWrap_translate hd]
  have loc := per_ticket_local hB mult top a ha zg hz
  exact ⟨loc.1,translated_good _ _ loc.2.1,loc.2.2⟩

end Superexponential.Smoothing.Bands
