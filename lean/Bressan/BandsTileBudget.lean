import Bressan.BandsTiles

noncomputable section
open scoped Classical
namespace Bressan.Bands
open Bressan.Schedule.Ticket (shear opening restore)

theorem diary_sum (B : ℤ) (top : ℕ) (f : Ticket → ℝ) :
    ((diary B top).map f).sum =
      (∑ t ∈ pulseSet B top, f (.shear t)) +
      (∑ i ∈ Finset.range (top+1), ∑ n ∈ openingsAt B top i, f (.opening i n)) +
      (∑ i ∈ Finset.range (top+1), ∑ n ∈ restoresAt B top i, f (.restore i n)) := by
  have hp := (List.mergeSort_perm (population B top).toList
    (fun a b => decide (time B a ≤ time B b))).map f
  unfold diary
  rw [hp.sum_eq,Finset.sum_map_toList]
  have dis1 : Disjoint ((pulseSet B top).image shear)
      ((cols B top).image (fun c => opening c.1 c.2)) := by
    apply Finset.disjoint_left.mpr; simp
  have dis2 : Disjoint ((pulseSet B top).image shear ∪
      (cols B top).image (fun c => opening c.1 c.2))
      ((parked B top).image (fun c => restore c.1 c.2)) := by
    apply Finset.disjoint_left.mpr; simp; aesop
  rw [population,Finset.sum_union dis2,Finset.sum_union dis1]
  rw [Finset.sum_image (by intro a _ b _; simp),
      Finset.sum_image (by rintro ⟨i,n⟩ _ ⟨j,m⟩ _; simp),
      Finset.sum_image (by rintro ⟨i,n⟩ _ ⟨j,m⟩ _; simp)]
  congr 1
  · congr 1
    rw [cols,Finset.sum_filter]
    erw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i hi
    rw [openingsAt,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    simp [cols,hi,hn]
  · rw [parked,cols,Finset.filter_filter,Finset.sum_filter]
    erw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i hi
    rw [restoresAt,openingsAt,Finset.filter_filter,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    simp [parked,cols,hi,hn]

theorem flat_price {α β : Type*} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

def ratio (B : ℤ) (top i : ℕ) : ℝ := (width B i:ℝ)/(P B top:ℝ)
def edgePrice (B : ℤ) (top i : ℕ) : ℝ := 2*(kick B i:ℝ)/(P B top:ℝ)

theorem tileDiary_price {B : ℤ} (hB : 8 ≤ B) (C : ℝ) (hC : 0 ≤ C) (top : ℕ) :
    ((tileDiary B top).map (Tile.price (P B top) C)).sum ≤
      2*(B:ℝ)+3+48*C*(top+1:ℕ) := by
  let bp : 0<B := by omega
  let f (t : Ticket) := ((tilesOf B top t).map (Tile.price (P B top) C)).sum
  have pp : 0 < (P B top:ℝ) := by exact_mod_cast wpos bp (top+1)
  have qp (i : ℕ) (n : ℤ) (hi : i ≤ top) :
      (((rows B top i).flatMap (quarterRow B i n)).map (Tile.price (P B top) C)).sum ≤
        16*C*ratio B top i := by
    apply (rows_price _ _ _ _ (fun j _ => quarterRow_price C hC top i n j)).trans
    have eq := row_normalization bp hi
    have pos : 0 ≤ ratio B top i := div_nonneg (by exact_mod_cast (wpos bp i).le) pp.le
    change _ ≤ 16*C*((width B i:ℝ)/(P B top:ℝ))
    dsimp [ratio] at pos
    calc
      _ = 3*C*((rows B top i).length*((width B i:ℝ)/(P B top:ℝ))^2) := by ring
      _ ≤ _ := by rw [eq]; nlinarith [mul_nonneg hC pos]
  have ep (i : ℕ) (n : ℤ) (hi : i ≤ top) :
      (((rows B top i).flatMap (exchangeRow B i n)).map (Tile.price (P B top) C)).sum ≤
        16*C*ratio B top i := by
    apply (rows_price _ _ _ _ (fun j _ => exchangeRow_price bp C hC top i n j)).trans_eq
    dsimp [ratio]
    calc
      _ = 16*C*((rows B top i).length*((width B i:ℝ)/(P B top:ℝ))^2) := by ring
      _ = _ := by rw [row_normalization bp hi]
  have direct (i : ℕ) : 2*|(kick B i:ℝ)/(P B top:ℝ)| = edgePrice B top i := by
    have hk : 0 ≤ (kick B i:ℝ) := by unfold kick fine; push_cast; have := rpos bp i; positivity
    rw [abs_of_nonneg (div_nonneg hk pp.le)]; dsimp [edgePrice]; ring
  have os (i : ℕ) (hi : i ≤ top) :
      (∑ n ∈ openingsAt B top i, f (.opening i n)) ≤
        (openingsAt B top i).card*(16*C*ratio B top i) +
        (restoresAt B top i).card*(16*C*ratio B top i) + 2*edgePrice B top i := by
    let S := openingsAt B top i
    let R := restoresAt B top i
    have sub : R ⊆ S := Finset.filter_subset _ _
    let k := 16*C*ratio B top i
    have parkI (n : ℤ) (hn : n∈S) : n∈R ↔ park B top i n := by
      have hc := (Finset.mem_filter.mp hn).2
      simp [R,restoresAt,S,hn,hc]
    have cnt := (event_counts hB hi).2.2
    have cnt' : ((S \ R).card:ℝ) = 2 := by exact_mod_cast cnt
    change (∑ n ∈ S, f (.opening i n)) ≤ _
    calc
      _ ≤ ∑ n ∈ S, (k + if n ∈ R then k else edgePrice B top i) := by
        apply Finset.sum_le_sum
        intro n hn
        dsimp [f,tilesOf]
        rw [List.map_append,List.sum_append]
        apply add_le_add (qp i n hi)
        by_cases h : n∈R
        · simpa [h,(parkI n hn).mp h] using ep i n hi
        · have np := mt (parkI n hn).mpr h
          simp [h,np,Tile.price,direct]
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_ite,show S.filter (fun n => n ∈ R) = R by
          ext n; simp; exact fun hn => sub hn,
          show S.filter (fun n => n ∉ R) = S \ R by ext; simp]
        simp [k,S,R] at cnt' ⊢
        rw [cnt']
        ring
  rw [tileDiary,flat_price,diary_sum]
  change (∑ t ∈ pulseSet B top, f (.shear t)) + _ + _ ≤ _
  have ps : (∑ t ∈ pulseSet B top, f (.shear t)) =
      (pulseSet B top).card*(4*(B:ℝ)/(P B top:ℝ)) := by
    have bb : 0 ≤ (2*(B:ℝ))/(P B top:ℝ) := by positivity
    have ff (t : ℤ) : f (.shear t) = 4*(B:ℝ)/(P B top:ℝ) := by
      simp only [f,tilesOf,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Tile.price,add_zero,Int.cast_mul,Int.cast_ofNat,abs_of_nonneg bb]; ring
    simp_rw [ff]
    simp
  rw [ps]
  have ostr := Finset.sum_le_sum (s:=Finset.range (top+1)) (fun i hi => os i (by simpa using hi))
  have rst : ∀ i ∈ Finset.range (top+1), (∑ n ∈ restoresAt B top i, f (.restore i n)) ≤
      (restoresAt B top i).card*(16*C*ratio B top i) := by
    intro i hi
    simpa [f,tilesOf] using (Finset.sum_le_sum (s:=restoresAt B top i)
      (fun n _ => ep i n (by simpa using hi)))
  apply (add_le_add (add_le_add le_rfl ostr) (Finset.sum_le_sum rst)).trans
  have st := shear_budget hB top
  have tt := turn_budget hB top (16*C) (by positivity)
  apply (le_of_eq ?_).trans (add_le_add st tt |>.trans_eq (by ring))
  let R := Finset.range (top+1)
  have rearrange (i : ℕ) :
      (openingsAt B top i).card*(16*C*ratio B top i) +
      (restoresAt B top i).card*(16*C*ratio B top i) + 2*edgePrice B top i +
      (restoresAt B top i).card*(16*C*ratio B top i) =
      4*(kick B i:ℝ)/(P B top:ℝ) + ((openingsAt B top i).card+2*((restoresAt B top i).card:ℝ))*
      (16*C*(width B i:ℝ)/(P B top:ℝ)) := by unfold ratio edgePrice; ring
  rw [add_assoc,←Finset.sum_add_distrib,add_assoc,←Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => rearrange i)

end Bressan.Bands
