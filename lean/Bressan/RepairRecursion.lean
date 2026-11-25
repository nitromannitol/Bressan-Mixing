import Bressan.RepairQuarters

/-! # Executing recursive dyadic balancing by measurable planar bijections -/
noncomputable section
namespace Bressan.Repair
open MeasureTheory Set

def mapWord : List BoxMap → BoxMap
  | [] => MeasurableEquiv.refl _
  | e::es => e.trans (mapWord es)

private lemma word_preserving (es : List BoxMap) (h : ∀ e ∈ es, MeasurePreserving e volume volume) :
    MeasurePreserving (mapWord es) volume volume := by
  induction es with
  | nil => exact MeasurePreserving.id _
  | cons e es ih => exact (ih fun g hg => h g (by simp [hg])).comp (h _ (by simp))

private lemma word_fixes (es : List BoxMap) {S : Set ProductPlane} (h : ∀ e ∈ es, fixesOff e S) :
    fixesOff (mapWord es) S := by
  intro x hx
  induction es with
  | nil => rfl
  | cons e es ih =>
    change mapWord es (e x) = x
    rw [h _ (by simp) _ hx]
    exact ih fun g hg => h g (by simp [hg])

private lemma word_children (s : SquareCell) (e : Fin 4 → BoxMap)
    (fixes : ∀ i, fixesOff (e i) (s.child i).region) (indices : List (Fin 4))
    (unique : indices.Nodup) {i : Fin 4} {p : ProductPlane} (hp : p ∈ (s.child i).region) :
    mapWord (indices.map e) p = if i ∈ indices then e i p else p := by
  induction indices generalizing p with
  | nil => simp [mapWord]
  | cons j js ih =>
    obtain ⟨hj,hjs⟩ := List.nodup_cons.mp unique
    change mapWord (js.map e) (e j p) = _
    by_cases eq : j=i
    · subst j
      have ins : e i p ∈ (s.child i).region := by
        change p ∈ (e i) ⁻¹' (s.child i).region
        rw [preimage_box (fixes i)]
        exact hp
      rw [ih hjs ins]
      simp [hj]
    · have outside : p ∉ (s.child j).region :=
        fun h => disjoint_left.mp (s.children_disjoint (Ne.symm eq)) hp h
      rw [fixes j p outside, ih hjs hp]
      simp [Ne.symm eq]

theorem child_word_explicit (s : SquareCell) (e : Fin 4 → BoxMap)
    (mp : ∀ i, MeasurePreserving (e i) volume volume)
    (fixes : ∀ i, fixesOff (e i) (s.child i).region) :
    let g := mapWord ((List.finRange 4).map e);
     MeasurePreserving g volume volume ∧ fixesOff g s.region ∧
      ∀ (i : Fin 4) (E : Set ProductPlane),
        (g '' E ∩ (s.child i).region) = e i '' (E ∩ (s.child i).region) := by
  let L := (List.finRange 4).map e
  let g := mapWord L
  have on (i : Fin 4) {p : ProductPlane} (hp : p ∈ (s.child i).region) :
      g p = e i p := by
    simpa [g,L] using word_children s e fixes (List.finRange 4) (List.nodup_finRange 4) hp
  have invbox (i : Fin 4) {p : ProductPlane} (hp : p ∈ (s.child i).region) : e i p ∈ (s.child i).region := by
    change p ∈ (e i) ⁻¹' (s.child i).region
    rwa [preimage_box (fixes i)]
  have mpG := word_preserving L (by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact mp i)
  have fixG := word_fixes L (S := s.region) (by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact fun p out => fixes i p (fun inside => out (s.child_subset _ inside)))
  refine ⟨mpG,fixG,fun i E => ?_⟩
  ext p
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,hp⟩
    let u := (e i).symm (g q)
    have hu : u ∈ (s.child i).region := by
      rw [← preimage_box (fixes i)]
      simpa [u] using hp
    have eq : q = u := g.injective (by rw [on i hu]; simp [u])
    exact ⟨q,⟨hq,eq ▸ hu⟩,(on i (eq ▸ hu)).symm⟩
  · rintro ⟨q,⟨hq,hq'⟩,rfl⟩
    exact ⟨⟨q,hq,on i hq'⟩,invbox i hq'⟩

private theorem child_word (s : SquareCell) (e : Fin 4 → BoxMap)
    (mp : ∀ i, MeasurePreserving (e i) volume volume)
    (fixes : ∀ i, fixesOff (e i) (s.child i).region) :
    ∃ g : BoxMap, MeasurePreserving g volume volume ∧ fixesOff g s.region ∧
      ∀ (i : Fin 4) (E : Set ProductPlane),
        (g '' E ∩ (s.child i).region) = e i '' (E ∩ (s.child i).region) := by
  exact ⟨_,child_word_explicit s e mp fixes⟩

/-- The blue densities on all physical dyadic descendants at one fixed depth. -/
def fractions (E : Set ProductPlane) : (n : ℕ) → SquareCell → Grid n
  | 0,s => .leaf (volume.real (E ∩ s.region)/s.side^2)
  | n+1,s => .split fun i => fractions E n (s.child i)


theorem SquareCell.children_cover (s : SquareCell) : (⋃ i, (s.child i).region) = s.region := by
  apply Set.Subset.antisymm (iUnion_subset s.child_subset)
  rintro ⟨x,y⟩ ⟨⟨xlo,xhi⟩,⟨ylo,yhi⟩⟩
  apply mem_iUnion.mpr
  have pos := s.pos
  by_cases hx : x ≤ s.x+s.side/2 <;> by_cases hy : y ≤ s.y+s.side/2
  · use 0; norm_num [child, region, Set.mem_prod]; exact ⟨⟨xlo,hx⟩,ylo,hy⟩
  · use 1; norm_num [child, region, Set.mem_prod]
    exact ⟨⟨xlo,hx⟩,lt_of_not_ge hy,by linarith⟩
  · use 2; norm_num [child, region, Set.mem_prod]
    exact ⟨⟨lt_of_not_ge hx,by linarith⟩,ylo,hy⟩
  · use 3; norm_num [child, region, Set.mem_prod]
    exact ⟨⟨lt_of_not_ge hx,by linarith⟩,lt_of_not_ge hy,by linarith⟩

private theorem area_partition (E : Set ProductPlane) (hE : MeasurableSet E) (s : SquareCell) :
    volume.real (E ∩ s.region) = ∑ i, volume.real (E ∩ (s.child i).region) := by
  rw [← s.children_cover, inter_iUnion]
  exact measureReal_iUnion_fintype (fun i j hij =>
    (s.children_disjoint hij).mono inter_subset_right inter_subset_right)
    (fun i => hE.inter (s.child i).region_measurable)
    (fun i => measure_ne_top_of_subset inter_subset_right (s.child i).finite_area)

theorem average_fractions (E : Set ProductPlane) (hE : MeasurableSet E) (n : ℕ) (s : SquareCell) :
    blue (fractions E n s) = volume.real (E ∩ s.region) / s.side^2 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [fractions, blue, mean, ih]
    rw [area_partition _ hE s, Fin.sum_univ_four]
    change (_ / (s.side/2)^2 + _ / (s.side/2)^2 + _ / (s.side/2)^2 + _ / (s.side/2)^2)/4 = _
    field_simp [s.pos.ne']
    ring

private theorem fractions_local (E F : Set ProductPlane) (n : ℕ) (s : SquareCell)
    (same : E ∩ s.region = F ∩ s.region) : fractions E n s = fractions F n s := by
  induction n generalizing s with
  | zero => simp [fractions,same]
  | succ n ih =>
    simp only [fractions,Grid.split.injEq]
    funext i
    apply ih
    have h := congrArg (· ∩ (s.child i).region) same
    simpa only [inter_assoc, inter_eq_right.mpr (s.child_subset i)] using h

lemma fractions_of_children_word (s : SquareCell) (e : Fin 4 → BoxMap)
    (g : BoxMap) (hfix : ∀ i, fixesOff (e i) (s.child i).region)
    (on : ∀ (i : Fin 4) (C : Set ProductPlane),
      (g '' C) ∩ (s.child i).region = e i '' (C ∩ (s.child i).region))
    (E : Set ProductPlane) (n : ℕ) (i : Fin 4) :
    fractions (g '' E) n (s.child i) = fractions (e i '' E) n (s.child i) :=
  fractions_local _ _ _ _ ((on i E).trans (image_inter_box (hfix i) E).symm)

theorem uniform_rearrangement (E : Set ProductPlane) (hE : MeasurableSet E) (n : ℕ)
    (s : SquareCell) :
    ∃ u : BoxMap, MeasurePreserving u volume volume ∧ fixesOff u s.region ∧
      fractions (u '' E) n s = uniform n (volume.real (E ∩ s.region) / s.side^2) := by
  induction n generalizing E s with
  | zero =>
    refine ⟨MeasurableEquiv.refl _, MeasurePreserving.id _, fun _ _ => rfl,?_⟩
    simp [fractions,uniform]
  | succ n ih =>
    obtain ⟨p,hp,hpf,q⟩ := square_quartering s E hE
    choose e emp efix be using fun i => ih (p '' E) (p.measurableSet_image.mpr hE) (s.child i)
    obtain ⟨g,gmp,gfx,gon⟩ := child_word s e emp efix
    refine ⟨p.trans g,gmp.comp hp,fun x hx => ?_, ?_⟩
    · change g (p x) = x
      rw [hpf x hx, gfx x hx]
    · have wordeq : (p.trans g) '' E = g '' (p '' E) := by rw [Set.image_image]; rfl
      simp only [wordeq, fractions, uniform, Grid.split.injEq]
      funext i
      rw [fractions_of_children_word s e g efix gon,be i,q i]
      congr 1
      change _ / (s.side/2)^2 = _
      field_simp [s.pos.ne']
      ring

/-- The *actual* plane coloring obtained by a supported area-preserving
bijection agrees in all leaf fractions with the combinatorial stopping-time
repair, for every depth and any measurable input color. -/
theorem realize_repair (E : Set ProductPlane) (hE : MeasurableSet E) (n : ℕ)
    (s : SquareCell) :
    ∃ u : BoxMap, MeasurePreserving u volume volume ∧ fixesOff u s.region ∧
      fractions (u '' E) n s = repair (fractions E n s) := by
  induction n generalizing E s with
  | zero =>
    refine ⟨MeasurableEquiv.refl _,MeasurePreserving.id _,fun _ _ => rfl,?_⟩
    simp [fractions,repair]
  | succ n ih =>
    by_cases dense : ∃ i, 1/2 < bad (fractions E n (s.child i))
    · obtain ⟨g,gm,gf,gu⟩ := uniform_rearrangement E hE (n+1) s
      refine ⟨g,gm,gf,gu.trans ?_⟩
      change _ = if ∃ i, 1/2 < bad (fractions E n (s.child i)) then _ else _
      rw [if_pos dense]
      change _ = uniform (n+1) (blue (fractions E (n+1) s))
      rw [average_fractions E hE]
    · choose e emp efix be using fun i => ih E hE (s.child i)
      obtain ⟨g,gm,gf,gon⟩ := child_word s e emp efix
      refine ⟨g,gm,gf,?_⟩
      simp only [fractions, repair, if_neg dense, Grid.split.injEq]
      funext i
      exact (fractions_of_children_word s e g efix gon E n i).trans (be i)

theorem densities_valid (E : Set ProductPlane) (s : SquareCell) (n : ℕ) :
    allLeaves (fun p => 0 ≤ p ∧ p ≤ 1) (fractions E n s) := by
  induction n generalizing s with
  | zero =>
    change 0 ≤ volume.real (E ∩ s.region)/s.side^2 ∧ _ ≤ 1
    constructor
    · exact div_nonneg measureReal_nonneg (sq_nonneg _)
    · apply (div_le_one (sq_pos_of_pos s.pos)).mpr
      exact (measureReal_mono inter_subset_right s.finite_area).trans_eq s.area
  | succ n ih => exact fun i => ih (s.child i)

theorem repair_measurable_set (E : Set ProductPlane) (hE : MeasurableSet E) (n : ℕ)
    (s : SquareCell) (sparse : bad (fractions E n s) ≤ 1/2) :
    ∃ e : BoxMap, MeasurePreserving e volume volume ∧ fixesOff e s.region ∧
      allLeaves (fun p => 1/8 ≤ p ∧ p ≤ 7/8) (fractions (e '' E) n s) := by
  obtain ⟨e,he,hf,hr⟩ := realize_repair E hE n s
  exact ⟨e,he,hf,hr ▸ repaired_leaves _ (densities_valid _ _ _) sparse⟩

end Bressan.Repair
