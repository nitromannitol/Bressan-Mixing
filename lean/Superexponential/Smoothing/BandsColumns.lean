import Superexponential.Smoothing.BandsRowTiles

/-! Adapted from `lean/Bressan/BandsColumns.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
namespace Superexponential.Smoothing.Bands

private theorem fold_fixed {α X : Type} {f : α → X → X} {l : List α} {q : X}
    (h : ∀ a∈l,f a q=q) : fold f l q=q := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [fold_cons,h a List.mem_cons_self]; exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem fold_unique_owner {α X : Type} [DecidableEq α] (l : List α) (f : α → X → X)
    (k : α) (p q : X) (nd : l.Nodup) (hit : f k p=q)
    (miss : ∀ j ∈ l, j ≠ k → f j p=p ∧ f j q=q) :
    fold f l p = if k∈l then q else p := by
  induction l with
  | nil => simp [fold]
  | cons a l ih =>
    rw [fold_cons]
    by_cases ha : a=k
    · subst a
      rw [hit,if_pos List.mem_cons_self]
      apply fold_fixed
      intro j hj
      exact (miss j (List.mem_cons_of_mem _ hj) (fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hj))).2
    · rw [(miss a List.mem_cons_self ha).1,ih (List.nodup_cons.mp nd).2 (fun j hj => miss j (List.mem_cons_of_mem _ hj))]
      simp [Ne.symm ha]

theorem rawWord_flatMap {α : Type} (l : List α) (f : α → List Tile) (p : Pt) :
    rawWord (l.flatMap f) p = fold (fun j => rawWord (f j)) l p := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => simp only [rawWord,fold,List.flatMap_cons,List.foldl_append,List.foldl_cons] at ih ⊢; exact ih _

theorem rows_apply {B : ℤ} (bp : 0<B) {top i : ℕ} (hi : i≤top)
    (p q : Pt) (f : ℕ → List Tile) (yr : 0≤p.2 ∧ p.2<(P B top:ℝ))
    (same : row (width B i) q.2 = row (width B i) p.2)
    (hit : ∀ j : ℕ, row (width B i) p.2 = j → rawWord (f j) p=q)
    (miss : ∀ (j : ℕ) (z : Pt),
      ¬ ((j:ℝ)*(width B i:ℝ)<z.2 ∧ z.2<(j:ℝ)*(width B i:ℝ)+(width B i:ℝ)) →
      rawWord (f j) z=z) :
    rawWord ((rows B top i).flatMap f) p=q := by
  let w := width B i
  let k := row w p.2
  have hw : 0<(w:ℝ) := by exact_mod_cast wpos bp i
  have kn : 0≤k := Int.floor_nonneg.mpr (div_nonneg yr.1 hw.le)
  have kl : k<N B top i := by
    apply Int.floor_lt.mpr
    apply (div_lt_iff₀ hw).mpr
    have eq := period_grid B hi
    have tt : (P B top:ℝ) = (N B top i:ℝ)*(w:ℝ) := by exact_mod_cast eq.trans (mul_comm ..)
    exact yr.2.trans_eq tt
  have km : k.toNat ∈ rows B top i := by
    change k.toNat ∈ List.range _
    rw [List.mem_range]; omega
  have ne (z : Pt) (h : row w z.2=k) (j : ℕ) (hn : j≠k.toNat) :
      ¬((j:ℝ)*(w:ℝ)<z.2 ∧ z.2<(j:ℝ)*(w:ℝ)+w) := by
    intro hh
    have eq := row_label (wpos bp i) (p:=z) (j:=(j:ℤ)) (by exact_mod_cast And.intro hh.1.le hh.2)
    change row w z.2 = _ at eq
    omega
  rw [rawWord_flatMap,fold_unique_owner (rows B top i) _ k.toNat p q List.nodup_range
    (hit k.toNat (Int.toNat_of_nonneg kn).symm)
    (fun j _ hn => ⟨miss j p (ne p rfl j hn),miss j q (ne q same j hn)⟩),if_pos km]

theorem allQuarterRows {B : ℤ} (bp : 0<B) (mult : 4 ∣ B) {top i : ℕ} (hi : i≤top)
    (n : ℤ) (p : Pt) (hg : good p) (yr : 0≤p.2 ∧ p.2<(P B top:ℝ)) :
    rawWord ((rows B top i).flatMap (quarterRow B i n)) p = quarter B i n p := by
  apply rows_apply bp hi p _ _ yr
  · by_cases hx : p.1 ∈ source B i n
    · have h := quarter_row bp i n hx hg
      apply row_label (wpos bp i); simpa [rowBase] using h
    · simp [quarter,hx]
  · intro j; exact quarterRow_own bp mult i n j hg
  · exact quarterRow_off B i n

theorem allExchangeRows {B : ℤ} (bp : 0<B) {top i : ℕ} (hi : i≤top)
    (n : ℤ) (p : Pt) (hg : good p) (yr : 0≤p.2 ∧ p.2<(P B top:ℝ)) :
    rawWord ((rows B top i).flatMap (exchangeRow B i n)) p = exchange B bp i n p :=
  rows_apply bp hi p _ _ yr rfl (fun j => exchangeRow_own bp i n j hg) (exchangeRow_off B i n)

end Superexponential.Smoothing.Bands
