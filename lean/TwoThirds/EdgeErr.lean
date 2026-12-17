import TwoThirds.Edge11

/-! # Lemma 3.1, Step 4: where a halving leaves wrong tiles (tex 288, 300).

"A tile can be wrong only if a move of Steps 1 and 2 has used it" (tex 300). For one halving of
`halving_step`, the only points whose image is not given by the finish alone are those of the
squares exchanged by its two exchanges: left of `a`, the squares `[a - u, a - u/2] × (y + [0, u/2])`,
`y ∈ g₁`, and `[a - u/2, a] × (y + [0, u/2])`, `y ∈ g₃`; right of `b`, the squares at `b` at the
heights `g₃`, and those at the heights `g₁` moved down by the finish. On the grids of `Edge_halvings`
these squares lie in one rectangle of width `u/2` and height `p = m u/2` per period `d = M u`
(`Edge_bands`), which is the paper's "bounded number of intervals of height `p` per period `d`". -/

noncomputable section

open Set MeasureTheory
open scoped symmDiff

namespace TwoThirds

open Superexponential (TwoTorus stripes column)

/-- The rectangles `[x, x + W] × (y₀ + r d + [0, h])`, `r < n`: one per period `d`. -/
def Edge_bands (x W y0 h d : ℝ) (n : ℕ) : Set TwoTorus :=
  ⋃ (r : ℕ) (_ : r < n), rect x (y0 + r * d) W h

theorem Edge_bands_eq {x W y0 h d x' W' y0' h' d' : ℝ} {n n' : ℕ} (e1 : x = x') (e2 : W = W')
    (e3 : y0 = y0') (e4 : h = h') (e5 : d = d') (e6 : n = n') :
    Edge_bands x W y0 h d n = Edge_bands x' W' y0' h' d' n' := by
  subst e1 e2 e3 e4 e5 e6; rfl

theorem Edge_up_add (a b : ℝ) (z : TwoTorus) : up a (up b z) = up (b + a) z := by
  refine Prod.ext rfl ?_
  show z.2 + ((b : ℝ) : UnitAddCircle) + ((a : ℝ) : UnitAddCircle) =
    z.2 + ((b + a : ℝ) : UnitAddCircle)
  rw [AddCircle.coe_add, add_assoc]

theorem Edge_down_rect {x y W h c : ℝ} {z : TwoTorus} (hz : z ∈ rect x y W h) :
    down c z ∈ rect x (y - c) W h := by
  obtain ⟨a, e, ⟨h1, h2⟩, ⟨h3, h4⟩, rfl⟩ := exists_of_mem_rect hz
  have k : down c (pt a e) = pt a (e - c) := by simp only [down, pt, AddCircle.coe_sub]
  rw [k]
  exact pt_mem_rect (by linarith) (by linarith) (by linarith) (by linarith)

theorem Edge_down_bands {x W y0 h d c : ℝ} {n : ℕ} {z : TwoTorus}
    (hz : z ∈ Edge_bands x W y0 h d n) : down c z ∈ Edge_bands x W (y0 - c) h d n := by
  obtain ⟨r, hr, hz⟩ := mem_iUnion₂.1 hz
  have k := Edge_down_rect (c := c) hz
  rw [show y0 + r * d - c = y0 - c + r * d by ring] at k
  exact mem_iUnion₂.2 ⟨r, hr, k⟩

/-- Agreement passes to the preimages under `up d`, on the preimage of the region. -/
theorem Edge_agree_upPre (d : ℝ) {A B E : Set TwoTorus} (h : AgreeOn A B E) :
    AgreeOn {z | up d z ∈ A} {z | up d z ∈ B} {z | up d z ∈ E} := by
  have hm : MeasurePreserving (up d) volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_add_right volume (d : UnitAddCircle))
  exact measure_mono_null (fun z hz => hz) (hm.quasiMeasurePreserving.preimage_null h)

/-- The squares of side `s` of a grid with `o ≤ q mod 2M < o + m` lie in the rectangles
`[x, x + s] × (o s + r (2M s) + [0, m s])`, `r < N/(2M)`. -/
theorem Edge_grid_band {N M m o : ℕ} {P : ℕ → Bool} {x s x' W y0 h d : ℝ} {n : ℕ} (hs : 0 < s)
    (hMN : 2 * M ∣ N) (hP : ∀ q, P q = true → o ≤ q % (2 * M) ∧ q % (2 * M) < o + m)
    (e1 : x' = x) (e2 : W = s) (e3 : y0 = o * s) (e4 : h = m * s) (e5 : d = 2 * M * s)
    (e6 : n = N / (2 * M)) :
    (⋃ y ∈ Edge_grid N P s, rect x y s s) ⊆ Edge_bands x' W y0 h d n := by
  subst e1 e2 e3 e4 e5 e6
  intro z hz
  obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 hz
  obtain ⟨q, hq, hPq, rfl⟩ := Edge_mem_grid.1 hy
  obtain ⟨h1, h2⟩ := hP q hPq
  have hr : q / (2 * M) < N / (2 * M) := Nat.div_lt_div_of_lt_of_dvd hMN hq
  have hq' : (q : ℝ) = 2 * M * ((q / (2 * M) : ℕ) : ℝ) + ((q % (2 * M) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod q (2 * M)).symm
  have h1' : (o : ℝ) ≤ ((q % (2 * M) : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : ((q % (2 * M) : ℕ) : ℝ) + 1 ≤ o + m := by exact_mod_cast h2
  have k1 := mul_le_mul_of_nonneg_right h1' hs.le
  have k2 := mul_le_mul_of_nonneg_right h2' hs.le
  refine mem_iUnion₂.2 ⟨q / (2 * M), hr, Edge_rect_sub le_rfl le_rfl ?_ ?_ hz⟩
  · rw [hq']; linarith
  · rw [hq']; linarith

/-! ## One halving -/

/-- Left of `a` and off the squares of its two exchanges, a halving is the identity. -/
theorem Edge_halv_errL {k J t n : ℕ} {a b x0 u : ℝ} {g1 g3 : List ℝ} {Y : Set TwoTorus}
    (hu : 0 < u) (hax : a ≤ x0) (hxb : x0 + Par.e k t * n ≤ b) (hb : b + u / 2 ≤ 1)
    (hg1 : ∀ y ∈ g1, 0 ≤ y ∧ y + u / 2 ≤ 1) (hg3 : ∀ y ∈ g3, 0 ≤ y ∧ y + u / 2 ≤ 1)
    {w : TwoTorus} (h0 : 0 < rep w.1) (h1 : rep w.1 < a)
    (n1 : w ∉ ⋃ y ∈ g1, rect (a - u) y (u / 2) (u / 2))
    (n3 : w ∉ ⋃ y ∈ g3, rect (a - u / 2) y (u / 2) (u / 2)) :
    w ∈ Edge_halvTarget k J t n a b x0 u g1 g3 Y ↔ w ∈ Y := by
  have he : 0 ≤ Par.e k t * n := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; positivity
  have e3 : Edge_sqEx (a - u / 2) (b - (a - u / 2)) (u / 2) g3 w = w := by
    unfold Edge_sqEx
    exact Edge_ex_out n3 (Edge_out_sq hg3 (by linarith) (by linarith) (Or.inl (by linarith)))
  have e1 : Edge_sqEx (a - u) (b - (a - u)) (u / 2) g1 w = w := by
    unfold Edge_sqEx
    exact Edge_ex_out n1 (Edge_out_sq hg1 (by linarith) (by linarith) (Or.inl (by linarith)))
  show Edge_sqEx (a - u / 2) (b - (a - u / 2)) (u / 2) g3 w ∈ Edge_finTarget k J t n x0
    {v | Edge_sqEx (a - u) (b - (a - u)) (u / 2) g1 v ∈ Y} ↔ w ∈ Y
  rw [e3, Edge_finTarget_left (by linarith) (by linarith) h0 (by linarith)]
  show Edge_sqEx (a - u) (b - (a - u)) (u / 2) g1 w ∈ Y ↔ w ∈ Y
  rw [e1]

/-- Right of `b` and off the squares at `b` (those of `g₃`, and those of `g₁` moved down by the
finish), a halving is the move down by `V e n/2`. -/
theorem Edge_halv_errR {k J t n : ℕ} {a b x0 u : ℝ} {g1 g3 : List ℝ} {Y : Set TwoTorus}
    (hu : 0 < u) (hua : u ≤ a) (hax : a ≤ x0) (hxb : x0 + Par.e k t * n ≤ b) (hb : b + u / 2 ≤ 1)
    (hg1 : ∀ y ∈ g1, 0 ≤ y ∧ y + u / 2 ≤ 1) (hg3 : ∀ y ∈ g3, 0 ≤ y ∧ y + u / 2 ≤ 1)
    {w : TwoTorus} (h : b < rep w.1)
    (n3 : w ∉ ⋃ y ∈ g3, rect b y (u / 2) (u / 2))
    (n1 : up (Par.V k * (Par.e k t * n) / 2) w ∉ ⋃ y ∈ g1, rect b y (u / 2) (u / 2)) :
    w ∈ Edge_halvTarget k J t n a b x0 u g1 g3 Y ↔ up (Par.V k * (Par.e k t * n) / 2) w ∈ Y := by
  have he : 0 ≤ Par.e k t * n := by
    simp only [Par.e, Par.w, Par.rho, Par.H, Par.K, Par.m]; positivity
  have e3 : Edge_sqEx (a - u / 2) (b - (a - u / 2)) (u / 2) g3 w = w := by
    unfold Edge_sqEx
    rw [show a - u / 2 + (b - (a - u / 2)) = b by ring]
    exact Edge_ex_out (Edge_out_sq hg3 (by linarith) (by linarith) (Or.inr (by linarith))) n3
  have e1 : Edge_sqEx (a - u) (b - (a - u)) (u / 2) g1 (up (Par.V k * (Par.e k t * n) / 2) w) =
      up (Par.V k * (Par.e k t * n) / 2) w := by
    unfold Edge_sqEx
    rw [show a - u + (b - (a - u)) = b by ring]
    exact Edge_ex_out (Edge_out_sq hg1 (by linarith) (by linarith)
      (Or.inr (show a - u + u / 2 ≤ rep (up (Par.V k * (Par.e k t * n) / 2) w).1 from
        (by show a - u + u / 2 ≤ rep w.1; linarith)))) n1
  show Edge_sqEx (a - u / 2) (b - (a - u / 2)) (u / 2) g3 w ∈ Edge_finTarget k J t n x0
    {v | Edge_sqEx (a - u) (b - (a - u)) (u / 2) g1 v ∈ Y} ↔ _
  rw [e3, Edge_finTarget_right (by linarith) (by linarith) (by linarith)]
  show Edge_sqEx (a - u) (b - (a - u)) (u / 2) g1 (up (Par.V k * (Par.e k t * n) / 2) w) ∈ Y ↔ _
  rw [e1]

/-! ## The rectangles of the halvings -/

/-- The rectangles of the halving `j` left of `a`: width `u_j/2`, `u_j = u/2^j`, height `h = p`,
period `d_j = M u_j`, at the offsets `0` (the left halves) and `d_j/2` (the halves brought back). -/
def Edge_errL (a u h M : ℝ) (n0 j : ℕ) : Set TwoTorus :=
  Edge_bands (a - u / 2 ^ j) (u / 2 ^ (j + 1)) 0 h (M * (u / 2 ^ j)) (n0 * 2 ^ j) ∪
    Edge_bands (a - u / 2 ^ (j + 1)) (u / 2 ^ (j + 1)) (M * (u / 2 ^ (j + 1))) h
      (M * (u / 2 ^ j)) (n0 * 2 ^ j)

/-- The rectangles of the halving `j` right of `b`, after the later finishes of the `L` halvings
have moved them down. -/
def Edge_errR (b u h M : ℝ) (n0 j L : ℕ) : Set TwoTorus :=
  Edge_bands b (u / 2 ^ (j + 1)) (M * (u / 2 ^ L)) h (M * (u / 2 ^ j)) (n0 * 2 ^ j) ∪
    Edge_bands b (u / 2 ^ (j + 1)) (M * (u / 2 ^ L) - M * (u / 2 ^ j)) h (M * (u / 2 ^ j))
      (n0 * 2 ^ j)

theorem Edge_errL_succ (a u h h' M : ℝ) (n0 n0' j : ℕ) (eh : h' = h) (en : n0' = 2 * n0) :
    Edge_errL a (u / 2) h' M n0' j = Edge_errL a u h M n0 (j + 1) := by
  unfold Edge_errL
  subst eh en
  congr 1 <;> apply Edge_bands_eq <;> ring

theorem Edge_errR_succ (b u h h' M : ℝ) (n0 n0' j L : ℕ) (eh : h' = h) (en : n0' = 2 * n0) :
    Edge_errR b (u / 2) h' M n0' j L = Edge_errR b u h M n0 (j + 1) (L + 1) := by
  unfold Edge_errR
  subst eh en
  congr 1 <;> apply Edge_bands_eq <;> ring

theorem Edge_up_bands {x W y0 h d c : ℝ} {n : ℕ} {z : TwoTorus}
    (hz : up c z ∈ Edge_bands x W y0 h d n) : z ∈ Edge_bands x W (y0 - c) h d n := by
  have k := Edge_down_bands (c := c) hz
  have e : down c (up c z) = z := Prod.ext rfl (by
    show z.2 + ((c : ℝ) : UnitAddCircle) - ((c : ℝ) : UnitAddCircle) = z.2
    exact add_sub_cancel_right _ _)
  rwa [e] at k

/-- The later shifts of the halvings: `Σ_{j < L} M u/2^{j+2} = M u/2 - M u/2^{L+1}`. -/
theorem Edge_geom2 (M u : ℝ) (L : ℕ) :
    ∑ j ∈ Finset.range L, M * (u / 2 ^ (j + 1 + 1)) = M * (u / 2) - M * (u / 2 ^ (L + 1)) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih]; ring

/-! ## The squares of the first halving lie in its rectangles -/

theorem Edge_errL_zero1 {N M m : ℕ} {a u : ℝ} {z : TwoTorus} (hu : 0 < u) (hMN : 2 * M ∣ N)
    (hz : z ∈ ⋃ y ∈ Edge_grid N (fun q => decide (q % (2 * M) < m)) (u / 2),
      rect (a - u) y (u / 2) (u / 2)) :
    z ∈ Edge_errL a u (m * (u / 2)) M (N / (2 * M)) 0 := by
  have k : z ∈ Edge_bands (a - u / 2 ^ 0) (u / 2 ^ (0 + 1)) 0 (m * (u / 2)) (M * (u / 2 ^ 0))
      (N / (2 * M) * 2 ^ 0) :=
    Edge_grid_band (o := 0) (m := m) (half_pos hu) hMN
      (fun q hq => ⟨Nat.zero_le _, by simpa using hq⟩) (by ring) (by ring) (by simp) rfl
      (by ring) (by ring) hz
  unfold Edge_errL
  exact mem_union_left _ k

theorem Edge_errL_zero3 {N M m : ℕ} {a u : ℝ} {z : TwoTorus} (hu : 0 < u) (hMN : 2 * M ∣ N)
    (hz : z ∈ ⋃ y ∈ Edge_grid N (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m)) (u / 2),
      rect (a - u / 2) y (u / 2) (u / 2)) :
    z ∈ Edge_errL a u (m * (u / 2)) M (N / (2 * M)) 0 := by
  have k : z ∈ Edge_bands (a - u / 2 ^ (0 + 1)) (u / 2 ^ (0 + 1)) (M * (u / 2 ^ (0 + 1)))
      (m * (u / 2)) (M * (u / 2 ^ 0)) (N / (2 * M) * 2 ^ 0) :=
    Edge_grid_band (o := M) (m := m) (half_pos hu) hMN (fun q hq => by simpa using hq)
      (by ring) (by ring) (by ring) rfl (by ring) (by ring) hz
  unfold Edge_errL
  exact mem_union_right _ k

theorem Edge_errR_zero3 {N M m L : ℕ} {b u S : ℝ} {z : TwoTorus} (hu : 0 < u) (hMN : 2 * M ∣ N)
    (hS : S = M * (u / 2) - M * (u / 2 ^ (L + 1)))
    (hz : up S z ∈ ⋃ y ∈ Edge_grid N (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m))
      (u / 2), rect b y (u / 2) (u / 2)) :
    z ∈ Edge_errR b u (m * (u / 2)) M (N / (2 * M)) 0 (L + 1) := by
  have k : up S z ∈ Edge_bands b (u / 2) (M * (u / 2)) (m * (u / 2)) (M * u) (N / (2 * M)) :=
    Edge_grid_band (o := M) (m := m) (half_pos hu) hMN (fun q hq => by simpa using hq) rfl rfl
      rfl rfl (by ring) rfl hz
  have k2 := Edge_up_bands k
  have e : Edge_bands b (u / 2 ^ (0 + 1)) (M * (u / 2 ^ (L + 1))) (m * (u / 2)) (M * (u / 2 ^ 0))
      (N / (2 * M) * 2 ^ 0) = Edge_bands b (u / 2) (M * (u / 2) - S) (m * (u / 2)) (M * u)
      (N / (2 * M)) := Edge_bands_eq rfl (by ring) (by rw [hS]; ring) rfl (by ring) (by ring)
  unfold Edge_errR
  refine mem_union_left _ ?_
  rw [e]; exact k2

theorem Edge_errR_zero1 {N M m L : ℕ} {b u S : ℝ} {z : TwoTorus} (hu : 0 < u) (hMN : 2 * M ∣ N)
    (hS : S = M * u - M * (u / 2 ^ (L + 1)))
    (hz : up S z ∈ ⋃ y ∈ Edge_grid N (fun q => decide (q % (2 * M) < m)) (u / 2),
      rect b y (u / 2) (u / 2)) :
    z ∈ Edge_errR b u (m * (u / 2)) M (N / (2 * M)) 0 (L + 1) := by
  have k : up S z ∈ Edge_bands b (u / 2) 0 (m * (u / 2)) (M * u) (N / (2 * M)) :=
    Edge_grid_band (o := 0) (m := m) (half_pos hu) hMN
      (fun q hq => ⟨Nat.zero_le _, by simpa using hq⟩) rfl rfl (by simp) rfl (by ring) rfl hz
  have k2 := Edge_up_bands k
  have e : Edge_bands b (u / 2 ^ (0 + 1)) (M * (u / 2 ^ (L + 1)) - M * (u / 2 ^ 0)) (m * (u / 2))
      (M * (u / 2 ^ 0)) (N / (2 * M) * 2 ^ 0) = Edge_bands b (u / 2) (0 - S) (m * (u / 2))
      (M * u) (N / (2 * M)) := Edge_bands_eq rfl (by ring) (by rw [hS]; ring) rfl (by ring) (by ring)
  unfold Edge_errR
  refine mem_union_right _ ?_
  rw [e]; exact k2

/-! ## One halving of `Edge_halvings`, off its rectangles -/

theorem Edge_halv_errL_grid {k J t n N M m : ℕ} {a b x0 u : ℝ} {Y : Set TwoTorus}
    (hu : 0 < u) (hax : a ≤ x0) (hxb : x0 + Par.e k t * n ≤ b) (hb : b + u / 2 ≤ 1)
    (hN : (N : ℝ) * (u / 2) ≤ 1) (hMN : 2 * M ∣ N) {z : TwoTorus} (h0 : 0 < rep z.1)
    (h1 : rep z.1 < a) (hE : z ∉ Edge_errL a u (m * (u / 2)) M (N / (2 * M)) 0) :
    z ∈ Edge_halvTarget k J t n a b x0 u (Edge_grid N (fun q => decide (q % (2 * M) < m)) (u / 2))
      (Edge_grid N (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m)) (u / 2)) Y ↔
      z ∈ Y :=
  Edge_halv_errL hu hax hxb hb (Edge_grid_ok _ (half_pos hu) hN).1
    (Edge_grid_ok _ (half_pos hu) hN).1 h0 h1 (fun h => hE (Edge_errL_zero1 hu hMN h))
    (fun h => hE (Edge_errL_zero3 hu hMN h))

theorem Edge_halv_errR_grid {k J t n N M m L : ℕ} {a b x0 u S : ℝ} {Y : Set TwoTorus}
    (hu : 0 < u) (hua : u ≤ a) (hax : a ≤ x0) (hxb : x0 + Par.e k t * n ≤ b) (hb : b + u / 2 ≤ 1)
    (hN : (N : ℝ) * (u / 2) ≤ 1) (hMN : 2 * M ∣ N)
    (hD : Par.V k * (Par.e k t * n) / 2 = M * (u / 2))
    (hS : S = M * (u / 2) - M * (u / 2 ^ (L + 1))) {z : TwoTorus} (hz : b < rep z.1)
    (hE : z ∉ Edge_errR b u (m * (u / 2)) M (N / (2 * M)) 0 (L + 1)) :
    up S z ∈ Edge_halvTarget k J t n a b x0 u
      (Edge_grid N (fun q => decide (q % (2 * M) < m)) (u / 2))
      (Edge_grid N (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m)) (u / 2)) Y ↔
      up (S + Par.V k * (Par.e k t * n) / 2) z ∈ Y := by
  have h3 : up S z ∉ ⋃ y ∈ Edge_grid N (fun q => decide (M ≤ q % (2 * M) ∧ q % (2 * M) < M + m))
      (u / 2), rect b y (u / 2) (u / 2) := fun h => hE (Edge_errR_zero3 hu hMN hS h)
  have h1 : up (Par.V k * (Par.e k t * n) / 2) (up S z) ∉
      ⋃ y ∈ Edge_grid N (fun q => decide (q % (2 * M) < m)) (u / 2), rect b y (u / 2) (u / 2) := by
    intro h
    rw [Edge_up_add] at h
    exact hE (Edge_errR_zero1 hu hMN (by rw [hS, hD]; ring) h)
  rw [Edge_halv_errR (w := up S z) hu hua hax hxb hb (Edge_grid_ok _ (half_pos hu) hN).1
    (Edge_grid_ok _ (half_pos hu) hN).1 hz h3 h1, Edge_up_add]

/-! ## The measure of the sets (tex 300: "a bounded number of intervals of height `p` per
period `d`") -/

theorem Edge_circle_image_le {a W : ℝ} (hW : W ≤ 1) :
    volume (((↑) : ℝ → UnitAddCircle) '' Ioo a (a + W)) ≤ ENNReal.ofReal W := by
  have hm := AddCircle.measurePreserving_mk (T := (1 : ℝ)) a
  have hO : MeasurableSet (((↑) : ℝ → UnitAddCircle) '' Ioo a (a + W)) :=
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet
  rw [← hm.measure_preimage hO.nullMeasurableSet, Measure.restrict_apply' measurableSet_Ioc]
  calc _ ≤ volume (Ioo a (a + W)) := measure_mono fun s hs => by
          obtain ⟨⟨r, hr, e⟩, hs2⟩ := hs
          obtain ⟨n, hn⟩ := coe_eq_coe_iff.1 e
          have h1 : (-1 : ℝ) < n := by rw [← hn]; linarith [hr.1, hs2.2]
          have h2 : (n : ℝ) < 1 := by rw [← hn]; linarith [hr.2, hs2.1]
          have h3 : n = 0 := by
            have : (-1 : ℤ) < n := by exact_mod_cast h1
            have : n < 1 := by exact_mod_cast h2
            omega
          rw [h3, Int.cast_zero, sub_eq_zero] at hn
          rw [← hn]; exact hr
    _ = ENNReal.ofReal W := by rw [Real.volume_Ioo, add_sub_cancel_left]

theorem Edge_rect_volume {x y W h : ℝ} (hW : W ≤ 1) (hh : h ≤ 1) :
    volume (rect x y W h) ≤ ENNReal.ofReal W * ENNReal.ofReal h := by
  have e : rect x y W h = (((↑) : ℝ → UnitAddCircle) '' Ioo x (x + W)) ×ˢ
      (((↑) : ℝ → UnitAddCircle) '' Ioo y (y + h)) := by
    unfold rect; rw [Set.prod_image_image_eq]; rfl
  rw [e, Measure.volume_eq_prod, Measure.prod_prod]
  exact mul_le_mul' (Edge_circle_image_le hW) (Edge_circle_image_le hh)

/-- `n` rectangles of size `W × h`. -/
theorem Edge_bands_volume {x W y0 h d : ℝ} {n : ℕ} (hW : W ≤ 1) (hh : h ≤ 1) :
    volume (Edge_bands x W y0 h d n) ≤ n * (ENNReal.ofReal W * ENNReal.ofReal h) := by
  have e : Edge_bands x W y0 h d n = ⋃ r ∈ Finset.range n, rect x (y0 + r * d) W h := by
    ext z; simp [Edge_bands]
  rw [e]
  calc _ ≤ ∑ r ∈ Finset.range n, volume (rect x (y0 + r * d) W h) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _r ∈ Finset.range n, ENNReal.ofReal W * ENNReal.ofReal h :=
        Finset.sum_le_sum fun r _ => Edge_rect_volume hW hh
    _ = n * (ENNReal.ofReal W * ENNReal.ofReal h) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The rectangles of the halving `j`: `2 n₀ 2^j` rectangles of width `u/2^{j+1}` and height `h`,
two per period `d_j = M u/2^j`. With `h = p`, `n₀ = 1/D` and `d_0 = D`, their area is `p²/D` per
unit of height for each halving. -/
theorem Edge_errL_volume (a u h M : ℝ) (n0 j : ℕ) (hu : u / 2 ^ (j + 1) ≤ 1) (hh : h ≤ 1) :
    volume (Edge_errL a u h M n0 j) ≤
      2 * ((n0 * 2 ^ j : ℕ) * (ENNReal.ofReal (u / 2 ^ (j + 1)) * ENNReal.ofReal h)) := by
  unfold Edge_errL
  refine (measure_union_le _ _).trans ?_
  rw [two_mul]
  exact add_le_add (Edge_bands_volume hu hh) (Edge_bands_volume hu hh)

theorem Edge_errR_volume (b u h M : ℝ) (n0 j L : ℕ) (hu : u / 2 ^ (j + 1) ≤ 1) (hh : h ≤ 1) :
    volume (Edge_errR b u h M n0 j L) ≤
      2 * ((n0 * 2 ^ j : ℕ) * (ENNReal.ofReal (u / 2 ^ (j + 1)) * ENNReal.ofReal h)) := by
  unfold Edge_errR
  refine (measure_union_le _ _).trans ?_
  rw [two_mul]
  exact add_le_add (Edge_bands_volume hu hh) (Edge_bands_volume hu hh)

end TwoThirds
