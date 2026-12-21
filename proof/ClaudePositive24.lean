import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import ClaudeDirected23
import AllCells

/- Claude | S.A.I.L. Return 24 | One and four, Supplement 04.
   Section 6.3 positivity in one step, over the reals, for every family member
   (4 ≤ m, a ≤ 2, b ≤ 2). Lean 4.19.0, Mathlib v4.19.0 (c44e0c8).
   Route: the directed span equality of Return 23 (dcolSpan_K_eq_H) gives a vector y,
   zero off K ∪ swap K, with the same directed incidence image as the all-ones vector on
   H ∪ swap H. Astra's AllCells.fromSeed (Rules over ℝ) then gives one t in (0,1) and a
   strictly positive w on H ∪ swap H with the same image as K16/16. Read back as a matrix:
   real row, column and label sums of Midpoint.Scaled (d = 1), positive exactly on H,
   and equal to t on the cells of H that K16 misses. No rank, dimension or positivity
   hypothesis beyond the family bounds. -/

set_option autoImplicit false

namespace ClaudePositive24
open Corners ClaudeBridge Module Matrix ClaudeRank23 ClaudeDirected23

noncomputable section
open Classical

variable {m a b : Nat}

/-! ## 1. The scalar rules over ℝ -/

theorem rulesReal : AllCells.Rules ℝ where
  one := one_pos
  irrefl := lt_irrefl 0
  trans := by intro x y z h1 h2; exact lt_trans h1 h2
  smaller := by
    intro x y hx hy
    have hm : 0 < min x y := lt_min hx hy
    refine ⟨min x y / 2, by linarith, ?_, ?_⟩
    · linarith [min_le_left x y]
    · linarith [min_le_right x y]
  split := fun c => lt_or_le 0 c
  quotient := by
    intro x c hx hc
    exact ⟨x / c, div_pos hx hc, div_mul_cancel₀ x (ne_of_gt hc)⟩
  mono := by intro t d c h hc; exact mul_lt_mul_of_pos_right h hc
  nonpos := by intro t c ht hc; nlinarith
  lt := by intro x u hx hu; linarith
  positive := by intro x y h; linarith
  newCell := by intro t; ring
  unchanged := by intro x t y; ring

/-! ## 2. The directed incidence map on H ∪ swap H -/

/-- The index set: ordered cells of H ∪ swap H. -/
abbrev I (m a b : Nat) := Edge m a b (Sym (Hcell m a b))

/-- The map v ↦ (directed incidence of H) v. -/
def A (m a b : Nat) (v : I m a b → ℝ) : DCoord m a b → ℝ :=
  (dinc m a b (Hcell m a b)).mulVec v

theorem A_apply (v : I m a b → ℝ) (c : DCoord m a b) :
    A m a b v c = ∑ q : I m a b, v q * dcol m a b (cellOf q.1) c := by
  simp only [A, Matrix.mulVec, dotProduct, dinc, Matrix.of_apply]
  exact Finset.sum_congr rfl (fun q _ => mul_comm _ _)

theorem linStep : AllCells.LinearStep (A m a b) := by
  intro x y u t j
  simp only [A_apply]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun q _ => by ring)

/-! ## 3. Sums over a subtype of index pairs -/

theorem sum_edge {n : Nat} (S : Cell → Prop) (f : Fin n × Fin n → ℝ) :
    ∑ p : {p : Fin n × Fin n // S (cellOf p)}, f p.1 =
      ∑ x : Fin n × Fin n, if S (cellOf x) then f x else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun x => by simp) f).symm

/-! ## 4. The aggregate vector y from the span equality -/

theorem ones_mem (m a b : Nat) :
    A m a b (fun _ => 1) ∈ dcolSpan m a b (Hcell m a b) := by
  unfold dcolSpan
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun _ => 1, ?_⟩
  funext c
  rw [A_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun q _ => by simp)

theorem agg (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    ∃ y : I m a b → ℝ, A m a b y = A m a b (fun _ => 1) ∧
      ∀ i : I m a b, ¬ (SeedMatrix.Kcell m a b (cellOf i.1) ∨
        SeedMatrix.Kcell m a b (cellOf i.1).swap) → y i = 0 := by
  have h1 := ones_mem m a b
  rw [← dcolSpan_K_eq_H hm ha hb] at h1
  unfold dcolSpan at h1
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h1
  let Y : Fin (4*m+a+b) × Fin (4*m+a+b) → ℝ := fun x =>
    if h : Sym (Kcell m a b) (cellOf x) then c ⟨x, h⟩ else 0
  have hY : ∀ x, ¬ Sym (Kcell m a b) (cellOf x) → Y x = 0 := by
    intro x hx; simp only [Y, dif_neg hx]
  refine ⟨fun q => Y q.1, ?_, fun q hq => hY q.1 hq⟩
  rw [← hc]
  funext j
  rw [A_apply, Finset.sum_apply]
  have lhs := sum_edge (Sym (Hcell m a b)) (fun x => Y x * dcol m a b (cellOf x) j)
  have rhs := sum_edge (Sym (Kcell m a b)) (fun x => Y x * dcol m a b (cellOf x) j)
  rw [lhs]
  have e2 : ∑ q : Edge m a b (Sym (Kcell m a b)), (c q • dcol m a b (cellOf q.1)) j =
      ∑ q : Edge m a b (Sym (Kcell m a b)), Y q.1 * dcol m a b (cellOf q.1) j := by
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, Y, dif_pos q.2]
  rw [e2, rhs]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hk : Sym (Kcell m a b) (cellOf x)
  · have hh : Sym (Hcell m a b) (cellOf x) := sym_mono (kInH hm ha hb) _ hk
    rw [if_pos hh, if_pos hk]
  · rw [hY x hk, if_neg hk]; simp

/-! ## 5. One common step (finite-vector form) -/

/-- The seed K16/16 as a vector on H ∪ swap H. -/
def xK (m a b : Nat) (q : I m a b) : ℝ :=
  (SeedMatrix.K16 m a b (cellOf q.1).1 (cellOf q.1).2 : ℝ) / 16

/-- One t in (0,1) and one strictly positive vector w on H ∪ swap H with the directed
    incidence image of K16/16, equal to t wherever K16 vanishes. -/
theorem oneStep (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ w : I m a b → ℝ,
      A m a b w = A m a b (xK m a b) ∧ (∀ q, 0 < w q) ∧
      (∀ q, SeedMatrix.K16 m a b (cellOf q.1).1 (cellOf q.1).2 = 0 → w q = t) := by
  obtain ⟨t, ht, ht1, w, hw, hpos, hnew⟩ := AllCells.fromSeed hm ha hb rulesReal
    (Finset.univ : Finset (I m a b)).toList (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))
    (A m a b) linStep (fun q => cellOf q.1) (fun r => (r : ℝ) / 16) (by simp)
    (fun k hk => div_pos (Nat.cast_pos.mpr hk) (by norm_num)) (agg hm ha hb)
  exact ⟨t, ht, ht1, w, hw, hpos, fun q hq => hnew q (by rw [hq]; simp)⟩

/-! ## 6. Real matrix sums in the form of Midpoint.Scaled -/

/-- Eighths.matSum with real entries and the same natural-number tests. -/
def rsum (vs : List Nat) (X : Nat → Nat → ℝ) (g : Cell → Nat) : ℝ :=
  (vs.map fun i => (vs.map fun j => X i j * (g (i,j) : ℝ)).sum).sum

/-- Midpoint.Scaled for a real matrix with d = 1: row and column sums count the vertex
    (1 on 1..n, 0 elsewhere) and every natural label sum is the count in xs. -/
def ScaledR (n : Nat) (xs : List Nat) (X : Nat → Nat → ℝ) : Prop :=
  (∀ i, rsum (List.range' 1 n) X (Eighths.hit i ∘ Prod.fst) = ((List.range' 1 n).count i : ℝ)) ∧
  (∀ j, rsum (List.range' 1 n) X (Eighths.hit j ∘ Prod.snd) = ((List.range' 1 n).count j : ℝ)) ∧
  (∀ l, rsum (List.range' 1 n) X (Eighths.hit l ∘ label) = (xs.count l : ℝ))

theorem list_sum_div {α : Type} (l : List α) (f : α → ℝ) (d : ℝ) :
    (l.map fun x => f x / d).sum = (l.map f).sum / d := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, add_div]

theorem matSum_cast (vs : List Nat) (K : Nat → Nat → Nat) (g : Cell → Nat) :
    ((Eighths.matSum vs K g : Nat) : ℝ) = rsum vs (fun i j => (K i j : ℝ)) g := by
  unfold rsum Eighths.matSum Eighths.linear
  simp [Nat.cast_list_sum, List.map_map, Function.comp_def]

theorem rsum_div (vs : List Nat) (X : Nat → Nat → ℝ) (g : Cell → Nat) (d : ℝ) :
    rsum vs (fun i j => X i j / d) g = rsum vs X g / d := by
  unfold rsum
  rw [← list_sum_div]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [← list_sum_div]
  congr 1
  apply List.map_congr_left
  intro j _
  ring

/-- The passage from numerators to real entries: Scaled n d xs K gives ScaledR for K/d. -/
theorem scaledR_of_scaled {n d : Nat} {xs : List Nat} {K : Nat → Nat → Nat} (hd : 0 < d)
    (h : Midpoint.Scaled n d xs K) : ScaledR n xs (fun i j => (K i j : ℝ) / d) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hd' : (d : ℝ) ≠ 0 := by positivity
  refine ⟨fun i => ?_, fun j => ?_, fun l => ?_⟩
  · rw [rsum_div, ← matSum_cast, h1 i]; push_cast; field_simp
  · rw [rsum_div, ← matSum_cast, h2 j]; push_cast; field_simp
  · rw [rsum_div, ← matSum_cast, h3 l]; push_cast; field_simp

theorem list_range_sum (n : Nat) (f : Nat → ℝ) :
    ((List.range' 1 n).map f).sum = ∑ v : Fin n, f (v.val + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp [Nat.add_comm]

theorem rsum_fin (n : Nat) (X : Nat → Nat → ℝ) (g : Cell → Nat) :
    rsum (List.range' 1 n) X g =
      ∑ p : Fin n × Fin n, X (cellOf p).1 (cellOf p).2 * (g (cellOf p) : ℝ) := by
  unfold rsum
  rw [list_range_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [list_range_sum]
  rfl

/-! ## 7. Each row, column and label test is a signed directed coordinate on H ∪ swap H -/

theorem hcell_swap (e : Cell) : Hcell m a b e.swap ↔ Hcell m a b e := by
  unfold Hcell Grid
  rw [AllCells.flip]
  simp only [Prod.fst_swap, Prod.snd_swap]
  tauto

theorem sym_hcell (e : Cell) : ClaudeDirected23.Sym (Hcell m a b) e ↔ Hcell m a b e := by
  unfold ClaudeDirected23.Sym
  rw [hcell_swap]
  tauto

theorem test_row (hm : 4 ≤ m) (i : Nat) : ∃ (s : ℝ) (c : DCoord m a b), ∀ q : I m a b,
    ((Eighths.hit i ∘ Prod.fst) (cellOf q.1) : ℝ) = s * dcol m a b (cellOf q.1) c := by
  by_cases h : 1 ≤ i ∧ i ≤ 4*m+a+b
  · refine ⟨1, .inl ⟨i-1, by omega⟩, fun q => ?_⟩
    simp only [Function.comp, dcol, cellOf, Eighths.hit]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · refine ⟨0, .inl ⟨0, by omega⟩, fun q => ?_⟩
    have := q.1.1.isLt
    simp only [Function.comp, cellOf, Eighths.hit]
    split_ifs <;> first | (exfalso; omega) | norm_num

theorem test_col (hm : 4 ≤ m) (j : Nat) : ∃ (s : ℝ) (c : DCoord m a b), ∀ q : I m a b,
    ((Eighths.hit j ∘ Prod.snd) (cellOf q.1) : ℝ) = s * dcol m a b (cellOf q.1) c := by
  by_cases h : 1 ≤ j ∧ j ≤ 4*m+a+b
  · refine ⟨1, .inr (.inl ⟨j-1, by omega⟩), fun q => ?_⟩
    simp only [Function.comp, dcol, cellOf, Eighths.hit]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · refine ⟨0, .inl ⟨0, by omega⟩, fun q => ?_⟩
    have := q.1.2.isLt
    simp only [Function.comp, cellOf, Eighths.hit]
    split_ifs <;> first | (exfalso; omega) | norm_num

theorem test_label (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (l : Nat) :
    ∃ (s : ℝ) (c : DCoord m a b), ∀ q : I m a b,
      ((Eighths.hit l ∘ label) (cellOf q.1) : ℝ) = s * dcol m a b (cellOf q.1) c := by
  by_cases hl : ∃ k : Fin (2*m), SeedGraph.atIndex m a b k.val = l
  · obtain ⟨k, hk⟩ := hl
    refine ⟨-1, .inr (.inr k), fun q => ?_⟩
    simp only [Function.comp, dcol, Eighths.hit, hk]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · refine ⟨0, .inl ⟨0, by omega⟩, fun q => ?_⟩
    have hq : Hcell m a b (cellOf q.1) := (sym_hcell _).mp q.2
    obtain ⟨k, hk⟩ := labelIndex hm ha hb hq.1 hq.2
    have hne : label (cellOf q.1) ≠ l := fun e => hl ⟨k, hk.trans e⟩
    simp only [Function.comp, Eighths.hit, if_neg hne]
    norm_num

/-- A sum over H ∪ swap H against a signed coordinate is that coordinate of the image. -/
theorem sum_test (v : I m a b → ℝ) (g : Cell → Nat) (s : ℝ) (c : DCoord m a b)
    (hg : ∀ q : I m a b, (g (cellOf q.1) : ℝ) = s * dcol m a b (cellOf q.1) c) :
    ∑ q : I m a b, v q * (g (cellOf q.1) : ℝ) = s * A m a b v c := by
  rw [A_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun q _ => by rw [hg q]; ring)

/-! ## 8. Extension by zero to all natural index pairs -/

/-- A vector on H ∪ swap H extended by zero to all index pairs. -/
def Wv (v : I m a b → ℝ) (p : Fin (4*m+a+b) × Fin (4*m+a+b)) : ℝ :=
  if h : ClaudeDirected23.Sym (Hcell m a b) (cellOf p) then v ⟨p, h⟩ else 0

/-- Index pairs to natural cells, zero outside 1..n. -/
def ext2 {n : Nat} (F : Fin n × Fin n → ℝ) (i j : Nat) : ℝ :=
  if h : (1 ≤ i ∧ i ≤ n) ∧ (1 ≤ j ∧ j ≤ n) then F (⟨i-1, by omega⟩, ⟨j-1, by omega⟩) else 0

theorem ext2_cell {n : Nat} (F : Fin n × Fin n → ℝ) (p : Fin n × Fin n) :
    ext2 F (cellOf p).1 (cellOf p).2 = F p := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  have h : (1 ≤ (cellOf p).1 ∧ (cellOf p).1 ≤ n) ∧ (1 ≤ (cellOf p).2 ∧ (cellOf p).2 ≤ n) := by
    simp only [cellOf]; omega
  rw [ext2, dif_pos h]
  congr 1

theorem ext2_out {n : Nat} (F : Fin n × Fin n → ℝ) (i j : Nat) (h : ¬ Grid n (i,j)) :
    ext2 F i j = 0 := by
  unfold Grid at h
  rw [ext2, dif_neg (by simp only at h; omega)]

theorem sum_Wv (v : I m a b → ℝ) (g : Cell → Nat) :
    ∑ p, Wv v p * (g (cellOf p) : ℝ) = ∑ q : I m a b, v q * (g (cellOf q.1) : ℝ) := by
  have e1 : ∑ q : I m a b, v q * (g (cellOf q.1) : ℝ) =
      ∑ q : I m a b, (fun p => Wv v p * (g (cellOf p) : ℝ)) q.1 := by
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp only [Wv, dif_pos q.2]
  rw [e1, sum_edge (ClaudeDirected23.Sym (Hcell m a b)) (fun p => Wv v p * (g (cellOf p) : ℝ))]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases hs : ClaudeDirected23.Sym (Hcell m a b) (cellOf p)
  · rw [if_pos hs]
  · rw [if_neg hs]; simp [Wv, dif_neg hs]

/-- The seed, extended by zero from H ∪ swap H, is K16/16 at every index pair. -/
theorem Wv_xK (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (p : Fin (4*m+a+b) × Fin (4*m+a+b)) :
    Wv (xK m a b) p = (SeedMatrix.K16 m a b (cellOf p).1 (cellOf p).2 : ℝ) / 16 := by
  unfold Wv
  split_ifs with hs
  · rfl
  · have hz : SeedMatrix.K16 m a b (cellOf p).1 (cellOf p).2 = 0 := by
      by_contra hne
      have hk := (SeedMatrix.kSupport hm ha hb (cellOf p)).mp (Nat.pos_of_ne_zero hne)
      exact hs (sym_mono (kInH hm ha hb) _ hk)
    rw [hz]; simp

/-! ## 9. Section 6.3 in one step -/

/-- **One-step positivity on H.** For every family member there are t in (0,1) and a real
    matrix X with the row, column and label sums of the target (Midpoint.Scaled with d = 1,
    every natural label included), X ≥ 0 everywhere, X > 0 exactly on the cells of H
    (grid and Tight.InH), and X = t on every cell of H where K16 vanishes. -/
theorem positive (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ X : Nat → Nat → ℝ,
      ScaledR (4*m+a+b) (Primitive.sorted m a b) X ∧
      (∀ i j, 0 ≤ X i j) ∧
      (∀ i j, 0 < X i j ↔ Grid (4*m+a+b) (i,j) ∧ Tight.InH m a b (i,j)) ∧
      (∀ i j, Grid (4*m+a+b) (i,j) ∧ Tight.InH m a b (i,j) →
        SeedMatrix.K16 m a b i j = 0 → X i j = t) := by
  obtain ⟨t, ht, ht1, w, hw, hpos, hnew⟩ := oneStep hm ha hb
  let X : Nat → Nat → ℝ := ext2 (Wv w)
  have hX : ∀ p, X (cellOf p).1 (cellOf p).2 = Wv w p := fun p => ext2_cell _ p
  have hX' : ∀ i j p, cellOf p = (i,j) → X i j = Wv w p := by
    intro i j p hp; have := hX p; rw [hp] at this; exact this
  -- the sums: X and K16/16 agree on every test
  have h0 := scaledR_of_scaled (by norm_num) (SeedMatrix.kScaled hm ha hb)
  have same : ∀ (g : Cell → Nat), (∃ (s : ℝ) (c : DCoord m a b), ∀ q : I m a b,
      (g (cellOf q.1) : ℝ) = s * dcol m a b (cellOf q.1) c) →
      rsum (List.range' 1 (4*m+a+b)) X g =
        rsum (List.range' 1 (4*m+a+b)) (fun i j => (SeedMatrix.K16 m a b i j : ℝ) / ((16:ℕ):ℝ)) g := by
    rintro g ⟨s, c, hg⟩
    rw [rsum_fin, rsum_fin]
    have l1 : ∑ p, X (cellOf p).1 (cellOf p).2 * (g (cellOf p) : ℝ) =
        ∑ p, Wv w p * (g (cellOf p) : ℝ) :=
      Finset.sum_congr rfl (fun p _ => by rw [hX p])
    have l2 : ∑ p, (SeedMatrix.K16 m a b (cellOf p).1 (cellOf p).2 : ℝ) / ((16:ℕ):ℝ) *
        (g (cellOf p) : ℝ) = ∑ p, Wv (xK m a b) p * (g (cellOf p) : ℝ) :=
      Finset.sum_congr rfl (fun p _ => by rw [Wv_xK hm ha hb p]; norm_num)
    rw [l1, l2, sum_Wv, sum_Wv, sum_test w g s c hg, sum_test (xK m a b) g s c hg, hw]
  refine ⟨t, ht, ht1, X, ⟨fun i => ?_, fun j => ?_, fun l => ?_⟩, ?_, ?_, ?_⟩
  · rw [same _ (test_row hm i)]; exact h0.1 i
  · rw [same _ (test_col hm j)]; exact h0.2.1 j
  · rw [same _ (test_label hm ha hb l)]; exact h0.2.2 l
  · intro i j
    by_cases hg : Grid (4*m+a+b) (i,j)
    · obtain ⟨p, hp⟩ := cellOf_surj hg
      rw [hX' i j p hp]
      unfold Wv
      split_ifs
      · exact le_of_lt (hpos _)
      · exact le_refl 0
    · rw [show X i j = 0 from ext2_out _ i j hg]
  · intro i j
    constructor
    · intro hx
      by_cases hg : Grid (4*m+a+b) (i,j)
      · obtain ⟨p, hp⟩ := cellOf_surj hg
        rw [hX' i j p hp] at hx
        unfold Wv at hx
        split_ifs at hx with hs
        · rw [hp] at hs
          exact (sym_hcell _).mp hs
        · exact absurd hx (lt_irrefl 0)
      · rw [show X i j = 0 from ext2_out _ i j hg] at hx
        exact absurd hx (lt_irrefl 0)
    · intro hH
      obtain ⟨p, hp⟩ := cellOf_surj hH.1
      have hs : ClaudeDirected23.Sym (Hcell m a b) (cellOf p) := by rw [hp]; exact Or.inl hH
      rw [hX' i j p hp]
      simp only [Wv, dif_pos hs]
      exact hpos _
  · intro i j hH hz
    obtain ⟨p, hp⟩ := cellOf_surj hH.1
    have hs : ClaudeDirected23.Sym (Hcell m a b) (cellOf p) := by rw [hp]; exact Or.inl hH
    rw [hX' i j p hp]
    simp only [Wv, dif_pos hs]
    apply hnew
    show SeedMatrix.K16 m a b (cellOf p).1 (cellOf p).2 = 0
    rw [hp]; exact hz

#print axioms ClaudePositive24.rulesReal
#print axioms ClaudePositive24.linStep
#print axioms ClaudePositive24.agg
#print axioms ClaudePositive24.oneStep
#print axioms ClaudePositive24.scaledR_of_scaled
#print axioms ClaudePositive24.positive

end
end ClaudePositive24
