import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import ClaudeBridge
import ClaudeReal22
import SeedGraph

/- Claude | S.A.I.L. Return 23 | One and four, Supplement 03, step 3.
   Finite real coordinates, the dependency subspace, its finrank 5, the column rank n+2m-5 of
   the incidence columns on K and on H, and the equality of their column spans.
   Lean 4.19.0, Mathlib v4.19.0 (c44e0c8). The supplied modules are imported unchanged.
   Coordinates: Fin n for the vertices (index v stands for vertex v+1) and Fin (2m) for the
   labels (index k stands for label SeedGraph.atIndex m a b k). No value outside these
   coordinates enters any finrank statement. No rank, positivity, Birkhoff decomposition or
   dimension formula is assumed. -/
namespace ClaudeRank23
open Corners ClaudeBridge Module Matrix

set_option autoImplicit false

noncomputable section
open Classical

variable {m a b : Nat}

/-- The ambient coordinates: n vertex coordinates and 2m label coordinates. -/
abbrev Coord (m a b : Nat) := Fin (4*m+a+b) ⊕ Fin (2*m)

/-- The cell with 1-based vertices of a pair of vertex indices. -/
def cellOf {n : Nat} (p : Fin n × Fin n) : Cell := (p.1.val+1, p.2.val+1)

/-- The column index set of S: its cells in the grid, as index pairs. A cell and its
    reverse are different indices; they give equal columns. -/
abbrev Edge (m a b : Nat) (S : Cell → Prop) :=
  {p : Fin (4*m+a+b) × Fin (4*m+a+b) // S (cellOf p)}

/-- The incidence column of a cell: 1 at each endpoint (2 at a loop) and -1 at its label. -/
def col (m a b : Nat) (e : Cell) : Coord m a b → ℝ
  | .inl v => (if v.val+1 = e.1 then 1 else 0) + (if v.val+1 = e.2 then 1 else 0)
  | .inr k => if SeedGraph.atIndex m a b k.val = label e then -1 else 0

/-- The incidence matrix of S: rows are the n+2m coordinates, one column per cell of S. -/
def inc (m a b : Nat) (S : Cell → Prop) : Matrix (Coord m a b) (Edge m a b S) ℝ :=
  Matrix.of fun c p => col m a b (cellOf p.1) c

/-- The span of the incidence columns of S. -/
def colSpan (m a b : Nat) (S : Cell → Prop) : Submodule ℝ (Coord m a b → ℝ) :=
  Submodule.span ℝ (Set.range fun p : Edge m a b S => col m a b (cellOf p.1))

/-- The dependencies on S: vertex values u = x ∘ inl and label values w = x ∘ inr with
    u(i) + u(j) = w(l) on every cell (i,j) of S of label l. -/
def deps (m a b : Nat) (S : Cell → Prop) : Submodule ℝ (Coord m a b → ℝ) where
  carrier := {x | ∀ p : Edge m a b S, ∀ k : Fin (2*m),
    SeedGraph.atIndex m a b k.val = label (cellOf p.1) →
      x (.inl p.1.1) + x (.inl p.1.2) = x (.inr k)}
  add_mem' := by
    intro x y hx hy p k hk
    have h1 := hx p k hk
    have h2 := hy p k hk
    simp only [Pi.add_apply]
    linarith
  zero_mem' := by
    intro p k _
    simp
  smul_mem' := by
    intro r x hx p k hk
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_add, hx p k hk]

theorem mem_deps {S : Cell → Prop} {x : Coord m a b → ℝ} :
    x ∈ deps m a b S ↔ ∀ p : Edge m a b S, ∀ k : Fin (2*m),
      SeedGraph.atIndex m a b k.val = label (cellOf p.1) →
        x (.inl p.1.1) + x (.inl p.1.2) = x (.inr k) := Iff.rfl

/-- The label of a cell of H is one of the 2m indexed labels. -/
theorem labelIndex (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) {e : Cell}
    (hg : Grid (4*m+a+b) e) (hH : Tight.InH m a b e) :
    ∃ k : Fin (2*m), SeedGraph.atIndex m a b k.val = label e :=
  (SeedGraph.labels m a b hm ha hb _).mp (hLabel hm ha hb e hg hH)

/-- Pairing a coordinate vector with an incidence column gives u(i) + u(j) - w(l). -/
theorem dot_col (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (x : Coord m a b → ℝ)
    (i j : Fin (4*m+a+b)) (k : Fin (2*m))
    (hk : SeedGraph.atIndex m a b k.val = label (i.val+1, j.val+1)) :
    ∑ c, col m a b (i.val+1, j.val+1) c * x c = x (.inl i) + x (.inl j) - x (.inr k) := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ v : Fin (4*m+a+b), col m a b (i.val+1, j.val+1) (.inl v) * x (.inl v) =
      x (.inl i) + x (.inl j) := by
    simp only [col, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      add_left_inj, Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h2 : ∑ k' : Fin (2*m), col m a b (i.val+1, j.val+1) (.inr k') * x (.inr k') =
      - x (.inr k) := by
    rw [Finset.sum_eq_single k]
    · simp [col, hk]
    · intro k' _ hne
      have hn : SeedGraph.atIndex m a b k'.val ≠ label (i.val+1, j.val+1) := fun h =>
        hne (SeedGraph.labelInj m a b hm ha hb k' k (h.trans hk.symm))
      simp [col, hn]
    · simp
  rw [h1, h2]
  ring

/-- The kernel of the transposed incidence matrix is the dependency subspace. -/
theorem ker_eq (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (S : Cell → Prop)
    (hi : ∀ e, S e → Grid (4*m+a+b) e ∧ Tight.InH m a b e) :
    LinearMap.ker (inc m a b S)ᵀ.mulVecLin = deps m a b S := by
  ext x
  rw [LinearMap.mem_ker, mem_deps, Matrix.mulVecLin_apply]
  constructor
  · intro h p k hk
    have e := congrFun h p
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, inc, Matrix.of_apply,
      Pi.zero_apply] at e
    rw [cellOf] at hk
    rw [cellOf, dot_col hm ha hb x p.1.1 p.1.2 k hk] at e
    linarith
  · intro h
    funext p
    obtain ⟨k, hk⟩ := labelIndex hm ha hb (hi _ p.2).1 (hi _ p.2).2
    have hp := h p k hk
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, inc, Matrix.of_apply,
      Pi.zero_apply]
    rw [cellOf] at hk ⊢
    rw [dot_col hm ha hb x p.1.1 p.1.2 k hk]
    linarith

/-! ## The five-parameter linear map -/

theorem gv_lin (β C Av : ℝ) (i : Nat) :
    gv m a β C Av i = β * gv m a 1 0 0 i + C * gv m a 0 1 0 i + Av * gv m a 0 0 1 i := by
  unfold gv
  split_ifs <;> ring

theorem hv_lin (β C Av : ℝ) (l : Nat) :
    hv m a b β C Av l = β * hv m a b 1 0 0 l + C * hv m a b 0 1 0 l + Av * hv m a b 0 0 1 l := by
  unfold hv
  split_ifs <;> ring

theorem paramU_eq (α d β C Av : ℝ) (i : Nat) :
    paramU m a α d β C Av i =
      α + (i : ℝ) * d + β * gv m a 1 0 0 i + C * gv m a 0 1 0 i + Av * gv m a 0 0 1 i := by
  unfold paramU
  rw [nsmul_eq_mul, gv_lin β C Av i]
  ring

theorem paramW_eq (α d β C Av : ℝ) (l : Nat) :
    paramW m a b α d β C Av l =
      α + α + ((l+1 : Nat) : ℝ) * d + β * hv m a b 1 0 0 l + C * hv m a b 0 1 0 l +
        Av * hv m a b 0 0 1 l := by
  unfold paramW
  rw [nsmul_eq_mul, hv_lin β C Av l]
  ring

/-- The coordinate vector of the five parameters (α, d, β, C, Av). -/
def paramVec (m a b : Nat) (t : Fin 5 → ℝ) : Coord m a b → ℝ
  | .inl v => paramU m a (t 0) (t 1) (t 2) (t 3) (t 4) (v.val+1)
  | .inr k => paramW m a b (t 0) (t 1) (t 2) (t 3) (t 4) (SeedGraph.atIndex m a b k.val)

/-- The parametrization is linear. -/
def param (m a b : Nat) : (Fin 5 → ℝ) →ₗ[ℝ] (Coord m a b → ℝ) where
  toFun := paramVec m a b
  map_add' := by
    intro s t
    funext c
    cases c with
    | inl v =>
      simp only [paramVec, Pi.add_apply, paramU_eq]
      ring
    | inr k =>
      simp only [paramVec, Pi.add_apply, paramW_eq]
      ring
  map_smul' := by
    intro r t
    funext c
    cases c with
    | inl v =>
      simp only [paramVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, paramU_eq]
      ring
    | inr k =>
      simp only [paramVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, paramW_eq]
      ring

theorem param_inl (t : Fin 5 → ℝ) (v : Fin (4*m+a+b)) :
    param m a b t (.inl v) = paramU m a (t 0) (t 1) (t 2) (t 3) (t 4) (v.val+1) := rfl

theorem param_inr (t : Fin 5 → ℝ) (k : Fin (2*m)) :
    param m a b t (.inr k) =
      paramW m a b (t 0) (t 1) (t 2) (t 3) (t 4) (SeedGraph.atIndex m a b k.val) := rfl

/-- Injectivity, from ClaudeBridge.paramInj (vertex coordinates suffice). -/
theorem param_injective (hm : 4 ≤ m) (ha : a ≤ 2) : Function.Injective (param m a b) := by
  intro s t h
  have hu : ∀ i, 1 ≤ i → i ≤ 4*m+a+b →
      paramU m a (s 0) (s 1) (s 2) (s 3) (s 4) i = paramU m a (t 0) (t 1) (t 2) (t 3) (t 4) i := by
    intro i h1 h2
    have e := congrFun h (.inl ⟨i-1, by omega⟩)
    rw [param_inl, param_inl] at e
    simp only [show i-1+1 = i by omega] at e
    exact e
  obtain ⟨h0, h1, h2, h3, h4⟩ := paramInj hm ha b hu
  funext q
  fin_cases q
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- The dependency subspace is the image of the five parameters, for every S between the
    sparse cells and H. -/
theorem deps_eq_range (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (S : Cell → Prop)
    (lo : ∀ e, Ksparse m a b e → S e)
    (hi : ∀ e, S e → Grid (4*m+a+b) e ∧ Tight.InH m a b e) :
    deps m a b S = LinearMap.range (param m a b) := by
  ext x
  rw [mem_deps, LinearMap.mem_range]
  constructor
  · intro hx
    -- extend x by zero to Nat-indexed vertex and label values
    let u : Nat → ℝ := fun i =>
      if h : 1 ≤ i ∧ i ≤ 4*m+a+b then x (.inl ⟨i-1, by omega⟩) else 0
    let w : Nat → ℝ := fun l =>
      if h : ∃ k : Fin (2*m), SeedGraph.atIndex m a b k.val = l then
        x (.inr (Classical.choose h)) else 0
    have uv : ∀ v : Fin (4*m+a+b), u (v.val+1) = x (.inl v) := by
      intro v
      have h : 1 ≤ v.val+1 ∧ v.val+1 ≤ 4*m+a+b := ⟨by omega, by omega⟩
      simp only [u, dif_pos h]
      congr 2
    have wk : ∀ k : Fin (2*m), w (SeedGraph.atIndex m a b k.val) = x (.inr k) := by
      intro k
      have hex : ∃ k' : Fin (2*m), SeedGraph.atIndex m a b k'.val = SeedGraph.atIndex m a b k.val :=
        ⟨k, rfl⟩
      simp only [w, dif_pos hex]
      congr 2
      exact SeedGraph.labelInj m a b hm ha hb _ _ (Classical.choose_spec hex)
    have hold : ∀ e, S e → Holds u w e := by
      intro e he
      obtain ⟨⟨g1, g2, g3, g4⟩, hH⟩ := hi e he
      obtain ⟨k, hk⟩ := labelIndex hm ha hb ⟨g1, g2, g3, g4⟩ hH
      let i : Fin (4*m+a+b) := ⟨e.1-1, by omega⟩
      let j : Fin (4*m+a+b) := ⟨e.2-1, by omega⟩
      have hc : cellOf (i, j) = e := by
        simp only [cellOf, i, j]
        ext <;> dsimp <;> omega
      have hp : S (cellOf (i, j)) := hc ▸ he
      have hx' := hx ⟨(i, j), hp⟩ k (by rw [hc]; exact hk)
      unfold Holds
      have e1 : u e.1 = x (.inl i) := by
        have := uv i; simp only [i, show e.1-1+1 = e.1 by omega] at this; exact this
      have e2 : u e.2 = x (.inl j) := by
        have := uv j; simp only [j, show e.2-1+1 = e.2 by omega] at this; exact this
      rw [e1, e2, ← hk, wk k]
      exact hx'
    obtain ⟨α, d, β, C, Av, hU, hW⟩ := (between hm ha hb S lo hi u w).mp hold
    refine ⟨![α, d, β, C, Av], ?_⟩
    funext c
    cases c with
    | inl v =>
      rw [param_inl, ← uv v, hU (v.val+1) (by omega) (by omega)]
      rfl
    | inr k =>
      have hl : HLabel m a b (SeedGraph.atIndex m a b k.val) :=
        (SeedGraph.labels m a b hm ha hb _).mpr ⟨k, rfl⟩
      rw [param_inr, ← wk k, hW _ hl]
      rfl
  · rintro ⟨t, rfl⟩ p k hk
    have hc := hConverse hm ha hb (t 0) (t 1) (t 2) (t 3) (t 4) (cellOf p.1) (hi _ p.2).1
      (hi _ p.2).2
    unfold Holds at hc
    rw [param_inl, param_inl, param_inr, hk]
    exact hc

/-- Main result 1: the dependency subspace has dimension five. -/
theorem finrank_deps (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (S : Cell → Prop)
    (lo : ∀ e, Ksparse m a b e → S e)
    (hi : ∀ e, S e → Grid (4*m+a+b) e ∧ Tight.InH m a b e) :
    finrank ℝ (deps m a b S) = 5 := by
  rw [deps_eq_range hm ha hb S lo hi, LinearMap.finrank_range_of_inj (param_injective hm ha),
    Module.finrank_fin_fun]

/-- The rank of a matrix is the finrank of the span of its columns (here: colSpan). -/
theorem rank_eq_colSpan (S : Cell → Prop) : (inc m a b S).rank = finrank ℝ (colSpan m a b S) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  rfl

/-- Main result 2: the incidence columns of S have rank n + 2m - 5. -/
theorem rank_inc (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (S : Cell → Prop)
    (lo : ∀ e, Ksparse m a b e → S e)
    (hi : ∀ e, S e → Grid (4*m+a+b) e ∧ Tight.InH m a b e) :
    (inc m a b S).rank + 5 = (4*m+a+b) + 2*m := by
  have rn := LinearMap.finrank_range_add_finrank_ker (inc m a b S)ᵀ.mulVecLin
  rw [ker_eq hm ha hb S hi, finrank_deps hm ha hb S lo hi, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at rn
  rw [← Matrix.rank_transpose]
  exact rn

/-- The incidence columns of the support K of the starting point. -/
theorem kLo (e : Cell) (h : Ksparse m a b e) : Kcell m a b e := by
  rcases h with h|h
  · exact Or.inl h
  · subst h; exact Or.inr (Or.inr q47)

/-- H as a cell predicate, with the grid condition. -/
def Hcell (m a b : Nat) (e : Cell) : Prop := Grid (4*m+a+b) e ∧ Tight.InH m a b e

theorem rank_K (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    (inc m a b (Kcell m a b)).rank = 4*m+a+b + 2*m - 5 := by
  have := rank_inc hm ha hb (Kcell m a b) kLo (kInH hm ha hb)
  omega

theorem rank_H (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    (inc m a b (Hcell m a b)).rank = 4*m+a+b + 2*m - 5 := by
  have := rank_inc hm ha hb (Hcell m a b) (sparseInH hm ha hb) (fun _ h => h)
  omega

theorem finrank_deps_K (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    finrank ℝ (deps m a b (Kcell m a b)) = 5 :=
  finrank_deps hm ha hb (Kcell m a b) kLo (kInH hm ha hb)

theorem finrank_deps_H (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    finrank ℝ (deps m a b (Hcell m a b)) = 5 :=
  finrank_deps hm ha hb (Hcell m a b) (sparseInH hm ha hb) (fun _ h => h)

theorem colSpan_mono {S T : Cell → Prop} (h : ∀ e, S e → T e) :
    colSpan m a b S ≤ colSpan m a b T := by
  apply Submodule.span_mono
  rintro _ ⟨p, rfl⟩
  exact ⟨⟨p.1, h _ p.2⟩, rfl⟩

/-- Main result 3: the columns on K and the columns on H span the same subspace. -/
theorem colSpan_K_eq_H (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    colSpan m a b (Kcell m a b) = colSpan m a b (Hcell m a b) := by
  apply Submodule.eq_of_le_of_finrank_eq (colSpan_mono (S := Kcell m a b) (T := Hcell m a b) (kInH hm ha hb))
  rw [← rank_eq_colSpan, ← rank_eq_colSpan, rank_K hm ha hb, rank_H hm ha hb]

/-- Every incidence column of a cell of H lies in the span of the columns on K. -/
theorem col_mem_K (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (p : Edge m a b (Hcell m a b)) :
    col m a b (cellOf p.1) ∈ colSpan m a b (Kcell m a b) := by
  rw [colSpan_K_eq_H hm ha hb]
  exact Submodule.subset_span ⟨p, rfl⟩

/-- The dependencies on K and on H coincide. -/
theorem deps_K_eq_H (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    deps m a b (Kcell m a b) = deps m a b (Hcell m a b) := by
  rw [deps_eq_range hm ha hb (Kcell m a b) kLo (kInH hm ha hb),
    deps_eq_range hm ha hb (Hcell m a b) (sparseInH hm ha hb) (fun _ h => h)]

/-- The order-19 case (m, a, b) = (4, 1, 2): 19 vertex and 8 label coordinates,
    nullity 5 and rank 22 on K and on H. -/
theorem order19 :
    Fintype.card (Coord 4 1 2) = 27 ∧
    finrank ℝ (deps 4 1 2 (Kcell 4 1 2)) = 5 ∧ (inc 4 1 2 (Kcell 4 1 2)).rank = 22 ∧
    finrank ℝ (deps 4 1 2 (Hcell 4 1 2)) = 5 ∧ (inc 4 1 2 (Hcell 4 1 2)).rank = 22 := by
  refine ⟨by simp, finrank_deps_K (by decide) (by decide) (by decide),
    rank_K (by decide) (by decide) (by decide), finrank_deps_H (by decide) (by decide) (by decide),
    rank_H (by decide) (by decide) (by decide)⟩

#print axioms ClaudeRank23.dot_col
#print axioms ClaudeRank23.ker_eq
#print axioms ClaudeRank23.param_injective
#print axioms ClaudeRank23.deps_eq_range
#print axioms ClaudeRank23.finrank_deps
#print axioms ClaudeRank23.rank_inc
#print axioms ClaudeRank23.rank_K
#print axioms ClaudeRank23.rank_H
#print axioms ClaudeRank23.colSpan_K_eq_H
#print axioms ClaudeRank23.col_mem_K
#print axioms ClaudeRank23.deps_K_eq_H
#print axioms ClaudeRank23.order19

end
end ClaudeRank23
