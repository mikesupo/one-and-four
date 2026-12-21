import ClaudeRank23

/- Claude | S.A.I.L. Return 23 | One and four, Supplement 03, optional step.
   The directed rank 2n+2m-6 and the marginal rank 2n-1 on the directed support
   S ∪ swap S, for every S between the sparse cells and H (so for K and for H), from
   SeedGraph.skew and SeedGraph.marginalConnected as supplied.
   Lean 4.19.0, Mathlib v4.19.0 (c44e0c8). No rank, positivity, Birkhoff decomposition or
   dimension formula is assumed. -/
namespace ClaudeDirected23
open Corners ClaudeBridge Module Matrix ClaudeRank23

set_option autoImplicit false

noncomputable section
open Classical

variable {m a b : Nat}

/-! ## Helpers -/

/-- Extension by zero from Fin n to Nat (index v stands for vertex v+1). -/
def ext0 {n : Nat} (f : Fin n → ℝ) (i : Nat) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ n then f ⟨i-1, by omega⟩ else 0

theorem ext0_val {n : Nat} (f : Fin n → ℝ) (v : Fin n) : ext0 f (v.val+1) = f v := by
  have h : 1 ≤ v.val+1 ∧ v.val+1 ≤ n := ⟨by omega, by omega⟩
  rw [ext0, dif_pos h]
  rfl

/-- A cell of the grid is the cell of a pair of indices. -/
theorem cellOf_surj {n : Nat} {e : Cell} (hg : Grid n e) : ∃ p : Fin n × Fin n, cellOf p = e := by
  obtain ⟨g1, g2, g3, g4⟩ := hg
  refine ⟨(⟨e.1-1, by omega⟩, ⟨e.2-1, by omega⟩), ?_⟩
  simp only [cellOf]
  ext <;> dsimp <;> omega

theorem cellOf_swap {n : Nat} (p : Fin n × Fin n) : cellOf p.swap = (cellOf p).swap := rfl

theorem label_swap (e : Cell) : label e.swap = label e := by
  unfold label
  simp only [Prod.fst_swap, Prod.snd_swap]
  omega

/-- The cells of S in either orientation. -/
def Sym (S : Cell → Prop) (e : Cell) : Prop := S e ∨ S e.swap

theorem sym_mono {S T : Cell → Prop} (h : ∀ e, S e → T e) (e : Cell) (hs : Sym S e) : Sym T e :=
  hs.imp (h _) (h _)

/-! ## Directed coordinates: n row values, n column values, 2m label values -/

abbrev DCoord (m a b : Nat) := Fin (4*m+a+b) ⊕ (Fin (4*m+a+b) ⊕ Fin (2*m))

/-- The directed column of an ordered cell (i,j): 1 at row i, 1 at column j, -1 at its label. -/
def dcol (m a b : Nat) (e : Cell) : DCoord m a b → ℝ
  | .inl v => if v.val+1 = e.1 then 1 else 0
  | .inr (.inl v) => if v.val+1 = e.2 then 1 else 0
  | .inr (.inr k) => if SeedGraph.atIndex m a b k.val = label e then -1 else 0

/-- The directed incidence matrix: one column per ordered cell of S ∪ swap S. -/
def dinc (m a b : Nat) (S : Cell → Prop) : Matrix (DCoord m a b) (Edge m a b (Sym S)) ℝ :=
  Matrix.of fun c p => dcol m a b (cellOf p.1) c

def dcolSpan (m a b : Nat) (S : Cell → Prop) : Submodule ℝ (DCoord m a b → ℝ) :=
  Submodule.span ℝ (Set.range fun p : Edge m a b (Sym S) => dcol m a b (cellOf p.1))

/-- Directed dependencies: r(i) + c(j) = w(l) on every ordered cell (i,j) of S ∪ swap S. -/
def ddeps (m a b : Nat) (S : Cell → Prop) : Submodule ℝ (DCoord m a b → ℝ) where
  carrier := {x | ∀ p : Edge m a b (Sym S), ∀ k : Fin (2*m),
    SeedGraph.atIndex m a b k.val = label (cellOf p.1) →
      x (.inl p.1.1) + x (.inr (.inl p.1.2)) = x (.inr (.inr k))}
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

theorem mem_ddeps {S : Cell → Prop} {x : DCoord m a b → ℝ} :
    x ∈ ddeps m a b S ↔ ∀ p : Edge m a b (Sym S), ∀ k : Fin (2*m),
      SeedGraph.atIndex m a b k.val = label (cellOf p.1) →
        x (.inl p.1.1) + x (.inr (.inl p.1.2)) = x (.inr (.inr k)) := Iff.rfl

theorem dot_dcol (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (x : DCoord m a b → ℝ)
    (i j : Fin (4*m+a+b)) (k : Fin (2*m))
    (hk : SeedGraph.atIndex m a b k.val = label (i.val+1, j.val+1)) :
    ∑ c, dcol m a b (i.val+1, j.val+1) c * x c =
      x (.inl i) + x (.inr (.inl j)) - x (.inr (.inr k)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ v : Fin (4*m+a+b), dcol m a b (i.val+1, j.val+1) (.inl v) * x (.inl v) =
      x (.inl i) := by
    simp only [dcol, ite_mul, one_mul, zero_mul, add_left_inj, Fin.val_inj,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h2 : ∑ v : Fin (4*m+a+b), dcol m a b (i.val+1, j.val+1) (.inr (.inl v)) *
      x (.inr (.inl v)) = x (.inr (.inl j)) := by
    simp only [dcol, ite_mul, one_mul, zero_mul, add_left_inj, Fin.val_inj,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h3 : ∑ k' : Fin (2*m), dcol m a b (i.val+1, j.val+1) (.inr (.inr k')) *
      x (.inr (.inr k')) = - x (.inr (.inr k)) := by
    rw [Finset.sum_eq_single k]
    · simp [dcol, hk]
    · intro k' _ hne
      have hn : SeedGraph.atIndex m a b k'.val ≠ label (i.val+1, j.val+1) := fun h =>
        hne (SeedGraph.labelInj m a b hm ha hb k' k (h.trans hk.symm))
      simp [dcol, hn]
    · simp
  rw [h1, h2, h3]
  ring

theorem dker_eq (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (S : Cell → Prop)
    (hi : ∀ e, S e → Grid (4*m+a+b) e ∧ Tight.InH m a b e) :
    LinearMap.ker (dinc m a b S)ᵀ.mulVecLin = ddeps m a b S := by
  ext x
  rw [LinearMap.mem_ker, mem_ddeps, Matrix.mulVecLin_apply]
  constructor
  · intro h p k hk
    have e := congrFun h p
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, dinc, Matrix.of_apply,
      Pi.zero_apply] at e
    rw [cellOf] at hk
    rw [cellOf, dot_dcol hm ha hb x p.1.1 p.1.2 k hk] at e
    linarith
  · intro h
    funext p
    obtain ⟨k, hk⟩ : ∃ k : Fin (2*m), SeedGraph.atIndex m a b k.val = label (cellOf p.1) := by
      rcases p.2 with hp | hp
      · exact labelIndex hm ha hb (hi _ hp).1 (hi _ hp).2
      · obtain ⟨k, hk⟩ := labelIndex hm ha hb (hi _ hp).1 (hi _ hp).2
        exact ⟨k, hk.trans (label_swap _)⟩
    have hp := h p k hk
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, dinc, Matrix.of_apply,
      Pi.zero_apply]
    rw [cellOf] at hk ⊢
    rw [dot_dcol hm ha hb x p.1.1 p.1.2 k hk]
    linarith

/-- The six-parameter map: the five undirected parameters and the skew constant δ,
    giving rows u + δ, columns u - δ and labels w. -/
def dparamVec (m a b : Nat) (t : (Fin 5 → ℝ) × ℝ) : DCoord m a b → ℝ
  | .inl v => param m a b t.1 (.inl v) + t.2
  | .inr (.inl v) => param m a b t.1 (.inl v) - t.2
  | .inr (.inr k) => param m a b t.1 (.inr k)

def dparam (m a b : Nat) : ((Fin 5 → ℝ) × ℝ) →ₗ[ℝ] (DCoord m a b → ℝ) where
  toFun := dparamVec m a b
  map_add' := by
    intro s t
    funext c
    rcases c with v | v | k <;>
      simp only [dparamVec, Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add] <;> ring
  map_smul' := by
    intro r t
    funext c
    rcases c with v | v | k <;>
      simp only [dparamVec, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul,
        RingHom.id_apply] <;> ring

theorem dparam_row (t : (Fin 5 → ℝ) × ℝ) (v : Fin (4*m+a+b)) :
    dparam m a b t (.inl v) = param m a b t.1 (.inl v) + t.2 := rfl
theorem dparam_col (t : (Fin 5 → ℝ) × ℝ) (v : Fin (4*m+a+b)) :
    dparam m a b t (.inr (.inl v)) = param m a b t.1 (.inl v) - t.2 := rfl
theorem dparam_lab (t : (Fin 5 → ℝ) × ℝ) (k : Fin (2*m)) :
    dparam m a b t (.inr (.inr k)) = param m a b t.1 (.inr k) := rfl

theorem dparam_injective (hm : 4 ≤ m) (ha : a ≤ 2) : Function.Injective (dparam m a b) := by
  intro s t h
  have hv : ∀ v : Fin (4*m+a+b),
      param m a b s.1 (.inl v) = param m a b t.1 (.inl v) ∧ s.2 = t.2 := by
    intro v
    have e1 := congrFun h (.inl v)
    have e2 := congrFun h (.inr (.inl v))
    rw [dparam_row, dparam_row] at e1
    rw [dparam_col, dparam_col] at e2
    constructor <;> linarith
  have h2 : s.2 = t.2 := (hv ⟨0, by omega⟩).2
  have h1 : param m a b s.1 = param m a b t.1 := by
    funext c
    rcases c with v | k
    · exact (hv v).1
    · have e := congrFun h (.inr (.inr k))
      rw [dparam_lab, dparam_lab] at e
      exact e
  exact Prod.ext (param_injective hm ha h1) h2

/-- The vertex-average of a directed vector, as an undirected coordinate vector. -/
def avg (m a b : Nat) (x : DCoord m a b → ℝ) : Coord m a b → ℝ
  | .inl v => (x (.inl v) + x (.inr (.inl v))) / 2
  | .inr k => x (.inr (.inr k))

/-- The directed dependencies are exactly the image of the six parameters. -/
theorem ddeps_eq_range (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (S : Cell → Prop)
    (lo : ∀ e, Ksparse m a b e → S e)
    (hi : ∀ e, S e → Grid (4*m+a+b) e ∧ Tight.InH m a b e) :
    ddeps m a b S = LinearMap.range (dparam m a b) := by
  ext x
  rw [mem_ddeps, LinearMap.mem_range]
  constructor
  · intro hx
    -- both orientations of each cell of S
    have both : ∀ p : Fin (4*m+a+b) × Fin (4*m+a+b), S (cellOf p) → ∀ k : Fin (2*m),
        SeedGraph.atIndex m a b k.val = label (cellOf p) →
        x (.inl p.1) + x (.inr (.inl p.2)) = x (.inr (.inr k)) ∧
        x (.inl p.2) + x (.inr (.inl p.1)) = x (.inr (.inr k)) := by
      intro p hp k hk
      refine ⟨hx ⟨p, Or.inl hp⟩ k hk, ?_⟩
      have hs : Sym S (cellOf p.swap) := Or.inr (by rw [cellOf_swap, Prod.swap_swap]; exact hp)
      have e := hx ⟨p.swap, hs⟩ k (by rw [cellOf_swap, label_swap]; exact hk)
      exact e
    -- the average is an undirected dependency on S
    have hy : avg m a b x ∈ deps m a b S := by
      intro p k hk
      obtain ⟨e1, e2⟩ := both p.1 p.2 k hk
      show (x (.inl p.1.1) + x (.inr (.inl p.1.1))) / 2 +
        (x (.inl p.1.2) + x (.inr (.inl p.1.2))) / 2 = x (.inr (.inr k))
      linarith
    rw [deps_eq_range hm ha hb S lo hi] at hy
    obtain ⟨t, ht⟩ := hy
    -- the skew part r - c is constant (SeedGraph.skew)
    have sk := SeedGraph.skew hm ha hb (ext0 fun v => x (.inl v)) (ext0 fun v => x (.inr (.inl v)))
      (fun l => if h : ∃ k : Fin (2*m), SeedGraph.atIndex m a b k.val = l then
        x (.inr (.inr (Classical.choose h))) else 0)
      (fun x y => x - y) (by intros; dsimp only; linarith) (by
        intro e he
        obtain ⟨p, rfl⟩ := cellOf_surj (hi e (lo e he)).1
        have hS : S (cellOf p) := lo _ he
        obtain ⟨k, hk⟩ := labelIndex hm ha hb (hi _ hS).1 (hi _ hS).2
        have hex : ∃ k' : Fin (2*m), SeedGraph.atIndex m a b k'.val = label (cellOf p) := ⟨k, hk⟩
        have hw : (if h : ∃ k : Fin (2*m), SeedGraph.atIndex m a b k.val = label (cellOf p) then
            x (.inr (.inr (Classical.choose h))) else 0) = x (.inr (.inr k)) := by
          rw [dif_pos hex]
          congr 3
          exact SeedGraph.labelInj m a b hm ha hb _ _ ((Classical.choose_spec hex).trans hk.symm)
        obtain ⟨e1, e2⟩ := both p hS k hk
        simp only [cellOf, ext0_val] at hw ⊢
        rw [hw]
        exact ⟨e1, e2⟩)
    let v0 : Fin (4*m+a+b) := ⟨0, by omega⟩
    refine ⟨(t, (x (.inl v0) - x (.inr (.inl v0))) / 2), ?_⟩
    have hav : ∀ c, param m a b t c = avg m a b x c := fun c => congrFun ht c
    have skv : ∀ v : Fin (4*m+a+b), x (.inl v) - x (.inr (.inl v)) =
        x (.inl v0) - x (.inr (.inl v0)) := by
      intro v
      have h := sk (v.val+1) (by omega) (by omega)
      have h0 : ext0 (fun v => x (.inl v)) 1 - ext0 (fun v => x (.inr (.inl v))) 1 =
          x (.inl v0) - x (.inr (.inl v0)) := by
        rw [show (1:Nat) = v0.val + 1 from rfl, ext0_val, ext0_val]
      simp only [ext0_val] at h
      rw [h, h0]
    funext c
    rcases c with v | v | k
    · rw [dparam_row, hav]
      have := skv v
      simp only [avg]
      linarith
    · rw [dparam_col, hav]
      have := skv v
      simp only [avg]
      linarith
    · rw [dparam_lab, hav]
      rfl
  · rintro ⟨t, rfl⟩ p k hk
    rw [dparam_row, dparam_col, dparam_lab]
    have hy : param m a b t.1 ∈ deps m a b S := by
      rw [deps_eq_range hm ha hb S lo hi]
      exact ⟨t.1, rfl⟩
    rcases p with ⟨q, hq⟩
    rcases hq with hq | hq
    · have := hy ⟨q, hq⟩ k hk
      dsimp only at this ⊢
      linarith
    · have := hy ⟨q.swap, by rw [cellOf_swap]; exact hq⟩ k
        (by rw [cellOf_swap, label_swap]; exact hk)
      dsimp only [Prod.fst_swap, Prod.snd_swap] at this ⊢
      linarith

theorem finrank_ddeps (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (S : Cell → Prop)
    (lo : ∀ e, Ksparse m a b e → S e)
    (hi : ∀ e, S e → Grid (4*m+a+b) e ∧ Tight.InH m a b e) :
    finrank ℝ (ddeps m a b S) = 6 := by
  rw [ddeps_eq_range hm ha hb S lo hi, LinearMap.finrank_range_of_inj (dparam_injective hm ha),
    Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]

/-- Directed rank: rank + 6 = 2n + 2m on S ∪ swap S. -/
theorem drank (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (S : Cell → Prop)
    (lo : ∀ e, Ksparse m a b e → S e)
    (hi : ∀ e, S e → Grid (4*m+a+b) e ∧ Tight.InH m a b e) :
    (dinc m a b S).rank + 6 = 2*(4*m+a+b) + 2*m := by
  have rn := LinearMap.finrank_range_add_finrank_ker (dinc m a b S)ᵀ.mulVecLin
  rw [dker_eq hm ha hb S hi, finrank_ddeps hm ha hb S lo hi, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at rn
  rw [← Matrix.rank_transpose]
  change Module.finrank ℝ (LinearMap.range (dinc m a b S)ᵀ.mulVecLin) + 6 = _
  omega

/-! ## Marginal coordinates: n row values and n column values -/

abbrev MCoord (m a b : Nat) := Fin (4*m+a+b) ⊕ Fin (4*m+a+b)

def mcol (m a b : Nat) (e : Cell) : MCoord m a b → ℝ
  | .inl v => if v.val+1 = e.1 then 1 else 0
  | .inr v => if v.val+1 = e.2 then 1 else 0

/-- The marginal matrix: rows and columns only, one column per ordered cell of S ∪ swap S. -/
def minc (m a b : Nat) (S : Cell → Prop) : Matrix (MCoord m a b) (Edge m a b (Sym S)) ℝ :=
  Matrix.of fun c p => mcol m a b (cellOf p.1) c

def mdeps (m a b : Nat) (S : Cell → Prop) : Submodule ℝ (MCoord m a b → ℝ) where
  carrier := {x | ∀ p : Edge m a b (Sym S), x (.inl p.1.1) + x (.inr p.1.2) = 0}
  add_mem' := by
    intro x y hx hy p
    have h1 := hx p
    have h2 := hy p
    simp only [Pi.add_apply]
    linarith
  zero_mem' := by
    intro p
    simp
  smul_mem' := by
    intro r x hx p
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_add, hx p, mul_zero]

theorem mem_mdeps {S : Cell → Prop} {x : MCoord m a b → ℝ} :
    x ∈ mdeps m a b S ↔ ∀ p : Edge m a b (Sym S), x (.inl p.1.1) + x (.inr p.1.2) = 0 := Iff.rfl

theorem dot_mcol (x : MCoord m a b → ℝ) (i j : Fin (4*m+a+b)) :
    ∑ c, mcol m a b (i.val+1, j.val+1) c * x c = x (.inl i) + x (.inr j) := by
  rw [Fintype.sum_sum_type]
  simp only [mcol, ite_mul, one_mul, zero_mul, add_left_inj, Fin.val_inj,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem mker_eq (S : Cell → Prop) :
    LinearMap.ker (minc m a b S)ᵀ.mulVecLin = mdeps m a b S := by
  ext x
  rw [LinearMap.mem_ker, mem_mdeps, Matrix.mulVecLin_apply]
  constructor
  · intro h p
    have e := congrFun h p
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, minc, Matrix.of_apply,
      Pi.zero_apply] at e
    rw [cellOf, dot_mcol] at e
    exact e
  · intro h
    funext p
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, minc, Matrix.of_apply,
      Pi.zero_apply]
    rw [cellOf, dot_mcol]
    exact h p

def mvec (m a b : Nat) (t : ℝ) : MCoord m a b → ℝ
  | .inl _ => t
  | .inr _ => -t

def mparam (m a b : Nat) : ℝ →ₗ[ℝ] (MCoord m a b → ℝ) where
  toFun := mvec m a b
  map_add' := by
    intro s t
    funext c
    rcases c with v | v
    · rfl
    · show -(s+t) = -s + -t
      ring
  map_smul' := by
    intro r t
    funext c
    rcases c with v | v
    · rfl
    · show -(r*t) = r * -t
      ring

theorem mparam_injective (hm : 4 ≤ m) : Function.Injective (mparam m a b) := by
  intro s t h
  exact congrFun h (.inl ⟨0, by omega⟩)

theorem mdeps_eq_range (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (S : Cell → Prop)
    (lo : ∀ e, Ksparse m a b e → S e)
    (hi : ∀ e, S e → Grid (4*m+a+b) e ∧ Tight.InH m a b e) :
    mdeps m a b S = LinearMap.range (mparam m a b) := by
  ext x
  rw [mem_mdeps, LinearMap.mem_range]
  constructor
  · intro hx
    have key := SeedGraph.marginalConnected hm ha hb (ext0 fun v => x (.inl v))
      (ext0 fun v => -x (.inr v)) (by
        intro e he
        obtain ⟨p, rfl⟩ := cellOf_surj (hi e (lo e he)).1
        have hS : S (cellOf p) := lo _ he
        have h1 : x (.inl p.1) + x (.inr p.2) = 0 := hx ⟨p, Or.inl hS⟩
        have h2 : x (.inl p.2) + x (.inr p.1) = 0 :=
          hx ⟨p.swap, Or.inr (by rw [cellOf_swap, Prod.swap_swap]; exact hS)⟩
        simp only [cellOf, ext0_val]
        constructor <;> linarith)
    let v0 : Fin (4*m+a+b) := ⟨0, by omega⟩
    refine ⟨x (.inl v0), ?_⟩
    have h0 : ext0 (fun v => x (.inl v)) 1 = x (.inl v0) := by
      rw [show (1:Nat) = v0.val + 1 from rfl, ext0_val]
    funext c
    rcases c with v | v
    · have h := (key (v.val+1) (by omega) (by omega)).1
      rw [ext0_val, h0] at h
      exact h.symm
    · have h := (key (v.val+1) (by omega) (by omega)).2
      rw [ext0_val, h0] at h
      show -x (.inl v0) = x (.inr v)
      linarith
  · rintro ⟨t, rfl⟩ p
    show t + -t = 0
    ring

theorem finrank_mdeps (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (S : Cell → Prop)
    (lo : ∀ e, Ksparse m a b e → S e)
    (hi : ∀ e, S e → Grid (4*m+a+b) e ∧ Tight.InH m a b e) :
    finrank ℝ (mdeps m a b S) = 1 := by
  rw [mdeps_eq_range hm ha hb S lo hi, LinearMap.finrank_range_of_inj (mparam_injective hm),
    Module.finrank_self]

/-- Marginal rank: rank + 1 = 2n on S ∪ swap S. -/
theorem mrank (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (S : Cell → Prop)
    (lo : ∀ e, Ksparse m a b e → S e)
    (hi : ∀ e, S e → Grid (4*m+a+b) e ∧ Tight.InH m a b e) :
    (minc m a b S).rank + 1 = 2*(4*m+a+b) := by
  have rn := LinearMap.finrank_range_add_finrank_ker (minc m a b S)ᵀ.mulVecLin
  rw [mker_eq S, finrank_mdeps hm ha hb S lo hi, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum, Fintype.card_fin] at rn
  rw [← Matrix.rank_transpose]
  change Module.finrank ℝ (LinearMap.range (minc m a b S)ᵀ.mulVecLin) + 1 = _
  omega

/-! ## K and H -/

theorem drank_K (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    (dinc m a b (Kcell m a b)).rank = 2*(4*m+a+b) + 2*m - 6 := by
  have := drank hm ha hb (Kcell m a b) kLo (kInH hm ha hb)
  omega

theorem drank_H (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    (dinc m a b (Hcell m a b)).rank = 2*(4*m+a+b) + 2*m - 6 := by
  have := drank hm ha hb (Hcell m a b) (sparseInH hm ha hb) (fun _ h => h)
  omega

theorem mrank_K (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    (minc m a b (Kcell m a b)).rank = 2*(4*m+a+b) - 1 := by
  have := mrank hm ha hb (Kcell m a b) kLo (kInH hm ha hb)
  omega

theorem mrank_H (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    (minc m a b (Hcell m a b)).rank = 2*(4*m+a+b) - 1 := by
  have := mrank hm ha hb (Hcell m a b) (sparseInH hm ha hb) (fun _ h => h)
  omega

theorem drank_eq_colSpan (S : Cell → Prop) :
    (dinc m a b S).rank = finrank ℝ (dcolSpan m a b S) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  rfl

theorem dcolSpan_mono {S T : Cell → Prop} (h : ∀ e, S e → T e) :
    dcolSpan m a b S ≤ dcolSpan m a b T := by
  apply Submodule.span_mono
  rintro _ ⟨p, rfl⟩
  exact ⟨⟨p.1, sym_mono h _ p.2⟩, rfl⟩

/-- The directed columns on K ∪ swap K and on H ∪ swap H span the same subspace. -/
theorem dcolSpan_K_eq_H (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    dcolSpan m a b (Kcell m a b) = dcolSpan m a b (Hcell m a b) := by
  apply Submodule.eq_of_le_of_finrank_eq
    (dcolSpan_mono (S := Kcell m a b) (T := Hcell m a b) (kInH hm ha hb))
  rw [← drank_eq_colSpan, ← drank_eq_colSpan, drank_K hm ha hb, drank_H hm ha hb]

/-- The order-19 case (4,1,2): directed rank 40 = 2n+2m-6, marginal rank 37 = 2n-1. -/
theorem order19 :
    finrank ℝ (ddeps 4 1 2 (Kcell 4 1 2)) = 6 ∧ (dinc 4 1 2 (Kcell 4 1 2)).rank = 40 ∧
    (dinc 4 1 2 (Hcell 4 1 2)).rank = 40 ∧
    finrank ℝ (mdeps 4 1 2 (Kcell 4 1 2)) = 1 ∧ (minc 4 1 2 (Kcell 4 1 2)).rank = 37 ∧
    (minc 4 1 2 (Hcell 4 1 2)).rank = 37 :=
  ⟨finrank_ddeps (by decide) (by decide) (by decide) (Kcell 4 1 2) kLo (kInH (by decide) (by decide) (by decide)),
   drank_K (by decide) (by decide) (by decide), drank_H (by decide) (by decide) (by decide),
   finrank_mdeps (by decide) (by decide) (by decide) (Kcell 4 1 2) kLo (kInH (by decide) (by decide) (by decide)),
   mrank_K (by decide) (by decide) (by decide), mrank_H (by decide) (by decide) (by decide)⟩

#print axioms ClaudeDirected23.dker_eq
#print axioms ClaudeDirected23.dparam_injective
#print axioms ClaudeDirected23.ddeps_eq_range
#print axioms ClaudeDirected23.finrank_ddeps
#print axioms ClaudeDirected23.drank
#print axioms ClaudeDirected23.mdeps_eq_range
#print axioms ClaudeDirected23.finrank_mdeps
#print axioms ClaudeDirected23.mrank
#print axioms ClaudeDirected23.drank_K
#print axioms ClaudeDirected23.drank_H
#print axioms ClaudeDirected23.mrank_K
#print axioms ClaudeDirected23.mrank_H
#print axioms ClaudeDirected23.dcolSpan_K_eq_H
#print axioms ClaudeDirected23.order19

end
end ClaudeDirected23
