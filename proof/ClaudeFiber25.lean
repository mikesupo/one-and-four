import ClaudeBirkhoff24
import ClaudeKernel25
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/- Claude | S.A.I.L. Return 25 | One and four, Supplement 05, Theorem 2 (Section 6.4), part 2.
   Directions of the nonnegative fibers (all of ker J and ker M) through the strictly positive
   point of ClaudePositive24 and AllCells.residual (no topology). The injective zero extension
   from I into full n×n matrices. Every doubly stochastic matrix with the target X-ray vanishes
   outside H (Mathlib's Birkhoff theorem with Astra's Tight.tight). Hence the full target fiber
   is the zero extension of the real fiber and has affine dimension fiberCount, and the X-rays of
   the doubly stochastic matrices supported on H have affine dimension 2m-5.
   Lean 4.19.0, Mathlib v4.19.0 (c44e0c8). -/
namespace ClaudeFiber25
open Corners ClaudeBridge Module Matrix ClaudeRank23 ClaudeDirected23 ClaudePositive24
  ClaudeBirkhoff24 ClaudeKernel25 Weighted Midpoint
open scoped NNReal

set_option autoImplicit false

noncomputable section
open Classical

variable {m a b : Nat}

/-! ## 1. Directions of a nonnegative fiber through a strictly positive point -/

/-- The nonnegative fiber of a linear map f over y. -/
def NNFiber {ι W : Type} [AddCommGroup W] [Module ℝ W] (f : (ι → ℝ) →ₗ[ℝ] W) (y : W) :
    Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ f x = y}

/-- If the fiber has a strictly positive point u, its direction space is all of ker f:
    d in ker f is t⁻¹ (u - (u - t d)) with u - t d > 0 (AllCells.residual). -/
theorem vectorSpan_nnfiber {ι W : Type} [Fintype ι] [AddCommGroup W] [Module ℝ W]
    (f : (ι → ℝ) →ₗ[ℝ] W) (u : ι → ℝ) (hu : ∀ i, 0 < u i) :
    vectorSpan ℝ (NNFiber f (f u)) = LinearMap.ker f := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, ⟨-, hx⟩, y, ⟨-, hy⟩, rfl⟩
    show x -ᵥ y ∈ LinearMap.ker f
    rw [vsub_eq_sub, LinearMap.mem_ker, map_sub, hx, hy, sub_self]
  · intro d hd
    obtain ⟨t, ht, -, hpos⟩ := AllCells.residual rulesReal (Finset.univ : Finset ι).toList
      (fun i => Finset.mem_toList.mpr (Finset.mem_univ i)) u d hu
    have h1 : u ∈ NNFiber f (f u) := ⟨fun i => (hu i).le, rfl⟩
    have h2 : u - t • d ∈ NNFiber f (f u) := by
      refine ⟨fun i => ?_, ?_⟩
      · have := hpos i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · rw [map_sub, map_smul, LinearMap.mem_ker.mp hd, smul_zero, sub_zero]
    have h3 := vsub_mem_vectorSpan ℝ h1 h2
    have e : d = t⁻¹ • (u -ᵥ (u - t • d)) := by
      rw [vsub_eq_sub, sub_sub_cancel, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ h3

/-! ## 2. The real fibers of J and M -/

/-- The strictly positive point on I with the joint totals of the seed K16/16. -/
theorem posPoint (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    ∃ w : I m a b → ℝ, (∀ q, 0 < w q) ∧ J m a b w = J m a b (xK m a b) := by
  obtain ⟨t, -, -, w, hw, hpos, -⟩ := oneStep hm ha hb
  exact ⟨w, hpos, hw⟩

/-- The real fiber of Theorem 2: nonnegative vectors on I with the target's joint totals. -/
def fiberJ (m a b : Nat) : Set (I m a b → ℝ) := NNFiber (J m a b) (J m a b (xK m a b))

/-- Nonnegative vectors on I with the target's row and column totals. -/
def fiberM (m a b : Nat) : Set (I m a b → ℝ) := NNFiber (Mg m a b) (Mg m a b (xK m a b))

theorem Mg_eq_of_J {x y : I m a b → ℝ} (h : J m a b x = J m a b y) : Mg m a b x = Mg m a b y := by
  funext c
  cases c with
  | inl i => rw [Mg_row, Mg_row, h]
  | inr j => rw [Mg_col, Mg_col, h]

theorem xK_nonneg (q : I m a b) : 0 ≤ xK m a b q := by
  unfold xK; positivity

theorem xK_mem : xK m a b ∈ fiberJ m a b := ⟨xK_nonneg, rfl⟩

theorem fiberJ_sub : fiberJ m a b ⊆ fiberM m a b :=
  fun _ hx => ⟨hx.1, Mg_eq_of_J hx.2⟩

/-- **Directions of the real fiber = ker J.** -/
theorem vectorSpan_fiberJ (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    vectorSpan ℝ (fiberJ m a b) = LinearMap.ker (J m a b) := by
  obtain ⟨w, hw, hJ⟩ := posPoint hm ha hb
  rw [fiberJ, ← hJ]
  exact vectorSpan_nnfiber _ w hw

/-- **Directions of the marginal fiber = ker M.** -/
theorem vectorSpan_fiberM (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    vectorSpan ℝ (fiberM m a b) = LinearMap.ker (Mg m a b) := by
  obtain ⟨w, hw, hJ⟩ := posPoint hm ha hb
  rw [fiberM, ← Mg_eq_of_J hJ]
  exact vectorSpan_nnfiber _ w hw

theorem direction_fiberJ (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    (affineSpan ℝ (fiberJ m a b)).direction = LinearMap.ker (J m a b) := by
  rw [direction_affineSpan, vectorSpan_fiberJ hm ha hb]

/-- **Affine dimension of the real fiber = fiberCount.** -/
theorem affdim_fiberJ (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    finrank ℝ (vectorSpan ℝ (fiberJ m a b)) = HDim.fiberCount m a b := by
  rw [vectorSpan_fiberJ hm ha hb, finrank_kerJ hm ha hb]

theorem affdim_fiberM (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    finrank ℝ (vectorSpan ℝ (fiberM m a b)) = HDim.fiberCount m a b + (2*m - 5) := by
  rw [vectorSpan_fiberM hm ha hb, finrank_kerMg hm ha hb]

/-- The label image of the marginal fiber: its directions are L(ker M). -/
theorem vectorSpan_image_L (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    vectorSpan ℝ (L m a b '' fiberM m a b) = (LinearMap.ker (Mg m a b)).map (L m a b) := by
  have h := AffineMap.vectorSpan_image_eq_submodule_map (k := ℝ) (L m a b).toAffineMap
    (s := fiberM m a b)
  rw [LinearMap.coe_toAffineMap, LinearMap.toAffineMap_linear, vectorSpan_fiberM hm ha hb] at h
  exact h.symm

/-- **Affine dimension of the label image of the marginal fiber = 2m-5.** -/
theorem affdim_image_L (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    finrank ℝ (vectorSpan ℝ (L m a b '' fiberM m a b)) = 2*m - 5 := by
  rw [vectorSpan_image_L hm ha hb, finrank_L_kerMg hm ha hb]

/-! ## 3. Zero extension into full n×n matrices -/

abbrev Mat (m a b : Nat) := Matrix (Fin (4*m+a+b)) (Fin (4*m+a+b)) ℝ

/-- Extension by zero from I (ordered cells of H) to all n×n matrices. -/
def ext (m a b : Nat) : (I m a b → ℝ) →ₗ[ℝ] Mat m a b where
  toFun v := Matrix.of fun i j => Wv v (i, j)
  map_add' v w := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Wv, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c v := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, Wv, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    split_ifs <;> simp

theorem ext_apply (v : I m a b → ℝ) (i j : Fin (4*m+a+b)) : ext m a b v i j = Wv v (i, j) := rfl

theorem ext_cell (v : I m a b → ℝ) (q : I m a b) : ext m a b v q.1.1 q.1.2 = v q := by
  rw [ext_apply, Wv, dif_pos q.2]

theorem ext_out (v : I m a b → ℝ) (i j : Fin (4*m+a+b)) (h : ¬ Hcell m a b (cellOf (i, j))) :
    ext m a b v i j = 0 := by
  rw [ext_apply, Wv, dif_neg (by rwa [sym_hcell])]

/-- **The zero extension is injective.** -/
theorem ext_injective : Function.Injective (ext m a b) := by
  intro v v' h
  funext q
  rw [← ext_cell v q, ← ext_cell v' q, h]

theorem mem_range_ext (X : Mat m a b) :
    X ∈ LinearMap.range (ext m a b) ↔ ∀ i j, ¬ Hcell m a b (cellOf (i, j)) → X i j = 0 := by
  constructor
  · rintro ⟨v, rfl⟩ i j h
    exact ext_out v i j h
  · intro h
    refine ⟨fun q => X q.1.1 q.1.2, ?_⟩
    ext i j
    rw [ext_apply, Wv]
    split_ifs with hs
    · rfl
    · exact (h i j (by rwa [sym_hcell] at hs)).symm

theorem ext_nonneg_iff (v : I m a b → ℝ) :
    (∀ i j, 0 ≤ ext m a b v i j) ↔ ∀ q, 0 ≤ v q := by
  constructor
  · intro h q
    rw [← ext_cell v q]
    exact h _ _
  · intro h i j
    rw [ext_apply, Wv]
    split_ifs
    · exact h _
    · exact le_refl 0

/-! ## 4. Totals of v on I are totals of its zero extension -/

theorem sum_I (v : I m a b → ℝ) (F : Fin (4*m+a+b) × Fin (4*m+a+b) → ℝ) :
    ∑ q : I m a b, v q * F q.1 = ∑ i, ∑ j, ext m a b v i j * F (i, j) := by
  have e1 : ∑ q : I m a b, v q * F q.1 =
      ∑ q : I m a b, (fun p => Wv v p * F p) q.1 := by
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp only [Wv, dif_pos q.2]
  rw [e1, sum_edge (ClaudeDirected23.Sym (Hcell m a b)) (fun p => Wv v p * F p),
    ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases hs : ClaudeDirected23.Sym (Hcell m a b) (cellOf p)
  · rw [if_pos hs]; rfl
  · rw [if_neg hs]; simp [ext_apply, Wv, dif_neg hs]

/-- The full X-ray of a matrix: its total on every natural label (0 off the labels 2..2n). -/
def xray (m a b : Nat) : Mat m a b →ₗ[ℝ] (ℕ → ℝ) where
  toFun X l := ∑ i, ∑ j, X i j * ((Eighths.hit l (label (cellOf (i, j))) : ℕ) : ℝ)
  map_add' X Y := by
    funext l
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' c X := by
    funext l
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, Pi.smul_apply,
      RingHom.id_apply]

theorem xray_apply (X : Mat m a b) (l : ℕ) :
    xray m a b X l = ∑ i, ∑ j, X i j * ((Eighths.hit l (label (cellOf (i, j))) : ℕ) : ℝ) := rfl

theorem xray_ext (v : I m a b → ℝ) (l : ℕ) : xray m a b (ext m a b v) l = labelTotal v l := by
  rw [xray_apply, labelTotal,
    sum_I v (fun p => ((Eighths.hit l (label (cellOf p)) : ℕ) : ℝ))]

theorem J_row (v : I m a b → ℝ) (i : Fin (4*m+a+b)) :
    J m a b v (.inl i) = ∑ j, ext m a b v i j := by
  rw [J_apply, sum_I v (fun p => dcol m a b (cellOf p) (.inl i)), Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [dcol, cellOf]
  · intro i' _ hi
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have : (i : ℕ) ≠ i' := fun h => hi (Fin.ext h.symm)
    simp [dcol, cellOf, this]
  · simp

theorem J_col (v : I m a b → ℝ) (j : Fin (4*m+a+b)) :
    J m a b v (.inr (.inl j)) = ∑ i, ext m a b v i j := by
  rw [J_apply, sum_I v (fun p => dcol m a b (cellOf p) (.inr (.inl j)))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single j]
  · simp [dcol, cellOf]
  · intro j' _ hj
    have : (j : ℕ) ≠ j' := fun h => hj (Fin.ext h.symm)
    simp [dcol, cellOf, this]
  · simp

theorem J_lab (v : I m a b → ℝ) (k : Fin (2*m)) :
    J m a b v (.inr (.inr k)) = - xray m a b (ext m a b v) (SeedGraph.atIndex m a b k.val) := by
  rw [xray_ext, labelTotal_at, L_lab, neg_neg]

/-- J x = J y iff the zero extensions have the same row sums, column sums and full X-ray. -/
theorem J_eq_iff (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (x y : I m a b → ℝ) :
    J m a b x = J m a b y ↔
      (∀ i, ∑ j, ext m a b x i j = ∑ j, ext m a b y i j) ∧
      (∀ j, ∑ i, ext m a b x i j = ∑ i, ext m a b y i j) ∧
      xray m a b (ext m a b x) = xray m a b (ext m a b y) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_, funext fun l => ?_⟩
    · rw [← J_row, ← J_row, h]
    · rw [← J_col, ← J_col, h]
    · by_cases hl : ∃ k : Fin (2*m), SeedGraph.atIndex m a b k.val = l
      · obtain ⟨k, rfl⟩ := hl
        have := congrFun h (.inr (.inr k))
        rw [J_lab, J_lab, neg_inj] at this
        exact this
      · rw [xray_ext, xray_ext, labelTotal_out hm ha hb x l (fun k hk => hl ⟨k, hk⟩),
          labelTotal_out hm ha hb y l (fun k hk => hl ⟨k, hk⟩)]
  · rintro ⟨h1, h2, h3⟩
    funext c
    rcases c with i | j | k
    · rw [J_row, J_row, h1]
    · rw [J_col, J_col, h2]
    · rw [J_lab, J_lab, h3]

/-! ## 5. The target values -/

/-- The target X-ray: label l has total (count of l in Primitive.sorted). -/
def target (m a b : Nat) : ℕ → ℝ := fun l => ((Primitive.sorted m a b).count l : ℝ)

theorem ext_xK (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (i j : Fin (4*m+a+b)) :
    ext m a b (xK m a b) i j =
      (SeedMatrix.K16 m a b (i.val+1) (j.val+1) : ℝ) / ((16:ℕ):ℝ) := by
  rw [ext_apply, Wv_xK hm ha hb]
  norm_num [cellOf]

theorem kScaledR (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    ScaledR (4*m+a+b) (Primitive.sorted m a b)
      (fun i j => (SeedMatrix.K16 m a b i j : ℝ) / ((16:ℕ):ℝ)) :=
  scaledR_of_scaled (by norm_num) (SeedMatrix.kScaled hm ha hb)

theorem xK_row (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (i : Fin (4*m+a+b)) :
    ∑ j, ext m a b (xK m a b) i j = 1 := by
  simp only [ext_xK hm ha hb]
  exact rowSum (kScaledR hm ha hb) i

theorem xK_col (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (j : Fin (4*m+a+b)) :
    ∑ i, ext m a b (xK m a b) i j = 1 := by
  simp only [ext_xK hm ha hb]
  exact colSum (kScaledR hm ha hb) j

theorem xK_xray (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    xray m a b (ext m a b (xK m a b)) = target m a b := by
  funext l
  rw [xray_apply]
  simp only [ext_xK hm ha hb]
  exact labelSum (kScaledR hm ha hb) l

/-! ## 6. The full fiber: doubly stochastic matrices with the target X-ray -/

/-- All n×n doubly stochastic matrices with the target X-ray (no support condition). -/
def Target (m a b : Nat) : Set (Mat m a b) :=
  {X | X ∈ doublyStochastic ℝ (Fin (4*m+a+b)) ∧ xray m a b X = target m a b}

/-- The doubly stochastic matrices that vanish outside H. -/
def DSH (m a b : Nat) : Set (Mat m a b) :=
  {X | X ∈ doublyStochastic ℝ (Fin (4*m+a+b)) ∧
    ∀ i j, ¬ Hcell m a b (cellOf (i, j)) → X i j = 0}

theorem ext_mem_target_iff (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (v : I m a b → ℝ) :
    ext m a b v ∈ Target m a b ↔ v ∈ fiberJ m a b := by
  simp only [Target, fiberJ, NNFiber, Set.mem_setOf_eq, mem_doublyStochastic_iff_sum]
  rw [J_eq_iff hm ha hb, ext_nonneg_iff, xK_xray hm ha hb]
  simp only [xK_row hm ha hb, xK_col hm ha hb]
  tauto

theorem ext_mem_DSH_iff (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (v : I m a b → ℝ) :
    ext m a b v ∈ DSH m a b ↔ v ∈ fiberM m a b := by
  simp only [DSH, fiberM, NNFiber, Set.mem_setOf_eq, mem_doublyStochastic_iff_sum]
  have hM : Mg m a b v = Mg m a b (xK m a b) ↔
      (∀ i, ∑ j, ext m a b v i j = 1) ∧ (∀ j, ∑ i, ext m a b v i j = 1) := by
    constructor
    · intro h
      refine ⟨fun i => ?_, fun j => ?_⟩
      · rw [← J_row, ← Mg_row, h, Mg_row, J_row, xK_row hm ha hb]
      · rw [← J_col, ← Mg_col, h, Mg_col, J_col, xK_col hm ha hb]
    · rintro ⟨h1, h2⟩
      funext c
      cases c with
      | inl i => rw [Mg_row, Mg_row, J_row, J_row, h1, xK_row hm ha hb]
      | inr j => rw [Mg_col, Mg_col, J_col, J_col, h2, xK_col hm ha hb]
  rw [hM, ext_nonneg_iff]
  have hz : ∀ i j, ¬ Hcell m a b (cellOf (i, j)) → ext m a b v i j = 0 :=
    fun i j h => ext_out v i j h
  tauto

/-- The X-ray of a permutation matrix is the label count of its board. -/
theorem xray_perm (τ : Equiv.Perm (Fin (4*m+a+b))) (l : ℕ) :
    xray m a b (τ.permMatrix ℝ) l = (((Diag (boardOf τ)).count l : ℕ) : ℝ) := by
  rw [xray_apply, count_board]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.sum_eq_single (τ v)]
  · simp [pm_apply]
  · intro u _ hu
    simp [pm_apply, Ne.symm hu]
  · simp

/-- **Every doubly stochastic matrix with the target X-ray vanishes outside H.**
    Birkhoff writes it as a convex combination of permutation matrices; as a mixture over ℝ≥0
    it meets the target (Weighted.MixW), so every term of positive weight lies in H by
    Astra's Tight.tight. -/
theorem vanish (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) {X : Mat m a b} (hX : X ∈ Target m a b) :
    ∀ i j, ¬ Hcell m a b (cellOf (i, j)) → X i j = 0 := by
  obtain ⟨hds, hxr⟩ := hX
  obtain ⟨d, hd0, hd1, hdX⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hds
  have hX : ∀ i j, X i j = ∑ τ, d τ * (if τ i = j then 1 else 0) := by
    intro i j
    rw [← hdX, Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, pm_apply]
  let ts : TermsW ℝ≥0 := (Finset.univ : Finset (Equiv.Perm (Fin (4*m+a+b)))).toList.map
    fun τ => ((⟨d τ, hd0 τ⟩ : ℝ≥0), boardOf τ)
  have sumTs : ∀ f : ℝ≥0 × Cells → ℝ,
      (ts.map f).sum = ∑ τ, f ((⟨d τ, hd0 τ⟩ : ℝ≥0), boardOf τ) := by
    intro f
    simp only [ts, List.map_map]
    exact Finset.sum_map_toList _ _
  have hmix : MixW (4*m+a+b) (Primitive.sorted m a b) ts := by
    rw [ClaudeNNReal.mixW_real]
    refine ⟨fun r hr => ?_, fun l => ?_⟩
    · obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hr
      exact permBoard τ
    · have htot : (ts.map fun r => (r.1 : ℝ)).sum = 1 := by
        rw [sumTs]; simpa using hd1
      rw [htot, one_mul, sumTs]
      have e := congrFun hxr l
      rw [target, ← hdX, map_sum] at e
      rw [← e, Finset.sum_apply]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      rw [map_smul, Pi.smul_apply, smul_eq_mul, xray_perm, NNReal.coe_mk, mul_comm]
  intro i j hij
  rw [hX]
  refine Finset.sum_eq_zero (fun τ _ => ?_)
  by_cases hτ : τ i = j
  · by_cases hd : d τ = 0
    · rw [hd, zero_mul]
    · exfalso
      have hr : ((⟨d τ, hd0 τ⟩ : ℝ≥0), boardOf τ) ∈ ts :=
        List.mem_map.mpr ⟨τ, Finset.mem_toList.mpr (Finset.mem_univ τ), rfl⟩
      have hne : (⟨d τ, hd0 τ⟩ : ℝ≥0) ≠ 0 := by
        intro h
        apply hd
        have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
        simpa using this
      have he : cellOf (i, j) ∈ boardOf τ := by
        rw [boardOf, ← hτ]
        exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      have hin := (Tight.tight hm ha hb hmix _ hr hne _ he).2
      apply hij
      refine ⟨?_, hin⟩
      simp only [Grid, cellOf]
      omega
  · rw [if_neg hτ, mul_zero]

/-! ## 7. The full fiber is the zero extension of the real fiber -/

/-- **Target = ext(fiberJ).** -/
theorem target_eq (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    Target m a b = ext m a b '' fiberJ m a b := by
  ext X
  constructor
  · intro hX
    obtain ⟨v, rfl⟩ := (mem_range_ext X).mpr (vanish hm ha hb hX)
    exact ⟨v, (ext_mem_target_iff hm ha hb v).mp hX, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact (ext_mem_target_iff hm ha hb v).mpr hv

/-- **DSH = ext(fiberM).** -/
theorem DSH_eq (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    DSH m a b = ext m a b '' fiberM m a b := by
  ext X
  constructor
  · intro hX
    obtain ⟨v, rfl⟩ := (mem_range_ext X).mpr hX.2
    exact ⟨v, (ext_mem_DSH_iff hm ha hb v).mp hX, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact (ext_mem_DSH_iff hm ha hb v).mpr hv

theorem finrank_map_ext (K : Submodule ℝ (I m a b → ℝ)) :
    finrank ℝ (K.map (ext m a b)) = finrank ℝ K :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (ext m a b) ext_injective K)).symm

theorem vectorSpan_target (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    vectorSpan ℝ (Target m a b) = (LinearMap.ker (J m a b)).map (ext m a b) := by
  have h := AffineMap.vectorSpan_image_eq_submodule_map (k := ℝ) (ext m a b).toAffineMap
    (s := fiberJ m a b)
  rw [LinearMap.coe_toAffineMap, LinearMap.toAffineMap_linear, vectorSpan_fiberJ hm ha hb] at h
  rw [target_eq hm ha hb, ← h]

/-- **Affine dimension of the full target fiber (all n×n doubly stochastic matrices with the
    target X-ray) = fiberCount = 4(m-4)^2 + 2(m-4) + 4 + 2e.** -/
theorem affdim_target (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    finrank ℝ (vectorSpan ℝ (Target m a b)) = HDim.fiberCount m a b := by
  rw [vectorSpan_target hm ha hb, finrank_map_ext, finrank_kerJ hm ha hb]

/-! ## 8. The X-rays of DSH: affine dimension 2m-5 -/

/-- Placing the 2m label values at the natural labels atIndex k (0 elsewhere). -/
def E (m a b : Nat) : (Fin (2*m) → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun y l := ∑ k, if SeedGraph.atIndex m a b k.val = l then y k else 0
  map_add' y y' := by
    funext l
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs <;> simp
  map_smul' c y := by
    funext l
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    split_ifs <;> simp

theorem E_apply (y : Fin (2*m) → ℝ) (l : ℕ) :
    E m a b y l = ∑ k, if SeedGraph.atIndex m a b k.val = l then y k else 0 := rfl

theorem E_at (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (y : Fin (2*m) → ℝ) (k : Fin (2*m)) :
    E m a b y (SeedGraph.atIndex m a b k.val) = y k := by
  rw [E_apply, Finset.sum_eq_single k]
  · simp
  · intro k' _ hk
    rw [if_neg]
    intro h
    exact hk (atIndex_inj hm ha hb h)
  · simp

theorem E_injective (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) : Function.Injective (E m a b) := by
  intro y y' h
  funext k
  rw [← E_at hm ha hb y k, ← E_at hm ha hb y' k, h]

/-- The X-ray of a zero extension is the 2m label totals L, placed at their labels. -/
theorem xray_ext_eq (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (v : I m a b → ℝ) :
    xray m a b (ext m a b v) = E m a b (L m a b v) := by
  funext l
  rw [xray_ext]
  by_cases hl : ∃ k : Fin (2*m), SeedGraph.atIndex m a b k.val = l
  · obtain ⟨k, rfl⟩ := hl
    rw [labelTotal_at, E_at hm ha hb]
  · rw [labelTotal_out hm ha hb v l (fun k hk => hl ⟨k, hk⟩), E_apply]
    symm
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [if_neg (fun hk => hl ⟨k, hk⟩)]

theorem xray_DSH_eq (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    xray m a b '' DSH m a b = ((E m a b).comp (L m a b)) '' fiberM m a b := by
  have e : (fun v => xray m a b (ext m a b v)) = ⇑((E m a b).comp (L m a b)) := by
    funext v
    rw [LinearMap.comp_apply, xray_ext_eq hm ha hb]
  rw [DSH_eq hm ha hb, Set.image_image, e]

/-- **Affine dimension of the X-rays of the doubly stochastic matrices supported on H = 2m-5.** -/
theorem affdim_face (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    finrank ℝ (vectorSpan ℝ (xray m a b '' DSH m a b)) = 2*m - 5 := by
  have h := AffineMap.vectorSpan_image_eq_submodule_map (k := ℝ)
    ((E m a b).comp (L m a b)).toAffineMap (s := fiberM m a b)
  rw [LinearMap.coe_toAffineMap, LinearMap.toAffineMap_linear, vectorSpan_fiberM hm ha hb] at h
  rw [xray_DSH_eq hm ha hb, ← h, Submodule.map_comp,
    ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (E m a b) (E_injective hm ha hb) _),
    finrank_L_kerMg hm ha hb]

/-! ## 9. The positive target matrix -/

/-- A target matrix (in Target) that is strictly positive exactly on the cells of H. -/
theorem posMatrix (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    ∃ u : Mat m a b, u ∈ Target m a b ∧ u ∈ DSH m a b ∧
      ∀ i j, 0 < u i j ↔ Hcell m a b (cellOf (i, j)) := by
  obtain ⟨w, hw, hJ⟩ := posPoint hm ha hb
  have hwJ : w ∈ fiberJ m a b := ⟨fun q => (hw q).le, hJ⟩
  refine ⟨ext m a b w, (ext_mem_target_iff hm ha hb w).mpr hwJ,
    (ext_mem_DSH_iff hm ha hb w).mpr (fiberJ_sub hwJ), fun i j => ?_⟩
  constructor
  · intro h
    by_contra hn
    rw [ext_out w i j hn] at h
    exact lt_irrefl 0 h
  · intro h
    have q : ClaudeDirected23.Sym (Hcell m a b) (cellOf (i, j)) := (sym_hcell _).mpr h
    have := ext_cell w ⟨(i, j), q⟩
    simp only at this
    rw [this]
    exact hw _

/-- The order-19 case (4,1,2): the target fiber has affine dimension 8, the face 3. -/
theorem order19 :
    finrank ℝ (vectorSpan ℝ (Target 4 1 2)) = 8 ∧
    finrank ℝ (vectorSpan ℝ (xray 4 1 2 '' DSH 4 1 2)) = 3 := by
  refine ⟨?_, ?_⟩
  · rw [affdim_target (by norm_num) (by norm_num) (by norm_num)]; rfl
  · rw [affdim_face (by norm_num) (by norm_num) (by norm_num)]

#print axioms ClaudeFiber25.vectorSpan_nnfiber
#print axioms ClaudeFiber25.vectorSpan_fiberJ
#print axioms ClaudeFiber25.vectorSpan_fiberM
#print axioms ClaudeFiber25.affdim_fiberJ
#print axioms ClaudeFiber25.affdim_image_L
#print axioms ClaudeFiber25.ext_injective
#print axioms ClaudeFiber25.mem_range_ext
#print axioms ClaudeFiber25.J_eq_iff
#print axioms ClaudeFiber25.vanish
#print axioms ClaudeFiber25.target_eq
#print axioms ClaudeFiber25.DSH_eq
#print axioms ClaudeFiber25.affdim_target
#print axioms ClaudeFiber25.affdim_face
#print axioms ClaudeFiber25.posMatrix
#print axioms ClaudeFiber25.order19

end
end ClaudeFiber25
