import ClaudePositive24
import HDim

/- Claude | S.A.I.L. Return 25 | One and four, Supplement 05, Theorem 2 (Section 6.4), part 1.
   The number of ordered cells of H, and the kernels of the joint (directed) map J and the
   marginal map M on H ∪ swap H, by rank-nullity on the maps themselves.
   Lean 4.19.0, Mathlib v4.19.0 (c44e0c8). Uses ClaudeDirected23.drank_H / mrank_H,
   HCount.directedMem / directedUnique / directedCount and HDim.nullities as supplied.
   No rank, dimension or count is assumed. -/
namespace ClaudeKernel25
open Corners ClaudeBridge Module Matrix ClaudeRank23 ClaudeDirected23 ClaudePositive24

set_option autoImplicit false

noncomputable section
open Classical

variable {m a b : Nat}

/-! ## 1. The index set I has HCount.countD elements -/

theorem cellOf_inj {n : Nat} : Function.Injective (cellOf (n := n)) := by
  intro p q h
  simp only [cellOf, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Hcell is membership in Astra's directed list (box is Grid). -/
theorem hcell_iff_mem (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (e : Cell) :
    Hcell m a b e ↔ e ∈ HCount.directed m a b :=
  (HCount.directedMem hm ha hb e).symm

/-- The decoded cells of I are exactly the cells of the directed list. -/
theorem image_eq (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    (Finset.univ.filter (fun p : Fin (4*m+a+b) × Fin (4*m+a+b) =>
        ClaudeDirected23.Sym (Hcell m a b) (cellOf p))).image cellOf =
      (HCount.directed m a b).toFinset := by
  ext e
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_toFinset]
  rw [← hcell_iff_mem hm ha hb]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (sym_hcell _).mp hp
  · intro he
    obtain ⟨p, hp⟩ := cellOf_surj he.1
    exact ⟨p, (sym_hcell _).mpr (hp ▸ he), hp⟩

/-- **card I = countD.** -/
theorem card_I (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    Fintype.card (I m a b) = HCount.countD m a b := by
  rw [Fintype.card_subtype, ← Finset.card_image_of_injective _ cellOf_inj, image_eq hm ha hb,
    List.toFinset_card_of_nodup (HCount.directedUnique hm ha hb),
    HCount.directedCount hm ha hb]

/-! ## 2. The joint map J, the marginal map M and the label map L -/

/-- J: directed row, column and negative label totals of a vector on I. -/
def J (m a b : Nat) : (I m a b → ℝ) →ₗ[ℝ] (DCoord m a b → ℝ) :=
  (dinc m a b (Hcell m a b)).mulVecLin

/-- M: row and column totals of a vector on I. -/
def Mg (m a b : Nat) : (I m a b → ℝ) →ₗ[ℝ] (MCoord m a b → ℝ) :=
  (minc m a b (Hcell m a b)).mulVecLin

/-- The label incidence: 1 when the decoded label of the cell is atIndex k. -/
def lmat (m a b : Nat) : Matrix (Fin (2*m)) (I m a b) ℝ :=
  Matrix.of fun k q => if SeedGraph.atIndex m a b k.val = label (cellOf q.1) then 1 else 0

/-- L: the label totals (signs adjusted: the negative label rows of J, negated). -/
def L (m a b : Nat) : (I m a b → ℝ) →ₗ[ℝ] (Fin (2*m) → ℝ) := (lmat m a b).mulVecLin

theorem J_apply (v : I m a b → ℝ) (c : DCoord m a b) :
    J m a b v c = ∑ q : I m a b, v q * dcol m a b (cellOf q.1) c := by
  rw [J, Matrix.mulVecLin_apply]; exact A_apply v c

theorem Mg_apply (v : I m a b → ℝ) (c : MCoord m a b) :
    Mg m a b v c = ∑ q : I m a b, v q * mcol m a b (cellOf q.1) c := by
  simp only [Mg, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, minc, Matrix.of_apply]
  exact Finset.sum_congr rfl (fun q _ => mul_comm _ _)

theorem L_apply (v : I m a b → ℝ) (k : Fin (2*m)) :
    L m a b v k = ∑ q : I m a b,
      v q * (if SeedGraph.atIndex m a b k.val = label (cellOf q.1) then 1 else 0) := by
  simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, lmat, Matrix.of_apply]
  exact Finset.sum_congr rfl (fun q _ => mul_comm _ _)

theorem Mg_row (v : I m a b → ℝ) (i : Fin (4*m+a+b)) :
    Mg m a b v (.inl i) = J m a b v (.inl i) := by
  rw [Mg_apply, J_apply]; rfl

theorem Mg_col (v : I m a b → ℝ) (j : Fin (4*m+a+b)) :
    Mg m a b v (.inr j) = J m a b v (.inr (.inl j)) := by
  rw [Mg_apply, J_apply]; rfl

theorem L_lab (v : I m a b → ℝ) (k : Fin (2*m)) :
    L m a b v k = - J m a b v (.inr (.inr k)) := by
  rw [L_apply, J_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  simp only [dcol]
  split_ifs <;> ring

/-- **ker J = ker M ⊓ ker L.** -/
theorem kerJ_eq : LinearMap.ker (J m a b) = LinearMap.ker (Mg m a b) ⊓ LinearMap.ker (L m a b) := by
  ext v
  simp only [Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · intro h
    refine ⟨funext fun c => ?_, funext fun k => ?_⟩
    · cases c with
      | inl i => rw [Mg_row, h]; rfl
      | inr j => rw [Mg_col, h]; rfl
    · rw [L_lab, h]; simp
  · rintro ⟨h1, h2⟩
    funext c
    rcases c with i | j | k
    · rw [← Mg_row, h1]; rfl
    · rw [← Mg_col, h1]; rfl
    · have := congrFun h2 k
      rw [L_lab] at this
      simp only [Pi.zero_apply, neg_eq_zero] at this
      simpa using this

/-! ## 3. Rank-nullity on J and M themselves -/

theorem rank_J (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    finrank ℝ (LinearMap.range (J m a b)) = 2*(4*m+a+b) + 2*m - 6 :=
  drank_H hm ha hb

theorem rank_Mg (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    finrank ℝ (LinearMap.range (Mg m a b)) = 2*(4*m+a+b) - 1 :=
  mrank_H hm ha hb

theorem nullity_J_add (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    finrank ℝ (LinearMap.range (J m a b)) + finrank ℝ (LinearMap.ker (J m a b)) =
      HCount.countD m a b := by
  rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card, card_I hm ha hb]

theorem nullity_Mg_add (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    finrank ℝ (LinearMap.range (Mg m a b)) + finrank ℝ (LinearMap.ker (Mg m a b)) =
      HCount.countD m a b := by
  rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card, card_I hm ha hb]

/-- **dim ker J = fiberCount = 4(m-4)^2 + 2(m-4) + 4 + 2e.** -/
theorem finrank_kerJ (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    finrank ℝ (LinearMap.ker (J m a b)) = HDim.fiberCount m a b := by
  have h1 := nullity_J_add hm ha hb
  rw [rank_J hm ha hb] at h1
  have h2 := HDim.nullities (joint := 2*(4*m+a+b) + 2*m - 6) (margin := 2*(4*m+a+b) - 1)
    hm ha hb (by omega) (by omega)
  dsimp only at h2
  rw [HCount.directedCount hm ha hb] at h2
  omega

/-- **dim ker M = fiberCount + (2m-5).** -/
theorem finrank_kerMg (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    finrank ℝ (LinearMap.ker (Mg m a b)) = HDim.fiberCount m a b + (2*m - 5) := by
  have h1 := nullity_Mg_add hm ha hb
  rw [rank_Mg hm ha hb] at h1
  have h2 := HDim.nullities (joint := 2*(4*m+a+b) + 2*m - 6) (margin := 2*(4*m+a+b) - 1)
    hm ha hb (by omega) (by omega)
  dsimp only at h2
  rw [HCount.directedCount hm ha hb] at h2
  omega

/-! ## 4. The label image of ker M has dimension 2m-5 -/

/-- finrank (map L K) + finrank (K ⊓ ker L) = finrank K, for any subspace K. -/
theorem finrank_map_add (K : Submodule ℝ (I m a b → ℝ)) :
    finrank ℝ (K.map (L m a b)) + finrank ℝ (K ⊓ LinearMap.ker (L m a b) : Submodule ℝ _) =
      finrank ℝ K := by
  have h := LinearMap.finrank_range_add_finrank_ker ((L m a b).domRestrict K)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact h

/-- **dim L(ker M) = 2m-5.** -/
theorem finrank_L_kerMg (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    finrank ℝ ((LinearMap.ker (Mg m a b)).map (L m a b)) = 2*m - 5 := by
  have h := finrank_map_add (m := m) (a := a) (b := b) (LinearMap.ker (Mg m a b))
  rw [← kerJ_eq, finrank_kerJ hm ha hb, finrank_kerMg hm ha hb] at h
  omega

/-! ## 5. The 2m label coordinates against all natural label totals -/

/-- The total of v on the cells with natural label l (zero for labels H never uses). -/
def labelTotal (v : I m a b → ℝ) (l : Nat) : ℝ :=
  ∑ q : I m a b, v q * ((Eighths.hit l (label (cellOf q.1)) : ℕ) : ℝ)

theorem atIndex_inj (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) {k k' : Fin (2*m)}
    (h : SeedGraph.atIndex m a b k.val = SeedGraph.atIndex m a b k'.val) : k = k' := by
  have hk := k.isLt
  have hk' := k'.isLt
  apply Fin.ext
  unfold SeedGraph.atIndex at h
  split_ifs at h <;> omega

theorem labelTotal_at (v : I m a b → ℝ) (k : Fin (2*m)) :
    labelTotal v (SeedGraph.atIndex m a b k.val) = L m a b v k := by
  rw [labelTotal, L_apply]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  simp only [Eighths.hit]
  split_ifs <;> simp_all

/-- A natural label that is no atIndex value has total 0 for every v (no cell of H has it). -/
theorem labelTotal_out (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (v : I m a b → ℝ) (l : Nat)
    (hl : ∀ k : Fin (2*m), SeedGraph.atIndex m a b k.val ≠ l) : labelTotal v l = 0 := by
  rw [labelTotal]
  refine Finset.sum_eq_zero (fun q _ => ?_)
  have hq : Hcell m a b (cellOf q.1) := (sym_hcell _).mp q.2
  obtain ⟨k, hk⟩ := labelIndex hm ha hb hq.1 hq.2
  have hne : label (cellOf q.1) ≠ l := fun e => hl k (hk.trans e)
  simp [Eighths.hit, hne]

/-- **ker L = the vectors with every natural label total zero.** -/
theorem mem_kerL_iff (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (v : I m a b → ℝ) :
    v ∈ LinearMap.ker (L m a b) ↔ ∀ l : Nat, labelTotal v l = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h l
    by_cases hl : ∃ k : Fin (2*m), SeedGraph.atIndex m a b k.val = l
    · obtain ⟨k, rfl⟩ := hl
      rw [labelTotal_at, h]; rfl
    · exact labelTotal_out hm ha hb v l (fun k hk => hl ⟨k, hk⟩)
  · intro h
    funext k
    rw [← labelTotal_at]
    exact h _

/-- The 2m values atIndex k are exactly the labels of the cells of H (SeedGraph.labels). -/
theorem atIndex_hlabel (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (l : Nat) :
    SeedGraph.HLabel m a b l ↔ ∃ k : Fin (2*m), SeedGraph.atIndex m a b k.val = l :=
  SeedGraph.labels m a b hm ha hb l

/-- The order-19 case (4,1,2): 48 ordered cells, dim ker J = 8, dim ker M = 11, image 3. -/
theorem order19 :
    Fintype.card (I 4 1 2) = 48 ∧ finrank ℝ (LinearMap.ker (J 4 1 2)) = 8 ∧
    finrank ℝ (LinearMap.ker (Mg 4 1 2)) = 11 ∧
    finrank ℝ ((LinearMap.ker (Mg 4 1 2)).map (L 4 1 2)) = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_I (by norm_num) (by norm_num) (by norm_num)]; rfl
  · rw [finrank_kerJ (by norm_num) (by norm_num) (by norm_num)]; rfl
  · rw [finrank_kerMg (by norm_num) (by norm_num) (by norm_num)]; rfl
  · rw [finrank_L_kerMg (by norm_num) (by norm_num) (by norm_num)]

#print axioms ClaudeKernel25.card_I
#print axioms ClaudeKernel25.kerJ_eq
#print axioms ClaudeKernel25.finrank_kerJ
#print axioms ClaudeKernel25.finrank_kerMg
#print axioms ClaudeKernel25.finrank_L_kerMg
#print axioms ClaudeKernel25.atIndex_inj
#print axioms ClaudeKernel25.mem_kerL_iff
#print axioms ClaudeKernel25.order19

end
end ClaudeKernel25
