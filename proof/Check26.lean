import ClaudeFace25

/- Claude | S.A.I.L. Return 26 | One and four, Supplement 06.
   Statement check for Theorem 2 (Section 6.4): ClaudeFiber25.affdim_target and
   ClaudeFace25.face / smallest_face, restated with Mathlib's own doublyStochastic,
   convexHull, IsExtreme and vectorSpan, plain label sums over all natural labels,
   and Astra's Tight.InH. Nothing about H or the seed is assumed in the statements:
   the fiber is the set of ALL doubly stochastic n x n real matrices with the target
   label sums, and the hull is over ALL permutations of Fin n. -/

set_option autoImplicit false
open Module

namespace Check26

/-- Label sums of an n x n matrix at every natural label (cell (i+1, j+1) has label i+j+1). -/
def labelSums {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℕ → ℝ :=
  fun l => ∑ i, ∑ j, if Corners.label (i.val + 1, j.val + 1) = l then X i j else 0

/-- Label count of the permutation board of τ (cells (v+1, τ v + 1)). -/
def permCount {n : ℕ} (τ : Equiv.Perm (Fin n)) : ℕ → ℝ :=
  fun l => (((List.finRange n).map fun v => Corners.label (v.val + 1, (τ v).val + 1)).count l : ℝ)

/-- The target: label counts of Primitive.sorted m a b, at every natural label. -/
def tgt (m a b : ℕ) : ℕ → ℝ := fun l => ((Primitive.sorted m a b).count l : ℝ)

/-- The convex hull of all permutation label counts. -/
def hull (n : ℕ) : Set (ℕ → ℝ) := convexHull ℝ (Set.range fun τ : Equiv.Perm (Fin n) => permCount τ)

/-- All doubly stochastic matrices with the target label sums (no support condition). -/
def fullFiber (m a b : ℕ) : Set (Matrix (Fin (4*m+a+b)) (Fin (4*m+a+b)) ℝ) :=
  {X | X ∈ doublyStochastic ℝ (Fin (4*m+a+b)) ∧ labelSums X = tgt m a b}

/-- Label sums of the doubly stochastic matrices vanishing off the grid cells of H. -/
def faceSet (m a b : ℕ) : Set (ℕ → ℝ) :=
  labelSums '' {X : Matrix (Fin (4*m+a+b)) (Fin (4*m+a+b)) ℝ |
    X ∈ doublyStochastic ℝ (Fin (4*m+a+b)) ∧
    ∀ i j, ¬ (ClaudeBridge.Grid (4*m+a+b) (i.val + 1, j.val + 1) ∧
      Tight.InH m a b (i.val + 1, j.val + 1)) → X i j = 0}

theorem labelSums_eq (m a b : ℕ) (X : Matrix (Fin (4*m+a+b)) (Fin (4*m+a+b)) ℝ) :
    labelSums X = ClaudeFiber25.xray m a b X := by
  funext l
  rw [ClaudeFiber25.xray_apply]
  simp only [labelSums, Eighths.hit, ClaudeRank23.cellOf]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  split_ifs <;> simp

theorem permCount_eq {n : ℕ} (τ : Equiv.Perm (Fin n)) : permCount τ = ClaudeFace25.permXray τ := by
  funext l
  simp only [permCount, ClaudeFace25.permXray, Midpoint.Diag, ClaudeBirkhoff24.boardOf, List.map_map]
  rfl

theorem fullFiber_eq (m a b : ℕ) : fullFiber m a b = ClaudeFiber25.Target m a b := by
  ext X
  simp only [fullFiber, ClaudeFiber25.Target, Set.mem_setOf_eq, labelSums_eq]
  exact Iff.rfl

theorem faceSet_eq (m a b : ℕ) : faceSet m a b = ClaudeFiber25.xray m a b '' ClaudeFiber25.DSH m a b := by
  unfold faceSet ClaudeFiber25.DSH
  ext z
  simp only [Set.mem_image, Set.mem_setOf_eq, labelSums_eq, ClaudeRank23.Hcell, ClaudeRank23.cellOf]

theorem hull_eq (n : ℕ) : hull n = convexHull ℝ (Set.range fun τ : Equiv.Perm (Fin n) =>
    ClaudeFace25.permXray τ) := by
  unfold hull
  have e : (fun τ : Equiv.Perm (Fin n) => permCount τ) = fun τ => ClaudeFace25.permXray τ :=
    funext permCount_eq
  rw [e]

/-- Theorem 2, the full fiber: affine dimension fiberCount = 4(m-4)^2+2(m-4)+4+2e. -/
theorem fiber_plain (m a b : ℕ) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    finrank ℝ (vectorSpan ℝ (fullFiber m a b)) = HDim.fiberCount m a b := by
  rw [fullFiber_eq]; exact ClaudeFiber25.affdim_target hm ha hb

/-- Theorem 2, the face: convex, extreme in the hull of all permutation label counts,
    contains the target, affine dimension 2m-5, and inside every such face that contains
    the target (so it is the smallest one). -/
theorem face_plain (m a b : ℕ) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    Convex ℝ (faceSet m a b) ∧ IsExtreme ℝ (hull (4*m+a+b)) (faceSet m a b) ∧
    tgt m a b ∈ faceSet m a b ∧ finrank ℝ (vectorSpan ℝ (faceSet m a b)) = 2*m - 5 ∧
    ∀ F : Set (ℕ → ℝ), Convex ℝ F → IsExtreme ℝ (hull (4*m+a+b)) F → tgt m a b ∈ F →
      faceSet m a b ⊆ F := by
  have tg : tgt m a b = ClaudeFiber25.target m a b := rfl
  rw [faceSet_eq, hull_eq, tg]
  obtain ⟨h1, h2, h3, h4⟩ := ClaudeFace25.face hm ha hb
  refine ⟨h1, h2, h3, h4, fun F hc he ht z hz => ?_⟩
  exact (ClaudeFace25.smallest_face hm ha hb z).mp hz F hc he ht

/-- Order 19: the full fiber has affine dimension 8 and the face 3. -/
theorem order19_plain :
    finrank ℝ (vectorSpan ℝ (fullFiber 4 1 2)) = 8 ∧
    finrank ℝ (vectorSpan ℝ (faceSet 4 1 2)) = 3 := by
  rw [fullFiber_eq, faceSet_eq]; exact ClaudeFiber25.order19

end Check26

#print axioms Check26.fiber_plain
#print axioms Check26.face_plain
#print axioms Check26.order19_plain
