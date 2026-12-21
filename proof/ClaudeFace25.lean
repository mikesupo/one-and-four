import ClaudeFiber25
import ProjectFace
import Mathlib.Analysis.Convex.Extreme

/- Claude | S.A.I.L. Return 25 | One and four, Supplement 05, Theorem 2 (Section 6.4), part 3.
   The smallest face. Astra's ProjectFace.Data instantiated with A = all n×n doubly stochastic
   matrices, S = those vanishing outside H, f = the full X-ray map, u = the positive target
   matrix, T = the open interval (0,1) and both segments t*x + (1-t)*y. ProjectFace.Face with
   these segments is shown equal to Mathlib's convex face (Convex and IsExtreme), and the X-ray
   image of the doubly stochastic matrices is the convex hull of the permutation X-rays
   (Mathlib's Birkhoff theorem). No claim that linear images of faces are faces is used.
   Lean 4.19.0, Mathlib v4.19.0 (c44e0c8). -/
namespace ClaudeFace25
open Corners ClaudeBridge Module Matrix ClaudeRank23 ClaudeDirected23 ClaudePositive24
  ClaudeBirkhoff24 ClaudeKernel25 ClaudeFiber25

set_option autoImplicit false

noncomputable section
open Classical

variable {m a b : Nat}

/-! ## 1. Segments over the open interval, and faces -/

/-- The open interval (0,1). -/
abbrev Open01 := {t : ℝ // 0 < t ∧ t < 1}

/-- The segment map t*x + (1-t)*y. -/
def seg {E : Type} [AddCommGroup E] [Module ℝ E] (t : Open01) (x y : E) : E :=
  (t : ℝ) • x + (1 - (t : ℝ)) • y

/-- **ProjectFace.Face with open-interval segments is exactly a convex face:**
    F is convex and an extreme subset of A (Mathlib's IsExtreme). -/
theorem face_iff {E : Type} [AddCommGroup E] [Module ℝ E] (A F : Set E) :
    ProjectFace.Face (seg (E := E)) (· ∈ A) (· ∈ F) ↔ Convex ℝ F ∧ IsExtreme ℝ A F := by
  constructor
  · rintro ⟨hFA, hseg, hext⟩
    refine ⟨convex_iff_openSegment_subset.mpr ?_, fun x hx => hFA x hx, ?_⟩
    · rintro x hx y hy z ⟨s, t, hs, ht, hst, rfl⟩
      have h := hseg ⟨s, hs, by linarith⟩ x y hx hy
      have e : (1:ℝ) - s = t := by linarith
      simpa only [seg, e] using h
    · rintro x hx y hy z hz ⟨s, t, hs, ht, hst, rfl⟩
      have e : (1:ℝ) - s = t := by linarith
      apply hext ⟨s, hs, by linarith⟩ x y hx hy
      simpa only [seg, e] using hz
  · rintro ⟨hconv, hFA, hext⟩
    refine ⟨fun x hx => hFA hx, fun t x y hx hy => ?_, fun t x y hx hy hz => ?_⟩
    · exact hconv hx hy t.2.1.le (by linarith [t.2.2]) (by ring)
    · exact hext hx hy hz ⟨t, 1 - t, t.2.1, by linarith [t.2.2], by ring, rfl⟩

/-! ## 2. ProjectFace.Data for the X-ray map -/

theorem entry_le_one {n : Nat} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ doublyStochastic ℝ (Fin n)) (i j : Fin n) : X i j ≤ 1 := by
  rw [mem_doublyStochastic_iff_sum] at hX
  rw [← hX.2.1 i]
  exact Finset.single_le_sum (fun j _ => hX.1 i j) (Finset.mem_univ j)

theorem entry_nonneg {n : Nat} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ doublyStochastic ℝ (Fin n)) (i j : Fin n) : 0 ≤ X i j :=
  ((mem_doublyStochastic_iff_sum).mp hX).1 i j

theorem seg_apply {n : Nat} (t : Open01) (x y : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    seg t x y i j = (t : ℝ) * x i j + (1 - (t : ℝ)) * y i j := by
  simp [seg]

/-- Astra's ProjectFace.Data, instantiated. -/
theorem data (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) {u : Mat m a b}
    (hu : u ∈ Target m a b) (huD : u ∈ DSH m a b)
    (hpos : ∀ i j, 0 < u i j ↔ Hcell m a b (cellOf (i, j))) :
    ProjectFace.Data (seg (E := Mat m a b)) (seg (E := ℕ → ℝ))
      (· ∈ doublyStochastic ℝ (Fin (4*m+a+b))) (· ∈ DSH m a b) (xray m a b) u where
  convex t x y hx hy := convex_doublyStochastic hx hy t.2.1.le (by linarith [t.2.2]) (by ring)
  affine t x y _ _ := by
    simp only [seg, map_add, map_smul]
  support := by
    refine ⟨fun x hx => hx.1, fun t x y hx hy => ?_, fun t x y hx hy hz => ?_⟩
    · refine ⟨convex_doublyStochastic hx.1 hy.1 t.2.1.le (by linarith [t.2.2]) (by ring),
        fun i j h => ?_⟩
      have e : seg t x y i j = (t : ℝ) * x i j + (1 - (t : ℝ)) * y i j := seg_apply t x y i j
      rw [e, hx.2 i j h, hy.2 i j h]
      ring
    · have zero : ∀ i j, ¬ Hcell m a b (cellOf (i, j)) → x i j = 0 ∧ y i j = 0 := by
        intro i j h
        have hz' := hz.2 i j h
        rw [seg_apply] at hz'
        have h0 := entry_nonneg hx i j
        have h1 := entry_nonneg hy i j
        have ht := t.2.1
        have ht1 := t.2.2
        have hA : (t : ℝ) * x i j = 0 := by
          nlinarith [mul_nonneg ht.le h0, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - t) h1]
        have hB : (1 - (t : ℝ)) * y i j = 0 := by linarith
        exact ⟨(mul_eq_zero.mp hA).resolve_left ht.ne',
          (mul_eq_zero.mp hB).resolve_left (by linarith)⟩
      exact ⟨⟨hx, fun i j h => (zero i j h).1⟩, ⟨hy, fun i j h => (zero i j h).2⟩⟩
  point := huD
  fiber x hx hfx := ⟨hx, vanish hm ha hb ⟨hx, hfx.trans hu.2⟩⟩
  reach x hx := by
    obtain ⟨hxds, hx0⟩ := hx
    have hxs := (mem_doublyStochastic_iff_sum).mp hxds
    have hus := (mem_doublyStochastic_iff_sum).mp huD.1
    let g : Fin (4*m+a+b) × Fin (4*m+a+b) → ℝ := fun p =>
      if Hcell m a b (cellOf p) then u p.1 p.2 else 1
    haveI : Nonempty (Fin (4*m+a+b) × Fin (4*m+a+b)) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    obtain ⟨p0, -, hp0⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
    have hg : ∀ p, 0 < g p := by
      intro p
      simp only [g]
      split_ifs with h
      · exact (hpos p.1 p.2).mpr h
      · exact one_pos
    have hg1 : ∀ p, g p ≤ 1 := by
      intro p
      simp only [g]
      split_ifs
      · exact entry_le_one huD.1 _ _
      · exact le_refl 1
    have hμ := hg p0
    have hμ1 := hg1 p0
    set μ := g p0 with hμdef
    have hne : (1:ℝ) - μ/2 ≠ 0 := by intro h; linarith
    refine ⟨⟨μ/2, by linarith, by linarith⟩, (1 - μ/2)⁻¹ • (u - (μ/2) • x), ?_, ?_⟩
    · rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
      · simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        apply mul_nonneg (inv_nonneg.mpr (by linarith))
        by_cases h : Hcell m a b (cellOf (i, j))
        · have h1 : μ ≤ u i j := by
            have := hp0 (i, j) (Finset.mem_univ _)
            simp only [g, if_pos h] at this
            exact this
          have h2 := entry_le_one hxds i j
          nlinarith
        · rw [hx0 i j h, huD.2 i j h]
          simp
      · simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hus.2.1 i, hxs.2.1 i,
          mul_one, inv_mul_cancel₀ hne]
      · simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hus.2.2 j, hxs.2.2 j,
          mul_one, inv_mul_cancel₀ hne]
    · show (μ/2) • x + (1 - μ/2) • ((1 - μ/2)⁻¹ • (u - (μ/2) • x)) = u
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
      abel

/-! ## 3. The X-ray polytope is the convex hull of the permutation X-rays (Birkhoff) -/

/-- The X-ray of the permutation board of τ: label l counted on the cells (v+1, τ v + 1). -/
def permXray {n : Nat} (τ : Equiv.Perm (Fin n)) : ℕ → ℝ :=
  fun l => (((Midpoint.Diag (boardOf τ)).count l : ℕ) : ℝ)

/-- **xray(all doubly stochastic matrices) = convex hull of the permutation X-rays.** -/
theorem xray_ds_eq_hull :
    xray m a b '' (doublyStochastic ℝ (Fin (4*m+a+b)) : Set (Mat m a b)) =
      convexHull ℝ (Set.range fun τ : Equiv.Perm (Fin (4*m+a+b)) => permXray τ) := by
  rw [doublyStochastic_eq_convexHull_permMatrix, LinearMap.image_convexHull]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
    exact ⟨σ, funext fun l => (xray_perm σ l).symm⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨_, ⟨σ, rfl⟩, funext fun l => xray_perm σ l⟩

/-! ## 4. The smallest face -/

/-- **Smallest face (segment form).** z is the X-ray of a doubly stochastic matrix supported on H
    iff z lies in every ProjectFace.Face of xray(doubly stochastic) that contains the target. -/
theorem smallest_seg (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (z : ℕ → ℝ) :
    z ∈ xray m a b '' DSH m a b ↔
      ∀ F : (ℕ → ℝ) → Prop,
        ProjectFace.Face (seg (E := ℕ → ℝ))
          (ProjectFace.image (xray m a b) (· ∈ doublyStochastic ℝ (Fin (4*m+a+b)))) F →
        F (target m a b) → F z := by
  obtain ⟨u, hu, huD, hpos⟩ := posMatrix hm ha hb
  have h := ProjectFace.smallest (data hm ha hb hu huD hpos) z
  rw [hu.2] at h
  exact h

/-- **Smallest face (convex form).** The X-rays of the doubly stochastic matrices supported on H
    are exactly the points in every convex extreme subset (face) of the convex hull of the
    permutation X-rays that contains the target X-ray. -/
theorem smallest_face (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (z : ℕ → ℝ) :
    z ∈ xray m a b '' DSH m a b ↔
      ∀ F : Set (ℕ → ℝ), Convex ℝ F →
        IsExtreme ℝ (convexHull ℝ (Set.range fun τ : Equiv.Perm (Fin (4*m+a+b)) =>
          permXray τ)) F →
        target m a b ∈ F → z ∈ F := by
  rw [smallest_seg hm ha hb, ← xray_ds_eq_hull]
  constructor
  · intro h F hc he ht
    exact h (· ∈ F) ((face_iff _ F).mpr ⟨hc, he⟩) ht
  · intro h F hF ht
    have hF' : ProjectFace.Face (seg (E := ℕ → ℝ))
        (· ∈ xray m a b '' (doublyStochastic ℝ (Fin (4*m+a+b)) : Set (Mat m a b)))
        (· ∈ {y | F y}) := hF
    obtain ⟨hc, he⟩ := (face_iff _ _).mp hF'
    exact h {y | F y} hc he ht

/-- **The face itself.** xray(DSH) is convex, an extreme subset of the permutation-X-ray hull,
    contains the target X-ray, and has affine dimension 2m-5. -/
theorem face (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    Convex ℝ (xray m a b '' DSH m a b) ∧
    IsExtreme ℝ (convexHull ℝ (Set.range fun τ : Equiv.Perm (Fin (4*m+a+b)) => permXray τ))
      (xray m a b '' DSH m a b) ∧
    target m a b ∈ xray m a b '' DSH m a b ∧
    finrank ℝ (vectorSpan ℝ (xray m a b '' DSH m a b)) = 2*m - 5 := by
  obtain ⟨u, hu, huD, hpos⟩ := posMatrix hm ha hb
  have h := ProjectFace.imageFace (data hm ha hb hu huD hpos)
  have h' : ProjectFace.Face (seg (E := ℕ → ℝ))
      (· ∈ xray m a b '' (doublyStochastic ℝ (Fin (4*m+a+b)) : Set (Mat m a b)))
      (· ∈ xray m a b '' DSH m a b) := h
  obtain ⟨hc, he⟩ := (face_iff _ _).mp h'
  rw [xray_ds_eq_hull] at he
  exact ⟨hc, he, ⟨u, huD, hu.2⟩, affdim_face hm ha hb⟩

/-- Every point of the face has a preimage in DSH only: a doubly stochastic matrix whose X-ray
    lies in xray(DSH) vanishes outside H (ProjectFace.saturated). -/
theorem saturated (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) {X : Mat m a b}
    (hX : X ∈ doublyStochastic ℝ (Fin (4*m+a+b))) (hz : xray m a b X ∈ xray m a b '' DSH m a b) :
    X ∈ DSH m a b := by
  obtain ⟨u, hu, huD, hpos⟩ := posMatrix hm ha hb
  exact ProjectFace.saturated (data hm ha hb hu huD hpos) hX hz

#print axioms ClaudeFace25.face_iff
#print axioms ClaudeFace25.data
#print axioms ClaudeFace25.xray_ds_eq_hull
#print axioms ClaudeFace25.smallest_seg
#print axioms ClaudeFace25.smallest_face
#print axioms ClaudeFace25.face
#print axioms ClaudeFace25.saturated

end
end ClaudeFace25
