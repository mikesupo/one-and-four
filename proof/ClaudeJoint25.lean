import ClaudeFiber25
import Together

/- Claude | S.A.I.L. Return 25 | One and four, Supplement 05, optional consequence.
   One mixture over ℝ≥0 of total 1 meeting the target in which every allowed permutation
   (all cells in H) has positive weight: Astra's Together.simultaneous applied to
   ClaudeBirkhoff24.participates with W = ℝ≥0, one = 1 and g = division by the number of
   allowed permutations. The list is nonempty: Birkhoff on the positive target matrix gives a
   permutation of positive weight, whose cells are positive entries, hence in H.
   Kept separate from the dimension identities. Lean 4.19.0, Mathlib v4.19.0 (c44e0c8). -/
namespace ClaudeJoint25
open Corners ClaudeBridge Matrix ClaudeRank23 ClaudeDirected23 ClaudePositive24
  ClaudeBirkhoff24 ClaudeFiber25 Weighted Midpoint
open scoped NNReal

set_option autoImplicit false

noncomputable section
open Classical

variable {m a b : Nat}

/-- The allowed permutations: every cell (v+1, σ v + 1) lies in H. -/
def allowed (m a b : Nat) : List (Equiv.Perm (Fin (4*m+a+b))) :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin (4*m+a+b)) =>
    ∀ v, Hcell m a b (cellOf (v, σ v))).toList

theorem mem_allowed (σ : Equiv.Perm (Fin (4*m+a+b))) :
    σ ∈ allowed m a b ↔ ∀ v, Hcell m a b (cellOf (v, σ v)) := by
  simp [allowed]

/-- **Nonemptiness.** Some permutation has all its cells in H. -/
theorem allowed_exists (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    ∃ σ : Equiv.Perm (Fin (4*m+a+b)), ∀ v, Hcell m a b (cellOf (v, σ v)) := by
  obtain ⟨u, -, huD, hpos⟩ := posMatrix hm ha hb
  obtain ⟨d, hd0, hd1, hdu⟩ := exists_eq_sum_perm_of_mem_doublyStochastic huD.1
  obtain ⟨σ, hσ⟩ : ∃ σ, 0 < d σ := by
    by_contra h
    push_neg at h
    have hz : ∑ σ, d σ = 0 := Finset.sum_eq_zero (fun σ _ => le_antisymm (h σ) (hd0 σ))
    rw [hd1] at hz
    exact one_ne_zero hz
  refine ⟨σ, fun v => (hpos v (σ v)).mp ?_⟩
  have e : u v (σ v) = ∑ τ, d τ * (if τ v = σ v then 1 else 0) := by
    rw [← hdu, Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, pm_apply]
  rw [e]
  calc (0:ℝ) < d σ * (if σ v = σ v then (1:ℝ) else 0) := by simpa using hσ
    _ ≤ ∑ τ, d τ * (if τ v = σ v then 1 else 0) :=
      Finset.single_le_sum (f := fun τ => d τ * (if τ v = σ v then (1:ℝ) else 0))
        (fun τ _ => mul_nonneg (hd0 τ) (by split_ifs <;> norm_num)) (Finset.mem_univ σ)

theorem allowed_length (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) : (allowed m a b).length ≠ 0 := by
  obtain ⟨σ, hσ⟩ := allowed_exists hm ha hb
  exact (List.length_pos_of_mem ((mem_allowed σ).mpr hσ)).ne'

/-- **One joint mixture.** A single mixture over ℝ≥0, total 1, meeting the target, in which
    every allowed permutation is a term of positive weight. -/
theorem joint (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    ∃ ts : TermsW ℝ≥0, MixW (4*m+a+b) (Primitive.sorted m a b) ts ∧ Weighted.total ts = 1 ∧
      ∀ σ : Equiv.Perm (Fin (4*m+a+b)), (∀ v, Hcell m a b (cellOf (v, σ v))) →
        Together.occurs (boardOf σ) ts := by
  have hlen := allowed_length hm ha hb
  have hc : ((allowed m a b).length : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hlen
  have each : ∀ p ∈ allowed m a b, ∃ ts : TermsW ℝ≥0,
      MixW (4*m+a+b) (Primitive.sorted m a b) ts ∧ Weighted.total ts = 1 ∧
        Together.occurs (boardOf p) ts := by
    intro p hp
    obtain ⟨ts, h, ht, -, r, hr, hb', hp'⟩ := participates hm ha hb p ((mem_allowed p).mp hp)
    exact ⟨ts, h, ht, r, hr, hb', hp'⟩
  obtain ⟨ts, h, ht, hall⟩ := Together.simultaneous (1 : ℝ≥0) boardOf (allowed m a b) each
    (fun x => x / ((allowed m a b).length : ℝ≥0)) (zero_div _) (fun u v => add_div u v _)
    (fun u hu => div_ne_zero hu hc)
    (by simp only; rw [ClaudeNNReal.times_eq, mul_one, div_self hc])
  exact ⟨ts, h, ht, fun σ hσ => hall σ ((mem_allowed σ).mpr hσ)⟩

#print axioms ClaudeJoint25.allowed_exists
#print axioms ClaudeJoint25.joint

end
end ClaudeJoint25
