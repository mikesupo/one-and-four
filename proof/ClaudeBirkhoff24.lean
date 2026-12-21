import Mathlib.Analysis.Convex.Birkhoff
import ClaudePositive24

/- Claude | S.A.I.L. Return 24 | One and four, Supplement 04.
   Participation of every permutation inside H, for every family member, from the one-step
   positive point (ClaudePositive24.positive) and Mathlib's Birkhoff theorem
   (exists_eq_sum_perm_of_mem_doublyStochastic). Lean 4.19.0, Mathlib v4.19.0 (c44e0c8).
   Remove a small multiple ε of the permutation matrix of σ from the positive point X,
   rescale the remainder by 1/(1-ε): it is doubly stochastic (its label sums are not the
   target's, and nothing here claims they are). Birkhoff writes it as a convex combination
   of permutation matrices; adding ε back on σ gives a convex combination equal to X, whose
   label sums are the target's. The result is stated in Astra's Weighted.MixW over ℝ≥0.
   participates_iff adds the forward direction from Astra's Tight.tight: a permutation is a
   term of positive weight in some mixture meeting the target iff all its cells lie in H. -/

set_option autoImplicit false

open scoped NNReal
namespace ClaudeBirkhoff24
open Corners ClaudeBridge Matrix ClaudeRank23 ClaudeDirected23 ClaudePositive24 Weighted Midpoint

noncomputable section
open Classical

variable {m a b : Nat}

/-- The board (list of cells, 1-based) of a permutation of Fin n. -/
def boardOf {n : Nat} (τ : Equiv.Perm (Fin n)) : Cells :=
  (List.finRange n).map fun v => (v.val + 1, (τ v).val + 1)

theorem pm_apply {n : Nat} (τ : Equiv.Perm (Fin n)) (i j : Fin n) :
    τ.permMatrix ℝ i j = if τ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

theorem finRange_succ (n : Nat) :
    (List.finRange n).map (fun v : Fin n => v.val + 1) = List.range' 1 n := by
  have e : (fun v : Fin n => v.val + 1) = (fun x => x + 1) ∘ Fin.val := rfl
  rw [e, ← List.map_map, List.map_coe_finRange, List.range'_eq_map_range]
  apply List.map_congr_left
  intro x _
  omega

theorem permBoard {n : Nat} (τ : Equiv.Perm (Fin n)) : PermBoard n (boardOf τ) := by
  constructor
  · rw [boardOf, List.map_map]
    exact (finRange_succ n).symm ▸ List.Perm.refl _
  · rw [boardOf, List.map_map]
    have e : (Prod.snd ∘ fun v : Fin n => (v.val + 1, (τ v).val + 1)) =
        (fun v : Fin n => v.val + 1) ∘ τ := rfl
    rw [e, ← List.map_map, ← finRange_succ n]
    exact (τ.map_finRange_perm).map _

theorem count_board {n : Nat} (τ : Equiv.Perm (Fin n)) (l : Nat) :
    (((Diag (boardOf τ)).count l : ℕ) : ℝ) =
      ∑ v : Fin n, ((Eighths.hit l (label (cellOf (v, τ v))) : ℕ) : ℝ) := by
  have h := (Midpoint.hitMap (boardOf τ) label l).symm
  unfold Diag
  rw [h]
  unfold Eighths.linear boardOf
  rw [List.map_map, Nat.cast_list_sum, List.map_map, Fin.sum_univ_def]
  rfl

/-- Row, column and label sums of a real matrix on Fin n × Fin n, read from ScaledR. -/
theorem rowSum {n : Nat} {xs : List Nat} {X : Nat → Nat → ℝ} (h : ScaledR n xs X) (v : Fin n) :
    ∑ u : Fin n, X (v.val+1) (u.val+1) = 1 := by
  have e := h.1 (v.val+1)
  rw [rsum_fin, Fintype.sum_prod_type] at e
  have c1 : (List.range' 1 n).count (v.val+1) = 1 :=
    List.count_eq_one_of_mem (List.nodup_range' 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rw [c1, Nat.cast_one, Finset.sum_eq_single v] at e
  · rw [← e]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    simp [cellOf, Eighths.hit]
  · intro w _ hw
    refine Finset.sum_eq_zero (fun u _ => ?_)
    have h2 : (w : ℕ) ≠ (v : ℕ) := fun h' => hw (Fin.ext h')
    simp [cellOf, Eighths.hit, h2]
  · simp

theorem colSum {n : Nat} {xs : List Nat} {X : Nat → Nat → ℝ} (h : ScaledR n xs X) (u : Fin n) :
    ∑ v : Fin n, X (v.val+1) (u.val+1) = 1 := by
  have e := h.2.1 (u.val+1)
  rw [rsum_fin, Fintype.sum_prod_type_right] at e
  have c1 : (List.range' 1 n).count (u.val+1) = 1 :=
    List.count_eq_one_of_mem (List.nodup_range' 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rw [c1, Nat.cast_one, Finset.sum_eq_single u] at e
  · rw [← e]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    simp [cellOf, Eighths.hit]
  · intro w _ hw
    refine Finset.sum_eq_zero (fun v _ => ?_)
    have h2 : (w : ℕ) ≠ (u : ℕ) := fun h' => hw (Fin.ext h')
    simp [cellOf, Eighths.hit, h2]
  · simp

theorem labelSum {n : Nat} {xs : List Nat} {X : Nat → Nat → ℝ} (h : ScaledR n xs X) (l : Nat) :
    ∑ v : Fin n, ∑ u : Fin n, X (v.val+1) (u.val+1) *
      ((Eighths.hit l (label (cellOf (v, u))) : ℕ) : ℝ) = (xs.count l : ℝ) := by
  have e := h.2.2 l
  rw [rsum_fin, Fintype.sum_prod_type] at e
  exact e

/-- The positive point as a matrix on Fin n. -/
theorem matrixPoint (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    ∃ Xm : Matrix (Fin (4*m+a+b)) (Fin (4*m+a+b)) ℝ,
      (∀ v u, 0 ≤ Xm v u) ∧ (∀ v u, 0 < Xm v u ↔ Hcell m a b (cellOf (v, u))) ∧
      (∀ v, ∑ u, Xm v u = 1) ∧ (∀ u, ∑ v, Xm v u = 1) ∧
      (∀ l, ∑ v, ∑ u, Xm v u * ((Eighths.hit l (label (cellOf (v, u))) : ℕ) : ℝ) =
        ((Primitive.sorted m a b).count l : ℝ)) := by
  obtain ⟨t, -, -, X, hS, hnn, hpos, -⟩ := positive hm ha hb
  refine ⟨fun v u => X (v.val+1) (u.val+1), fun v u => hnn _ _, fun v u => hpos _ _,
    rowSum hS, colSum hS, labelSum hS⟩

/-- **Participation.** Every permutation whose cells all lie in H is a term of positive
    weight in a mixture over ℝ≥0 of total 1 that meets the target (Weighted.MixW with
    Primitive.sorted m a b); every listed board is a permutation board and every term of
    positive weight lies inside H. -/
theorem participates (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (σ : Equiv.Perm (Fin (4*m+a+b))) (hσ : ∀ v, Hcell m a b (cellOf (v, σ v))) :
    ∃ ts : TermsW ℝ≥0, MixW (4*m+a+b) (Primitive.sorted m a b) ts ∧ Weighted.total ts = 1 ∧
      (∀ r ∈ ts, ∃ τ : Equiv.Perm (Fin (4*m+a+b)), r.2 = boardOf τ ∧
        (r.1 ≠ 0 → ∀ v, Hcell m a b (cellOf (v, τ v)))) ∧
      ∃ r ∈ ts, r.2 = boardOf σ ∧ r.1 ≠ 0 := by
  obtain ⟨Xm, hnn, hpos, hrow, hcol, hlab⟩ := matrixPoint hm ha hb
  haveI : NeZero (4*m+a+b) := ⟨by omega⟩
  -- the smallest entry of X on the cells of σ
  obtain ⟨v0, -, hv0⟩ := Finset.exists_min_image Finset.univ (fun v => Xm v (σ v)) Finset.univ_nonempty
  have hμ : 0 < Xm v0 (σ v0) := (hpos _ _).mpr (hσ v0)
  have hμ1 : Xm v0 (σ v0) ≤ 1 := by
    rw [← hrow v0]
    exact Finset.single_le_sum (fun u _ => hnn v0 u) (Finset.mem_univ (σ v0))
  set ε : ℝ := Xm v0 (σ v0) / 2 with hεdef
  have hε0 : 0 < ε := by linarith
  have hε1 : ε < 1 := by linarith
  have hεv : ∀ v, ε < Xm v (σ v) := fun v => by
    have := hv0 v (Finset.mem_univ v); linarith
  have hne : (1:ℝ) - ε ≠ 0 := (by linarith : (0:ℝ) < 1 - ε).ne'
  -- the doubly stochastic remainder
  let R : Matrix (Fin (4*m+a+b)) (Fin (4*m+a+b)) ℝ :=
    fun i j => (Xm i j - ε * (if σ i = j then 1 else 0)) / (1 - ε)
  have hR : R ∈ doublyStochastic ℝ (Fin (4*m+a+b)) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · apply div_nonneg _ (by linarith)
      by_cases h : σ i = j
      · subst h; simp only [if_true, mul_one]; linarith [hεv i]
      · simp only [h, if_false, mul_zero, sub_zero]; exact hnn i j
    · simp only [R, div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _), hrow i, mul_one, mul_inv_cancel₀ hne]
    · simp only [R]
      have e : ∀ i, (if σ i = j then (1:ℝ) else 0) = if σ.symm j = i then 1 else 0 := by
        intro i
        by_cases h : σ i = j
        · rw [if_pos h, if_pos (by rw [← h]; simp)]
        · rw [if_neg h, if_neg (by intro h'; apply h; rw [← h']; simp)]
      simp only [e, div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _), hcol j, mul_one, mul_inv_cancel₀ hne]
  obtain ⟨d, hd0, hd1, hdR⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hR
  -- the weights
  let c : Equiv.Perm (Fin (4*m+a+b)) → ℝ := fun τ => (1 - ε) * d τ + if τ = σ then ε else 0
  have hc0 : ∀ τ, 0 ≤ c τ := by
    intro τ
    have := hd0 τ
    have h1 : 0 ≤ (1 - ε) * d τ := mul_nonneg (by linarith) this
    by_cases h : τ = σ
    · rw [h] at h1; simp only [c, h, if_true]; linarith
    · simp only [c, h, if_false]; linarith
  have hcsum : ∑ τ, c τ = 1 := by
    simp only [c]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd1, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _)]
    ring
  have hcσ : 0 < c σ := by
    have h1 : 0 ≤ (1 - ε) * d σ := mul_nonneg (by linarith) (hd0 σ)
    simp only [c, if_true]; linarith
  -- X is the mixture
  have hX : ∀ i j, Xm i j = ∑ τ, c τ * (if τ i = j then 1 else 0) := by
    intro i j
    have e := congrFun (congrFun hdR i) j
    rw [Matrix.sum_apply] at e
    simp only [Matrix.smul_apply, smul_eq_mul, pm_apply] at e
    have e2 : ∑ τ, c τ * (if τ i = j then (1:ℝ) else 0) =
        (1 - ε) * ∑ τ, d τ * (if τ i = j then (1:ℝ) else 0) + ε * (if σ i = j then 1 else 0) := by
      simp only [c, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      congr 1
      rw [Finset.sum_eq_single σ]
      · simp
      · intro τ _ h; simp [h]
      · simp
    rw [e2, e]
    simp only [R]
    generalize (if σ i = j then (1:ℝ) else 0) = s
    field_simp
  -- the terms
  let ts : TermsW ℝ≥0 := (Finset.univ : Finset (Equiv.Perm (Fin (4*m+a+b)))).toList.map
    fun τ => ((⟨c τ, hc0 τ⟩ : ℝ≥0), boardOf τ)
  have sumTs : ∀ f : ℝ≥0 × Cells → ℝ,
      (ts.map f).sum = ∑ τ, f ((⟨c τ, hc0 τ⟩ : ℝ≥0), boardOf τ) := by
    intro f
    simp only [ts, List.map_map]
    exact Finset.sum_map_toList _ _
  have htot : (ts.map fun r => (r.1 : ℝ)).sum = 1 := by
    rw [sumTs]; simpa using hcsum
  refine ⟨ts, ?_, ?_, ?_, ?_⟩
  · rw [ClaudeNNReal.mixW_real]
    refine ⟨fun r hr => ?_, fun l => ?_⟩
    · obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hr
      exact permBoard τ
    · rw [htot, one_mul, sumTs, ← hlab l]
      simp only [count_board]
      -- Σ_τ (Σ_v hit(τ)) * c τ = Σ_v Σ_u X v u * hit
      simp only [hX, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      rw [Finset.sum_eq_single (τ v)]
      · simp [mul_comm]
      · intro u _ hu; simp [Ne.symm hu]
      · simp
  · rw [← NNReal.coe_inj, ClaudeNNReal.total_real, htot]; rfl
  · intro r hr
    obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hr
    refine ⟨τ, rfl, fun hne v => ?_⟩
    have hcτ : 0 < c τ := lt_of_le_of_ne (hc0 τ) (fun h => hne (by ext; exact h.symm))
    rw [← hpos, hX]
    calc 0 < c τ * (if τ v = τ v then (1:ℝ) else 0) := by simpa using hcτ
      _ ≤ ∑ ρ, c ρ * (if ρ v = τ v then 1 else 0) :=
        Finset.single_le_sum (f := fun ρ => c ρ * (if ρ v = τ v then (1:ℝ) else 0))
          (fun ρ _ => mul_nonneg (hc0 ρ) (by split_ifs <;> norm_num)) (Finset.mem_univ τ)
  · refine ⟨((⟨c σ, hc0 σ⟩ : ℝ≥0), boardOf σ), ?_, rfl, ?_⟩
    · exact List.mem_map.mpr ⟨σ, Finset.mem_toList.mpr (Finset.mem_univ σ), rfl⟩
    · intro h
      have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
      simp only [NNReal.coe_mk, NNReal.coe_zero] at this
      linarith

/-- **Participants are exactly the permutations inside H.** The forward direction is
    Astra's Tight.tight (Section 5.1 prices) at ℝ≥0; the reverse is `participates`. -/
theorem participates_iff (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (σ : Equiv.Perm (Fin (4*m+a+b))) :
    (∃ ts : TermsW ℝ≥0, MixW (4*m+a+b) (Primitive.sorted m a b) ts ∧
      ∃ r ∈ ts, r.2 = boardOf σ ∧ r.1 ≠ 0) ↔
    ∀ v, Hcell m a b (cellOf (v, σ v)) := by
  constructor
  · rintro ⟨ts, h, r, hr, hb', hp⟩ v
    have he : cellOf (v, σ v) ∈ r.2 := by
      rw [hb', boardOf]
      exact List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
    refine ⟨?_, (Tight.tight hm ha hb h r hr hp _ he).2⟩
    simp only [Grid, cellOf]
    omega
  · intro hσ
    obtain ⟨ts, h, -, -, r, hr, hb', hp⟩ := participates hm ha hb σ hσ
    exact ⟨ts, h, r, hr, hb', hp⟩

#print axioms ClaudeBirkhoff24.permBoard
#print axioms ClaudeBirkhoff24.matrixPoint
#print axioms ClaudeBirkhoff24.participates
#print axioms ClaudeBirkhoff24.participates_iff

end
end ClaudeBirkhoff24
