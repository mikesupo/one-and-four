import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import ClaudeFloor24
import Profile19

/- Claude | S.A.I.L. Return 26 | One and four, Supplement 06 (Optimal19 section 1 only).
   Lean 4.19.0, Mathlib v4.19.0 (c44e0c8). Order 19, (m,a,b) = (4,1,2), target z.
   Board k (one-based, Roster19.roster order) is bd (k-1); Fin index i stands for board i+1.
   Contents:
   1. bd, cnt, and the aggregate identity for any reordering-invariant board function.
   2. massVec ts (the 40 aggregate masses of a mixture) and the bridge achievable_iff:
      a vector is the mass vector of some total-one mixture meeting the target
      (repeats, any cell order, zero terms allowed) iff it is nonnegative, sums to 1 and
      meets every label equation sum_i v_i cnt_i(l) = z(l), for every natural l.
   3. Optimal v (achievable with every mass >= 3/164); optimal_iff_maximin (it is the
      maximin optimum, via ClaudeFloor24.best); optimal_iff_desc (necessity via
      ClaudeFloor24.equality, sufficiency checked on all labels).
   4. fixed_iff and fixed_card: exactly 34 coordinates are the same in every optimum,
      the other six vary; push_eq and histLaw: the histogram law is the same for every optimum.
   5. affdim_opt: the optimal set has affine dimension 4 (finrank of its vectorSpan). -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

open scoped NNReal BigOperators
namespace ClaudeOptimal26
open Weighted Midpoint Corners Mixtures Boundary19 Roster19 Balance19 ClaudeNNReal ClaudeFloor24

/-! ## 1. The 40 boards and the aggregate identity -/

/-- Board i+1 of the roster. -/
def bd (i : Fin 40) : Cells := roster.get (Fin.cast size.symm i)

theorem ofFn_bd : List.ofFn bd = roster := by decide +kernel

/-- The one-based IDs of Profile19 and of the note. -/
theorem board_eq : ∀ i : Fin 40, Profile19.board (i.val + 1) = bd i := by decide +kernel

theorem bd_mem (i : Fin 40) : bd i ∈ roster := by
  rw [← ofFn_bd]; exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem mem_roster {p : Cells} (hp : p ∈ roster) : ∃ i, bd i = p := by
  rw [← ofFn_bd] at hp; exact List.mem_ofFn.mp hp

/-- Distinct indices are different boards, even up to reordering of cells. -/
theorem perm_eq : ∀ i j : Fin 40, (bd i).Perm (bd j) → i = j := by decide +kernel

theorem sum_bd (f : Cells → ℝ) : ∑ i : Fin 40, f (bd i) = (roster.map f).sum := by
  rw [← List.sum_ofFn, ← ofFn_bd, List.map_ofFn]
  rfl

theorem single' (g : Cells → ℝ) (hg : ∀ p q : Cells, p.Perm q → g p = g q)
    (r : ℝ≥0 × Cells) (hup : r.1 ≠ 0 → ∃ q ∈ roster, r.2.Perm q) :
    (roster.map fun p => g p * (if r.2.Perm p then (r.1 : ℝ) else 0)).sum = g r.2 * (r.1 : ℝ) := by
  by_cases h0 : r.1 = 0
  · simp [h0]
  · obtain ⟨q, hq, hrq⟩ := hup h0
    have step : (roster.map fun p => g p * (if r.2.Perm p then (r.1 : ℝ) else 0)) =
        roster.map fun p => if decide (q.Perm p) then g r.2 * (r.1 : ℝ) else 0 := by
      apply List.map_congr_left
      intro p _
      by_cases hp : r.2.Perm p
      · have hqp : q.Perm p := hrq.symm.trans hp
        simp [hp, hqp, hg _ _ hp]
      · have hqp : ¬ q.Perm p := fun h' => hp (hrq.trans h')
        simp [hp, hqp]
    rw [step, sum_ite, uniq q hq]
    simp

/-- For any g that ignores the order of cells: summing g times aggregate mass over the 40
    boards equals summing g times weight over the terms of the mixture. -/
theorem aggregate (g : Cells → ℝ) (hg : ∀ p q : Cells, p.Perm q → g p = g q)
    (ts : TermsW ℝ≥0) (hup : ∀ r ∈ ts, r.1 ≠ 0 → ∃ q ∈ roster, r.2.Perm q) :
    (roster.map fun p => g p * mass p ts).sum = (ts.map fun r => g r.2 * (r.1 : ℝ)).sum := by
  induction ts with
  | nil => simp [mass]
  | cons r rs ih =>
    have e : (roster.map fun p => g p * mass p (r :: rs)) =
        roster.map fun p => g p * (if r.2.Perm p then (r.1 : ℝ) else 0) + g p * mass p rs := by
      apply List.map_congr_left; intro p _; rw [mass_cons, mul_add]
    rw [e, List.sum_map_add, single' g hg r (hup r List.mem_cons_self),
      ih (fun s hs => hup s (List.mem_cons_of_mem _ hs))]
    simp

/-! ## 2. Mass vectors and the bridge to mixtures -/

def cnt (i : Fin 40) (l : ℕ) : ℕ := (Diag (bd i)).count l

/-- The 40 aggregate masses of a mixture, in roster order. -/
def massVec (ts : TermsW ℝ≥0) : Fin 40 → ℝ := fun i => mass (bd i) ts

theorem mass_nonneg (p : Cells) (ts : TermsW ℝ≥0) : 0 ≤ mass p ts := by
  unfold mass
  apply List.sum_nonneg
  intro x hx
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
  exact NNReal.coe_nonneg _

theorem mass_eq (p : Cells) (ts : TermsW ℝ≥0) :
    mass p ts = (ts.map fun r => if r.2.Perm p then (r.1 : ℝ) else 0).sum := by
  induction ts with
  | nil => simp [mass]
  | cons r rs ih => rw [mass_cons, ih]; simp

/-- Repeats, reorderings and zero terms: what the mass vector ignores. -/
theorem massVec_append (ts ts' : TermsW ℝ≥0) : massVec (ts ++ ts') = massVec ts + massVec ts' := by
  funext i
  simp [massVec, mass_eq, List.map_append, List.sum_append]

theorem massVec_reorder (a : ℝ≥0) (p q : Cells) (hpq : p.Perm q) (ts : TermsW ℝ≥0) :
    massVec ((a, p) :: ts) = massVec ((a, q) :: ts) := by
  funext i
  simp only [massVec, mass_cons]
  have : p.Perm (bd i) ↔ q.Perm (bd i) := ⟨fun h => hpq.symm.trans h, fun h => hpq.trans h⟩
  by_cases h : p.Perm (bd i)
  · simp [h, this.mp h]
  · simp [h, mt this.mpr h]

theorem massVec_split (a b : ℝ≥0) (p : Cells) (ts : TermsW ℝ≥0) :
    massVec ((a + b, p) :: ts) = massVec ((a, p) :: (b, p) :: ts) := by
  funext i
  simp only [massVec, mass_cons]
  by_cases h : p.Perm (bd i)
  · simp [h]; ring
  · simp [h]

theorem massVec_zero (p : Cells) (ts : TermsW ℝ≥0) : massVec ((0, p) :: ts) = massVec ts := by
  funext i
  simp [massVec, mass_cons]

/-- The 40-coordinate description: nonnegative, total one, every label equation. -/
def Feasible (v : Fin 40 → ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧ ∀ l : ℕ, ∑ i, v i * (cnt i l : ℝ) = (z.count l : ℝ)

/-- v is the mass vector of some total-one mixture meeting the target. -/
def Achievable (v : Fin 40 → ℝ) : Prop :=
  ∃ ts : TermsW ℝ≥0, MixW 19 z ts ∧ total ts = 1 ∧ massVec ts = v

theorem count_perm (l : ℕ) (p q : Cells) (h : p.Perm q) :
    (((Diag p).count l : ℕ) : ℝ) = (((Diag q).count l : ℕ) : ℝ) := by
  unfold Diag; rw [(h.map label).count_eq]

theorem feasible_of_mix {ts : TermsW ℝ≥0} (h : MixW 19 z ts) (ht : total ts = 1) :
    Feasible (massVec ts) := by
  have hup : ∀ r ∈ ts, r.1 ≠ 0 → ∃ q ∈ roster, r.2.Perm q := fun r hr hp => upper h r hr hp
  have hT : (ts.map fun r => (r.1 : ℝ)).sum = 1 := by rw [← total_real, ht]; simp
  obtain ⟨_, hlab⟩ := (mixW_real 19 z ts).mp h
  refine ⟨fun i => mass_nonneg _ _, ?_, fun l => ?_⟩
  · have e := aggregate (fun _ => 1) (fun _ _ _ => rfl) ts hup
    simp only [one_mul] at e
    have s := sum_bd (fun p => mass p ts)
    simp only at s
    rw [show (∑ i, massVec ts i) = ∑ i, mass (bd i) ts from rfl, s, e, hT]
  · have e := aggregate (fun p => (((Diag p).count l : ℕ) : ℝ)) (count_perm l) ts hup
    have s := sum_bd (fun p => (((Diag p).count l : ℕ) : ℝ) * mass p ts)
    simp only at s e
    have : ∑ i, massVec ts i * (cnt i l : ℝ) = ∑ i, (((Diag (bd i)).count l : ℕ) : ℝ) * mass (bd i) ts := by
      apply Finset.sum_congr rfl; intro i _; simp only [massVec, cnt]; ring
    rw [this, s, e, hlab l, hT, one_mul]

/-- The mixture listing board i+1 once with weight v i. -/
noncomputable def ofVec (v : Fin 40 → ℝ) : TermsW ℝ≥0 := List.ofFn fun i => (Real.toNNReal (v i), bd i)

theorem map_ofVec (v : Fin 40 → ℝ) (hv : ∀ i, 0 ≤ v i) (g : Cells → ℝ) :
    ((ofVec v).map fun r => g r.2 * (r.1 : ℝ)).sum = ∑ i, g (bd i) * v i := by
  rw [ofVec, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  simp [Real.coe_toNNReal _ (hv i)]

theorem sum_ofVec (v : Fin 40 → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ((ofVec v).map fun r => (r.1 : ℝ)).sum = ∑ i, v i := by
  have := map_ofVec v hv (fun _ => 1)
  simp only [one_mul] at this
  exact this

theorem massVec_ofVec (v : Fin 40 → ℝ) (hv : ∀ i, 0 ≤ v i) : massVec (ofVec v) = v := by
  funext j
  rw [massVec, mass_eq, ofVec, List.map_ofFn, List.sum_ofFn]
  have : ∀ i : Fin 40, (Function.comp (fun r : ℝ≥0 × Cells => if r.2.Perm (bd j) then (r.1 : ℝ) else 0)
      (fun i => (Real.toNNReal (v i), bd i))) i = if i = j then v j else 0 := by
    intro i
    simp only [Function.comp_apply]
    by_cases hij : i = j
    · subst hij; simp [Real.coe_toNNReal _ (hv i)]
    · have : ¬ (bd i).Perm (bd j) := fun h => hij (perm_eq i j h)
      simp [this, hij]
  rw [Finset.sum_congr rfl (fun i _ => this i)]
  simp

theorem permBoard_bd (i : Fin 40) : PermBoard 19 (bd i) := by
  have hm := fair164.1.1
  have : bd i ∈ census fair := by rw [fair164.2.1]; exact bd_mem i
  obtain ⟨r, hr, e⟩ := List.mem_map.mp this
  rw [← e]; exact hm r hr

/-- The bridge, both directions. -/
theorem achievable_iff (v : Fin 40 → ℝ) : Achievable v ↔ Feasible v := by
  constructor
  · rintro ⟨ts, h, ht, rfl⟩; exact feasible_of_mix h ht
  · rintro ⟨hv, hs, hl⟩
    refine ⟨ofVec v, ?_, ?_, massVec_ofVec v hv⟩
    · rw [mixW_real]
      refine ⟨?_, fun l => ?_⟩
      · intro r hr
        obtain ⟨i, hi⟩ := List.mem_ofFn.mp hr
        rw [← hi]; exact permBoard_bd i
      · rw [map_ofVec v hv (fun p => (((Diag p).count l : ℕ) : ℝ)), sum_ofVec v hv, hs, one_mul, ← hl l]
        apply Finset.sum_congr rfl; intro i _; simp only [cnt]; ring
    · apply NNReal.coe_injective
      rw [total_real, sum_ofVec v hv, hs]; simp

/-! ## 3. The label table and the optimal set -/

theorem cnt5 : ∀ i : Fin 40, cnt i 5 = (![3, 4, 4, 3, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 3, 0, 0, 0, 0, 4, 5, 5, 4, 4, 5, 4, 4, 1, 1, 1, 0, 0, 0, 0, 0] : Fin 40 → ℕ) i := by
  decide +kernel

theorem cnt6 : ∀ i : Fin 40, cnt i 6 = (![2, 1, 1, 2, 5, 4, 4, 5, 5, 5, 4, 6, 6, 4, 5, 5, 5, 4, 1, 2, 6, 6, 5, 5, 1, 0, 0, 1, 0, 0, 1, 0, 4, 4, 4, 5, 5, 4, 5, 4] : Fin 40 → ℕ) i := by
  decide +kernel

theorem cnt12 : ∀ i : Fin 40, cnt i 12 = (![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 0, 0, 2, 2, 2, 2, 4, 2, 2, 0, 0, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 2, 2, 2, 2, 2, 4, 2, 4] : Fin 40 → ℕ) i := by
  decide +kernel

theorem cnt16 : ∀ i : Fin 40, cnt i 16 = (![1, 2, 1, 2, 2, 3, 2, 3, 3, 2, 2, 2, 2, 2, 2, 3, 2, 2, 1, 1, 2, 2, 2, 2, 1, 2, 1, 2, 1, 1, 1, 1, 3, 2, 2, 2, 3, 2, 2, 2] : Fin 40 → ℕ) i := by
  decide +kernel

theorem cnt20 : ∀ i : Fin 40, cnt i 20 = (![3, 2, 3, 2, 2, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 1, 2, 2, 3, 3, 2, 2, 2, 2, 3, 2, 3, 2, 3, 3, 3, 3, 1, 2, 2, 2, 1, 2, 2, 2] : Fin 40 → ℕ) i := by
  decide +kernel

theorem cnt24 : ∀ i : Fin 40, cnt i 24 = (![2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 4, 4, 2, 2, 2, 2, 0, 2, 2, 4, 4, 2, 2, 2, 2, 2, 2, 0, 2, 2, 0, 2, 2, 2, 2, 2, 0, 2, 0] : Fin 40 → ℕ) i := by
  decide +kernel

theorem cnt31 : ∀ i : Fin 40, cnt i 31 = (![6, 1, 5, 2, 5, 0, 4, 1, 1, 5, 7, 3, 3, 4, 5, 1, 5, 7, 5, 6, 3, 3, 5, 5, 5, 0, 4, 1, 7, 4, 5, 7, 0, 4, 4, 5, 1, 7, 5, 7] : Fin 40 → ℕ) i := by
  decide +kernel

theorem cnt32 : ∀ i : Fin 40, cnt i 32 = (![0, 5, 1, 4, 1, 6, 2, 5, 5, 1, 0, 2, 2, 2, 1, 5, 1, 0, 1, 0, 2, 2, 1, 1, 1, 6, 2, 5, 0, 2, 1, 0, 6, 2, 2, 1, 5, 0, 1, 0] : Fin 40 → ℕ) i := by
  decide +kernel

theorem zcount : z.count 5 = 2 ∧ z.count 6 = 3 ∧ z.count 12 = 2 ∧ z.count 16 = 2 ∧
    z.count 20 = 2 ∧ z.count 24 = 2 ∧ z.count 31 = 3 ∧ z.count 32 = 3 := by decide +kernel

/-- Labels other than the eight: no board and no target entry carries them. -/
theorem off_labels (l : ℕ) (hl : l ∉ Profile19.labels) : z.count l = 0 ∧ ∀ i, cnt i l = 0 := by
  obtain ⟨hz, hr, _⟩ := Profile19.support
  refine ⟨List.count_eq_zero_of_not_mem fun h => hl ?_, fun i => List.count_eq_zero_of_not_mem fun h => hl ?_⟩
  · exact of_decide_eq_true (List.all_eq_true.mp hz l h)
  · exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hr _ (bd_mem i)) l h)

/-- The seven boards of zero gap: 6, 12, 13, 21, 22, 26, 33. -/
def Z7 : Finset (Fin 40) := {5, 11, 12, 20, 21, 25, 32}

theorem gap_pos_iff : ∀ i : Fin 40, 0 < gap (bd i) ↔ i ∉ Z7 := by decide +kernel

/-- Q (board 4) is not board 26: Q has gap 2, board 26 gap 0. -/
theorem q_not_26 : (bd 3).Perm Boundary19.q ∧ ¬ (bd 3).Perm (bd 25) ∧ gap (bd 3) = 2 ∧ gap (bd 25) = 0 := by
  decide +kernel

/-- The description of the optimal set, in units of 1/164. -/
def Desc (v : Fin 40 → ℝ) : Prop :=
  (∀ i, i ∉ Z7 → v i = 3/164) ∧ v 25 = 29/164 ∧
  v 5 + v 32 = 18/164 ∧ 3/164 ≤ v 5 ∧ 3/164 ≤ v 32 ∧
  v 11 + v 12 + v 20 + v 21 = 18/164 ∧ 3/164 ≤ v 11 ∧ 3/164 ≤ v 12 ∧ 3/164 ≤ v 20 ∧ 3/164 ≤ v 21

/-- Achievable with every one of the 40 masses at least 3/164. -/
def Optimal (v : Fin 40 → ℝ) : Prop := Achievable v ∧ ∀ i, 3/164 ≤ v i

theorem floor_le {v : Fin 40 → ℝ} (hv : Achievable v) {k : ℝ} (hk : ∀ i, k ≤ v i) : k ≤ 3/164 := by
  obtain ⟨ts, h, ht, rfl⟩ := hv
  apply best.2 ts k h ht
  intro p hp
  obtain ⟨i, rfl⟩ := mem_roster hp
  exact hk i

theorem fair_exists : ∃ w, Achievable w ∧ ∀ i, 3/164 ≤ w i := by
  obtain ⟨ts, h, ht, hl⟩ := best.1
  exact ⟨massVec ts, ⟨ts, h, ht, rfl⟩, fun i => hl _ (bd_mem i)⟩

/-- Optimal means: achievable and no achievable vector has a larger smallest mass. -/
theorem optimal_iff_maximin (v : Fin 40 → ℝ) : Optimal v ↔
    (Achievable v ∧ ∀ w : Fin 40 → ℝ, Achievable w → ∀ k : ℝ, (∀ i, k ≤ w i) → ∀ i, k ≤ v i) := by
  constructor
  · rintro ⟨hv, hf⟩
    exact ⟨hv, fun w hw k hk i => (floor_le hw hk).trans (hf i)⟩
  · rintro ⟨hv, hm⟩
    obtain ⟨w, hw, hf⟩ := fair_exists
    exact ⟨hv, hm w hw _ hf⟩

macro "expand" : tactic => `(tactic| simp only [cnt5, cnt6, cnt12, cnt16, cnt20, cnt24, cnt31, cnt32,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.reduceSucc, Fin.succ_zero_eq_one, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, mul_zero,
    mul_one, add_zero, zero_add] at *)

/-- Necessity: every optimum has the description. Uses ClaudeFloor24.equality. -/
theorem desc_of_optimal {v : Fin 40 → ℝ} (hv : Optimal v) : Desc v := by
  obtain ⟨⟨ts, h, ht, rfl⟩, hf⟩ := hv
  have hT : (ts.map fun r => (r.1 : ℝ)).sum = 1 := by rw [← total_real, ht]; simp
  have heq := ClaudeFloor24.equality (3/164) h (fun p hp => by
    obtain ⟨i, rfl⟩ := mem_roster hp; exact hf i) (by rw [hT]; norm_num)
  have hP : ∀ i, i ∉ Z7 → massVec ts i = 3/164 := fun i hi =>
    heq _ (bd_mem i) ((gap_pos_iff i).mpr hi)
  obtain ⟨_, hs, hl⟩ := feasible_of_mix h ht
  have l12 := hl 12
  have l16 := hl 16
  generalize massVec ts = v at *
  rw [zcount.2.2.1] at l12
  rw [zcount.2.2.2.1] at l16
  have p0 := hP 0 (by decide)
  have p1 := hP 1 (by decide)
  have p2 := hP 2 (by decide)
  have p3 := hP 3 (by decide)
  have p4 := hP 4 (by decide)
  have p6 := hP 6 (by decide)
  have p7 := hP 7 (by decide)
  have p8 := hP 8 (by decide)
  have p9 := hP 9 (by decide)
  have p10 := hP 10 (by decide)
  have p13 := hP 13 (by decide)
  have p14 := hP 14 (by decide)
  have p15 := hP 15 (by decide)
  have p16 := hP 16 (by decide)
  have p17 := hP 17 (by decide)
  have p18 := hP 18 (by decide)
  have p19 := hP 19 (by decide)
  have p22 := hP 22 (by decide)
  have p23 := hP 23 (by decide)
  have p24 := hP 24 (by decide)
  have p26 := hP 26 (by decide)
  have p27 := hP 27 (by decide)
  have p28 := hP 28 (by decide)
  have p29 := hP 29 (by decide)
  have p30 := hP 30 (by decide)
  have p31 := hP 31 (by decide)
  have p33 := hP 33 (by decide)
  have p34 := hP 34 (by decide)
  have p35 := hP 35 (by decide)
  have p36 := hP 36 (by decide)
  have p37 := hP 37 (by decide)
  have p38 := hP 38 (by decide)
  have p39 := hP 39 (by decide)
  have f5 := hf 5
  have f32 := hf 32
  have f11 := hf 11
  have f12 := hf 12
  have f20 := hf 20
  have f21 := hf 21
  expand
  refine ⟨hP, ?_, ?_, f5, f32, ?_, f11, f12, f20, f21⟩ <;> linarith

theorem sum_desc {v : Fin 40 → ℝ} (hd : Desc v) : ∑ i, v i = 1 := by
  obtain ⟨hP, h25, hA, _, _, hB, _⟩ := hd
  have p0 := hP 0 (by decide)
  have p1 := hP 1 (by decide)
  have p2 := hP 2 (by decide)
  have p3 := hP 3 (by decide)
  have p4 := hP 4 (by decide)
  have p6 := hP 6 (by decide)
  have p7 := hP 7 (by decide)
  have p8 := hP 8 (by decide)
  have p9 := hP 9 (by decide)
  have p10 := hP 10 (by decide)
  have p13 := hP 13 (by decide)
  have p14 := hP 14 (by decide)
  have p15 := hP 15 (by decide)
  have p16 := hP 16 (by decide)
  have p17 := hP 17 (by decide)
  have p18 := hP 18 (by decide)
  have p19 := hP 19 (by decide)
  have p22 := hP 22 (by decide)
  have p23 := hP 23 (by decide)
  have p24 := hP 24 (by decide)
  have p26 := hP 26 (by decide)
  have p27 := hP 27 (by decide)
  have p28 := hP 28 (by decide)
  have p29 := hP 29 (by decide)
  have p30 := hP 30 (by decide)
  have p31 := hP 31 (by decide)
  have p33 := hP 33 (by decide)
  have p34 := hP 34 (by decide)
  have p35 := hP 35 (by decide)
  have p36 := hP 36 (by decide)
  have p37 := hP 37 (by decide)
  have p38 := hP 38 (by decide)
  have p39 := hP 39 (by decide)
  expand
  linarith

theorem label_desc {v : Fin 40 → ℝ} (hd : Desc v) (l : ℕ) :
    ∑ i, v i * (cnt i l : ℝ) = (z.count l : ℝ) := by
  by_cases hl : l ∈ Profile19.labels
  · obtain ⟨hP, h25, hA, _, _, hB, _⟩ := hd
    have p0 := hP 0 (by decide)
    have p1 := hP 1 (by decide)
    have p2 := hP 2 (by decide)
    have p3 := hP 3 (by decide)
    have p4 := hP 4 (by decide)
    have p6 := hP 6 (by decide)
    have p7 := hP 7 (by decide)
    have p8 := hP 8 (by decide)
    have p9 := hP 9 (by decide)
    have p10 := hP 10 (by decide)
    have p13 := hP 13 (by decide)
    have p14 := hP 14 (by decide)
    have p15 := hP 15 (by decide)
    have p16 := hP 16 (by decide)
    have p17 := hP 17 (by decide)
    have p18 := hP 18 (by decide)
    have p19 := hP 19 (by decide)
    have p22 := hP 22 (by decide)
    have p23 := hP 23 (by decide)
    have p24 := hP 24 (by decide)
    have p26 := hP 26 (by decide)
    have p27 := hP 27 (by decide)
    have p28 := hP 28 (by decide)
    have p29 := hP 29 (by decide)
    have p30 := hP 30 (by decide)
    have p31 := hP 31 (by decide)
    have p33 := hP 33 (by decide)
    have p34 := hP 34 (by decide)
    have p35 := hP 35 (by decide)
    have p36 := hP 36 (by decide)
    have p37 := hP 37 (by decide)
    have p38 := hP 38 (by decide)
    have p39 := hP 39 (by decide)
    obtain ⟨z5, z6, z12, z16, z20, z24, z31, z32⟩ := zcount
    simp only [Profile19.labels, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | rw [z5] | rw [z6] | rw [z12] | rw [z16] | rw [z20] | rw [z24] | rw [z31] | rw [z32]
    all_goals
      expand
      linarith
  · obtain ⟨hz, hc⟩ := off_labels l hl
    simp [hz, hc]

/-- Sufficiency: the description gives an optimum (every label is checked). -/
theorem optimal_of_desc {v : Fin 40 → ℝ} (hd : Desc v) : Optimal v := by
  have hf : ∀ i, 3/164 ≤ v i := by
    intro i
    by_cases hi : i ∈ Z7
    · obtain ⟨_, h25, _, f5, f32, _, f11, f12, f20, f21⟩ := hd
      simp only [Z7, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | assumption | (rw [h25]; norm_num)
    · rw [hd.1 i hi]
  refine ⟨(achievable_iff v).mpr ⟨fun i => le_trans (by norm_num) (hf i), sum_desc hd, label_desc hd⟩, hf⟩

/-- Theorem (Optimal19 section 1, the optimal set): necessity and sufficiency. -/
theorem optimal_iff_desc (v : Fin 40 → ℝ) : Optimal v ↔ Desc v :=
  ⟨desc_of_optimal, optimal_of_desc⟩

/-- The same at the level of mixtures: a total-one mixture meeting the target gives every
    board aggregate mass at least 3/164 iff its mass vector has the description. -/
theorem mixture_iff {ts : TermsW ℝ≥0} (h : MixW 19 z ts) (ht : total ts = 1) :
    (∀ p ∈ roster, (3/164 : ℝ) ≤ mass p ts) ↔ Desc (massVec ts) := by
  rw [← optimal_iff_desc]
  constructor
  · intro hf; exact ⟨⟨ts, h, ht, rfl⟩, fun i => hf _ (bd_mem i)⟩
  · rintro ⟨_, hf⟩ p hp
    obtain ⟨i, rfl⟩ := mem_roster hp
    exact hf i

/-! ## 4. Fixed coordinates, explicit optima, the histogram law -/

/-- Base point: 29/164 on board 26, 3/164 elsewhere. -/
noncomputable def base : Fin 40 → ℝ := fun i => if i = 25 then 29/164 else 3/164

/-- The optimum with group A's 12/164 extra on a and group B's 6/164 extra on b. -/
noncomputable def E (a b : Fin 40) : Fin 40 → ℝ :=
  base + (12/164 : ℝ) • (Pi.single a (1 : ℝ) : Fin 40 → ℝ) + (6/164 : ℝ) • (Pi.single b (1 : ℝ) : Fin 40 → ℝ)

theorem desc_E (a b : Fin 40) (ha : a = 5 ∨ a = 32) (hb : b = 11 ∨ b = 12 ∨ b = 20 ∨ b = 21) :
    Desc (E a b) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have h25 : i ≠ 25 := by rintro rfl; exact hi (by decide)
    have hia : i ≠ a := by rintro rfl; rcases ha with rfl | rfl <;> exact hi (by decide)
    have hib : i ≠ b := by rintro rfl; rcases hb with rfl | rfl | rfl | rfl <;> exact hi (by decide)
    simp [E, base, Pi.single_apply, h25, hia, hib]
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) [E, base, Pi.single_apply] <;> norm_num

theorem optimal_E (a b : Fin 40) (ha : a = 5 ∨ a = 32) (hb : b = 11 ∨ b = 12 ∨ b = 20 ∨ b = 21) :
    Optimal (E a b) := optimal_of_desc (desc_E a b ha hb)

/-- The 34 fixed coordinates: all but boards 6, 12, 13, 21, 22, 33. -/
def Fixed : Finset (Fin 40) := Finset.univ \ {5, 11, 12, 20, 21, 32}

theorem fixed_card : Fixed.card = 34 := by decide

theorem fixed_value {v : Fin 40 → ℝ} (hv : Optimal v) (i : Fin 40) (hi : i ∈ Fixed) :
    v i = if i = 25 then 29/164 else 3/164 := by
  have hd := desc_of_optimal hv
  by_cases h25 : i = 25
  · subst h25; simp [hd.2.1]
  · have : i ∉ Z7 := by
      intro hz
      simp only [Fixed, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at hi
      simp only [Z7, Finset.mem_insert, Finset.mem_singleton] at hz
      tauto
    simp [h25, hd.1 i this]

/-- Exactly 34 coordinates are fixed: these, and no others. -/
theorem fixed_iff (i : Fin 40) :
    (∀ v w : Fin 40 → ℝ, Optimal v → Optimal w → v i = w i) ↔ i ∈ Fixed := by
  constructor
  · intro h
    by_contra hi
    simp only [Fixed, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_insert,
      Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · have := h _ _ (optimal_E 5 11 (by simp) (by simp)) (optimal_E 32 11 (by simp) (by simp))
      simp (config := { decide := true }) [E, base, Pi.single_apply] at this
    · have := h _ _ (optimal_E 5 11 (by simp) (by simp)) (optimal_E 5 12 (by simp) (by simp))
      simp (config := { decide := true }) [E, base, Pi.single_apply] at this
    · have := h _ _ (optimal_E 5 12 (by simp) (by simp)) (optimal_E 5 11 (by simp) (by simp))
      simp (config := { decide := true }) [E, base, Pi.single_apply] at this
    · have := h _ _ (optimal_E 5 20 (by simp) (by simp)) (optimal_E 5 11 (by simp) (by simp))
      simp (config := { decide := true }) [E, base, Pi.single_apply] at this
    · have := h _ _ (optimal_E 5 21 (by simp) (by simp)) (optimal_E 5 11 (by simp) (by simp))
      simp (config := { decide := true }) [E, base, Pi.single_apply] at this
    · have := h _ _ (optimal_E 32 11 (by simp) (by simp)) (optimal_E 5 11 (by simp) (by simp))
      simp (config := { decide := true }) [E, base, Pi.single_apply] at this
  · intro hi v w hv hw
    rw [fixed_value hv i hi, fixed_value hw i hi]

/-- Histogram of a board: its count function on labels (not its ordered cell list). -/
def hist (p : Cells) : ℕ → ℕ := fun l => (Diag p).count l

theorem hist_perm (p q : Cells) (h : p.Perm q) : hist p = hist q := by
  funext l; unfold hist Diag; rw [(h.map label).count_eq]

theorem hist_eq_iff (i j : Fin 40) : hist (bd i) = hist (bd j) ↔
    Profile19.row (bd i) = Profile19.row (bd j) := by
  constructor
  · intro h
    unfold Profile19.row
    exact List.map_inj_left.mpr fun t _ => congrFun h t
  · intro h
    funext l
    by_cases hl : l ∈ Profile19.labels
    · exact List.map_inj_left.mp h l hl
    · obtain ⟨_, hc⟩ := off_labels l hl
      exact (hc i).trans (hc j).symm

theorem classA : ∀ j : Fin 40, Profile19.row (bd j) = Profile19.row (bd 5) ↔ j = 5 ∨ j = 32 := by
  decide +kernel

theorem classB : ∀ j : Fin 40, Profile19.row (bd j) = Profile19.row (bd 11) ↔
    j = 11 ∨ j = 12 ∨ j = 20 ∨ j = 21 := by
  decide +kernel

open Classical in
/-- The push-forward of v by the histogram map: the mass of each histogram. -/
noncomputable def push (v : Fin 40 → ℝ) (h : ℕ → ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => hist (bd i) = h), v i

/-- Every optimum induces the same distribution on histograms. -/
theorem push_eq {v w : Fin 40 → ℝ} (hv : Optimal v) (hw : Optimal w) : push v = push w := by
  classical
  funext h
  have dv := desc_of_optimal hv
  have dw := desc_of_optimal hw
  by_cases hA : hist (bd 5) = h
  · have e : Finset.univ.filter (fun i => hist (bd i) = h) = {5, 32} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [← hA, hist_eq_iff]; exact classA j
    simp only [push, e]
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), dv.2.2.1, dw.2.2.1]
  by_cases hB : hist (bd 11) = h
  · have e : Finset.univ.filter (fun i => hist (bd i) = h) = {11, 12, 20, 21} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [← hB, hist_eq_iff]; exact classB j
    simp only [push, e]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    linarith [dv.2.2.2.2.2.1, dw.2.2.2.2.2.1]
  · unfold push
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : hist (bd i) = h := (Finset.mem_filter.mp hi).2
    have hfix : i ∈ Fixed := by
      by_contra hn
      simp only [Fixed, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_insert,
        Finset.mem_singleton] at hn
      have a5 : ∀ j : Fin 40, (j = 5 ∨ j = 32) → hist (bd j) = hist (bd 5) := fun j hj =>
        (hist_eq_iff j 5).mpr ((classA j).mpr hj)
      have b11 : ∀ j : Fin 40, (j = 11 ∨ j = 12 ∨ j = 20 ∨ j = 21) → hist (bd j) = hist (bd 11) :=
        fun j hj => (hist_eq_iff j 11).mpr ((classB j).mpr hj)
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hA ((a5 5 (by simp)).symm.trans hi')
      · exact hB ((b11 11 (by simp)).symm.trans hi')
      · exact hB ((b11 12 (by simp)).symm.trans hi')
      · exact hB ((b11 20 (by simp)).symm.trans hi')
      · exact hB ((b11 21 (by simp)).symm.trans hi')
      · exact hA ((a5 32 (by simp)).symm.trans hi')
    rw [fixed_value hv i hfix, fixed_value hw i hfix]

open Classical in
/-- Weight of the terms of a mixture whose histogram is h (cell order irrelevant). -/
noncomputable def termHist (ts : TermsW ℝ≥0) (h : ℕ → ℕ) : ℝ :=
  (ts.map fun r => if hist r.2 = h then (r.1 : ℝ) else 0).sum

theorem termHist_eq {ts : TermsW ℝ≥0} (hm : MixW 19 z ts) (h : ℕ → ℕ) :
    termHist ts h = push (massVec ts) h := by
  classical
  have hup : ∀ r ∈ ts, r.1 ≠ 0 → ∃ q ∈ roster, r.2.Perm q := fun r hr hp => upper hm r hr hp
  have e := aggregate (fun p => if hist p = h then (1 : ℝ) else 0)
    (fun p q hpq => by simp only [hist_perm p q hpq]) ts hup
  have s := sum_bd (fun p => (if hist p = h then (1 : ℝ) else 0) * mass p ts)
  simp only [ite_mul, one_mul, zero_mul] at e s
  unfold termHist push
  rw [← e, ← s, Finset.sum_filter]
  rfl

/-- The histogram law of an optimal mixture does not depend on the optimum. -/
theorem histLaw {ts ts' : TermsW ℝ≥0} (h : MixW 19 z ts) (ht : total ts = 1)
    (h' : MixW 19 z ts') (ht' : total ts' = 1)
    (hf : ∀ p ∈ roster, (3/164 : ℝ) ≤ mass p ts) (hf' : ∀ p ∈ roster, (3/164 : ℝ) ≤ mass p ts') :
    termHist ts = termHist ts' := by
  funext g
  rw [termHist_eq h, termHist_eq h']
  exact congrFun (push_eq ⟨⟨ts, h, ht, rfl⟩, fun i => hf _ (bd_mem i)⟩
    ⟨⟨ts', h', ht', rfl⟩, fun i => hf' _ (bd_mem i)⟩) g

/-! ## 5. Affine dimension 4 -/

def optSet : Set (Fin 40 → ℝ) := {v | Optimal v}

/-- Moves inside the two groups: 6 to 33, and 12 to 13, 21, 22 (witness coordinates 32, 12, 20, 21). -/
noncomputable def u : Fin 4 → Fin 40 → ℝ :=
  ![Pi.single 32 1 - Pi.single 5 1, Pi.single 12 1 - Pi.single 11 1,
    Pi.single 20 1 - Pi.single 11 1, Pi.single 21 1 - Pi.single 11 1]

theorem u_li : LinearIndependent ℝ u := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h32 := congrFun hg 32
  have h12 := congrFun hg 12
  have h20 := congrFun hg 20
  have h21 := congrFun hg 21
  simp [Fin.sum_univ_four, u, Pi.single_apply] at h32 h12 h20 h21
  intro k
  fin_cases k <;> simp <;> assumption

theorem diff_mem {v w : Fin 40 → ℝ} (hv : Optimal v) (hw : Optimal w) :
    v - w = (v 32 - w 32) • u 0 + (v 12 - w 12) • u 1 + (v 20 - w 20) • u 2 + (v 21 - w 21) • u 3 := by
  have dv := desc_of_optimal hv
  have dw := desc_of_optimal hw
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val_three]
  by_cases hi : i ∈ Fixed
  · have e : v i = w i := (fixed_iff i).mpr hi v w hv hw
    simp only [Fixed, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hi
    obtain ⟨h5, h11, h12, h20, h21, h32⟩ := hi
    simp [Pi.single_apply, h5, h11, h12, h20, h21, h32, e]
  · simp only [Fixed, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_insert,
      Finset.mem_singleton] at hi
    obtain ⟨_, _, hA, _, _, hB, _⟩ := dv
    obtain ⟨_, _, hA', _, _, hB', _⟩ := dw
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Pi.single_apply] <;> linarith

theorem vectorSpan_opt : vectorSpan ℝ optSet = Submodule.span ℝ (Set.range u) := by
  apply le_antisymm
  · rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro x ⟨v, hv, w, hw, rfl⟩
    change v -ᵥ w ∈ _
    rw [vsub_eq_sub, diff_mem hv hw]
    have m : ∀ k, u k ∈ Submodule.span ℝ (Set.range u) := fun k => Submodule.subset_span ⟨k, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (m 0)) (Submodule.smul_mem _ _ (m 1)))
      (Submodule.smul_mem _ _ (m 2))) (Submodule.smul_mem _ _ (m 3))
  · apply Submodule.span_le.mpr
    rintro x ⟨k, rfl⟩
    have mem : ∀ a b a' b', (a = 5 ∨ a = 32) → (b = 11 ∨ b = 12 ∨ b = 20 ∨ b = 21) →
        (a' = 5 ∨ a' = 32) → (b' = 11 ∨ b' = 12 ∨ b' = 20 ∨ b' = 21) →
        E a b - E a' b' ∈ vectorSpan ℝ optSet := fun a b a' b' ha hb ha' hb' =>
      vsub_mem_vectorSpan ℝ (optimal_E a b ha hb) (optimal_E a' b' ha' hb')
    have eA : u 0 = (164/12 : ℝ) • (E 32 11 - E 5 11) := by
      simp only [u, E, Matrix.cons_val_zero]; module
    have eB : ∀ b : Fin 40, (164/6 : ℝ) • (E 5 b - E 5 11) = Pi.single b 1 - Pi.single 11 1 := by
      intro b; simp only [E]; module
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [eA]; exact Submodule.smul_mem _ _ (mem _ _ _ _ (by simp) (by simp) (by simp) (by simp))
    · show u 1 ∈ _
      rw [show u 1 = _ from (eB 12).symm]
      exact Submodule.smul_mem _ _ (mem _ _ _ _ (by simp) (by simp) (by simp) (by simp))
    · show u 2 ∈ _
      rw [show u 2 = _ from (eB 20).symm]
      exact Submodule.smul_mem _ _ (mem _ _ _ _ (by simp) (by simp) (by simp) (by simp))
    · show u 3 ∈ _
      rw [show u 3 = _ from (eB 21).symm]
      exact Submodule.smul_mem _ _ (mem _ _ _ _ (by simp) (by simp) (by simp) (by simp))

/-- The optimal board distributions have affine dimension 4 in the space of the 40 masses
    (not the fiber dimension 8 or the face dimension 3 of Theorem 2 at order 19). -/
theorem affdim_opt : Module.finrank ℝ (vectorSpan ℝ optSet) = 4 := by
  rw [vectorSpan_opt, finrank_span_eq_card u_li]
  simp

end ClaudeOptimal26

#print axioms ClaudeOptimal26.aggregate
#print axioms ClaudeOptimal26.massVec_append
#print axioms ClaudeOptimal26.massVec_reorder
#print axioms ClaudeOptimal26.massVec_split
#print axioms ClaudeOptimal26.massVec_zero
#print axioms ClaudeOptimal26.achievable_iff
#print axioms ClaudeOptimal26.q_not_26
#print axioms ClaudeOptimal26.optimal_iff_maximin
#print axioms ClaudeOptimal26.optimal_iff_desc
#print axioms ClaudeOptimal26.mixture_iff
#print axioms ClaudeOptimal26.fixed_card
#print axioms ClaudeOptimal26.fixed_iff
#print axioms ClaudeOptimal26.push_eq
#print axioms ClaudeOptimal26.histLaw
#print axioms ClaudeOptimal26.affdim_opt
