import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import ClaudeNNReal
import Floor19

/- Claude | S.A.I.L. Return 24 | One and four, Supplement 04.
   The order-19 floor bound (Astra's Floor19) over nonnegative reals, and the same bound
   for aggregate board mass: repeated terms and any cell order allowed, nothing combined
   or reordered by hand. Lean 4.19.0, Mathlib v4.19.0 (c44e0c8).
   Contents: floorNN and floorReal (Floor19.bound specialized), scale and mixW_scale
   (an integer mixture times c in ℝ≥0 is an NNReal mixture), slackIdentity (sum over the 40 boards of
   gap * aggregate mass = 3 * total), floorAgg, atLeast55Agg (any Nat list),
   fairNormalized and best (3/164 attained and optimal), and equality (attainment forces
   aggregate mass exactly k on every board of positive gap). -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

open scoped NNReal
namespace ClaudeFloor24
open Weighted Midpoint Corners Mixtures Boundary19 Roster19 Balance19 ClaudeNNReal

/-! ## 1. Floor19.bound at ℝ≥0 and over ℝ -/

theorem floorNN {ts : TermsW ℝ≥0} (k : ℝ≥0) (h : MixW 19 z ts)
    (allBoards : (ts.map Prod.snd).Perm roster) (lo : ∀ r ∈ ts, k ≤ r.1) :
    164 * k ≤ 3 * total ts := by
  obtain ⟨w, hw⟩ := Floor19.bound k h allBoards
    (fun r hr => ⟨r.1 - k, (add_tsub_cancel_of_le (lo r hr)).symm⟩)
  rw [times_eq, times_eq] at hw
  have e : (3 : ℝ≥0) * total ts = 164 * k + w := by exact_mod_cast hw
  rw [e]
  exact le_self_add

theorem floorReal {ts : TermsW ℝ≥0} (k : ℝ) (h : MixW 19 z ts)
    (allBoards : (ts.map Prod.snd).Perm roster) (lo : ∀ r ∈ ts, k ≤ (r.1 : ℝ)) :
    164 * k ≤ 3 * (ts.map fun r => (r.1 : ℝ)).sum := by
  have hT : 0 ≤ (ts.map fun r => (r.1 : ℝ)).sum := by
    rw [← total_real]; exact NNReal.coe_nonneg _
  by_cases hk : 0 ≤ k
  · have := floorNN ⟨k, hk⟩ h allBoards
      (fun r hr => by rw [← NNReal.coe_le_coe]; exact lo r hr)
    rw [← total_real]
    have h2 : (((164 : ℝ≥0) * ⟨k, hk⟩ : ℝ≥0) : ℝ) ≤ ((3 * total ts : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.mpr this
    push_cast at h2
    exact h2
  · linarith

/-! ## 2. Integer mixtures as ℝ≥0 mixtures -/

/-- Nat weights cast and multiplied by c. -/
def scale (ts : Terms) (c : ℝ≥0) : TermsW ℝ≥0 := ts.map fun r => ((r.1 : ℝ≥0) * c, r.2)

theorem lin_scale (ts : Terms) (c : ℝ≥0) (g : Cells → Nat) :
    lin (scale ts c) g = (weighted ts g : ℝ≥0) * c := by
  induction ts with
  | nil => simp [scale, lin, weighted]
  | cons r rs ih =>
    simp only [scale, List.map_cons] at ih ⊢
    rw [lin, ih, times_eq]
    simp only [weighted, List.map_cons, List.sum_cons]
    push_cast
    ring

theorem total_scale (ts : Terms) (c : ℝ≥0) :
    Weighted.total (scale ts c) = (weight ts : ℝ≥0) * c := by
  unfold Weighted.total
  rw [lin_scale]
  congr 2
  simp [weighted, weight]

theorem mixW_scale {n : Nat} {xs : List Nat} {ts : Terms} (h : Mix n xs ts) (c : ℝ≥0) :
    MixW n xs (scale ts c) := by
  refine ⟨fun r hr => ?_, fun i => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact h.1 s hs
  · rw [lin_scale, times_eq, total_scale, h.2 i]
    push_cast
    ring

/-! ## 3. Aggregate mass and the slack identity, repeats and any cell order allowed -/

/-- Aggregate mass of board p in ts: total weight of the terms whose cell list is a
    reordering of p. -/
def mass (p : Cells) (ts : TermsW ℝ≥0) : ℝ :=
  ((ts.filter fun r => decide (r.2.Perm p)).map fun r => (r.1 : ℝ)).sum

theorem gap_perm {p q : Cells} (h : p.Perm q) : gap p = gap q := by
  unfold gap cost Diag
  rw [(h.map label).count_eq, (h.map label).count_eq, (h.map label).count_eq]

theorem uniq : ∀ q ∈ roster, (roster.filter fun p => decide (q.Perm p)).length = 1 := by
  decide +kernel

theorem sum_ite (l : List Cells) (P : Cells → Bool) (c : ℝ) :
    (l.map fun p => if P p then c else 0).sum = (l.filter P).length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    split_ifs
    · simp only [List.length_cons]; push_cast; ring
    · simp

theorem single (r : ℝ≥0 × Cells) (hup : r.1 ≠ 0 → ∃ q ∈ roster, r.2.Perm q) :
    (roster.map fun p => (gap p : ℝ) * (if r.2.Perm p then (r.1 : ℝ) else 0)).sum =
      (gap r.2 : ℝ) * (r.1 : ℝ) := by
  by_cases h0 : r.1 = 0
  · simp [h0]
  · obtain ⟨q, hq, hrq⟩ := hup h0
    have step : (roster.map fun p => (gap p : ℝ) * (if r.2.Perm p then (r.1 : ℝ) else 0)) =
        roster.map fun p => if decide (q.Perm p) then (gap r.2 : ℝ) * (r.1 : ℝ) else 0 := by
      apply List.map_congr_left
      intro p _
      by_cases hp : r.2.Perm p
      · have hqp : q.Perm p := hrq.symm.trans hp
        simp [hp, hqp, gap_perm hp]
      · have hqp : ¬ q.Perm p := fun h' => hp (hrq.trans h')
        simp [hp, hqp]
    rw [step, sum_ite, uniq q hq]
    simp

theorem mass_cons (p : Cells) (r : ℝ≥0 × Cells) (rs : TermsW ℝ≥0) :
    mass p (r :: rs) = (if r.2.Perm p then (r.1 : ℝ) else 0) + mass p rs := by
  unfold mass
  rw [List.filter_cons]
  by_cases hp : r.2.Perm p
  · simp [hp]
  · simp [hp]

theorem slackAgg (ts : TermsW ℝ≥0) (hup : ∀ r ∈ ts, r.1 ≠ 0 → ∃ q ∈ roster, r.2.Perm q) :
    (roster.map fun p => (gap p : ℝ) * mass p ts).sum =
      (ts.map fun r => (gap r.2 : ℝ) * (r.1 : ℝ)).sum := by
  induction ts with
  | nil => simp [mass]
  | cons r rs ih =>
    have e : (roster.map fun p => (gap p : ℝ) * mass p (r :: rs)) =
        roster.map fun p => (gap p : ℝ) * (if r.2.Perm p then (r.1 : ℝ) else 0) +
          (gap p : ℝ) * mass p rs := by
      apply List.map_congr_left; intro p _; rw [mass_cons, mul_add]
    rw [e, List.sum_map_add, single r (hup r List.mem_cons_self),
      ih (fun s hs => hup s (List.mem_cons_of_mem _ hs))]
    simp

/-- For every mixture: the sum over the 40 boards of gap times aggregate mass is 3T. -/
theorem slackIdentity {ts : TermsW ℝ≥0} (h : MixW 19 z ts) :
    (roster.map fun p => (gap p : ℝ) * mass p ts).sum =
      3 * (ts.map fun r => (r.1 : ℝ)).sum := by
  rw [slackAgg ts (fun r hr hp => upper h r hr hp)]
  have s := Floor19.slackSum h
  have s' := congrArg (fun x : ℝ≥0 => (x : ℝ)) s
  simp only at s'
  rw [lin_real, times_real, total_real] at s'
  rw [s']
  norm_num

theorem gapSum : (roster.map fun p => (gap p : ℝ)).sum = 164 := by
  have h := table.2
  have h' : (((roster.map gap).sum : ℕ) : ℝ) = 164 := by rw [h]; norm_num
  rw [Nat.cast_list_sum, List.map_map] at h'
  exact h'

theorem sum_le {α : Type} (l : List α) (f g : α → ℝ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    linarith

theorem eq_of_sum_eq {α : Type} (l : List α) (f g : α → ℝ) (hle : ∀ x ∈ l, f x ≤ g x)
    (hs : (l.map f).sum = (l.map g).sum) : ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at hs
    have h1 := hle a List.mem_cons_self
    have h2 := sum_le l f g (fun x hx => hle x (List.mem_cons_of_mem _ hx))
    have ha : f a = g a := by linarith
    have hl : (l.map f).sum = (l.map g).sum := by linarith
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)) hl x hx

/-- The floor bound for aggregate mass: any mixture (repeats, any cell order, zero terms)
    in which every one of the 40 boards carries total weight at least k. -/
theorem floorAgg {ts : TermsW ℝ≥0} (k : ℝ) (h : MixW 19 z ts)
    (lo : ∀ p ∈ roster, k ≤ mass p ts) :
    164 * k ≤ 3 * (ts.map fun r => (r.1 : ℝ)).sum := by
  rw [← slackIdentity h, ← gapSum, ← List.sum_map_mul_right]
  apply sum_le
  intro p hp
  have g0 : (0 : ℝ) ≤ gap p := Nat.cast_nonneg _
  have := lo p hp
  nlinarith

/-- Equality case: if 164 k = 3 T then every board of positive gap has aggregate mass k. -/
theorem equality {ts : TermsW ℝ≥0} (k : ℝ) (h : MixW 19 z ts)
    (lo : ∀ p ∈ roster, k ≤ mass p ts) (eq : 164 * k = 3 * (ts.map fun r => (r.1 : ℝ)).sum) :
    ∀ p ∈ roster, 0 < gap p → mass p ts = k := by
  have hs : (roster.map fun p => (gap p : ℝ) * k).sum =
      (roster.map fun p => (gap p : ℝ) * mass p ts).sum := by
    rw [slackIdentity h, ← eq, List.sum_map_mul_right, gapSum]
  have each := eq_of_sum_eq roster (fun p => (gap p : ℝ) * k) (fun p => (gap p : ℝ) * mass p ts)
    (fun p hp => mul_le_mul_of_nonneg_left (lo p hp) (Nat.cast_nonneg _)) hs
  intro p hp hg
  have e := each p hp
  have hg' : (0 : ℝ) < gap p := by exact_mod_cast hg
  simp only at e
  have := mul_left_cancel₀ (ne_of_gt hg') e
  exact this.symm

/-- The count of boards of positive gap, and the slacks of the boards Astra names:
    33 of the 40 slacks are positive, Q (board 4) has slack 2, boards 7, 14, 34, 35 slack 4. -/
theorem slacks : (roster.filter fun p => decide (0 < gap p)).length = 33 ∧
    gap (roster[3]!) = 2 ∧ gap (roster[6]!) = 4 ∧ gap (roster[13]!) = 4 ∧
    gap (roster[33]!) = 4 ∧ gap (roster[34]!) = 4 := by
  decide +kernel

/-- Which boards these are: board 4 is a reordering of Q = Midpoint.cells true 0 1 2, and
    exactly four of the 40 boards have the plus X-ray 2z - X-ray(Q), namely boards
    7, 14, 34 and 35 (labels beyond 39 are empty on every board). -/
theorem named : (roster[3]!).Perm (Midpoint.cells true 0 1 2) ∧
    (roster.filter fun p => (List.range 40).all fun l =>
      decide ((Diag p).count l + (Diag (Midpoint.cells true 0 1 2)).count l = 2 * z.count l)).length = 4 ∧
    [6,13,33,34].all (fun k => (List.range 40).all fun l =>
      decide ((Diag roster[k]!).count l + (Diag (Midpoint.cells true 0 1 2)).count l =
        2 * z.count l)) = true := by
  decide +kernel

/-! ## 4. Integer lists with repeats, and the normalized optimum -/

/-- Any integer mixture (an equally weighted list is the case of unit weights, repeats
    allowed) in which every one of the 40 boards appears with total weight at least 1
    has total weight at least 55. -/
theorem atLeast55Agg {ts : Terms} (h : Mix 19 z ts)
    (lo : ∀ p ∈ roster, 1 ≤ mass p (scale ts 1)) : 55 ≤ weight ts := by
  have b := floorAgg 1 (mixW_scale h 1) lo
  have e : ((scale ts 1).map fun r => (r.1 : ℝ)).sum = (weight ts : ℝ) := by
    rw [← total_real, total_scale]; simp
  rw [e] at b
  have b' : 164 ≤ 3 * weight ts := by exact_mod_cast (by linarith : (164 : ℝ) ≤ 3 * (weight ts : ℝ))
  omega

/-- Astra's fair witness divided by 164: a mixture of total 1 listing the 40 boards once
    each, every weight at least 3/164. -/
theorem fairNormalized :
    MixW 19 z (scale fair (1/164)) ∧ (scale fair (1/164)).map Prod.snd = roster ∧
      total (scale fair (1/164)) = 1 ∧ ∀ r ∈ scale fair (1/164), (3/164 : ℝ≥0) ≤ r.1 := by
  obtain ⟨hm, hc, hl, hw⟩ := fair164
  refine ⟨mixW_scale hm _, ?_, ?_, ?_⟩
  · rw [← hc]; simp [scale, census, List.map_map, Function.comp_def]
  · rw [total_scale, hw]; norm_num
  · intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    have : (3 : ℝ≥0) ≤ (s.1 : ℝ≥0) := by exact_mod_cast hl s hs
    simp only
    calc (3/164 : ℝ≥0) = 3 * (1/164) := by rw [mul_one_div]
      _ ≤ (s.1 : ℝ≥0) * (1/164) := mul_le_mul_of_nonneg_right this (by positivity)

/-- 3/164 is the best minimum normalized share: attained by the fair witness, and no
    mixture of total 1 gives every board aggregate mass above it. -/
theorem best :
    (∃ ts : TermsW ℝ≥0, MixW 19 z ts ∧ total ts = 1 ∧
      ∀ p ∈ roster, (3/164 : ℝ) ≤ mass p ts) ∧
    (∀ (ts : TermsW ℝ≥0) (k : ℝ), MixW 19 z ts → total ts = 1 →
      (∀ p ∈ roster, k ≤ mass p ts) → k ≤ 3/164) := by
  constructor
  · obtain ⟨hm, hc, ht, hw⟩ := fairNormalized
    refine ⟨_, hm, ht, fun p hp => ?_⟩
    -- the term listing p
    rw [← hc] at hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    unfold mass
    have hmem : r ∈ (scale fair (1/164)).filter fun s => decide (s.2.Perm r.2) :=
      List.mem_filter.mpr ⟨hr, by simp⟩
    have h1 : (3/164 : ℝ) ≤ (r.1 : ℝ) := by
      have := hw r hr
      have := NNReal.coe_le_coe.mpr this
      push_cast at this
      exact this
    have h2 : (r.1 : ℝ) ≤ (((scale fair (1/164)).filter fun s => decide (s.2.Perm r.2)).map
        fun s => (s.1 : ℝ)).sum :=
      List.single_le_sum (fun x hx => by
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact NNReal.coe_nonneg _) _
        (List.mem_map.mpr ⟨r, hmem, rfl⟩)
    linarith
  · intro ts k h ht lo
    have b := floorAgg k h lo
    rw [← total_real, ht] at b
    norm_num at b
    linarith

#print axioms ClaudeFloor24.floorNN
#print axioms ClaudeFloor24.floorReal
#print axioms ClaudeFloor24.mixW_scale
#print axioms ClaudeFloor24.slackIdentity
#print axioms ClaudeFloor24.floorAgg
#print axioms ClaudeFloor24.equality
#print axioms ClaudeFloor24.slacks
#print axioms ClaudeFloor24.named
#print axioms ClaudeFloor24.atLeast55Agg
#print axioms ClaudeFloor24.fairNormalized
#print axioms ClaudeFloor24.best
end ClaudeFloor24
