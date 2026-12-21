import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic.Linarith
import Scaled
import Boundary19

/- Claude | S.A.I.L. Return 21 | One and four, Supplement 01.
   Nonnegative real masses for Weights.lean. Lean 4.19.0, Mathlib v4.19.0 (c44e0c8).
   Same five-law instance as Astra's candidate. Weighted.times and Weighted.lin are related
   to multiplication by the count and to ordinary sums, in NNReal and after coercion to Real.
   Checks: the two specializations, Q mass exactly 1/2, duplicate and reordered copies of Q,
   zero-weight terms (also non-nearest ones), the all-zero boundary, and the order-19
   farther pair at weights 1/2, 1/2 (Q mass 0). -/
open scoped NNReal
namespace ClaudeNNReal
open Weighted Midpoint Corners Nearest Eighths Mixtures

instance nnCone : Weighted.Cone ℝ≥0 where
  assoc := fun a b c => add_assoc a b c
  comm := fun a b => add_comm a b
  left := fun a => zero_add a
  cancel := fun _ _ _ h => add_left_cancel h
  conical := by
    intro a b h
    have h0 : (0 : ℝ≥0) ≤ b := bot_le
    have h1 : a ≤ a+b := le_add_of_nonneg_right h0
    rw [h] at h1
    exact le_antisymm h1 bot_le

/-! ## 1. `times` and `lin` as ordinary arithmetic -/

theorem times_eq (a : ℝ≥0) (k : Nat) : Weighted.times a k = (k : ℝ≥0) * a := by
  induction k with
  | zero => simp [Weighted.times]
  | succ k ih => rw [Weighted.times, ih]; push_cast; ring

theorem times_smul (a : ℝ≥0) (k : Nat) : Weighted.times a k = k • a := by
  rw [times_eq, nsmul_eq_mul]

theorem times_real (a : ℝ≥0) (k : Nat) :
    ((Weighted.times a k : ℝ≥0) : ℝ) = (k : ℝ) * (a : ℝ) := by
  rw [times_eq, NNReal.coe_mul, NNReal.coe_natCast]

theorem lin_eq (ts : Weighted.TermsW ℝ≥0) (g : Cells → Nat) :
    Weighted.lin ts g = (ts.map fun r => (g r.2 : ℝ≥0) * r.1).sum := by
  induction ts with
  | nil => simp [Weighted.lin]
  | cons r rs ih => rw [Weighted.lin, ih, times_eq]; simp

theorem lin_real (ts : Weighted.TermsW ℝ≥0) (g : Cells → Nat) :
    ((Weighted.lin ts g : ℝ≥0) : ℝ) = (ts.map fun r => (g r.2 : ℝ) * (r.1 : ℝ)).sum := by
  induction ts with
  | nil => simp [Weighted.lin]
  | cons r rs ih => rw [Weighted.lin, NNReal.coe_add, ih, times_real]; simp

theorem total_eq (ts : Weighted.TermsW ℝ≥0) :
    Weighted.total ts = (ts.map Prod.fst).sum := by
  unfold Weighted.total; rw [lin_eq]; simp

theorem total_real (ts : Weighted.TermsW ℝ≥0) :
    ((Weighted.total ts : ℝ≥0) : ℝ) = (ts.map fun r => (r.1 : ℝ)).sum := by
  unfold Weighted.total; rw [lin_real]; simp

/-- MixW over ℝ≥0, written as real equations: every listed board is a permutation and
    sum_r w_r * count_i(r) = (sum_r w_r) * z_i for every label i. -/
theorem mixW_real (n : Nat) (xs : List Nat) (ts : Weighted.TermsW ℝ≥0) :
    Weighted.MixW n xs ts ↔ (∀ r ∈ ts, PermBoard n r.2) ∧
      ∀ i, (ts.map fun r => (((Diag r.2).count i : ℕ) : ℝ) * (r.1 : ℝ)).sum =
        (ts.map fun r => (r.1 : ℝ)).sum * (xs.count i : ℝ) := by
  unfold Weighted.MixW
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  rw [← NNReal.coe_inj, lin_real, times_real, total_real, mul_comm ((xs.count i : ℕ) : ℝ)]

/-! ## 2. The two specializations (as in the candidate) and what follows -/

theorem nearestReal (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (ts : Weighted.TermsW ℝ≥0)
    (h : Weighted.MixW (4*m+a+b) (Primitive.sorted m a b) ts)
    (r : ℝ≥0 × Cells) (hr : r ∈ ts) (hp : 0 < r.1)
    (tr : Trade (Primitive.sorted m a b) (Diag r.2) 2) :
    (Diag r.2).Perm (Diag (cells false (m-4) a b)) ∨
    r.2.Perm (cells true (m-4) a b) :=
  Weighted.nearestParticipant m a b hm ha hb ts h r hr (ne_of_gt hp) tr

/-- The doubled identity over ℝ≥0, valid at any total, zero included. -/
theorem doubledReal (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (ts : Weighted.TermsW ℝ≥0)
    (h : Weighted.MixW (4*m+a+b) (Primitive.sorted m a b) ts)
    (near : ∀ r ∈ ts, 0 < r.1 → Trade (Primitive.sorted m a b) (Diag r.2) 2) :
    Weighted.lin ts (isQ (cells true (m-4) a b)) * 2 = Weighted.total ts := by
  rw [mul_two]
  exact Weighted.halfWeight m a b hm ha hb ts h
    (fun r hr hn => near r hr (pos_iff_ne_zero.mpr hn))

theorem halfReal (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (ts : Weighted.TermsW ℝ≥0)
    (h : Weighted.MixW (4*m+a+b) (Primitive.sorted m a b) ts)
    (norm : Weighted.total ts = 1)
    (near : ∀ r ∈ ts, 0 < r.1 → Trade (Primitive.sorted m a b) (Diag r.2) 2) :
    Weighted.lin ts (isQ (cells true (m-4) a b)) = (1 : ℝ≥0)/2 := by
  have aux := doubledReal m a b hm ha hb ts h near
  rw [norm] at aux
  exact (eq_div_iff (two_ne_zero : (2 : ℝ≥0) ≠ 0)).2 aux

/-- The same mass as a real number. -/
theorem halfReal_coe (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (ts : Weighted.TermsW ℝ≥0)
    (h : Weighted.MixW (4*m+a+b) (Primitive.sorted m a b) ts)
    (norm : Weighted.total ts = 1)
    (near : ∀ r ∈ ts, 0 < r.1 → Trade (Primitive.sorted m a b) (Diag r.2) 2) :
    ((Weighted.lin ts (isQ (cells true (m-4) a b)) : ℝ≥0) : ℝ) = 1/2 := by
  rw [halfReal m a b hm ha hb ts h norm near]; simp

/-- A proportion needs only a nonzero total. -/
theorem halfProportion (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (ts : Weighted.TermsW ℝ≥0)
    (h : Weighted.MixW (4*m+a+b) (Primitive.sorted m a b) ts)
    (hT : Weighted.total ts ≠ 0)
    (near : ∀ r ∈ ts, 0 < r.1 → Trade (Primitive.sorted m a b) (Diag r.2) 2) :
    Weighted.lin ts (isQ (cells true (m-4) a b)) / Weighted.total ts = 1/2 := by
  rw [div_eq_iff hT, ← doubledReal m a b hm ha hb ts h near]
  rw [one_div, mul_comm _ (2 : ℝ≥0), ← mul_assoc, inv_mul_cancel₀ (two_ne_zero), one_mul]

/-- At total zero the doubled identity forces Q mass zero; no proportion is defined. -/
theorem zeroTotal (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (ts : Weighted.TermsW ℝ≥0)
    (h : Weighted.MixW (4*m+a+b) (Primitive.sorted m a b) ts)
    (hT : Weighted.total ts = 0)
    (near : ∀ r ∈ ts, 0 < r.1 → Trade (Primitive.sorted m a b) (Diag r.2) 2) :
    Weighted.lin ts (isQ (cells true (m-4) a b)) = 0 := by
  have aux := doubledReal m a b hm ha hb ts h near
  rw [hT] at aux
  exact (mul_eq_zero.mp aux).resolve_right two_ne_zero

/-! ## 3. Zero weights -/

theorem lin_append (ts zs : Weighted.TermsW ℝ≥0) (g : Cells → Nat) :
    Weighted.lin (ts ++ zs) g = Weighted.lin ts g + Weighted.lin zs g := by
  rw [lin_eq, lin_eq, lin_eq, List.map_append, List.sum_append]

theorem lin_zeros (zs : Weighted.TermsW ℝ≥0) (hz : ∀ r ∈ zs, r.1 = 0) (g : Cells → Nat) :
    Weighted.lin zs g = 0 := by
  induction zs with
  | nil => rfl
  | cons r rs ih =>
    rw [Weighted.lin, hz r List.mem_cons_self, ih (fun s hs => hz s (List.mem_cons_of_mem _ hs)),
      times_eq, mul_zero, zero_add]

/-- Appending zero-weight permutation boards changes no mass and keeps MixW. -/
theorem mixW_appendZeros {n : Nat} {xs : List Nat} {ts zs : Weighted.TermsW ℝ≥0}
    (h : Weighted.MixW n xs ts) (pz : ∀ r ∈ zs, PermBoard n r.2) (hz : ∀ r ∈ zs, r.1 = 0) :
    Weighted.MixW n xs (ts ++ zs) := by
  refine ⟨?_, fun i => ?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with e|e
    · exact h.1 r e
    · exact pz r e
  · have e := h.2 i
    unfold Weighted.total at e ⊢
    rw [lin_append, lin_append, lin_zeros zs hz, lin_zeros zs hz, add_zero, add_zero]
    exact e

/-- Any list of zero-weight permutation boards is a MixW with total zero. -/
theorem allZero {n : Nat} (xs : List Nat) (zs : Weighted.TermsW ℝ≥0)
    (pz : ∀ r ∈ zs, PermBoard n r.2) (hz : ∀ r ∈ zs, r.1 = 0) (g : Cells → Nat) :
    Weighted.MixW n xs zs ∧ Weighted.total zs = 0 ∧ Weighted.lin zs g = 0 := by
  have t : Weighted.total zs = 0 := lin_zeros zs hz _
  refine ⟨⟨pz, fun i => ?_⟩, t, lin_zeros zs hz g⟩
  rw [lin_zeros zs hz, t, times_eq, mul_zero]

/-- The scaled pair at weight 1/2 plus any zero-weight permutation boards
    (nearest or not) has total one and Q mass exactly one half. -/
theorem halfWithZeros (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (zs : Weighted.TermsW ℝ≥0)
    (pz : ∀ r ∈ zs, PermBoard (4*m+a+b) r.2) (hz : ∀ r ∈ zs, r.1 = 0) :
    Weighted.MixW (4*m+a+b) (Primitive.sorted m a b) (scaled m a b ((1:ℝ≥0)/2) ++ zs) ∧
    Weighted.total (scaled m a b ((1:ℝ≥0)/2) ++ zs) = 1 ∧
    Weighted.lin (scaled m a b ((1:ℝ≥0)/2) ++ zs) (isQ (cells true (m-4) a b)) = 1/2 := by
  obtain ⟨mx, near, tot, _⟩ := scaledPair m a b hm ha hb ((1:ℝ≥0)/2)
  have mz := mixW_appendZeros mx pz hz
  have t1 : Weighted.total (scaled m a b ((1:ℝ≥0)/2) ++ zs) = 1 := by
    unfold Weighted.total
    rw [lin_append, lin_zeros zs hz, add_zero]
    exact tot.trans (add_halves 1)
  refine ⟨mz, t1, halfReal m a b hm ha hb _ mz t1 ?_⟩
  intro r hr hp
  rcases List.mem_append.mp hr with e|e
  · exact near r e
  · exact absurd (hz r e) (ne_of_gt hp)

/-! ## 4. Concrete checks -/

theorem isQ_values (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    isQ (cells true (m-4) a b) (cells false (m-4) a b) = 0 ∧
    isQ (cells true (m-4) a b) (cells true (m-4) a b) = 1 ∧
    isQ (cells true (m-4) a b) (cells true (m-4) a b).reverse = 1 := by
  have e := (canonicalHalf m a b hm ha hb).2.2.2
  have h1 : isQ (cells true (m-4) a b) (cells true (m-4) a b) = 1 := by
    simp [isQ, List.Perm.refl]
  have h2 : isQ (cells true (m-4) a b) (cells true (m-4) a b).reverse = 1 := by
    simp [isQ, List.reverse_perm]
  simp only [unitPair, weighted, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.one_mul, Nat.add_zero, h1] at e
  exact ⟨by omega, h1, h2⟩

/-- Duplicate copies of Q, one of them with its cells listed in reverse order. -/
noncomputable def dupQ (m a b : Nat) : Weighted.TermsW ℝ≥0 :=
  [((1:ℝ≥0)/2, cells false (m-4) a b), ((1:ℝ≥0)/4, cells true (m-4) a b),
   ((1:ℝ≥0)/4, (cells true (m-4) a b).reverse)]

theorem dupQ_check (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    Weighted.MixW (4*m+a+b) (Primitive.sorted m a b) (dupQ m a b) ∧
    Weighted.total (dupQ m a b) = 1 ∧
    Weighted.lin (dupQ m a b) (isQ (cells true (m-4) a b)) = 1/2 ∧
    (∀ r ∈ dupQ m a b, 0 < r.1 → Trade (Primitive.sorted m a b) (Diag r.2) 2) := by
  obtain ⟨mx, near, _, _⟩ := canonicalHalf m a b hm ha hb
  obtain ⟨q0, q1, q2⟩ := isQ_values m a b hm ha hb
  have pP : PermBoard (4*m+a+b) (cells false (m-4) a b) := mx.1 _ List.mem_cons_self
  have pQ : PermBoard (4*m+a+b) (cells true (m-4) a b) :=
    mx.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have nP : Trade (Primitive.sorted m a b) (Diag (cells false (m-4) a b)) 2 :=
    near _ List.mem_cons_self Nat.one_pos
  have nQ : Trade (Primitive.sorted m a b) (Diag (cells true (m-4) a b)) 2 :=
    near _ (List.mem_cons_of_mem _ List.mem_cons_self) Nat.one_pos
  have dr : Diag (cells true (m-4) a b).reverse = (Diag (cells true (m-4) a b)).reverse := by
    simp [Diag, List.map_reverse]
  have pR : PermBoard (4*m+a+b) (cells true (m-4) a b).reverse := by
    have h1 : ((cells true (m-4) a b).reverse.map Prod.fst).Perm (List.range' 1 (4*m+a+b)) := by
      rw [List.map_reverse]; exact (List.reverse_perm _).trans pQ.1
    have h2 : ((cells true (m-4) a b).reverse.map Prod.snd).Perm (List.range' 1 (4*m+a+b)) := by
      rw [List.map_reverse]; exact (List.reverse_perm _).trans pQ.2
    exact ⟨h1, h2⟩
  have mix : Weighted.MixW (4*m+a+b) (Primitive.sorted m a b) (dupQ m a b) := by
    rw [mixW_real]
    refine ⟨?_, fun i => ?_⟩
    · intro r hr
      simp only [dupQ, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl
      · exact pP
      · exact pQ
      · exact pR
    · have e' : (Diag (cells false (m-4) a b)).count i + (Diag (cells true (m-4) a b)).count i =
          2 * (Primitive.sorted m a b).count i := by
        have e := mx.2 i
        simp only [unitPair, weighted, weight, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil] at e
        omega
      have ec : ((Diag (cells false (m-4) a b)).count i : ℝ) +
          ((Diag (cells true (m-4) a b)).count i : ℝ) =
          2 * ((Primitive.sorted m a b).count i : ℝ) := by exact_mod_cast e'
      have cr : (Diag (cells true (m-4) a b).reverse).count i =
          (Diag (cells true (m-4) a b)).count i := by
        rw [dr]; exact (List.reverse_perm _).count_eq i
      simp only [dupQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cr]
      push_cast
      linarith
  have tot : Weighted.total (dupQ m a b) = 1 := by
    rw [total_eq]; simp only [dupQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [← NNReal.coe_inj]; push_cast; norm_num
  have mass : Weighted.lin (dupQ m a b) (isQ (cells true (m-4) a b)) = 1/2 := by
    rw [lin_eq]
    simp only [dupQ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, q0, q1, q2]
    rw [← NNReal.coe_inj]; push_cast; norm_num
  have nr : ∀ r ∈ dupQ m a b, 0 < r.1 → Trade (Primitive.sorted m a b) (Diag r.2) 2 := by
    intro r hr _
    simp only [dupQ, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact nP
    · exact nQ
    · obtain ⟨u, v, hu, hv, hp⟩ := nQ
      exact ⟨u, v, hu, hv, hp.trans (by rw [dr]; exact (List.reverse_perm _).symm.append_left v)⟩
  exact ⟨mix, tot, mass, nr⟩

/-- The theorem's own conclusion agrees with the direct mass on dupQ. -/
theorem dupQ_viaTheorem (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    Weighted.lin (dupQ m a b) (isQ (cells true (m-4) a b)) = 1/2 := by
  obtain ⟨mix, tot, _, nr⟩ := dupQ_check m a b hm ha hb
  exact halfReal m a b hm ha hb _ mix tot nr

/-- Zero-weight terms need not be nearest: the order-19 boards R and S are four
    replacements from z, yet with weight zero they leave the Q mass at 1/2. -/
theorem zeroNonNearest :
    ¬ Trade Boundary19.z (Diag Boundary19.R) 2 ∧
    Weighted.MixW 19 Boundary19.z
      (scaled 4 1 2 ((1:ℝ≥0)/2) ++ [(0, Boundary19.R), (0, Boundary19.S), (0, Boundary19.q)]) ∧
    Weighted.total
      (scaled 4 1 2 ((1:ℝ≥0)/2) ++ [(0, Boundary19.R), (0, Boundary19.S), (0, Boundary19.q)]) = 1 ∧
    Weighted.lin
      (scaled 4 1 2 ((1:ℝ≥0)/2) ++ [(0, Boundary19.R), (0, Boundary19.S), (0, Boundary19.q)])
      (isQ Boundary19.q) = 1/2 := by
  obtain ⟨tw, ⟨_, fR⟩, _, _, _⟩ := Boundary19.fartherPair
  have pq : PermBoard 19 Boundary19.q :=
    (canonicalHalf 4 1 2 (by decide) (by decide) (by decide)).1.1 _
      (List.mem_cons_of_mem _ List.mem_cons_self)
  have pz : ∀ r ∈ [((0:ℝ≥0), Boundary19.R), (0, Boundary19.S), (0, Boundary19.q)],
      PermBoard (4*4+1+2) r.2 := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact tw.1
    · exact tw.2.1
    · exact pq
  have hz : ∀ r ∈ [((0:ℝ≥0), Boundary19.R), (0, Boundary19.S), (0, Boundary19.q)], r.1 = 0 := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl <;> rfl
  obtain ⟨mx, t1, q1⟩ := halfWithZeros 4 1 2 (by decide) (by decide) (by decide) _ pz hz
  exact ⟨fun t => absurd (fR 2 t) (by decide), mx, t1, q1⟩

/-- All-zero boundary: MixW holds, total and Q mass are zero, so the
    normalization hypothesis of halfReal cannot be met and no proportion exists. -/
theorem allZeroBoundary (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    let ts : Weighted.TermsW ℝ≥0 :=
      [(0, cells false (m-4) a b), (0, cells true (m-4) a b), (0, cells true (m-4) a b)]
    Weighted.MixW (4*m+a+b) (Primitive.sorted m a b) ts ∧ Weighted.total ts = 0 ∧
    Weighted.lin ts (isQ (cells true (m-4) a b)) = 0 ∧ Weighted.total ts ≠ 1 := by
  intro ts
  obtain ⟨mx, _, _, _⟩ := canonicalHalf m a b hm ha hb
  have pP : PermBoard (4*m+a+b) (cells false (m-4) a b) := mx.1 _ List.mem_cons_self
  have pQ : PermBoard (4*m+a+b) (cells true (m-4) a b) :=
    mx.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have pz : ∀ r ∈ ts, PermBoard (4*m+a+b) r.2 := by
    intro r hr
    simp only [ts, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact pP
    · exact pQ
    · exact pQ
  have hz : ∀ r ∈ ts, r.1 = 0 := by
    intro r hr
    simp only [ts, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl <;> rfl
  obtain ⟨mz, t0, l0⟩ := allZero (Primitive.sorted m a b) ts pz hz (isQ (cells true (m-4) a b))
  exact ⟨mz, t0, l0, by rw [t0]; exact zero_ne_one⟩

/-- The farther order-19 pair at real weights 1/2, 1/2: a valid mixture of total one
    whose Q mass is 0, not 1/2. The nearest hypothesis cannot be dropped. -/
theorem fartherPairReal :
    Weighted.MixW 19 Boundary19.z [((1:ℝ≥0)/2, Boundary19.R), ((1:ℝ≥0)/2, Boundary19.S)] ∧
    Weighted.total [((1:ℝ≥0)/2, Boundary19.R), ((1:ℝ≥0)/2, Boundary19.S)] = 1 ∧
    Weighted.lin [((1:ℝ≥0)/2, Boundary19.R), ((1:ℝ≥0)/2, Boundary19.S)] (isQ Boundary19.q) = 0 := by
  obtain ⟨tw, _, _, nr, ns⟩ := Boundary19.fartherPair
  have iR : isQ Boundary19.q Boundary19.R = 0 := by simp [isQ, nr]
  have iS : isQ Boundary19.q Boundary19.S = 0 := by simp [isQ, ns]
  refine ⟨?_, ?_, ?_⟩
  · rw [mixW_real]
    refine ⟨?_, fun i => ?_⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl
      · exact tw.1
      · exact tw.2.1
    · have e : ((Diag Boundary19.R).count i : ℝ) + ((Diag Boundary19.S).count i : ℝ) =
          2 * (Boundary19.z.count i : ℝ) := by exact_mod_cast tw.2.2 i
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast
      linarith
  · rw [total_eq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [← NNReal.coe_inj]; push_cast; norm_num
  · rw [lin_eq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, iR, iS]
    norm_num

#print axioms ClaudeNNReal.times_eq
#print axioms ClaudeNNReal.times_smul
#print axioms ClaudeNNReal.times_real
#print axioms ClaudeNNReal.lin_eq
#print axioms ClaudeNNReal.lin_real
#print axioms ClaudeNNReal.total_eq
#print axioms ClaudeNNReal.total_real
#print axioms ClaudeNNReal.mixW_real
#print axioms ClaudeNNReal.nearestReal
#print axioms ClaudeNNReal.doubledReal
#print axioms ClaudeNNReal.halfReal
#print axioms ClaudeNNReal.halfReal_coe
#print axioms ClaudeNNReal.halfProportion
#print axioms ClaudeNNReal.zeroTotal
#print axioms ClaudeNNReal.mixW_appendZeros
#print axioms ClaudeNNReal.allZero
#print axioms ClaudeNNReal.halfWithZeros
#print axioms ClaudeNNReal.isQ_values
#print axioms ClaudeNNReal.dupQ_check
#print axioms ClaudeNNReal.dupQ_viaTheorem
#print axioms ClaudeNNReal.zeroNonNearest
#print axioms ClaudeNNReal.allZeroBoundary
#print axioms ClaudeNNReal.fartherPairReal
end ClaudeNNReal
