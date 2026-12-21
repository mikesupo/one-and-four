import Half

/- S.A.I.L. | One and four | Michael S. Moniz
   Supplement 01. Finite mixtures over arbitrary nonnegative additive weights.
   Only the five laws in Cone are required. Nonzero means participating.
   Multiplication between weights, division and an approximation step are unnecessary. -/
namespace Weighted
open Midpoint Corners Rigid Nearest Eighths Anchor Mixtures
set_option maxHeartbeats 1800000
class Cone (W : Type) [Zero W] [Add W] : Prop where
  assoc : ∀ a b c : W, a + b + c = a + (b + c)
  comm : ∀ a b : W, a + b = b + a
  left : ∀ a : W, 0 + a = a
  cancel : ∀ a b c : W, a + b = a + c → b = c
  conical : ∀ a b : W, a + b = 0 → a = 0

instance : Cone Nat where
  assoc := Nat.add_assoc
  comm := Nat.add_comm
  left := Nat.zero_add
  cancel := fun _ _ _ => Nat.add_left_cancel
  conical := by intros; omega

abbrev TermsW (W : Type) := List (W × Cells)
variable {W : Type} [Zero W] [Add W]

def times (a : W) : Nat → W
  | 0 => 0
  | k+1 => times a k + a

def lin (ts : TermsW W) (g : Cells → Nat) : W :=
  match ts with
  | [] => 0
  | r::rs => times r.1 (g r.2) + lin rs g

def total (ts : TermsW W) := lin ts (fun _ => 1)

def MixW (n : Nat) (xs : List Nat) (ts : TermsW W) : Prop :=
  (∀ r ∈ ts, PermBoard n r.2) ∧
  ∀ i, lin ts (fun R => (Diag R).count i) = times (total ts) (xs.count i)

variable [Cone W]
open Cone
private theorem rightZ (a : W) : a + 0 = a := (comm _ _).trans (Cone.left _)
private theorem regroup (a b c d : W) : a + b + (c + d) = a + c + (b + d) := by
  rw [assoc, ←assoc b, comm b c, assoc c b, ←assoc]

theorem timesZero (k : Nat) : times (0 : W) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [times,ih,Cone.left]

theorem timesAdd (a : W) (k l : Nat) : times a (k+l) = times a k + times a l := by
  induction l with
  | zero => exact (rightZ _).symm
  | succ l ih => rw [Nat.add_succ,times,ih,times,assoc]

theorem linAdd (ts : TermsW W) (f g : Cells → Nat) :
    lin ts (fun R => f R + g R) = lin ts f + lin ts g := by
  induction ts with
  | nil => exact (Cone.left _).symm
  | cons r rs ih => simp only [lin,timesAdd,ih]; exact regroup _ _ _ _

theorem linConst (ts : TermsW W) (k : Nat) :
    lin ts (fun _ => k) = times (total ts) k := by
  induction k with
  | zero =>
    change lin ts (fun _ => 0) = 0
    induction ts with
    | nil => rfl
    | cons r rs ih => rw [lin,times,ih,Cone.left]
  | succ k ih =>
    rw [linAdd ts (fun _ => k) (fun _ => 1),ih,times]; rfl

theorem congrPositive {ts : TermsW W} {f g : Cells → Nat}
    (eq : ∀ r ∈ ts, r.1 ≠ 0 → f r.2 = g r.2) : lin ts f = lin ts g := by
  induction ts with
  | nil => rfl
  | cons r rs ih =>
    rw [lin,lin,ih (fun s hs => eq s (List.mem_cons_of_mem _ hs))]
    by_cases e : r.1 = 0
    · rw [e,timesZero,timesZero]
    · rw [eq r List.mem_cons_self e]

theorem zeroTerms {ts : TermsW W} {g : Cells → Nat} (h : lin ts g = 0)
    (r : W × Cells) (hr : r ∈ ts) (hp : r.1 ≠ 0) : g r.2 = 0 := by
  induction ts with
  | nil => cases hr
  | cons s ss ih =>
    rw [lin] at h
    rcases List.mem_cons.mp hr with e|ht
    · subst s
      have he := conical _ _ h
      cases hq : g r.2 with
      | zero => rfl
      | succ k =>
        rw [hq,times,comm] at he
        exact (hp (conical _ _ he)).elim
    · rw [comm] at h
      exact ih (conical _ _ h) ht

theorem support {n : Nat} {xs : List Nat} {ts : TermsW W} (h : MixW n xs ts)
    (r : W × Cells) (hr : r ∈ ts) (hp : r.1 ≠ 0) : Diag r.2 ⊆ xs := by
  intro i hi
  by_cases hx : i ∈ xs
  · exact hx
  · have e := h.2 i
    rw [List.count_eq_zero_of_not_mem hx,times] at e
    have z : (Diag r.2).count i = 0 := zeroTerms e r hr hp
    exact False.elim ((Nat.ne_of_gt (List.count_pos_iff.mpr hi)) z)

private theorem splitCount (xs : List Nat) (f : Nat → Bool) (i : Nat) :
    (xs.filter f).length =
    (xs.filter (fun j => f j && decide (j ≠ i))).length +
      (if f i then xs.count i else 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases e : x = i
    · subst x
      cases he : f i <;> simp [he,List.count_cons] at * <;> omega
    · cases he : f x <;> simp [he,List.count_cons,e,Ne.symm e] at * <;> omega

private theorem emptyFilter (xs : List Nat) (f : Nat → Bool)
    (no : ∀ j ∈ xs, f j = false) : (xs.filter f).length = 0 := by
  induction xs with
  | nil => rfl
  | cons i ys ih =>
    simp [no i List.mem_cons_self,ih (fun j hj => no j (List.mem_cons_of_mem _ hj))]

theorem filtered {n : Nat} {xs : List Nat} {ts : TermsW W} (h : MixW n xs ts)
    (f : Nat → Bool) :
    lin ts (fun R => ((Diag R).filter f).length) = times (total ts) (xs.filter f).length := by
  suffices aux : ∀ (ys : List Nat) (g : Nat → Bool), (∀ i ∈ xs, g i = true → i ∈ ys) →
      lin ts (fun R => ((Diag R).filter g).length) = times (total ts) (xs.filter g).length from
    aux xs f (fun _ hi _ => hi)
  intro ys
  induction ys with
  | nil =>
    intro g hg
    have nf : ∀ i ∈ xs, g i = false := by
      intro i hi
      cases e : g i with
      | false => rfl
      | true => cases hg i hi e
    rw [emptyFilter xs g nf,←linConst]
    exact congrPositive (fun r hr hp => emptyFilter _ _ (fun j hj => nf j (support h r hr hp hj)))
  | cons i ys ih =>
    intro g hg
    let v := fun j => g j && decide (j ≠ i)
    have sub : ∀ j ∈ xs, v j = true → j ∈ ys := by
      intro j hj he
      obtain ⟨e,ne⟩ := Bool.and_eq_true _ _ |>.mp he
      exact (List.mem_cons.mp (hg j hj e)).resolve_left (of_decide_eq_true ne)
    have q := ih v sub
    have z : (fun R => ((Diag R).filter g).length) =
        (fun R => ((Diag R).filter v).length + (if g i then (Diag R).count i else 0)) :=
      funext (fun R => splitCount _ _ i)
    rw [z,linAdd,q,splitCount xs g i,timesAdd]
    cases e : g i
    · exact congrArg (fun w => times (total ts) (xs.filter v).length + w) (linConst ts 0)
    · exact congrArg (fun w => times (total ts) (xs.filter v).length + w) (h.2 i)

theorem saturatedW {ts : TermsW W} (g : Cells → Nat) (c : Nat)
    (le : ∀ r ∈ ts, r.1 ≠ 0 → g r.2 ≤ c)
    (eq : lin ts g = times (total ts) c) :
    ∀ r ∈ ts, r.1 ≠ 0 → g r.2 = c := by
  let d := fun R => c - g R
  have z : lin ts g + lin ts d = lin ts g + 0 := by
    rw [rightZ,←linAdd,eq,←linConst]
    exact congrPositive (fun r hr hp => Nat.add_sub_of_le (le r hr hp))
  have hz := cancel _ _ _ z
  intro r hr hp
  have a := zeroTerms hz r hr hp
  have b := le r hr hp
  unfold d at a
  omega

/-- At every nonzero contributor both corner bounds are tight in aggregate. -/
theorem sharpW (m a b : Nat) (hm : 4≤m) (ha : a≤2) (hb : b≤2)
    (ts : TermsW W) (h : MixW (4*m+a+b) (Primitive.sorted m a b) ts)
    (r : W × Cells) (hr : r∈ts) (hp : r.1 ≠ 0) :
    Diag r.2 ⊆ Primitive.sorted m a b ∧
    mass (lowTest a) (highTest (4*m+a+b) b) (Diag r.2) = 8+a+b := by
  let L := lowTest a
  let H := highTest (4*m+a+b) b
  have t : mass L H (Primitive.sorted m a b) = 8+a+b := (target m a b hm ha hb).2.2
  have le : ∀ k ∈ ts, k.1 ≠ 0 → mass L H (Diag k.2) ≤ 8+a+b := by
    intro k hk hx
    exact (matchCut m a b hm ha hb _ (h.1 k hk) (support h k hk hx)).1
  have eq : lin ts (fun R => mass L H (Diag R)) = times (total ts) (8+a+b) := by
    rw [←t]
    unfold mass
    rw [linAdd,filtered h L,filtered h H,timesAdd]
  exact ⟨support h r hr hp, saturatedW _ _ le eq r hr hp⟩

/-- A nearest positive-weight contributor has the P profile or is the actual Q board. -/
theorem nearestParticipant (m a b : Nat) (hm : 4≤m) (ha : a≤2) (hb : b≤2)
    (ts : TermsW W) (h : MixW (4*m+a+b) (Primitive.sorted m a b) ts)
    (r : W × Cells) (hr : r∈ts) (hp : r.1 ≠ 0)
    (tr : Trade (Primitive.sorted m a b) (Diag r.2) 2) :
    (Diag r.2).Perm (Diag (cells false (m-4) a b)) ∨
    r.2.Perm (cells true (m-4) a b) := by
  obtain ⟨sup,me⟩ := sharpW m a b hm ha hb ts h r hr hp
  rcases axis m a b hm ha hb r.2 (h.1 r hr) sup me tr with e|e
  · right
    apply minusProfile m a b hm ha hb r.2 (h.1 r hr)
    intro i
    have w := (e.count_eq i).symm
    rw [List.count_append,List.count_append,ends_count,ends_count,Nat.add_comm,Nat.add_comm (offset _ _ _ false _)] at w
    exact w
  · left
    apply List.perm_iff_count.mpr
    intro i
    have w := (e.count_eq i).symm
    rw [List.count_append,List.count_append,ends_count,ends_count,Nat.add_comm,Nat.add_comm (offset _ _ _ true _)] at w
    have z := ((byFour (m-4) a b ha hb).2.2.2 i).1
    unfold N at z
    rw [show m-4+4=m by omega] at z
    exact Nat.add_right_cancel (w.trans z.symm)

/-- Sum of all copies of Q, including reordered cells. The doubled mass
    equation also holds when the total mass vanishes. -/
theorem halfWeight (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (ts : TermsW W) (h : MixW (4*m+a+b) (Primitive.sorted m a b) ts)
    (near : ∀ r ∈ ts, r.1 ≠ 0 → Trade (Primitive.sorted m a b) (Diag r.2) 2) :
    lin ts (isQ (cells true (m-4) a b)) + lin ts (isQ (cells true (m-4) a b)) = total ts := by
  classical
  have hf := (byFour (m-4) a b ha hb).2.2.2 (4+a)
  unfold N at hf
  rw [show m-4+4=m by omega] at hf
  have e1 : 5+a ≠ 4+a := by omega
  have e2 : 2*(4*m+a+b)-(4+b) ≠ 4+a := by omega
  have e3 : 2*(4*m+a+b)-(5+b) ≠ 4+a := by omega
  simp [offset,minus,opp,hit,e1,e2,e3] at hf
  let g := fun R => (Diag R).count (4+a)
  have point : ∀ r ∈ ts, r.1 ≠ 0 →
      g r.2 + 1 = (Primitive.sorted m a b).count (4+a) +
        2 * isQ (cells true (m-4) a b) r.2 := by
    intro r hr hp
    unfold g isQ
    split
    · next eq =>
        have z : (Diag r.2).Perm (Diag (cells true (m-4) a b)) := eq.map label
        rw [z.count_eq]
        omega
    · next ne =>
        have z := (nearestParticipant m a b hm ha hb ts h r hr hp (near r hr hp)).resolve_right ne
        rw [z.count_eq]
        omega
  let q := isQ (cells true (m-4) a b)
  let c := (Primitive.sorted m a b).count (4+a)
  have w : lin ts (fun R => g R+1) = lin ts (fun R => c + (q R + q R)) := by
    refine congrPositive ?_
    intro r hr hp
    exact (point r hr hp).trans (by rw [Nat.two_mul])
  rw [linAdd,linAdd,linAdd,linConst ts c] at w
  change lin ts g + total ts = times (total ts) c + (lin ts q + lin ts q) at w
  have eq : lin ts g = times (total ts) c := h.2 (4+a)
  rw [eq] at w
  exact (cancel _ _ _ w).symm

#print axioms Weighted.sharpW
#print axioms Weighted.nearestParticipant
#print axioms Weighted.halfWeight
end Weighted
