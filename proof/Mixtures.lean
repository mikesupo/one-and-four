import One
/- S.A.I.L. | Michael S. Moniz | Return 15.
   Finite mixtures after clearing positive rational weights to integers.
   For a weighted family, a participant is any term with positive weight. -/
namespace Mixtures
open Midpoint Corners Rigid Nearest Eighths Anchor
set_option maxHeartbeats 1800000

abbrev Terms := List (Nat × Cells)
def weight (ts : Terms) := (ts.map Prod.fst).sum
def weighted (ts : Terms) (f : Cells → Nat) :=
  (ts.map fun r => r.1 * f r.2).sum

def Mix (n : Nat) (xs : List Nat) (ts : Terms) : Prop :=
  (∀ r ∈ ts, PermBoard n r.2) ∧
  ∀ i, weighted ts (fun R => (Diag R).count i) = weight ts * xs.count i

def repeatList (d : Nat) (xs : List Nat) := (List.replicate d xs).flatten
def pooled (ts : Terms) := ts.flatMap (fun r => repeatList r.1 (Diag r.2))

theorem repeatCount (d i : Nat) (xs : List Nat) :
    (repeatList d xs).count i=d*xs.count i := by
  induction d with
  | zero => simp [repeatList]
  | succ d ih =>
    simp only [repeatList,List.replicate_succ,List.flatten_cons,List.count_append] at *
    rw [ih,Nat.succ_mul,Nat.add_comm]

theorem pooledCount (ts : Terms) (i : Nat) :
    (pooled ts).count i=weighted ts (fun R => (Diag R).count i) := by
  induction ts with
  | nil => simp [pooled,weighted]
  | cons r rs ih =>
    simp only [pooled,weighted,List.flatMap_cons,List.count_append,List.map_cons,List.sum_cons] at *
    rw [repeatCount,ih]

theorem pooledMass (ts : Terms) (L H : Nat → Bool) :
    mass L H (pooled ts) = weighted ts (fun R => mass L H (Diag R)) := by
  have rep : ∀ d xs, mass L H (repeatList d xs)=d*mass L H xs := by
    intro d xs
    induction d with
    | zero => simp [mass,repeatList]
    | succ d ih =>
      simp only [repeatList,List.replicate_succ,List.flatten_cons] at *
      rw [massAppend,ih,Nat.succ_mul,Nat.add_comm]
  induction ts with
  | nil => simp [weighted,pooled,mass]
  | cons r rs ih =>
    simp only [weighted,pooled,List.flatMap_cons,List.map_cons,List.sum_cons] at *
    rw [massAppend,rep,ih]

theorem participantSupport {n : Nat} {xs : List Nat} {ts : Terms} (h : Mix n xs ts)
    (r : Nat × Cells) (hr : r ∈ ts) (hp : 0<r.1) : Diag r.2 ⊆ xs := by
  intro i hi
  have mem : i ∈ pooled ts := by
    apply List.mem_flatMap.mpr
    exact ⟨r,hr,List.mem_flatten.mpr ⟨_,List.mem_replicate.mpr ⟨by omega,rfl⟩,hi⟩⟩
  have q := List.count_pos_iff.mpr mem
  rw [pooledCount,h.2] at q
  by_cases hx : i∈xs
  · exact hx
  · rw [List.count_eq_zero_of_not_mem hx,Nat.mul_zero] at q; omega

theorem saturated (ts : Terms) (g : Cells → Nat) (c : Nat)
    (le : ∀ r ∈ ts, 0<r.1 → g r.2 ≤ c) :
    weighted ts g ≤ weight ts * c ∧
    (weighted ts g = weight ts * c → ∀ r ∈ ts, 0<r.1 → g r.2=c) := by
  induction ts with
  | nil => simp [weighted,weight]
  | cons r rs ih =>
    obtain ⟨ub,eq⟩ := ih (fun t ht => le t (by simp [ht]))
    have cap : r.1*g r.2≤r.1*c := by
      by_cases z : r.1=0
      · simp [z]
      · exact Nat.mul_le_mul_left _ (le r List.mem_cons_self (by omega))
    have t1 : weighted (r::rs) g=r.1*g r.2+weighted rs g := rfl
    have t2 : weight (r::rs)=r.1+weight rs := rfl
    rw [t1,t2,Nat.add_mul]
    refine ⟨by omega,?_⟩
    intro he s hs hp
    rcases List.mem_cons.mp hs with rfl|ht
    · exact Nat.eq_of_mul_eq_mul_left hp (by omega)
    · exact eq (by omega) _ ht hp

theorem sharpMix (m a b : Nat) (hm : 4≤m) (ha : a≤2) (hb : b≤2)
    (ts : Terms) (h : Mix (4*m+a+b) (Primitive.sorted m a b) ts)
    (r : Nat × Cells) (hr : r∈ts) (hp : 0<r.1) :
    Diag r.2 ⊆ Primitive.sorted m a b ∧
    mass (lowTest a) (highTest (4*m+a+b) b) (Diag r.2) = 8+a+b := by
  let L := lowTest a
  let H := highTest (4*m+a+b) b
  let xs := Primitive.sorted m a b
  have perm : (pooled ts).Perm (repeatList (weight ts) xs) := by
    apply List.perm_iff_count.mpr
    intro i
    rw [pooledCount,repeatCount]; exact h.2 i
  have eq := massPerm L H perm
  rw [pooledMass] at eq
  have t : mass L H xs=8+a+b := (target m a b hm ha hb).2.2
  have rep : ∀ d, mass L H (repeatList d xs)=d*(8+a+b) := by
    intro d
    induction d with
    | zero => simp [mass,repeatList]
    | succ d ih =>
      simp only [repeatList,List.replicate_succ,List.flatten_cons] at *
      rw [massAppend,ih,t,Nat.succ_mul,Nat.add_comm]
  rw [rep] at eq
  have le : ∀ k ∈ ts, 0<k.1 → mass L H (Diag k.2) ≤ 8+a+b := by
    intro k hk hx
    exact (matchCut m a b hm ha hb _ (h.1 k hk) (participantSupport h k hk hx)).1
  exact ⟨participantSupport h r hr hp,
    (saturated ts (fun P => mass L H (Diag P)) _ le).2 eq r hr hp⟩

/-- A nearest positive-weight contributor has the P profile or is the actual Q board. -/
theorem nearestParticipant (m a b : Nat) (hm : 4≤m) (ha : a≤2) (hb : b≤2)
    (ts : Terms) (h : Mix (4*m+a+b) (Primitive.sorted m a b) ts)
    (r : Nat × Cells) (hr : r∈ts) (hp : 0<r.1)
    (tr : Trade (Primitive.sorted m a b) (Diag r.2) 2) :
    (Diag r.2).Perm (Diag (cells false (m-4) a b)) ∨
    r.2.Perm (cells true (m-4) a b) := by
  obtain ⟨sup,me⟩ := sharpMix m a b hm ha hb ts h r hr hp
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

#print axioms Mixtures.sharpMix
#print axioms Mixtures.nearestParticipant
end Mixtures
