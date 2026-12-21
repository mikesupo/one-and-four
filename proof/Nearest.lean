import Midpoints
/- S.A.I.L. | Michael S. Moniz | Return 11
   Exact nearest attainable histogram, using the multiset replacement metric.
   A trade of size k balances two lists by adding k entries on each side.
   Common padding is allowed. -/
namespace Nearest
open Midpoint Corners Primitive Eighths
set_option maxHeartbeats 1500000

def Trade (xs ys : List Nat) (k : Nat) : Prop :=
  ∃ u v : List Nat, u.length=k ∧ v.length=k ∧ (u++xs).Perm (v++ys)

theorem sameSum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum=ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jk => exact ih.trans jk

theorem tiny {xs ys : List Nat} {k : Nat} (t : Trade xs ys k)
    (e : xs.sum = ys.sum) (hk : k<2) : xs.Perm ys := by
  obtain ⟨u,v,hu,hv,h⟩ := t
  have w := sameSum h
  cases u with
  | nil =>
    have : v=[] := List.length_eq_zero_iff.mp (by simpa [hv] using hu.symm)
    subst v; exact h
  | cons i u =>
    cases v with
    | nil => simp at hu hv; omega
    | cons j v =>
      simp only [List.length_cons] at hu hv
      have uu : u=[] := List.length_eq_zero_iff.mp (by omega)
      have vv : v=[] := List.length_eq_zero_iff.mp (by omega)
      subst u; subst v
      simp only [List.cons_append,List.nil_append,List.sum_cons] at w h
      have he : i=j := by omega
      subst i
      exact h.cons_inv

theorem moment (P : Cells) (h : ∀ e ∈ P, 1≤e.1) :
    (Diag P).sum + P.length = (P.map Prod.fst).sum+(P.map Prod.snd).sum := by
  induction P with
  | nil => rfl
  | cons e es ih =>
    have he := h e (by simp)
    have hx := ih (fun x h' => h x (by simp [h']))
    simp only [Diag,List.map_cons,List.sum_cons,List.length_cons,label] at hx ⊢
    omega

theorem rangeSum (n : Nat) : (List.range' 1 n).sum + (List.range' 1 n).sum = n*n+n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have snoc : ∀ xs : List Nat, (xs++[1+n]).sum = xs.sum+(1+n) := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ht => simp [ht,Nat.add_assoc]
    rw [List.range'_1_concat,snoc]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega

theorem square {P : Cells} {n : Nat} (h : PermBoard n P) : (Diag P).sum=n*n := by
  have e := moment P (by
    intro x hx
    obtain ⟨i,_,hi⟩ := List.mem_range'.mp (grid _ _ h x hx).1
    omega)
  have t := h.1.length_eq
  simp only [List.length_map,List.length_range'] at t
  rw [sameSum h.1,sameSum h.2,rangeSum,t] at e
  omega

theorem lower {n : Nat} {xs : List Nat} (ht : xs.sum=n*n) (h : ¬Realizable n xs)
    (R : Cells) (hr : PermBoard n R) (k : Nat) (t : Trade xs (Diag R) k) : 2 ≤ k := by
  by_cases hk : 2 ≤ k
  · exact hk
  have hp := tiny t (ht.trans (square hr).symm) (by omega)
  exact False.elim (h ⟨R,hr.1,hr.2,hp.symm⟩)

def ends (n a b : Nat) (q : Bool) := [minus q a,opp n (minus q b)]
theorem ends_count (n a b i : Nat) (q : Bool) :
    (ends n a b q).count i = offset n a b q (hit i) := by
  simp [ends,List.count_cons,offset,hit,Nat.add_comm]

theorem upper {xs : List Nat} {P : Cells} {n a b : Nat} {q : Bool}
    (h : ∀ i, (Diag P).count i + offset n a b q (hit i) =
      xs.count i + offset n a b (!q) (hit i)) : Trade xs (Diag P) 2 := by
  refine ⟨ends n a b (!q),ends n a b q,rfl,rfl,List.perm_iff_count.mpr ?_⟩
  intro i
  rw [List.count_append,List.count_append,ends_count,ends_count]
  have := h i
  omega

theorem allOrders (n : Nat) (hn : 16 ≤ n) :
    ∃ a b xs P Q, a≤2 ∧ b≤2 ∧
      Witness n (if n%4=3 then 3 else 2) xs ∧ LeastTwo n xs ∧
      Twin n xs P Q ∧ Four n a b xs P Q ∧
      Trade xs (Diag P) 2 ∧ Trade xs (Diag Q) 2 ∧
      ∀ R, PermBoard n R → ∀ k, Trade xs (Diag R) k → 2≤k := by
  obtain ⟨a,b,xs,ha,hb,w,lt,P,Q,t,z⟩ := Midpoint.allOrders n hn
  refine ⟨a,b,xs,P,Q,ha,hb,w,lt,t,z,?_,?_,lower w.2.1 w.2.2.2.2.2⟩
  · exact upper (n:=n) (a:=a) (b:=b) (q:=false) (fun i => (z.2.2.2 i).1)
  · exact upper (n:=n) (a:=a) (b:=b) (q:=true) (fun i => (z.2.2.2 i).2)

#print axioms Nearest.lower
#print axioms Nearest.allOrders
end Nearest
