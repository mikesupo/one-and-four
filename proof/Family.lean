import Nearest
/- S.A.I.L. | Michael S. Moniz | Return 13. Every family member. -/
namespace Nearest
open Midpoint Corners Primitive Eighths

def Optimal (n k a b : Nat) (xs : List Nat) : Prop :=
  Witness n k xs ∧ LeastTwo n xs ∧
  ∃ P Q, Twin n xs P Q ∧ Four n a b xs P Q ∧
      Trade xs (Diag P) 2 ∧ Trade xs (Diag Q) 2 ∧
      ∀ R, PermBoard n R → ∀ t, Trade xs (Diag R) t → 2≤t

theorem family (m a b : Nat) (hm : 4≤m) (ha : a≤2) (hb : b≤2) :
    Optimal (4*m+a+b) (kCorner a+kCorner b) a b (Primitive.sorted m a b) := by
  obtain ⟨w,lt,P,Q,t,z⟩ := Midpoint.family m a b hm ha hb
  refine ⟨w,lt,P,Q,t,z,?_,?_,lower w.2.1 w.2.2.2.2.2⟩
  · exact upper (n:=4*m+a+b) (a:=a) (b:=b) (q:=false) (fun i => (z.2.2.2 i).1)
  · exact upper (n:=4*m+a+b) (a:=a) (b:=b) (q:=true) (fun i => (z.2.2.2 i).2)

#print axioms Nearest.family
end Nearest
