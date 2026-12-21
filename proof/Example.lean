import Half
/- S.A.I.L. | Michael S. Moniz | Return 19
   Every member has a concrete two-term mixture realizing halfWeight. -/
namespace Mixtures
open Midpoint Corners Rigid Nearest Eighths Anchor

def unitPair (m a b : Nat) : Terms :=
  [(1, cells false (m-4) a b), (1, cells true (m-4) a b)]

/-- The two explicit boards satisfy both hypotheses, have total weight two,
    and give weight one to the unique minus board (up to cell ordering). -/
theorem canonicalHalf (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    Mix (4*m+a+b) (Primitive.sorted m a b) (unitPair m a b) ∧
    (∀ r ∈ unitPair m a b, 0 < r.1 →
      Trade (Primitive.sorted m a b) (Diag r.2) 2) ∧
    weight (unitPair m a b) = 2 ∧
    weighted (unitPair m a b) (isQ (cells true (m-4) a b)) = 1 := by
  have ht := average (m-4) a b ha hb
  have hf := byFour (m-4) a b ha hb
  unfold N at ht hf
  rw [show m-4+4=m by omega] at ht hf
  have mx : Mix (4*m+a+b) (Primitive.sorted m a b) (unitPair m a b) := by
    constructor
    · intro r hr
      simp only [unitPair,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · exact ht.1
      · exact ht.2.1
    · intro i
      simpa [unitPair,weighted,weight] using ht.2.2 i
  have near : ∀ r ∈ unitPair m a b, 0 < r.1 →
      Trade (Primitive.sorted m a b) (Diag r.2) 2 := by
    intro r hr _
    simp only [unitPair,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact upper (n:=4*m+a+b) (a:=a) (b:=b) (q:=false) (fun i => (hf.2.2.2 i).1)
    · exact upper (n:=4*m+a+b) (a:=a) (b:=b) (q:=true) (fun i => (hf.2.2.2 i).2)
  have hw := halfWeight m a b hm ha hb _ mx near
  have h2 : weight (unitPair m a b) = 2 := rfl
  exact ⟨mx,near,h2,by omega⟩

#print axioms Mixtures.canonicalHalf
end Mixtures
