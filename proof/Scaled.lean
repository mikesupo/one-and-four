import Weights
import Example

/- S.A.I.L. | Michael S. Moniz | One and four
   The generic formulation reproduces the old mixture predicate exactly on
   naturals. For any Cone the two explicit boards work at any common weight. -/
namespace Weighted
open Midpoint Corners Rigid Nearest Eighths Anchor Mixtures

theorem natTimes (a k : Nat) : times a k = a*k := by
  induction k with
  | zero => simp [times]
  | succ k ih => rw [times,ih,Nat.mul_succ]

theorem natLin (ts : Terms) (g : Cells → Nat) : lin ts g = weighted ts g := by
  induction ts with
  | nil => rfl
  | cons r rs ih =>
    rw [lin,ih,natTimes]
    rfl

theorem natTotal (ts : Terms) : total ts = weight ts := by
  unfold total
  induction ts with
  | nil => rfl
  | cons r rs ih =>
    rw [lin,ih,natTimes,Nat.mul_one]
    rfl

theorem natMix (n : Nat) (xs : List Nat) (ts : Terms) :
    MixW n xs ts ↔ Mix n xs ts := by
  unfold MixW Mix
  simp only [natTotal,natTimes,natLin]

variable {W : Type} [Zero W] [Add W] [Cone W]

theorem sameScalar (w : W) (k : Nat) : times (w+w) k = times w k + times w k := by
  induction k with
  | zero => exact (Cone.left _).symm
  | succ k ih =>
    rw [times,ih,times,Cone.assoc,←Cone.assoc (times w k) w w,
        Cone.comm (times w k) w,Cone.assoc w (times w k) w,←Cone.assoc,Cone.comm w (times w k)]

def scaled (m a b : Nat) (w : W) : TermsW W :=
  [(w,cells false (m-4) a b),(w,cells true (m-4) a b)]

theorem scaledTotal (m a b : Nat) (w : W) : total (scaled m a b w) = w+w := by
  have z : w+0=w := (Cone.comm _ _).trans (Cone.left _)
  simp only [total,scaled,lin,times,Cone.left,z]

theorem scaledQ (m a b : Nat) (hm : 4≤m) (ha : a≤2) (hb : b≤2) (w : W) :
    lin (scaled m a b w) (isQ (cells true (m-4) a b)) = w := by
  have e := (canonicalHalf m a b hm ha hb).2.2.2
  simp only [unitPair,weighted,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.one_mul,Nat.add_zero] at e
  have z (v : W) : v+0=v := (Cone.comm _ _).trans (Cone.left _)
  simp only [scaled,lin,z,←timesAdd,e,times,Cone.left]

theorem scaledPair (m a b : Nat) (hm : 4≤m) (ha : a≤2) (hb : b≤2) (w : W) :
    MixW (4*m+a+b) (Primitive.sorted m a b) (scaled m a b w) ∧
    (∀ r ∈ scaled m a b w, Trade (Primitive.sorted m a b) (Diag r.2) 2) ∧
    total (scaled m a b w) = w+w ∧
    lin (scaled m a b w) (isQ (cells true (m-4) a b)) = w := by
  obtain ⟨mx,near,_⟩ := canonicalHalf m a b hm ha hb
  have z (v : W) : v+0=v := (Cone.comm _ _).trans (Cone.left _)
  refine ⟨⟨?_,?_⟩,?_,scaledTotal _ _ _ _,scaledQ m a b hm ha hb w⟩
  · intro r hr
    simp only [scaled,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact mx.1 (1,_) List.mem_cons_self
    · exact mx.1 (1,_) (List.mem_cons_of_mem _ List.mem_cons_self)
  · intro i
    have e := mx.2 i
    simp only [unitPair,weighted,weight,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.one_mul,Nat.add_zero,Nat.add_mul] at e
    rw [scaledTotal,sameScalar]
    simp only [scaled,lin,z,←timesAdd,e]
  · intro r hr
    simp only [scaled,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact near (1,_) List.mem_cons_self (Nat.succ_pos 0)
    · exact near (1,_) (List.mem_cons_of_mem _ List.mem_cons_self) (Nat.succ_pos 0)

#print axioms Weighted.natMix
#print axioms Weighted.scaledPair
end Weighted
