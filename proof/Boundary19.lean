import Half
/- S.A.I.L. | Michael S. Moniz | Boundary example for Independent Reading 01.
   A concrete order-19 pair at distance four whose total Q weight is zero.
   This is a supplement to the previously reviewed theorem. -/
namespace Boundary19
open Midpoint Corners Nearest Mixtures
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

def z := Primitive.sorted 4 1 2
def q := cells true 0 1 2
def board (columns : List Nat) : Cells := (List.range' 1 19).zip columns
def R := board [6,4,3,2,1,7,10,5,8,11,14,9,12,19,18,17,16,15,13]
def S := board [12,5,4,3,2,1,6,17,8,7,10,9,19,11,18,16,15,14,13]
def pair : Terms := [(1,R),(1,S)]

private theorem twoCounts (u : List Nat) (i j : Nat) (ne : i ≠ j) :
    u.count i + u.count j ≤ u.length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    by_cases hi : a = i
    · subst a
      simp [List.count_cons,ne]
      omega
    · by_cases hj : a = j
      · subst a
        simp [List.count_cons,Ne.symm ne]
        omega
      · simp [List.count_cons,hi,hj]
        omega

private theorem lowerAt (D : Cells) (i j : Nat) (ne : i ≠ j)
    (diff : (Diag D).count i + (Diag D).count j = z.count i + z.count j + 4)
    (k : Nat) (ht : Trade z (Diag D) k) : 4 ≤ k := by
  obtain ⟨u,v,hu,hv,hp⟩ := ht
  have ei := hp.count_eq i
  have ej := hp.count_eq j
  simp only [List.count_append] at ei ej
  have le := twoCounts u i j ne
  omega

def ExactlyFour (D : Cells) : Prop :=
    Trade z (Diag D) 4 ∧ ∀ k, Trade z (Diag D) k → 4 ≤ k

theorem fartherPair : Twin 19 z R S ∧ ExactlyFour R ∧ ExactlyFour S ∧
    ¬ R.Perm q ∧ ¬ S.Perm q := by
  have comb : (Diag R ++ Diag S).Perm (z ++ z) := by decide +kernel
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · unfold PermBoard
    decide +kernel
  · unfold PermBoard
    decide +kernel
  · intro i
    have h := comb.count_eq i
    rw [List.count_append,List.count_append] at h
    omega
  · refine ⟨[5,5,32,32],[6,6,31,31],rfl,rfl,?_⟩
    decide +kernel
  · exact lowerAt R 5 32 (by decide) (by decide +kernel)
  · refine ⟨[6,6,31,31],[5,5,32,32],rfl,rfl,?_⟩
    decide +kernel
  · exact lowerAt S 6 31 (by decide) (by decide +kernel)
  · decide +kernel
  · decide +kernel

theorem noQ : Mix 19 z pair ∧ weight pair = 2 ∧ weighted pair (isQ q) = 0 := by
  obtain ⟨ht,_,_,nr,ns⟩ := fartherPair
  refine ⟨⟨?_,?_⟩,rfl,?_⟩
  · intro t hm
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    · exact ht.1
    · exact ht.2.1
  · intro i
    simpa [pair,weighted,weight] using ht.2.2 i
  · simp [pair,weighted,isQ,nr,ns]

#print axioms Boundary19.fartherPair
#print axioms Boundary19.noQ
end Boundary19
