import SeedSupport
import Midpoints

/- One and four | Michael S. Moniz | Supplement 03
   E in eighths and the symmetric feasible point on K in sixteenths.
   Scaled is the original row, column and label predicate on numerators. -/
namespace SeedMatrix
open Corners Eighths Midpoint SeedSupport
set_option maxHeartbeats 1200000

def Kcell (m a b : Nat) (e : Cell) : Prop :=
  suppE m a b e ∨ e ∈ Midpoint.cells false (m-4) a b ∨ e ∈ Midpoint.cells true (m-4) a b

def E8 (m a b : Nat) := entry (board (m-4) a b)
def M2 (m a b : Nat) := cells false (m-4) a b ++ cells true (m-4) a b
def K16 (m a b i j : Nat) :=
  E8 m a b i j + (2 * entry (M2 m a b) i j + 2 * entry (M2 m a b) j i)

theorem eScaled {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    Scaled (4*m+a+b) 8 (Primitive.sorted m a b) (E8 m a b) := by
  have mg := marginals (m-4) a b ha hb
  unfold N at mg
  rw [show m-4+4=m by omega] at mg
  have perm : (Primitive.sorted m a b).Perm (labels m a b) := by
    unfold Primitive.sorted labels Primitive.high
    apply List.Perm.append_left
    exact List.perm_append_comm.trans ((List.reverse_perm _).append_right _)
  let vs := List.range' 1 (4*m+a+b)
  have hs : ∀ e ∈ board (m-4) a b, e.1 ∈ vs ∧ e.2 ∈ vs := by
    intro e he
    exact ⟨cover (g := Prod.fst) (fun f => (mg f).1) he,
           cover (g := Prod.snd) (fun f => (mg f).2.1) he⟩
  have eq (g) := matrixExpansion vs _ g (List.nodup_range' 1) hs
  unfold Scaled E8
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [eq,(mg _).1,testCount]
  · intro i
    rw [eq,(mg _).2.1,testCount]
  · intro i
    rw [eq,(mg _).2.2,testCount,perm.count_eq]

theorem eSupport {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (e : Cell) :
    0 < E8 m a b e.1 e.2 ↔ suppE m a b e ∨ suppE m a b e.swap :=
  (entryPositive _ e).trans (seedSupport hm ha hb e)

private theorem swapPerm {n : Nat} {xs : Cells} (h : PermBoard n xs) :
    PermBoard n (xs.map Prod.swap) := by
  unfold PermBoard
  rw [List.map_map,List.map_map]
  exact ⟨h.2,h.1⟩

private theorem swapDiag (xs : Cells) : Diag (xs.map Prod.swap) = Diag xs := by
  have h : (label ∘ (Prod.swap : Cell → Cell)) = label := by
    funext x
    simp [label,Nat.add_comm]
  rw [Diag,Diag,List.map_map,h]

private theorem swapTwin {n : Nat} {z : List Nat} {P Q : Cells} (h : Twin n z P Q) :
    Twin n z (P.map Prod.swap) (Q.map Prod.swap) := by
  refine ⟨swapPerm h.1,swapPerm h.2.1,?_⟩
  intro i
  rw [swapDiag,swapDiag]
  exact h.2.2 i

theorem swapEntry (xs : Cells) :
    entry (xs.map Prod.swap) = fun i j => entry xs j i := by
  funext i j
  induction xs with
  | nil => rfl
  | cons e es ih =>
    change hit e.2 i * hit e.1 j + entry (es.map Prod.swap) i j =
      hit e.1 j * hit e.2 i + entry es j i
    rw [ih,Nat.mul_comm]

private theorem addM (vs : List Nat) (X Y : Nat → Nat → Nat) (g : Cell → Nat) :
    matSum vs (fun i j => X i j + Y i j) g = matSum vs X g + matSum vs Y g := by
  simp only [matSum,Nat.add_mul,addL]

private theorem addScaled {n d k : Nat} {z : List Nat} {X Y : Nat → Nat → Nat}
    (h : Scaled n d z X) (v : Scaled n k z Y) :
    Scaled n (d+k) z (fun i j => X i j + Y i j) := by
  unfold Scaled
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro l; rw [addM,h.1,v.1,Nat.add_mul]
  · intro l; rw [addM,h.2.1,v.2.1,Nat.add_mul]
  · intro l; rw [addM,h.2.2,v.2.2,Nat.add_mul]

theorem kScaled {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    Scaled (4*m+a+b) 16 (Primitive.sorted m a b) (K16 m a b) := by
  have tw := average (m-4) a b ha hb
  unfold N at tw
  rw [show m-4+4=m by omega] at tw
  have h := halves tw
  have r := halves (swapTwin tw)
  rw [←List.map_append,swapEntry] at r
  have v := addScaled (eScaled (m:=m) (a:=a) (b:=b) hm ha hb)
    (addScaled (addScaled h h) (addScaled r r))
  unfold K16 M2
  simp only [Nat.two_mul]
  exact v

theorem kSupport {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (e : Cell) :
    0 < K16 m a b e.1 e.2 ↔ Kcell m a b e ∨ Kcell m a b e.swap := by
  have hs := eSupport hm ha hb e
  have h := entryPositive (M2 m a b) e
  have r := entryPositive (M2 m a b) e.swap
  simp only [M2,List.mem_append,Prod.fst_swap,Prod.snd_swap] at h r
  have parts : ∀ x y z : Nat, 0 < x+(2*y+2*z) ↔ (0<x ∨ 0<y ∨ 0<z) := by
    intros; omega
  unfold Kcell K16 M2
  rw [parts,hs,h,r]
  constructor
  · rintro ((p|p)|q|q)
    · exact Or.inl (Or.inl p)
    · exact Or.inr (Or.inl p)
    · exact Or.inl (Or.inr q)
    · exact Or.inr (Or.inr q)
  · rintro ((p|q)|(p|q))
    · exact Or.inl (Or.inl p)
    · exact Or.inr (Or.inl q)
    · exact Or.inl (Or.inr p)
    · exact Or.inr (Or.inr q)

private theorem symmetricHalf (r : Fn) (es : Edges) (i j : Nat) :
    entry (expand r es) i j = entry (expand r es) j i := by
  unfold entry
  rw [expandSum,expandSum]
  apply congrArg (fun f => linear f es)
  funext t
  dsimp
  rw [Nat.mul_comm (hit (r t.1) i),Nat.mul_comm (hit (r t.2.1) i),Nat.add_comm]

theorem symmetric (m a b i j : Nat) : K16 m a b i j = K16 m a b j i := by
  have h : E8 m a b i j = E8 m a b j i := by
    unfold E8 board entry
    rw [lap,lap]
    congr 1 <;> apply symmetricHalf
  unfold K16
  rw [h,Nat.add_comm (2*entry (M2 m a b) i j)]

theorem kPositivePoint {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    ∃ X : Nat → Nat → Nat, Scaled (4*m+a+b) 16 (Primitive.sorted m a b) X ∧
      ∀ e : Cell, 0 < X e.1 e.2 ↔ Kcell m a b e ∨ Kcell m a b e.swap :=
  ⟨K16 m a b,kScaled hm ha hb,kSupport hm ha hb⟩

#print axioms SeedMatrix.eScaled
#print axioms SeedMatrix.eSupport
#print axioms SeedMatrix.kScaled
#print axioms SeedMatrix.kSupport
#print axioms SeedMatrix.symmetric
#print axioms SeedMatrix.kPositivePoint
end SeedMatrix
