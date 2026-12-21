import Slots19
/- One and four | Michael S. Moniz | Supplement 06 | Astra
   Roster data and an all-parameter integer equivalence for six group
   totals. The variable inputs are group extras, in A,B,C,U,V,Q order.
   Labels outside the eight shown have no occurrences on the roster. -/
namespace Profile19
open Midpoint Corners Boundary19 Roster19 Balance19
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

def labels : List Nat := [5,6,12,16,20,24,31,32]
def board (i : Nat) : Cells := roster[i-1]?.getD []
def row (p : Cells) := labels.map (fun t => (Diag p).count t)
def band (j : Nat) := roster.filter (fun p => decide (gap p = j))

theorem bands :
    band 0 = [6,12,13,21,22,26,33].map board ∧
    band 1 = [2,8,9,16,28,37].map board ∧
    band 2 = [4].map board ∧
    (roster.filter (fun p => decide (2 < gap p))).length = 26 := by
  decide +kernel

theorem support :
    z.all (fun t => decide (t ∈ labels)) = true ∧
    roster.all (fun p => (Diag p).all (fun t => decide (t ∈ labels))) = true ∧
    (roster.map row).eraseDups.length = 13 := by
  decide +kernel

theorem groups :
    roster.filter (fun p => decide (row p = [1,4,2,3,1,2,0,6])) = [6,33].map board ∧
    roster.filter (fun p => decide (row p = [0,6,0,2,2,4,3,2])) = [12,13,21,22].map board ∧
    roster.filter (fun p => decide (row p = [5,0,2,2,2,2,0,6])) = [26].map board ∧
    roster.filter (fun p => decide (row p = [4,1,2,2,2,2,1,5])) = [2,28].map board ∧
    roster.filter (fun p => decide (row p = [0,5,2,3,1,2,1,5])) = [8,9,16,37].map board ∧
    roster.filter (fun p => decide (row p = [3,2,2,2,2,2,2,4])) = [4].map board := by
  decide +kernel

def data (t : Nat) : List Nat :=
  [z.count t, (roster.map fun p => (Diag p).count t).sum] ++
  [6,12,26,2,8,4].map (fun i => (Diag (board i)).count t)

theorem table : labels.map data =
    [[2,62,1,0,5,4,0,3],
     [3,136,4,6,0,1,5,2],
     [2,84,2,0,2,2,2,2],
     [2,76,3,2,2,2,3,2],
     [2,84,1,2,2,2,1,2],
     [2,76,2,4,2,2,2,2],
     [3,158,0,3,0,1,1,2],
     [3,84,6,2,6,5,5,4]] := by
  decide +kernel

def balanced (k n a b c x y q : Nat) : List Nat → Bool
  | [t,u,i,j,l,v,w,d] =>
    decide (k*u + a*i + b*j + c*l + x*v + y*w + q*d = n*t)
  | _ => false

def fits (r s a b c x y q : Nat) : Prop :=
  let k := 3*r+s
  let n := 164*r+55*s
  40*k + a+b+c+x+y+q = n ∧
  (labels.map data).all (balanced k n a b c x y q) = true

/-- For any r and s, the mass and all eight histogram equations hold
    exactly for the four stated constraints. The shortest-list application
    uses s < 3, after restricting extras to the six groups. -/
theorem characterize (r s a b c x y q : Nat) :
    fits r s a b c x y q ↔
    x+y+2*q=s ∧ a+y=12*r+4*s ∧ b=6*r+2*s ∧ c=26*r+8*s+y+q := by
  unfold fits
  simp only [table,List.all_cons,Bool.and_eq_true,balanced,decide_eq_true_eq,
    List.all_nil,and_true]
  constructor <;> intro h <;> omega

/-- Every third multiplicity has only one vector of group totals. -/
theorem noRemainder (r a b c x y q : Nat) :
    fits r 0 a b c x y q ↔
    a=12*r ∧ b=6*r ∧ c=26*r ∧ x=0 ∧ y=0 ∧ q=0 := by
  rw [characterize]
  omega

end Profile19
#print axioms Profile19.bands
#print axioms Profile19.support
#print axioms Profile19.groups
#print axioms Profile19.table
#print axioms Profile19.characterize
#print axioms Profile19.noRemainder
