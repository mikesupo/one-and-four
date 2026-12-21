import Std

/- S.A.I.L. | Michael S. Moniz | One and four
   Independent local verification for Appendix A and the two holes of B.
   The recursion branches directly on diagonal and superdiagonal cells.
   Rows are read in increasing order and a used column is removed. -/
namespace LocalCounts
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def ways : List Nat → List Nat → Nat
  | [],cs => if cs.isEmpty then 1 else 0
  | r::rs,cs =>
    (if r ∈ cs then ways rs (cs.erase r) else 0) +
    (if r+1 ∈ cs then ways rs (cs.erase (r+1)) else 0)

def side (s : Nat) (holes : List Nat) :=
  (List.range' 1 (s+5)).filter (fun x => !(holes.contains x))

def fill (s : Nat) (p q : List Nat) :=
  ways (side s (p.map fun x => s+x)) (side s (q.map fun y => 6-y))

def X : List (List Nat) := [[1],[5]]
def Y (s : Nat) : List (List Nat) := if s = 0 then [[4]] else [[4],[0]]
def both (s : Nat) := X.flatMap fun p => (Y s).map fun q => p++q

def count (s : Nat) (P Q : List (List Nat)) :=
  (P.map fun p => (Q.map fun q => fill s p q).sum).sum

def table (s : Nat) := [fill s [] [], count s X X, count s X (Y s),
  count s (Y s) X, count s (Y s) (Y s), count s (both s) (both s)]

def u (s : Nat) := if s = 0 then 1 else 3
def v (s : Nat) := if s = 2 then 3 else 1
def w (s : Nat) := if s = 0 then 2 else if s = 1 then 6 else 4

theorem cornerTable (s : Nat) (hs : s ≤ 2) :
    table s = [1,3,u s,u s,v s,w s] := by
  rcases show s = 0 ∨ s = 1 ∨ s = 2 by omega with rfl|rfl|rfl <;> decide +kernel

def allPairs (ps qs : List (List Nat)) (f : List Nat → List Nat → Bool) :=
  ps.all fun p => qs.all fun q => f p q

def check1 (s : Nat) := allPairs (X ++ Y s) (X ++ Y s) (fun p q =>
  fill s p q == (if 6-q.headD 0 ≤ s+p.headD 0 then 1 else 0))
def check2 (s : Nat) := allPairs (both s) (both s) (fun p q =>
  let r := s + min (p.headD 0) (p.getLastD 0)
  let r' := s + max (p.headD 0) (p.getLastD 0)
  let c := 6 - max (q.headD 0) (q.getLastD 0)
  let c' := 6 - min (q.headD 0) (q.getLastD 0)
  fill s p q == (if c ≤ r ∧ r < c' ∧ c' ≤ r' then 1 else 0))

theorem interlacing (s : Nat) (hs : s ≤ 2) :
    check1 s = true ∧ check2 s = true := by
  rcases show s = 0 ∨ s = 1 ∨ s = 2 by omega with rfl|rfl|rfl <;> decide +kernel

theorem plusHoles (s : Nat) (hs : s ≤ 2) :
    fill s [1] [5] = 1 ∧ fill s [5] [1] = 1 := by
  rcases show s = 0 ∨ s = 1 ∨ s = 2 by omega with rfl|rfl|rfl <;> decide +kernel

/-- Conditional on the local choices in A.2. Combine the 1+1, 0+2, 2+0 cases. -/
def combine : List Nat → List Nat → Nat
  | [x0,x1,x2,x3,x4,x5],[y0,y1,y2,y3,y4,y5] =>
    x1*y1 + x2*y2 + x3*y3 + x4*y4 + x0*y5 + x5*y0
  | _,_ => 0

theorem cornerProduct (a b : Nat) (ha : a ≤ 2) (hb : b ≤ 2) :
    combine (table a) (table b) = 9+2*u a*u b+v a*v b+w a+w b := by
  rw [cornerTable a ha,cornerTable b hb]
  simp only [combine,Nat.one_mul,Nat.mul_one,Nat.mul_assoc]
  omega

#print axioms LocalCounts.cornerTable
#print axioms LocalCounts.interlacing
#print axioms LocalCounts.plusHoles
#print axioms LocalCounts.cornerProduct
end LocalCounts
