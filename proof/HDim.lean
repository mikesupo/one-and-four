import HCount
/- Michael S. Moniz | One and four | Astra | Supplement 05
   Numerical step of section 6.4. Affine-space identification is separate.
   Move subtracted terms to the right to avoid Nat truncation. -/
namespace HDim
open HCount
def extraEnds (a b : Nat) := flag a + flag b
def halfCount (m a b : Nat) := 16 + a+b + extraEnds a b + 2*((m-3)*(m-2))
def fiberCount (m a b : Nat) := 4*((m-4)*(m-4)) + 2*(m-4) + 4 + 2*extraEnds a b

theorem countBalance {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    (directed m a b).length + 2 = 2*halfCount m a b ∧
    halfCount m a b + 10*m = 2*(m*m)+28+a+b+extraEnds a b ∧
    fiberCount m a b + 30*m = 4*(m*m)+60+2*extraEnds a b := by
  rw [directedCount hm ha hb]
  obtain ⟨d,rfl⟩ : ∃ d, m = d+4 := ⟨m-4,by omega⟩
  unfold halfCount fiberCount extraEnds countD
  rw [show d+4-3=d+1 by omega,show d+4-2=d+2 by omega,show d+4-4=d by omega]
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

/-- Given the established ranks on H, subtract them from the actual number
    of variables. The last equality compares the two kernel dimensions. -/
theorem nullities {m a b joint margin : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (hj : joint + 6 = 2*(4*m+a+b)+2*m) (hr : margin + 1 = 2*(4*m+a+b)) :
    let D := (directed m a b).length
    joint + fiberCount m a b = D ∧
    margin + (fiberCount m a b + (2*m-5)) = D ∧
    D-joint = fiberCount m a b ∧
    D-margin = (D-joint)+(2*m-5) := by
  obtain ⟨h1,h2,h3⟩ := countBalance hm ha hb
  dsimp only
  omega

theorem formulas {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    let D := (directed m a b).length
    let J := 2*(4*m+a+b)+2*m-6
    let M := 2*(4*m+a+b)-1
    (D-J) + 30*m = 4*(m*m)+60+2*extraEnds a b ∧
    (D-M) - (D-J) = 2*m-5 := by
  dsimp only
  have t := nullities (joint:=2*(4*m+a+b)+2*m-6) (margin:=2*(4*m+a+b)-1)
    hm ha hb (by omega) (by omega)
  have f := (countBalance hm ha hb).2.2
  dsimp only at t
  omega

#print axioms HDim.countBalance
#print axioms HDim.nullities
#print axioms HDim.formulas
end HDim
