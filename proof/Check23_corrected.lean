import SeedMatrix
import SeedGraph
import ClaudeReal22
/- S.A.I.L. | One and four | Supplement 03. Cross-check draft.
   Requires Mathlib. Pending an independent compile in Return 23. -/
namespace Check23
open Corners ClaudeBridge
variable {m a b : Nat}

theorem sameSupport : SeedSupport.suppE = ClaudeBridge.suppE := by rfl
theorem sameK : SeedMatrix.Kcell = ClaudeBridge.Kcell := by rfl
theorem sameSparse : SeedGraph.Ksparse = ClaudeBridge.Ksparse := by rfl
theorem sameLabels : SeedGraph.HLabel = ClaudeBridge.HLabel := by rfl

theorem scaledStart (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    Midpoint.Scaled (4*m+a+b) 16 (Primitive.sorted m a b) (SeedMatrix.K16 m a b) ∧
    ∀ e : Cell, 0 < SeedMatrix.K16 m a b e.1 e.2 ↔ Kcell m a b e ∨ Kcell m a b e.swap :=
  ⟨SeedMatrix.kScaled hm ha hb, SeedMatrix.kSupport hm ha hb⟩

theorem rowMinusColumn (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (r c w : Nat → ℝ)
    (h : ∀ e, Ksparse m a b e →
      r e.1 + c e.2 = w (label e) ∧ r e.2 + c e.1 = w (label e)) :
    ∀ i, 1 ≤ i → i ≤ 4*m+a+b → r i - c i = r 1 - c 1 :=
  SeedGraph.skew hm ha hb r c w (fun x y => x-y) (by intros; dsimp only; linarith) h

theorem sameEquations (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (u w : Nat → ℝ) :
    (∀ e, Kcell m a b e → Holds u w e) ↔
    (∀ e, Grid (4*m+a+b) e ∧ Tight.InH m a b e → Holds u w e) :=
  (kExact hm ha hb u w).trans (hExact hm ha hb u w).symm

#print axioms Check23.sameSupport
#print axioms Check23.sameK
#print axioms Check23.sameSparse
#print axioms Check23.sameLabels
#print axioms Check23.scaledStart
#print axioms Check23.rowMinusColumn
#print axioms Check23.sameEquations
end Check23
