import Tight
import Scaled
import Boundary19
import CornersRank
/- S.A.I.L. | Michael S. Moniz | Supplement 02. Applications and checks. -/
namespace SupportChecks
open Midpoint Corners Weighted Tight

theorem canonical {W : Type} [Zero W] [Add W] [Cone W]
    (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (w : W) (hw : w ≠ 0) (e : Cell)
    (he : e ∈ cells false (m-4) a b ∨ e ∈ cells true (m-4) a b) :
    InH m a b e := by
  have h := (scaledPair m a b hm ha hb w).1
  rcases he with p|q
  · exact (tight hm ha hb h (w,cells false (m-4) a b) List.mem_cons_self hw e p).2
  · exact (tight hm ha hb h (w,cells true (m-4) a b)
      (List.mem_cons_of_mem _ List.mem_cons_self) hw e q).2

theorem farther (e : Cell) (he : e ∈ Boundary19.R ∨ e ∈ Boundary19.S) :
    InH 4 1 2 e := by
  have h : MixW (4*4+1+2) (Primitive.sorted 4 1 2) Boundary19.pair :=
    (natMix _ _ _).mpr Boundary19.noQ.1
  rcases he with r|s
  · exact (tight (by decide) (by decide) (by decide) h (1,Boundary19.R)
      List.mem_cons_self (show (1:Nat) ≠ 0 by decide) e r).2
  · exact (tight (by decide) (by decide) (by decide) h (1,Boundary19.S)
      (List.mem_cons_of_mem _ List.mem_cons_self) (show (1:Nat) ≠ 0 by decide) e s).2

/-- All three normalized parameters can be varied freely in the
    abstract seed equations over Int, including the empty square range. -/
theorem seedExample (m : Nat) (α β γ : Int) :
    Squares.Seed m (fun _ => α) (fun _ => β) (fun _ => α+β) ∧
    Squares.Seed m (fun _ => α) (fun _ => β) (Squares.back m (fun _ => α+β)) ∧
    (∀ b : Nat, CornersRank.TwoLabels b (fun _ => γ) (γ+γ) (γ+γ)) := by
  exact ⟨⟨rfl,fun _ _ _ => rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩,
    ⟨rfl,fun _ _ _ => rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩,
    fun _ => ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩⟩

#print axioms SupportChecks.canonical
#print axioms SupportChecks.farther
#print axioms SupportChecks.seedExample
end SupportChecks
