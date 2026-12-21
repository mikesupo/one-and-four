import Unique
/- S.A.I.L. | Michael S. Moniz | Return 15
   A saturated corner with the Q multiplicities has one placement. -/
namespace Anchor
open Rigid Corners Midpoint Eighths Nearest
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem smallSubset (xs ys : Cells) (nd : (ys.map Prod.fst).Nodup)
    (len : xs.length=ys.length) (hd : (xs.map Prod.fst).Nodup) (h : xs ⊆ ys) :
    xs.Perm ys := by
  induction xs generalizing ys with
  | nil => have : ys=[] := List.length_eq_zero_iff.mp (by simpa using len.symm); subst ys; exact .refl _
  | cons e es ih =>
    have p := List.perm_cons_erase (h List.mem_cons_self)
    have hx := p.length_eq
    simp only [List.length_cons] at hx len
    have nd' := (p.map Prod.fst).nodup_iff.mp nd
    have sub : es ⊆ @List.erase Cell instBEqOfDecidableEq ys e := by
      intro y hy
      rcases List.mem_cons.mp (p.mem_iff.mp (h (List.mem_cons_of_mem e hy))) with he|ht
      · subst y; exact False.elim ((List.nodup_cons.mp hd).1 (List.mem_map.mpr ⟨e,hy,rfl⟩))
      · exact ht
    exact ((ih _ (List.nodup_cons.mp nd').2 (by omega) (List.nodup_cons.mp hd).2 sub).cons e).trans p.symm

def search (a target : Nat) (wanted : Cells) : List Nat → List Nat → List Nat → Nat → Bool → Bool
  | [], _, _, sc, ok => !(sc == target) || ok
  | l::ls, rr, cc, sc, ok =>
    (List.range l).all fun i =>
      decide (i+1 ∈ rr) || decide (l-i ∈ cc) ||
        search a target wanted ls ((i+1)::rr) ((l-i)::cc) (sc+mark a (i+1)+mark a (l-i))
          (ok && decide ((i+1,l-i) ∈ wanted))

theorem verified {n a t : Nat} {wanted : Cells} (xs : Cells) (h : Board n xs)
    (rr cc : List Nat) (acc : Nat) (ok : Bool)
    (dr : ∀ x ∈ xs, x.1 ∉ rr) (dc : ∀ x ∈ xs, x.2 ∉ cc)
    (check : search a t wanted (Diag xs) rr cc acc ok = true)
    (hit : acc + score a xs = t) : ok=true ∧ xs ⊆ wanted := by
  induction xs generalizing rr cc acc ok with
  | nil => simp [score,tot] at hit; subst t; simpa [Diag,search] using check
  | cons x xs ih =>
    obtain ⟨⟨hx,_⟩,⟨hy,_⟩⟩ := h.1 x (by simp)
    rw [Diag,List.map_cons,search,List.all_eq_true] at check
    have q := check (x.1-1) (List.mem_range.mpr (by unfold label;omega))
    have er := dr x (by simp)
    have ec := dc x (by simp)
    rw [show x.1-1+1=x.1 by omega,show label x-(x.1-1)=x.2 by unfold label; omega] at q
    simp only [er,ec,decide_false,Bool.false_or] at q
    have r := List.nodup_cons.mp h.2.1
    have c := List.nodup_cons.mp h.2.2
    have tail : Board n xs := ⟨fun y hy => h.1 y (by simp [hy]),r.2,c.2⟩
    have nr : ∀ y ∈ xs, y.1 ∉ x.1::rr := by
      intro y hy e
      rcases List.mem_cons.mp e with e|e
      · exact r.1 (List.mem_map.mpr ⟨y,hy,e⟩)
      · exact dr y (by simp [hy]) e
    have nc : ∀ y ∈ xs, y.2 ∉ x.2::cc := by
      intro y hy e
      rcases List.mem_cons.mp e with e|e
      · exact c.1 (List.mem_map.mpr ⟨y,hy,e⟩)
      · exact dc y (by simp [hy]) e
    have z := ih tail _ _ _ _ nr nc q (by rw [score_cons] at hit; omega)
    obtain ⟨⟨hok,hx'⟩,rest⟩ := (show (ok=true ∧ x ∈ wanted) ∧ xs ⊆ wanted by simpa using z)
    exact ⟨hok,by intro y hy; rcases List.mem_cons.mp hy with rfl|h'; exact hx'; exact rest h'⟩

theorem smallTest (s : Nat) (hs : s≤2) :
    search s (4+extra s) (lo true s) (Diag (lo true s)) [] [] 0 true = true := by
  have : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases this with rfl|rfl|rfl <;> decide +kernel

theorem lowShape {n a : Nat} (ha : a≤2) (R : Cells) (hr : Board n R)
    (h : Diag R = Diag (lo true a)) (c : score a R=4+extra a) :
    R.Perm (lo true a) := by
  have z := smallTest a ha
  rw [← h] at z
  have sub := (verified R hr [] [] 0 true (by simp) (by simp) z (by omega)).2
  have nd : ((lo true a).map Prod.fst).Nodup := by
    have : a=0 ∨ a=1 ∨ a=2 := by omega
    rcases this with rfl|rfl|rfl <;> decide
  exact smallSubset _ _ nd (by simpa [Diag] using congrArg List.length h) hr.2.1 sub

end Anchor
