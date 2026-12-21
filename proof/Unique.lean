import Cuts
/- S.A.I.L. | Michael S. Moniz | Return 13.
   The unordered pair of closest midpoint histograms is unique.
   This makes no uniqueness claim about the permutations themselves. -/
namespace Rigid
open Corners Midpoint Nearest Eighths
set_option maxHeartbeats 1500000

theorem massAppend (L H : Nat → Bool) (s t : List Nat) :
    mass L H (s++t)=mass L H s + mass L H t := by
  simp only [mass,List.filter_append,List.length_append]; omega

theorem massPerm (L H : Nat → Bool) {s t : List Nat} (h : s.Perm t) :
    mass L H s=mass L H t := by
  unfold mass; rw [(h.filter L).length_eq,(h.filter H).length_eq]

theorem sat (m a b : Nat) (hm : 4≤m) (ha : a≤2) (hb : b≤2)
    (P Q : Cells) (h : Twin (4*m+a+b) (Primitive.sorted m a b) P Q) :
    let xs := Primitive.sorted m a b
    let L := lowTest a
    let H := highTest (4*m+a+b) b
    Diag P ⊆ xs ∧ mass L H (Diag P)=mass L H xs ∧
    ¬ ((Diag P).filter L).Perm (xs.filter L) ∧
    ¬ ((Diag P).filter H).Perm (xs.filter H) := by
  let xs := Primitive.sorted m a b
  let L := lowTest a
  let H := highTest (4*m+a+b) b
  have s : (Diag P ++ Diag Q).Perm (xs++xs) := by
    apply List.perm_iff_count.mpr
    intro i
    rw [List.count_append,List.count_append,h.2.2 i,Nat.two_mul]
  have p : Diag P ⊆ xs := by
    intro i hi
    have := s.mem_iff.mp (List.mem_append.mpr (Or.inl hi))
    simpa using this
  have q : Diag Q ⊆ xs := by
    intro i hi
    have := s.mem_iff.mp (List.mem_append.mpr (Or.inr hi))
    simpa using this
  have u := matchCut m a b hm ha hb P h.1 p
  have v := matchCut m a b hm ha hb Q h.2.1 q
  have t : mass L H xs = 8+a+b := (target m a b hm ha hb).2.2
  have e := massPerm L H s
  rw [massAppend,massAppend] at e
  have r : mass L H (Diag P) = 8+a+b := by
    have f : mass L H (Diag P) ≤ 8+a+b := u.1
    have g : mass L H (Diag Q) ≤ 8+a+b := v.1
    omega
  exact ⟨p,r.trans t.symm,u.2 r⟩

theorem sortedTwo (xs : List Nat) (h : xs.length=2) :
    ∃ x y, x≤y ∧ xs.Perm [x,y] := by
  match xs with
  | [] | [_] | _::_::_::_ => simp at h
  | [x,y] =>
    by_cases e : x≤y
    · exact ⟨x,y,e,List.Perm.refl _⟩
    · exact ⟨y,x,by omega,List.Perm.swap _ _ _⟩

theorem outer {A B : List Nat} {l r x y z w : Nat}
    (sep : l+2<r)
    (valid' : ∀ i ∈ B, l≤i ∧ i≤r+1)
    (equal : A.sum=B.sum)
    (L H : Nat → Bool) (low : ∀ i, L i=true ↔ i≤l+1) (high : ∀ i, H i=true ↔ r≤i)
    (eq : mass L H A=mass L H B)
    (dl : ¬ (A.filter L).Perm (B.filter L))
    (dh : ¬ (A.filter H).Perm (B.filter H))
    (lt : x≤y) (mid : y≤z) (t : (x::w::A).Perm (y::z::B)) :
    x=l ∧ y=l+1 ∧ z=r ∧ w=r+1 := by
  have s := sameSum t
  simp only [List.sum_cons] at s
  have ex : x<y := by
    apply Classical.byContradiction; intro h
    have xx : x=y := by omega
    have ww : w=z := by omega
    rw [xx,ww] at t
    exact dl (t.cons_inv.cons_inv.filter L)
  have ew : z<w := by omega
  have xx : x ∈ B := by
    have v := t.mem_iff.mp List.mem_cons_self
    simp only [List.mem_cons] at v
    rcases v with h|h|h <;> first | exact h | omega
  have ww : w ∈ B := by
    have v := t.mem_iff.mp (List.mem_cons_of_mem x List.mem_cons_self)
    simp only [List.mem_cons] at v
    rcases v with h|h|h <;> first | exact h | omega
  have xL : L x=true := by
    apply Classical.byContradiction; intro hx
    have k := mt (low x).mpr hx
    have hy := mt (low y).mp (by omega)
    have hz := mt (low z).mp (by omega)
    have hw := mt (low w).mp (by omega)
    apply dl; simpa [List.filter_cons,hx,hy,hz,hw] using t.filter L
  have wH : H w=true := by
    apply Classical.byContradiction; intro hw
    have k := mt (high w).mpr hw
    have hx := mt (high x).mp (by omega)
    have hy := mt (high y).mp (by omega)
    have hz := mt (high z).mp (by omega)
    apply dh; simpa [List.filter_cons,hx,hy,hz,hw] using t.filter H
  have xl := (low x).mp xL
  have wr := (high w).mp wH
  have t1 := valid' _ xx
  have t2 := valid' _ ww
  have xH := mt (high x).mp (by omega)
  have wL := mt (low w).mp (by omega)
  have yH := mt (high y).mp (by omega)
  have zL := mt (low z).mp (by omega)
  have ct := massPerm L H t
  change mass L H ([x,w]++A) = mass L H ([y,z]++B) at ct
  rw [massAppend,massAppend,eq] at ct
  have two : mass L H [y,z]=2 := by
    have c : mass L H [x,w]=2 := by simp [mass,List.filter_cons,xL,xH,wL,wH]
    omega
  have k : L y=true ∧ H z=true := by
    by_cases yl : L y=true <;> by_cases zh : H z=true <;>
      simp [mass,List.filter_cons,yl,zh,yH,zL] at two ⊢
  have ey := (low y).mp k.1
  have := (high z).mp k.2
  omega

theorem pins {n a b : Nat} {xs : List Nat} {P Q : Cells}
    (sep : 5+a < 2*n-(5+b))
    (t : Twin n xs P Q)
    (h : (ends n a b false ++ xs).Perm (ends n a b true ++ Diag P)) :
    Four n a b xs Q P := by
  refine ⟨by omega,sep,by omega,?_⟩
  intro i
  have w := h.count_eq i
  rw [List.count_append,List.count_append,ends_count,ends_count] at w
  have e := t.2.2 i
  omega

/-- An axis statement for any supported board saturating the total corner bound. -/
theorem axis (m a b : Nat) (hm : 4≤m) (ha : a≤2) (hb : b≤2)
    (P : Cells) (hp : PermBoard (4*m+a+b) P)
    (sub : Diag P ⊆ Primitive.sorted m a b)
    (he : mass (lowTest a) (highTest (4*m+a+b) b) (Diag P)=8+a+b)
    (tr : Trade (Primitive.sorted m a b) (Diag P) 2) :
    let n := 4*m+a+b
    let xs := Primitive.sorted m a b
    (ends n a b false ++ xs).Perm (ends n a b true ++ Diag P) ∨
    (ends n a b true ++ xs).Perm (ends n a b false ++ Diag P) := by
  let n := 4*m+a+b
  let xs := Primitive.sorted m a b
  let l := 4+a
  let r := 2*n-(5+b)
  let L := lowTest a
  let H := highTest n b
  have sep : l+2<r := by unfold l r n; omega
  have low : ∀ i, L i=true ↔ i≤l+1 := by intro i; simp [L,lowTest,l]; omega
  have high : ∀ i, H i=true ↔ r≤i := by intro i; simp [H,highTest,r]
  have eq : mass L H (Diag P)=mass L H xs :=
    he.trans (target m a b hm ha hb).2.2.symm
  obtain ⟨dl,dh⟩ := (matchCut m a b hm ha hb P hp sub).2 he
  have valid : ∀ i ∈ xs, l≤i ∧ i≤r+1 := by
    intro i hi
    have t := support m a b ha hb i hi
    unfold Allowed at t
    unfold l r n; omega
  have pvalid : ∀ i ∈ Diag P, l≤i ∧ i≤r+1 := fun i hi => valid i (sub hi)
  have s : xs.sum=(Diag P).sum := (Primitive.full m a b hm ha hb).2.1.trans (square hp).symm
  obtain ⟨u,v,hu,hv,perm⟩ := tr
  obtain ⟨x,w,c1,h1⟩ := sortedTwo u hu
  obtain ⟨y,z,c2,h2⟩ := sortedTwo v hv
  have t : (x::w::xs).Perm (y::z::Diag P) :=
    ((h1.symm.append_right xs).trans perm).trans (h2.append_right _)
  have e1 : 2*n-(4+b)=r+1 := by unfold r n; omega
  have e2 : 5+a=l+1 := by unfold l; omega
  by_cases k : x≤y
  · obtain ⟨ex,ey,ez,ew⟩ := outer sep pvalid s L H low high eq.symm
      (fun t => dl t.symm) (fun t => dh t.symm) k c2 t
    left
    simp only [ends,minus,opp,Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append]
    rw [ex,ey,ez,ew,← e1,← e2] at t
    exact t
  · obtain ⟨ey,ex,ew,ez⟩ := outer sep valid s.symm L H low high eq dl dh
      (show y≤x by omega) c1 t.symm
    right
    simp only [ends,minus,opp,Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append]
    rw [ex,ey,ez,ew,← e1,← e2] at t
    exact t

/-- Uniqueness is in histogram space. No uniqueness of the underlying boards is asserted. -/
theorem unique (m a b : Nat) (hm : 4≤m) (ha : a≤2) (hb : b≤2)
    (P Q : Cells) (h : Twin (4*m+a+b) (Primitive.sorted m a b) P Q)
    (tr : Trade (Primitive.sorted m a b) (Diag P) 2) :
    Four (4*m+a+b) a b (Primitive.sorted m a b) P Q ∨
    Four (4*m+a+b) a b (Primitive.sorted m a b) Q P := by
  let n := 4*m+a+b
  let xs := Primitive.sorted m a b
  have e3 : 5+a < 2*n-(5+b) := by unfold n; omega
  have ht : Twin n xs Q P := ⟨h.2.1,h.1,by intro i; rw [Nat.add_comm]; exact h.2.2 i⟩
  obtain ⟨sub,eq,_,_⟩ := sat m a b hm ha hb P Q h
  rcases axis m a b hm ha hb P h.1 sub (eq.trans (target m a b hm ha hb).2.2) tr with alt|alt
  · right; exact pins e3 h alt
  · left
    change (ends n a b true ++ xs).Perm (ends n a b false ++ Diag P) at alt
    apply pins e3 ht
    apply List.perm_iff_count.mpr
    intro i
    have w := alt.count_eq i
    have pair : (Diag P).count i+(Diag Q).count i=2*xs.count i := h.2.2 i
    rw [List.count_append,List.count_append] at w ⊢
    omega

#print axioms Rigid.sat
#print axioms Rigid.axis
#print axioms Rigid.unique
end Rigid
