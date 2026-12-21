import SeedSupport
/- S.A.I.L. | Michael S. Moniz | One and four. Supplement 03.
   A parametrization of the label rows and connectivity of the sparse seed.
   The expression Ksparse has the same orientation as in Return 22. -/
namespace SeedGraph
open SeedSupport Corners
set_option maxHeartbeats 1500000
def Ksparse (m a b : Nat) (e : Cell) : Prop := suppE m a b e ∨ e = (4+a, 7+a)

def HLabel (m a b l : Nat) : Prop :=
  l = 4+a ∨ l = 5+a ∨ l = 10+2*a ∨ (∃ t, 3 ≤ t ∧ t+4 ≤ 2*m ∧ l = 4*t+2+2*a) ∨
  l = 8*m+2*a-10 ∨ l = 8*m+2*a+b-5 ∨ l = 8*m+2*a+b-4

def atIndex (m a b i : Nat) :=
  if i = 0 then 4+a else if i = 1 then 5+a else
  if i+2 < 2*m then 4*i+2+2*a else if i+2 = 2*m then 8*m+2*a+b-5 else 8*m+2*a+b-4

theorem labels (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (l : Nat) :
    HLabel m a b l ↔ ∃ i : Fin (2*m), atIndex m a b i.val = l := by
  constructor
  · rintro (h|h|h|⟨t,ht,hu,h⟩|h|h|h)
    · exact ⟨⟨0,by omega⟩,by simp [atIndex,h]⟩
    · exact ⟨⟨1,by omega⟩,by simp [atIndex,h]⟩
    · exact ⟨⟨2,by omega⟩,by dsimp [atIndex]; (repeat' split) <;> omega⟩
    · exact ⟨⟨t,by omega⟩,by dsimp [atIndex]; (repeat' split) <;> omega⟩
    · exact ⟨⟨2*m-3,by omega⟩,by dsimp [atIndex]; (repeat' split) <;> omega⟩
    · exact ⟨⟨2*m-2,by omega⟩,by dsimp [atIndex]; (repeat' split) <;> omega⟩
    · exact ⟨⟨2*m-1,by omega⟩,by dsimp [atIndex]; (repeat' split) <;> omega⟩
  · rintro ⟨⟨i,hi⟩,rfl⟩
    unfold HLabel
    dsimp only [atIndex]
    by_cases ht : 3 ≤ i ∧ i+4 ≤ 2*m
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,ht.1,ht.2,by (repeat' split) <;> omega⟩)))
    · repeat' split
      all_goals omega

theorem strictIndex (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (i j : Fin (2*m))
    (h : i.val < j.val) : atIndex m a b i.val < atIndex m a b j.val := by
  unfold atIndex
  repeat' split
  all_goals omega

theorem labelInj (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (i j : Fin (2*m))
    (h : atIndex m a b i.val = atIndex m a b j.val) : i=j := by
  rcases Nat.lt_trichotomy i.val j.val with l|e|l
  · have := strictIndex m a b hm ha hb i j l; omega
  · exact Fin.ext e
  · have := strictIndex m a b hm ha hb j i l; omega

variable {T : Type} {m a b : Nat}
private theorem rail (hm : 4 ≤ m) (A B : Nat → T)
    (f : ∀ i j, pairOK m i j → A i = B j) :
    (∀ i, 2 ≤ i → i ≤ m-2 → A i = B 1) ∧ (∀ j, 1 ≤ j → j ≤ m-2 → B j = B 1) := by
  have eqB : ∀ j, 1 ≤ j → j ≤ m-2 → B j = B 1 := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro hl hu
      by_cases z : j=0
      · subst j; rfl
      have d := f (j+1) (j+1) (by unfold pairOK; omega)
      have o := f (j+1) j (by unfold pairOK; omega)
      exact d.symm.trans (o.trans (ih (by omega) (by omega)))
  exact ⟨fun i l u => (f i i (by unfold pairOK; omega)).trans (eqB i (by omega) u),eqB⟩

private theorem corner (s : Nat) (f : Nat → T)
    (e : ∀ i j, 1 ≤ i → 1 ≤ j → (i+j=5+s ∨ i+j=6+s) → f i = f j) :
    ∀ i, 1 ≤ i → i ≤ 5+s → f i = f 1 := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro l u
    by_cases h : i=0
    · subst i; rfl
    have v := e (i+1) (5+s-i) (by omega) (by omega) (by omega)
    have w := e i (5+s-i) (by omega) (by omega) (by omega)
    exact v.trans (w.symm.trans (ih (by omega) (by omega)))

theorem connected (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (f : Nat → T)
    (eq : ∀ e, Ksparse m a b e → f e.1 = f e.2) :
    ∀ i, 1 ≤ i → i ≤ 4*m+a+b → f i = f 1 := by
  have lo := corner a f (fun i j hi hj h =>
    eq (i,j) (.inl (.inl ⟨hi,hj,by unfold label; dsimp; omega⟩)))
  have hi := corner b (fun i => f (4*m+a+b+1-i)) (by
    intro i j li lj h
    exact eq (4*m+a+b+1-i,4*m+a+b+1-j) (.inl (.inr (.inl
      (by unfold highCell label; dsimp; omega)))))
  dsimp only at hi
  obtain ⟨sa,sb⟩ := rail hm (fun i => f (4*i+1+a)) (fun j => f (4*j+2+a))
    (fun i j e => eq _ (.inl (.inr (.inr (.inr (.inr (.inl ⟨i,j,e,rfl⟩)))))))
  obtain ⟨sc,sd⟩ := rail hm (fun i => f (4*m+a-4*i)) (fun j => f (4*m+a-4*j-1))
    (fun i j e => eq _ (.inl (.inr (.inr (.inr (.inr (.inr ⟨i,j,e,rfl⟩)))))))
  have f6 : f (6+a) = f 1 := by
    have h : f (5+a) = f (6+a) := eq _ (.inl (.inr (.inr (.inl (.inr rfl)))))
    exact h.symm.trans (lo _ (by omega) (by omega))
  have f7 : f (7+a) = f 1 :=
    (eq _ (Or.inr rfl)).symm.trans (lo _ (by omega) (by omega))
  have d : f (4*m+a-4*1-1) = f 1 := by
    have h := sd (m-2) (by omega) (by omega)
    rw [show 4*m+a-4*(m-2)-1=7+a by omega] at h
    exact h.symm.trans f7
  have top : f (4*m+a+b+1-1) = f 1 := by
    have h : f (4*m+a-4) = f (4*m+a-5) :=
      eq _ (.inl (.inr (.inr (.inr (.inl (.inr rfl))))))
    have t := hi (5+b) (by omega) (by omega)
    rw [show 4*m+a+b+1-(5+b)=4*m+a-4 by omega] at t
    rw [←t,h,show 4*m+a-5=4*m+a-4*1-1 by omega,d]
  intro i l u
  by_cases c1 : i ≤ 5+a
  · exact lo i l c1
  by_cases c2 : 4*m+a-4 ≤ i
  · have h := hi (4*m+a+b+1-i) (by omega) (by omega)
    rw [show 4*m+a+b+1-(4*m+a+b+1-i)=i by omega] at h
    exact h.trans top
  rcases show (i-a)%4=0 ∨ (i-a)%4=1 ∨ (i-a)%4=2 ∨ (i-a)%4=3 by omega with e|e|e|e
  · obtain ⟨k,hk,l1,u1⟩ : ∃ k, i=4*m+a-4*k ∧ 2 ≤ k ∧ k ≤ m-2 :=
      ⟨m-(i-a)/4,by omega⟩
    rw [hk]; exact (sc k l1 u1).trans d
  · obtain ⟨k,hk,l1,u1⟩ : ∃ k, i=4*k+1+a ∧ 2 ≤ k ∧ k ≤ m-2 := ⟨(i-a)/4,by omega⟩
    rw [hk]; exact (sa k l1 u1).trans f6
  · obtain ⟨k,hk,l1,u1⟩ : ∃ k, i=4*k+2+a ∧ 1 ≤ k ∧ k ≤ m-2 := ⟨(i-a)/4,by omega⟩
    rw [hk]; exact (sb k l1 u1).trans f6
  · obtain ⟨k,hk,l1,u1⟩ : ∃ k, i=4*m+a-4*k-1 ∧ 1 ≤ k ∧ k ≤ m-2 :=
      ⟨(4*m+a-1-i)/4,by omega⟩
    rw [hk]; exact (sd k l1 u1).trans d

/-- The 2m label coordinates with an explicit one-to-one enumeration. -/
def indexLabel (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (i : Fin (2*m)) :
    {l : Nat // HLabel m a b l} :=
  ⟨atIndex m a b i.val,(labels m a b hm ha hb _).mpr ⟨i,rfl⟩⟩

theorem enumeration (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    (∀ i j, indexLabel m a b hm ha hb i = indexLabel m a b hm ha hb j → i=j) ∧
    (∀ l : {l : Nat // HLabel m a b l}, ∃ i, indexLabel m a b hm ha hb i = l) := by
  constructor
  · intro i j he
    exact labelInj m a b hm ha hb i j (congrArg Subtype.val he)
  · intro l
    obtain ⟨i,he⟩ := (labels m a b hm ha hb _).mp l.property
    exact ⟨i,Subtype.ext he⟩

/-- The skew part of a dependency is constant. For an additive commutative
    group take delta x y = x-y. Both edge orientations must hold. -/
theorem skew [Add T] (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (row col w : Nat → T) (delta : T → T → T)
    (sub : ∀ x y u v, x+v=y+u → delta x u = delta y v)
    (h : ∀ e, Ksparse m a b e → row e.1 + col e.2 = w (label e) ∧
      row e.2 + col e.1 = w (label e)) :
    ∀ i, 1 ≤ i → i ≤ 4*m+a+b → delta (row i) (col i) = delta (row 1) (col 1) := by
  apply connected hm ha hb (fun i => delta (row i) (col i))
  intro e he
  obtain ⟨f,g⟩ := h e he
  exact sub _ _ _ _ (f.trans g.symm)

theorem vertexBound (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (t : Cell) (ht : Ksparse m a b t) : 1 ≤ t.1 ∧ t.1 ≤ 4*m+a+b := by
  rcases t with ⟨i,j⟩
  rcases ht with (low|high|l|r|⟨x,y,px,eq⟩|⟨x,y,px,eq⟩)|edge
  · unfold lowCell label at low
    dsimp at low ⊢
    omega
  · unfold highCell label at high
    dsimp at high ⊢
    omega
  · simp only [Prod.mk.injEq] at l; dsimp; omega
  · simp only [Prod.mk.injEq] at r; dsimp; omega
  · unfold pairOK at px
    simp only [Prod.mk.injEq] at eq; dsimp; omega
  · unfold pairOK at px
    simp only [Prod.mk.injEq] at eq; dsimp; omega
  · simp only [Prod.mk.injEq] at edge; dsimp; omega

/-- The row-column lift of the unoriented seed is connected. -/
theorem marginalConnected (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (r c : Nat → T)
    (e : ∀ t, Ksparse m a b t → r t.1 = c t.2 ∧ r t.2 = c t.1) :
    ∀ i, 1 ≤ i → i ≤ 4*m+a+b → r i = r 1 ∧ c i = r 1 := by
  have prop := connected hm ha hb (fun i => r i = c i) (by
    intro t ht
    obtain ⟨p,q⟩ := e t ht
    exact propext ⟨fun h => q.trans (h.symm.trans p),fun h => p.trans (h.symm.trans q)⟩)
  let k := 3+a/2
  have loop : Ksparse m a b (k,k) := by
    left; left
    unfold lowCell label k
    dsimp
    omega
  have rc : r 1 = c 1 :=
    Eq.mp (prop k (by unfold k; omega) (by unfold k; omega)) (e (k,k) loop).1
  have both (i : Nat) (hl : 1 ≤ i) (hu : i ≤ 4*m+a+b) :
      r i = c i := Eq.mpr (prop i hl hu) rc
  have constant := connected hm ha hb c (by
    intro t ht
    obtain ⟨l,u⟩ := vertexBound hm ha hb t ht
    exact (both t.1 l u).symm.trans (e t ht).1)
  intro i l u
  have t := (constant i l u).trans rc.symm
  exact ⟨(both i l u).trans t,t⟩

#print axioms SeedGraph.enumeration
#print axioms SeedGraph.connected
#print axioms SeedGraph.vertexBound
#print axioms SeedGraph.skew
#print axioms SeedGraph.marginalConnected
end SeedGraph
