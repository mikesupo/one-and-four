import LocalSupport
/- S.A.I.L. | Michael S. Moniz | One and four, Supplement 02
   Section 6.2. An additive dependency on the listed positive middle
   edges of E extends to the complete middle bipartite graphs.
   Both reflections, and the boundary m=4, are covered. -/
namespace Squares
set_option maxHeartbeats 900000
variable {T : Type} [Add T]
class Cancellation (T : Type) [Add T] : Prop where
  left : ∀ a b c : T, a+b = a+c → b=c
  right : ∀ a b c : T, a+c = b+c → a=b
instance : Cancellation Int where
  left := by intros; omega
  right := by intros; omega

/-- For the lower side, A and B are the vertex values, W the label values.
    For the other side use that side's vertices and W read backwards. -/
structure Seed (m : Nat) (A B W : Nat → T) : Prop where
  start : A 2 + B 1 = W 3
  diag : ∀ i : Nat, 2 ≤ i → i ≤ m-2 → A i + B i = W (2*i)
  cross : ∀ i : Nat, 2 ≤ i → i ≤ m-3 →
    A i + B (i+1) = W (2*i+1) ∧ A (i+1) + B i = W (2*i+1)

variable [Cancellation T] {m : Nat} {A B C D W : Nat → T}

private theorem square (h : Seed m A B W) (i : Nat) (hi : 2 ≤ i) (hu : i ≤ m-3) :
    (W (2*i) = W (2*i+1) → W (2*i+1) = W (2*i+2)) ∧
    (W (2*i+2) = W (2*i+1) → W (2*i+1) = W (2*i)) := by
  have d := h.diag i hi (by omega)
  have f := h.diag (i+1) (by omega) (by omega)
  rw [show 2*(i+1)=2*i+2 by omega] at f
  obtain ⟨x,y⟩ := h.cross i hi hu
  constructor
  · intro e
    have k := Cancellation.left _ _ _ ((d.trans e).trans x.symm)
    exact y.symm.trans ((congrArg (fun b => A (i+1) + b) k).trans f)
  · intro e
    have k := Cancellation.left _ _ _ ((f.trans e).trans y.symm)
    exact x.symm.trans ((congrArg (fun b => A i + b) k).trans d)

def back (m : Nat) (W : Nat → T) (t : Nat) := W (2*m-1-t)

/-- The two first extreme edges share a label and the corresponding two
    low-corner vertex values agree after affine normalization. -/
theorem initial {l r β : T} (e : l = r) (x : l+B 2 = β) (y : r+B 1 = β) :
    B 1 = B 2 := by
  subst r
  exact Cancellation.left _ _ _ (y.trans x.symm)

/-- The opposite orientation supplies the missing parity of squares. -/
theorem constant (hm : 4 ≤ m) (s : Seed m A B W) (r : Seed m C D (back m W))
    (b : B 1 = B 2) : ∀ t : Nat, 3 ≤ t → t ≤ 2*m-4 → W t = W 3 := by
  have base : W 3 = W 4 :=
    s.start.symm.trans ((congrArg (fun v => A 2 + v) b).trans (s.diag 2 (by decide) (by omega)))
  apply LocalSupport.chain W m base
  intro i hi hu
  refine ⟨?_,(square s i hi hu).1⟩
  let j := m-i-1
  have k := (square r j (by unfold j; omega) (by unfold j; omega)).2
  unfold back at k
  rw [show 2*m-1-(2*j+2) = 2*i-1 by unfold j; omega,
      show 2*m-1-(2*j+1) = 2*i by unfold j; omega,
      show 2*m-1-2*j = 2*i+1 by unfold j; omega] at k
  exact k

private theorem connected (hm : 4 ≤ m) (s : Seed m A B W) (v : T)
    (w : ∀ t : Nat, 3 ≤ t → t ≤ 2*m-4 → W t = v) :
    (∀ i, 2 ≤ i → i ≤ m-2 → A i = A 2) ∧
    (∀ j, 1 ≤ j → j ≤ m-2 → B j = B 1) ∧ A 2 + B 1 = v := by
  have d : ∀ i, 2 ≤ i → i ≤ m-2 → A i + B i = v :=
    fun i l u => (s.diag i l u).trans (w _ (by omega) (by omega))
  have z := s.start.trans (w 3 (by decide) (by omega))
  have aux : ∀ i, 2 ≤ i → i ≤ m-2 → A i = A 2 ∧ B i = B 1 := by
    intro i
    induction i with
    | zero => intro hi; omega
    | succ i ih =>
      intro hl hu
      by_cases h : i = 1
      · subst i
        exact ⟨rfl,Cancellation.left _ _ _ ((d 2 (by decide) hu).trans z.symm)⟩
      have prev := ih (by omega) (by omega)
      obtain ⟨x,y⟩ := s.cross i (by omega) (by omega)
      have t := w (2*i+1) (by omega) (by omega)
      have q := d i (by omega) (by omega)
      exact ⟨(Cancellation.right _ _ _ ((y.trans t).trans q.symm)).trans prev.1,
        (Cancellation.left _ _ _ ((x.trans t).trans q.symm)).trans prev.2⟩
  refine ⟨fun i l u => (aux i l u).1,?_,z⟩
  intro j hj uj
  by_cases e : j=1
  · exact congrArg B e
  · exact (aux j (by omega) uj).2

/-- All interior edges, including those absent from the sparse seed. -/
theorem full (hm : 4 ≤ m) (s : Seed m A B W) (r : Seed m C D (back m W))
    (b : B 1 = B 2) (i j : Nat) (hi : 2 ≤ i) (ui : i ≤ m-2)
    (hj : 1 ≤ j) (uj : j ≤ m-2) :
    A i + B j = W (i+j) ∧ C i + D j = W (2*m-1-(i+j)) ∧
    A i = A 2 ∧ B j = B 1 ∧ C i = C 2 ∧ D j = D 1 := by
  have l := constant hm s r b
  have h : ∀ t : Nat, 3 ≤ t → t ≤ 2*m-4 → back m W t = W 3 :=
    fun t _ _ => l _ (by omega) (by omega)
  obtain ⟨a0,b0,q⟩ := connected hm s _ l
  obtain ⟨c0,d0,f⟩ := connected hm r _ h
  refine ⟨?_,?_,a0 i hi ui,b0 j hj uj,c0 i hi ui,d0 j hj uj⟩
  · rw [a0 i hi ui,b0 j hj uj,q,l (i+j) (by omega) (by omega)]
  · rw [c0 i hi ui,d0 j hj uj,f,l (2*m-1-(i+j)) (by omega) (by omega)]

#print axioms Squares.initial
#print axioms Squares.constant
#print axioms Squares.full
end Squares
