import Std

/- S.A.I.L. | Michael S. Moniz | One and four
   Sections 5.1 and 6.2, local support and propagation.
   Integer shifted coordinates, no finite cutoff on m. -/
namespace LocalSupport
set_option maxHeartbeats 280000

def ref (m x : Int) : Int := 4*m+1-x
def mid (m x : Int) : Prop := 6 ≤ x ∧ x ≤ 4*m-5
instance (m x : Int) : Decidable (mid m x) := by unfold mid; infer_instance
def sideA (x : Int) : Prop := x % 4 = 1 ∨ x % 4 = 0
instance (x : Int) : Decidable (sideA x) := by unfold sideA; infer_instance
def u (m x : Int) : Int := if mid m x then (if sideA x then -1 else -2) else 0
def extreme (a x y : Int) : Prop :=
  (x = 1 ∧ y = 10) ∨ (x = 4 ∧ y = 7) ∨ (x = 5 ∧ y = 6) ∨ (0 < a ∧ x = 0 ∧ y = 11)

theorem mirror (m x : Int) : u m (ref m x) = u m x := by
  unfold u mid sideA ref
  repeat' split
  all_goals omega

theorem low (m a x y : Int) (ha : a ≤ 2) (hx : 1-a ≤ x) (hy : 1-a ≤ y)
    (h : x+y = 5-a ∨ x+y = 6-a) : u m x + u m y = 0 := by
  have h1 : ¬mid m x := by unfold mid; omega
  have h2 : ¬mid m y := by unfold mid; omega
  simp [u,h1,h2]

theorem high (m b x y : Int) (hb : b ≤ 2) (hx : x ≤ 4*m+b) (hy : y ≤ 4*m+b)
    (h : ref m x + ref m y = 5-b ∨ ref m x + ref m y = 6-b) : u m x + u m y = 0 := by
  rw [←mirror m x,←mirror m y]
  exact low m b _ _ hb (by unfold ref; omega) (by unfold ref; omega) h

private theorem firstSorted (m a x y : Int) (hm : 4 ≤ m) (ha : 0 ≤ a) (hb : a ≤ 2)
    (hx : 1-a ≤ x) (h : x+y = 11) (ord : x ≤ y) :
    -2 ≤ u m x + u m y ∧ (u m x + u m y = -2 ↔ extreme a x y) := by
  have h1 : ¬mid m x := by unfold mid; omega
  simp only [u,if_neg h1,Int.zero_add]
  unfold extreme mid sideA
  repeat' split
  all_goals omega

theorem first (m a x y : Int) (hm : 4 ≤ m) (ha : 0 ≤ a) (hb : a ≤ 2)
    (hx : 1-a ≤ x) (hy : 1-a ≤ y) (h : x+y = 11) :
    -2 ≤ u m x + u m y ∧ (u m x + u m y = -2 ↔ extreme a x y ∨ extreme a y x) := by
  rcases Int.le_total x y with e|e
  · have f := firstSorted m a x y hm ha hb hx h e
    have z : ¬extreme a y x := by unfold extreme; omega
    simpa only [or_iff_left z] using f
  · have f := firstSorted m a y x hm ha hb hy (by omega) e
    have z : ¬extreme a x y := by unfold extreme; omega
    rw [Int.add_comm,or_iff_right z]
    exact f

theorem last (m b x y : Int) (hm : 4 ≤ m) (ha : 0 ≤ b) (hb : b ≤ 2)
    (hx : x ≤ 4*m+b) (hy : y ≤ 4*m+b) (h : ref m x + ref m y = 11) :
    -2 ≤ u m x + u m y ∧ (u m x + u m y = -2 ↔
      extreme b (ref m x) (ref m y) ∨ extreme b (ref m y) (ref m x)) := by
  rw [←mirror m x,←mirror m y]
  exact first m b _ _ hm ha hb (by unfold ref; omega) (by unfold ref; omega) h

def ab (m x y : Int) : Prop :=
  ∃ i j : Int, (2 ≤ i ∧ i ≤ m-2) ∧ (1 ≤ j ∧ j ≤ m-2) ∧ x = 4*i+1 ∧ y = 4*j+2

theorem abLabel (m x y : Int) (h : ab m x y) :
    ∃ t : Int, 3 ≤ t ∧ t ≤ 2*m-4 ∧ x+y = 4*t+3 ∧ ref m x + ref m y = 4*(2*m-1-t)+3 ∧
      3 ≤ 2*m-1-t ∧ 2*m-1-t ≤ 2*m-4 := by
  obtain ⟨i,j,hi,hj,hx,hy⟩ := h
  exact ⟨i+j,by unfold ref; omega⟩

private theorem abIff (m x y : Int) :
    ab m x y ↔ mid m x ∧ mid m y ∧ x%4=1 ∧ y%4=2 := by
  unfold ab mid
  constructor
  · rintro ⟨i,j,hi,hj,hx,hy⟩
    omega
  · intro h
    exact ⟨x/4,y/4,by omega⟩

private theorem mirrorIff (m x y : Int) :
    ab m (ref m x) (ref m y) ↔ mid m x ∧ mid m y ∧ x%4=0 ∧ y%4=3 := by
  rw [abIff]
  unfold mid ref
  constructor <;> intro h <;> omega

private theorem residues (x y t : Int) (h : x+y = 4*t+3) :
    (x%4=1 ∧ y%4=2) ∨ (y%4=1 ∧ x%4=2) ∨
    (x%4=0 ∧ y%4=3) ∨ (y%4=0 ∧ x%4=3) := by
  rcases show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega with e|e|e|e
  · exact Or.inr (Or.inr (Or.inl ⟨e,by omega⟩))
  · exact Or.inl ⟨e,by omega⟩
  · exact Or.inr (Or.inl ⟨by omega,e⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨by omega,e⟩))

theorem interior (m t x y : Int) (h : x+y = 4*t+3) :
    -3 ≤ u m x + u m y ∧ (u m x + u m y = -3 ↔
      ab m x y ∨ ab m y x ∨ ab m (ref m x) (ref m y) ∨ ab m (ref m y) (ref m x)) := by
  rw [mirrorIff,mirrorIff,abIff,abIff]
  by_cases hx : mid m x
  · by_cases hy : mid m y
    · rcases residues x y t h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
        simp [u,sideA,hx,hy,a,b]
    · simp [u,hx,hy]
      split <;> decide
  · simp [u,hx]
    repeat' split
    all_goals decide

/-- Consecutive and reflected squares propagate the first equality.
    Values may lie in any type. Hypotheses are already in difference form. -/
theorem chain {T : Type} (v : Nat → T) (m : Nat) (base : v 3 = v 4)
    (step : ∀ i : Nat, 2 ≤ i → i ≤ m-3 →
      (v (2*i-1) = v (2*i) → v (2*i) = v (2*i+1)) ∧
      (v (2*i) = v (2*i+1) → v (2*i+1) = v (2*i+2)))
    (t : Nat) (ht : 3 ≤ t) (hu : t ≤ 2*m-4) : v t = v 3 := by
  suffices aux : ∀ i : Nat, 2 ≤ i → i ≤ m-2 → v (2*i-1) = v 3 ∧ v (2*i) = v 3 by
    have z := aux ((t+1)/2) (by omega) (by omega)
    rcases show t = 2*((t+1)/2)-1 ∨ t = 2*((t+1)/2) by omega with h|h
    · exact (congrArg v h).trans z.1
    · exact (congrArg v h).trans z.2
  intro i
  induction i with
  | zero => intro hi; omega
  | succ i ih =>
    intro hi hm
    by_cases h : i = 1
    · subst i; exact ⟨rfl,base.symm⟩
    have prev := ih (by omega) (by omega)
    have s := step i (by omega) (by omega)
    have e := s.1 (prev.1.trans prev.2.symm)
    have k := s.2 e
    rw [show 2*(i+1)-1=2*i+1 by omega,show 2*(i+1)=2*i+2 by omega]
    exact ⟨e.symm.trans prev.2,k.symm.trans (e.symm.trans prev.2)⟩

#print axioms LocalSupport.low
#print axioms LocalSupport.high
#print axioms LocalSupport.first
#print axioms LocalSupport.last
#print axioms LocalSupport.abLabel
#print axioms LocalSupport.interior
#print axioms LocalSupport.chain
end LocalSupport
