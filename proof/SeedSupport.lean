import Eighths
/- One and four | Michael S. Moniz | Supplement 03
   Oriented support of the weighted seed of Section 6. The predicate
   definitions correspond to the sparse equations in Claude's Return 22.
   No numerical or rank assumptions. -/
namespace SeedSupport
open Corners Eighths
set_option maxHeartbeats 1600000
def lowCell (a : Nat) (e : Cell) : Prop := 1 ≤ e.1 ∧ 1 ≤ e.2 ∧ (label e = 4+a ∨ label e = 5+a)
def highCell (m a b : Nat) (e : Cell) : Prop :=
  e.1 ≤ 4*m+a+b ∧ e.2 ≤ 4*m+a+b ∧ (label e = 8*m+2*a+b-4 ∨ label e = 8*m+2*a+b-5)
def pairOK (m i j : Nat) : Prop :=
  (i = 2 ∧ j = 1) ∨ (2 ≤ i ∧ i+2 ≤ m ∧ j = i) ∨ (2 ≤ i ∧ i+3 ≤ m ∧ j = i+1) ∨
  (3 ≤ i ∧ i+2 ≤ m ∧ i = j+1)
def suppE (m a b : Nat) (e : Cell) : Prop :=
  lowCell a e ∨ highCell m a b e ∨
  (e = (1+a, 10+a) ∨ e = (5+a, 6+a)) ∨
  (e = (4*m+a, 4*m+a-9) ∨ e = (4*m+a-4, 4*m+a-5)) ∨
  (∃ i j, pairOK m i j ∧ e = (4*i+1+a, 4*j+2+a)) ∨
  (∃ i j, pairOK m i j ∧ e = (4*m+a-4*i, 4*m+a-4*j-1))

def pos (es : Edges) (x y : Nat) : Prop := ∃ w : Nat, (x,y,w) ∈ es ∧ 0 < w

theorem expand_iff (es : Edges) (r : Fn) (e : Cell) :
    e ∈ expand r es ↔ ∃ x y, pos es x y ∧ (e = (r x,r y) ∨ e = (r y,r x)) := by
  constructor
  · intro he
    obtain ⟨⟨x,y,w⟩,mem,h⟩ := List.mem_flatMap.mp he
    simp only [List.mem_append,List.mem_replicate] at h
    rcases h with ⟨h,e1⟩|⟨h,e2⟩
    · exact ⟨x,y,⟨w,mem,Nat.pos_of_ne_zero h⟩,Or.inl e1⟩
    · exact ⟨x,y,⟨w,mem,Nat.pos_of_ne_zero h⟩,Or.inr e2⟩
  · rintro ⟨x,y,⟨w,mem,hw⟩,he⟩
    refine List.mem_flatMap.mpr ⟨(x,y,w),mem,?_⟩
    simp only [List.mem_append,List.mem_replicate]
    exact he.imp (fun h => ⟨Nat.ne_of_gt hw,h⟩) (fun h => ⟨Nat.ne_of_gt hw,h⟩)

theorem posAppend (a b : Edges) (x y : Nat) :
    pos (a++b) x y ↔ pos a x y ∨ pos b x y := by
  constructor
  · rintro ⟨w,h,hw⟩
    exact (List.mem_append.mp h).imp (fun e => ⟨w,e,hw⟩) (fun e => ⟨w,e,hw⟩)
  · rintro (⟨w,h,hw⟩|⟨w,h,hw⟩)
    · exact ⟨w,List.mem_append.mpr (Or.inl h),hw⟩
    · exact ⟨w,List.mem_append.mpr (Or.inr h),hw⟩

theorem posCons (es : Edges) (x y i j w : Nat) (hw : 0 < w) :
    pos ((i,j,w)::es) x y ↔ (x = i ∧ y = j) ∨ pos es x y := by
  constructor
  · rintro ⟨k,h,hk⟩
    rcases List.mem_cons.mp h with h|h
    · simp only [Prod.mk.injEq] at h
      exact Or.inl ⟨h.1,h.2.1⟩
    · exact Or.inr ⟨k,h,hk⟩
  · rintro (⟨rfl,rfl⟩|⟨k,h,hk⟩)
    · exact ⟨w,List.mem_cons_self,hw⟩
    · exact ⟨k,List.mem_cons_of_mem _ h,hk⟩

@[simp] theorem empty (x y : Nat) : ¬ pos [] x y := by simp [pos]

def bandAt (k p i j : Nat) :=
  (k ≤ i ∧ i ≤ k+p ∧ j = i) ∨
  (k ≤ i ∧ i < k+p ∧ j = i+1) ∨
  (k < i ∧ i ≤ k+p ∧ i = j+1)

theorem bandIndices (a k p x y : Nat) :
    pos (run a k p) x y ↔ ∃ i j, bandAt k p i j ∧ x = A a i ∧ y = B a j := by
  induction p generalizing k with
  | zero =>
    simp only [run,posCons _ _ _ _ _ 5 (by decide),empty,or_false]
    constructor
    · intro e
      exact ⟨k,k,by unfold bandAt; omega,e⟩
    · rintro ⟨i,j,h,e⟩
      unfold bandAt at h
      rw [show i=k by omega,show j=k by omega] at e
      exact e
  | succ p ih =>
    rw [run,posAppend,ih]
    simp only [posCons _ _ _ _ _ 2 (by decide),posCons _ _ _ _ _ 3 (by decide),empty,or_false]
    constructor
    · rintro ((e|e|e)|⟨i,j,h,e⟩)
      · exact ⟨k,k,by unfold bandAt; omega,e⟩
      · exact ⟨k,k+1,by unfold bandAt; omega,e⟩
      · exact ⟨k+1,k,by unfold bandAt; omega,e⟩
      · exact ⟨i,j,by unfold bandAt at *; omega,e⟩
    · rintro ⟨i,j,h,e⟩
      have cases' : (i=k ∧ j=k) ∨ (i=k ∧ j=k+1) ∨
          (i=k+1 ∧ j=k) ∨ bandAt (k+1) p i j := by unfold bandAt at *; omega
      rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|q
      · exact Or.inl (Or.inl e)
      · exact Or.inl (Or.inr (Or.inl e))
      · exact Or.inl (Or.inr (Or.inr e))
      · exact Or.inr ⟨i,j,q,e⟩

theorem cornerTable (a x y : Nat) (ha : a ≤ 2) :
    (pos (tpl a) x y ∨ pos (tpl a) y x) ↔ lowCell a (x,y) := by
  have d : (x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7) ∨ 8≤x := by omega
  rcases d with d|h
  · rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases show a=0 ∨ a=1 ∨ a=2 by omega with rfl|rfl|rfl <;>
        simp [tpl,posCons,lowCell,label] <;> omega
  · have e : ∀ z : Nat, z ≤ 7 → x ≠ z := by intros; omega
    rcases show a=0 ∨ a=1 ∨ a=2 by omega with rfl|rfl|rfl <;>
      simp [tpl,posCons,lowCell,label,e] <;> omega

def near (m a : Nat) (e : Cell) : Prop :=
  (e = (1+a,10+a) ∨ e = (5+a,6+a)) ∨
  (∃ i j, pairOK m i j ∧ e = (4*i+1+a,4*j+2+a))

def wing (m a : Nat) (e : Cell) : Prop := lowCell a e ∨ near m a e

theorem endBand (p a x y : Nat) :
    (pos (base a) x y ∨ pos (run a 2 p) x y) ↔ near (p+4) a (x,y) := by
  simp only [bandIndices,base,posCons _ _ _ _ _ 3 (by decide),
    posCons _ _ _ _ _ 5 (by decide),empty,or_false,near,Prod.mk.injEq,A,B]
  constructor
  · rintro ((h|h|h)|⟨i,j,h,eq⟩)
    · left; left; omega
    · left; right; omega
    · exact Or.inr ⟨2,1,Or.inl ⟨rfl,rfl⟩,by omega⟩
    · exact Or.inr ⟨i,j,by unfold bandAt at h; unfold pairOK; omega,by omega⟩
  · rintro ((h|h)|⟨i,j,h,eq⟩)
    · left; left; omega
    · left; right; left; omega
    · by_cases e : i=2 ∧ j=1
      · left; right; right; omega
      · exact Or.inr ⟨i,j,by unfold pairOK at h; unfold bandAt; omega,by omega⟩

theorem wingIff (p a x y : Nat) (ha : a ≤ 2) :
    (pos (half p a) x y ∨ pos (half p a) y x) ↔
      (wing (p+4) a (x,y) ∨ wing (p+4) a (y,x)) := by
  have h : lowCell a (y,x) ↔ lowCell a (x,y) := by unfold lowCell label; dsimp; omega
  unfold half wing
  rw [posAppend,posAppend,posAppend,posAppend,h,←cornerTable _ _ _ ha,
    ←endBand,←endBand]
  constructor
  · rintro (((p|q)|r)|((p|q)|r))
    · exact Or.inl (Or.inl (Or.inl p))
    · exact Or.inl (Or.inr (Or.inl q))
    · exact Or.inl (Or.inr (Or.inr r))
    · exact Or.inr (Or.inl (Or.inr p))
    · exact Or.inr (Or.inr (Or.inl q))
    · exact Or.inr (Or.inr (Or.inr r))
  · rintro (((p|q)|(x|y))|((p|q)|(x|y)))
    · exact Or.inl (Or.inl (Or.inl p))
    · exact Or.inr (Or.inl (Or.inl q))
    · exact Or.inl (Or.inl (Or.inr x))
    · exact Or.inl (Or.inr y)
    · exact Or.inl (Or.inl (Or.inl p))
    · exact Or.inr (Or.inl (Or.inl q))
    · exact Or.inr (Or.inl (Or.inr x))
    · exact Or.inr (Or.inr y)

def imageWing (p a : Nat) (r : Fn) (e : Cell) : Prop :=
    ∃ x y, wing (p+4) a (x,y) ∧ e = (r x,r y)

theorem expanded (p a : Nat) (ha : a ≤ 2) (r : Fn) (x y : Nat) :
    (x,y) ∈ expand r (half p a) ↔
    imageWing p a r (x,y) ∨ imageWing p a r (y,x) := by
  rw [expand_iff]
  constructor
  · rintro ⟨i,j,h,e⟩
    have hw := (wingIff p a i j ha).mp (Or.inl h)
    simp only [Prod.mk.injEq] at e
    rcases hw with w|w <;> rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨i,j,w,rfl⟩
    · exact Or.inr ⟨i,j,w,rfl⟩
    · exact Or.inr ⟨j,i,w,rfl⟩
    · exact Or.inl ⟨j,i,w,rfl⟩
  · rintro (⟨i,j,w,e⟩|⟨i,j,w,e⟩)
    · rcases (wingIff p a i j ha).mpr (Or.inl w) with h|h
      · exact ⟨i,j,h,Or.inl e⟩
      · exact ⟨j,i,h,Or.inr e⟩
    · have z : (x,y) = (r j,r i) := congrArg Prod.swap e
      rcases (wingIff p a i j ha).mpr (Or.inl w) with h|h
      · exact ⟨i,j,h,Or.inr z⟩
      · exact ⟨j,i,h,Or.inl z⟩

theorem lowerWing (p a x y : Nat) :
    imageWing p a id (x,y) ↔ wing (p+4) a (x,y) := by
  constructor
  · rintro ⟨i,j,h,e⟩
    exact e.symm ▸ h
  · exact fun h => ⟨x,y,h,rfl⟩

def farWing (m a b : Nat) (e : Cell) : Prop :=
  highCell m a b e ∨
  (e = (4*m+a, 4*m+a-9) ∨ e = (4*m+a-4, 4*m+a-5)) ∨
  (∃ i j, pairOK m i j ∧ e = (4*m+a-4*i, 4*m+a-4*j-1))

theorem upperWing (p a b x y : Nat) (hb : b ≤ 2) :
    imageWing p b (back (N p a b)) (x,y) ↔ farWing (p+4) a b (x,y) := by
  unfold imageWing wing near farWing
  simp only [Prod.mk.injEq,N,back,highCell,lowCell,label]
  constructor
  · rintro ⟨i,j,(h|(h|h)|⟨u,v,h,d⟩),e⟩
    · left; omega
    · right; left; left; omega
    · right; left; right; omega
    · exact Or.inr (Or.inr ⟨u,v,h,by omega⟩)
  · rintro (h|(h|h)|⟨u,v,h,d⟩)
    · exact ⟨4*(p+4)+a+b+1-x,4*(p+4)+a+b+1-y,Or.inl (by omega),by omega⟩
    · exact ⟨1+b,10+b,Or.inr (Or.inl (Or.inl ⟨rfl,rfl⟩)),by omega⟩
    · exact ⟨5+b,6+b,Or.inr (Or.inl (Or.inr ⟨rfl,rfl⟩)),by omega⟩
    · exact ⟨4*u+1+b,4*v+2+b,Or.inr (Or.inr ⟨u,v,h,rfl,rfl⟩),by omega⟩

theorem joinWings (m a b : Nat) (e : Cell) :
    (wing m a e ∨ farWing m a b e) ↔ suppE m a b e := by
  unfold wing near farWing suppE
  constructor
  · rintro ((h|h|h)|(h|h|h))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · rintro (h|h|h|h|h|h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem seedSupport {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (e : Cell) :
    e ∈ board (m-4) a b ↔ suppE m a b e ∨ suppE m a b e.swap := by
  rcases e with ⟨x,y⟩
  rw [board,List.mem_append,expanded _ _ ha,expanded _ _ hb,lowerWing,lowerWing,
    upperWing _ _ _ _ _ hb,upperWing _ _ _ _ _ hb,show m-4+4=m by omega,←joinWings,←joinWings]
  change (_ ∨ _) ∨ (_ ∨ _) ↔ (_ ∨ _) ∨ (wing m a (y,x) ∨ farWing m a b (y,x))
  constructor <;> rintro ((h|h)|(h|h))
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)

theorem entryPositive (xs : List Cell) (e : Cell) :
    0 < entry xs e.1 e.2 ↔ e ∈ xs := by
  induction xs with
  | nil => simp [entry,linear]
  | cons c cs ih =>
    change 0 < hit c.1 e.1 * hit c.2 e.2 + entry cs e.1 e.2 ↔ _
    by_cases he : e=c
    · subst c
      simp [hit]; omega
    · have h : hit c.1 e.1 * hit c.2 e.2 = 0 := by
        unfold hit
        split
        · next h =>
          have v : e.2 ≠ c.2 := fun t => he (Prod.ext h t)
          simp [v]
        · simp
      rw [h,Nat.zero_add,ih,List.mem_cons,or_iff_right he]

#print axioms SeedSupport.cornerTable
#print axioms SeedSupport.bandIndices
#print axioms SeedSupport.seedSupport
#print axioms SeedSupport.entryPositive
end SeedSupport
