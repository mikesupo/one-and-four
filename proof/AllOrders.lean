import Eighths
/- S.A.I.L. | Michael S. Moniz | Return 09
   The sorted family, strict proper prefix inequalities, exact triple
   count and existence theorem covering every n >= 16. -/
namespace Primitive
open Eighths Corners
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

def high (n b : Nat) := ((corner b).map (opp n)).reverse
def sorted (m a b : Nat) := corner a ++ (center m a ++ high (4*m+a+b) b)

def Track (j s : Nat) : List Nat → Prop
  | [] => s=0
  | x :: xs => (j>0 → s>0) ∧ 2*j+1 ≤ s+x ∧
      Track (j+1) (s+x-(2*j+1)) xs

theorem trackMeaning {j s : Nat} {xs : List Nat} (h : Track j s xs) :
    (j*j+s+xs.sum = (j+xs.length)*(j+xs.length)) ∧
    ∀ i, i<xs.length → 0<j+i → (j+i)*(j+i) < j*j+s+(xs.take i).sum := by
  induction xs generalizing j s with
  | nil => simp [Track] at h; simp [h]
  | cons x xs ih =>
    rw [Track] at h
    obtain ⟨q,r,t⟩ := h
    obtain ⟨all,pre⟩ := ih t
    rw [List.length_cons,List.sum_cons]
    have step : (j+1)*(j+1)+(s+x-(2*j+1)) = j*j+s+x := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]; omega
    rw [step,show j+1+xs.length=j+(xs.length+1) by omega] at all
    constructor
    · omega
    · intro i hi hp
      cases i with
      | zero => simp; have := q (by omega); omega
      | succ i =>
        have v := pre i (by omega) (by omega)
        rw [step,show j+1+i=j+(i+1) by omega] at v
        rw [List.take_succ_cons,List.sum_cons]
        omega

theorem start (a : Nat) (ha : a ≤ 2) (ys : List Nat)
    (h : Track (4+a) 3 ys) : Track 0 0 (corner a ++ ys) := by
  have : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases this with rfl|rfl|rfl <;> simp [corner,Track] at h ⊢ <;> exact h

theorem finish (n b : Nat) (hn : 16 ≤ n) (hb : b ≤ 2) :
    Track (n-(4+b)) 3 (high n b) := by
  have : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases this with rfl|rfl|rfl <;> simp [high,corner,opp,Track] <;> omega

def pairs (t r a : Nat) := (List.range' t r).flatMap (fun u => [L a u,L a u])
theorem stepPairs (t r a : Nat) (ys : List Nat)
    (h : Track (2*(t+r)+a) 3 ys) :
    Track (2*t+a) 3 (pairs t r a ++ ys) := by
  induction r generalizing t with
  | zero => simpa [pairs] using h
  | succ r ih =>
    have h1 := ih (t+1) (by rwa [show t+1+r=t+(r+1) by omega])
    rw [show pairs t (r+1) a = L a t :: L a t :: pairs (t+1) r a by
          simp [pairs,List.range'_succ],List.cons_append,List.cons_append,Track]
    refine ⟨by omega,by unfold L; omega,?_⟩
    rw [show 3+L a t-(2*(2*t+a)+1)=4 by unfold L; omega,Track]
    refine ⟨by omega,by unfold L; omega,?_⟩
    rw [show 4+L a t-(2*(2*t+a+1)+1)=3 by unfold L; omega,
        show 2*t+a+1+1=2*(t+1)+a by omega]
    exact h1

theorem pairLength (t r a : Nat) : (pairs t r a).length = 2*r := by
  induction r generalizing t with
  | zero => simp [pairs]
  | succ r ih =>
    rw [show pairs t (r+1) a = L a t :: L a t :: pairs (t+1) r a by
      simp [pairs,List.range'_succ]]
    rw [List.length_cons,List.length_cons,ih]
    omega

theorem properties (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    (sorted m a b).length = 4*m+a+b ∧
    (sorted m a b).sum = (4*m+a+b)*(4*m+a+b) ∧
    ∀ j, 0 < j → j < 4*m+a+b → j*j < ((sorted m a b).take j).sum := by
  have c : center m a = pairs 2 (2*m-4) a := rfl
  have len : (sorted m a b).length = 4*m+a+b := by
    simp only [sorted,high,c,List.length_append,List.length_reverse,List.length_map,
               corner_size a ha,corner_size b hb,pairLength]
    omega
  have h : Track 0 0 (sorted m a b) := by
    unfold sorted
    apply start a ha
    rw [c]
    apply stepPairs 2 (2*m-4) a
    rw [show 2*(2+(2*m-4))+a=4*m+a+b-(4+b) by omega]
    exact finish _ b (by omega) hb
  obtain ⟨e,w⟩ := trackMeaning h
  simp only [len,Nat.zero_mul,Nat.zero_add] at e w
  exact ⟨len,e,fun j hj h' => w j h' hj⟩

/-- Number k counts distinct labels with multiplicity exactly three. -/
def Profile (xs : List Nat) (k : Nat) : Prop :=
  xs.Pairwise (· ≤ ·) ∧ (∀ x, xs.count x ≤ 3) ∧
  ∃ ts : List Nat, ts.Nodup ∧ ts.length=k ∧ ∀ x, x ∈ ts ↔ xs.count x=3

theorem join {xs ys : List Nat} {j k : Nat} (a : Profile xs j) (b : Profile ys k)
    (sep : ∀ x ∈ xs, ∀ y ∈ ys, x<y) : Profile (xs++ys) (j+k) := by
  obtain ⟨sa,ca,s,ns,ls,hs⟩ := a
  obtain ⟨sb,cb,t,nt,lt,ht⟩ := b
  have z (x : Nat) : xs.count x=0 ∨ ys.count x=0 := by
    by_cases h : x ∈ xs
    · right
      exact List.count_eq_zero_of_not_mem (fun h' => (Nat.lt_irrefl x) (sep x h x h'))
    · exact Or.inl (List.count_eq_zero_of_not_mem h)
  constructor
  · exact List.pairwise_append.mpr ⟨sa,sb,fun x h y h' => Nat.le_of_lt (sep x h y h')⟩
  constructor
  · intro x; rw [List.count_append]; have := z x; have := ca x; have := cb x; omega
  refine ⟨s++t,?_,by rw [List.length_append,ls,lt],?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨ns,nt,?_⟩
    intro x hx y hy e
    change x=y at e
    subst y
    have := (hs x).mp hx
    have := (ht x).mp hy
    have := z x
    omega
  · intro x; rw [List.mem_append,hs,ht,List.count_append]; have := z x; omega

theorem double (x : Nat) : Profile [x,x] 0 := by
  refine ⟨by simp,?_,[],by simp,rfl,?_⟩
  · intro y; have h : [x,x].count y ≤ 2 := List.count_le_length; omega
  · intro y; have h : [x,x].count y ≤ 2 := List.count_le_length; simp; omega
theorem triple (x : Nat) : Profile [x,x,x] 1 := by
  refine ⟨by simp,fun _ => List.count_le_length,[x],by simp,rfl,?_⟩
  intro y
  by_cases e : x=y
  · subst y; simp
  · have ne : y≠x := Ne.symm e
    rw [List.count_eq_zero_of_not_mem (by simp [ne])]
    simp [ne]
theorem singleP (x : Nat) : Profile [x] 0 := by
  refine ⟨by simp,?_,[],by simp,rfl,?_⟩
  · intro y; have h : [x].count y ≤ 1 := List.count_le_length; omega
  · intro y; have h : [x].count y ≤ 1 := List.count_le_length; simp; omega

def kCorner (a : Nat) := if a=2 then 2 else 1
theorem profLow (a : Nat) (ha : a≤2) : Profile (corner a) (kCorner a) := by
  have : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases this with rfl|rfl|rfl
  · exact join (singleP 4) (triple 5) (by simp)
  · exact join (double 5) (triple 6) (by simp)
  · exact join (triple 6) (triple 7) (by simp)
theorem profHigh (n b : Nat) (hn : n≥16) (hb : b≤2) :
    Profile (high n b) (kCorner b) := by
  have : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases this with rfl|rfl|rfl
  · exact join (triple (opp n 5)) (singleP (opp n 4)) (by simp [opp]; omega)
  · exact join (triple (opp n 6)) (double (opp n 5)) (by simp [opp]; omega)
  · exact join (triple (opp n 7)) (triple (opp n 6)) (by simp [opp]; omega)

theorem pairBounds {t r a x : Nat} (h : x ∈ pairs t r a) :
    4*t+2+2*a ≤ x ∧ x < 4*(t+r)+2+2*a := by
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,e⟩ := List.mem_range'.mp hi
  simp [L] at he
  omega
theorem profPairs (t r a : Nat) : Profile (pairs t r a) 0 := by
  induction r generalizing t with
  | zero => exact ⟨by simp [pairs],by simp [pairs],[],by simp,rfl,by simp [pairs]⟩
  | succ r ih =>
    rw [show pairs t (r+1) a = [L a t,L a t] ++ pairs (t+1) r a by
      simp [pairs,List.range'_succ]]
    apply join (double _) (ih (t+1))
    intro x hx y hy
    have := pairBounds hy
    simp [L] at hx
    omega

theorem lowBounds {a x : Nat} (ha : a≤2) (hx : x ∈ corner a) :
    4+a ≤ x ∧ x ≤ 5+a := by
  have : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases this with rfl|rfl|rfl <;> simp [corner] at hx <;> omega

theorem highBound {n b x : Nat} (hb : b≤2) (hx : x ∈ high n b) :
    2*n-(5+b) ≤ x := by
  unfold high at hx
  obtain ⟨i,hi,e⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
  have := lowBounds hb hi
  unfold opp at e
  omega

theorem profile (m a b : Nat) (hm : 4≤m) (ha : a≤2) (hb : b≤2) :
    Profile (sorted m a b) (kCorner a + kCorner b) := by
  have c : center m a = pairs 2 (2*m-4) a := rfl
  unfold sorted
  rw [c]
  have h := join (profPairs 2 (2*m-4) a) (profHigh (4*m+a+b) b (by omega) hb)
    (by
      intro x hx y hy
      have := pairBounds hx
      have := highBound hb hy
      omega)
  rw [Nat.zero_add] at h
  apply join (profLow a ha) h
  intro x hx y hy
  have := lowBounds ha hx
  rcases List.mem_append.mp hy with hd|hd
  · have := pairBounds hd; omega
  · have := highBound hb hd; omega

/-- All properties refer to the same sorted list. -/
def Witness (n k : Nat) (xs : List Nat) : Prop :=
  xs.length = n ∧ xs.sum = n*n ∧
  (∀ j, 0<j → j<n → j*j < (xs.take j).sum) ∧ Profile xs k ∧
  (∃ X, Matrix8 n xs X) ∧ ¬ Realizable n xs

theorem full (m a b : Nat) (hm : 4≤m) (ha : a≤2) (hb : b≤2) :
    Witness (4*m+a+b) (kCorner a + kCorner b) (sorted m a b) := by
  obtain ⟨leq,sum,slack⟩ := properties m a b hm ha hb
  have perm : (sorted m a b).Perm (labels m a b) := by
    unfold sorted labels high
    apply List.Perm.append_left
    exact List.perm_append_comm.trans ((List.reverse_perm _).append_right _)
  obtain ⟨⟨X,rows,cols,anti⟩,no⟩ := gap m a b hm ha hb
  refine ⟨leq,sum,slack,profile m a b hm ha hb,⟨X,rows,cols,?_⟩,?_⟩
  · intro i; rw [perm.count_eq i]; exact anti i
  · rintro ⟨ys,r,c,h⟩
    exact no ⟨ys,r,c,h.trans perm⟩

theorem allOrders (n : Nat) (hn : 16≤n) :
    ∃ xs, Witness n (if n%4=3 then 3 else 2) xs := by
  have hm : 4≤n/4 := by omega
  have r : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases r with h|h|h|h
  · have t := full (n/4) 0 0 hm (by decide) (by decide)
    rw [show 4*(n/4)+0+0=n by omega] at t
    rw [if_neg (by omega)]
    exact ⟨_,t⟩
  · have t := full (n/4) 0 1 hm (by decide) (by decide)
    rw [show 4*(n/4)+0+1=n by omega] at t
    rw [if_neg (by omega)]
    exact ⟨_,t⟩
  · have t := full (n/4) 1 1 hm (by decide) (by decide)
    rw [show 4*(n/4)+1+1=n by omega] at t
    rw [if_neg (by omega)]
    exact ⟨_,t⟩
  · have t := full (n/4) 1 2 hm (by decide) (by decide)
    rw [show 4*(n/4)+1+2=n by omega] at t
    rw [if_pos h]
    exact ⟨_,t⟩

#print axioms Primitive.full
#print axioms Primitive.allOrders
end Primitive
