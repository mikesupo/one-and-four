import AllOrders
/- S.A.I.L. | Michael S. Moniz | Return 11
   Two permutations with exactly the required midpoint.
   Each X-ray separately differs from the target by one in four positions. -/
namespace Midpoint
open Corners Eighths Primitive
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
abbrev Cells := List Cell
-- false is P and true is Q.
def lo : Bool → Nat → Cells
  | false, 0 => [(5,1),(2,4),(4,2),(3,3)]
  | false, 1 => [(1,5),(6,1),(5,2),(3,4),(4,3)]
  | false, _ => [(1,6),(7,1),(2,5),(6,2),(5,3),(4,4)]
  | true, 0  => [(1,5),(5,1),(2,3),(3,2)]
  | true, 1  => [(1,6),(6,1),(2,4),(4,2),(3,3)]
  | true, _  => [(1,7),(7,1),(2,5),(5,2),(3,4),(4,3)]
def proj (c : Bool) : Cell → Nat := if c then Prod.snd else Prod.fst
def hole (q c : Bool) : Nat := if q then 4 else if c then 5 else 1
def box (xs : Cells) (c : Bool) (f : Fn) := linear (f ∘ proj c) xs
def ray (xs : Cells) (f : Fn) := linear (f ∘ label) xs
def interval (x k : Nat) (f : Fn) := S k (fun i => f (x+i))
@[simp] theorem box_app (xs ys : Cells) (c : Bool) (f : Fn) :
    box (xs++ys) c f = box xs c f + box ys c f := lap _ _ _
@[simp] theorem ray_app (xs ys : Cells) (f : Fn) :
    ray (xs++ys) f = ray xs f + ray ys f := lap _ _ _
theorem ilo (q c : Bool) (a : Nat) (ha : a ≤ 2) (f : Fn) :
    box (lo q a) c f + f (a+hole q c) = interval 1 (a+5) f := by
  have : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases this with rfl|rfl|rfl <;> cases q <;> cases c <;>
    simp [lo,box,linear,proj,interval,S,hole] <;> omega

def minus (q : Bool) (a : Nat) := if q then 5+a else 4+a
theorem rlo (q : Bool) (a : Nat) (ha : a ≤ 2) (f : Fn) :
    ray (lo q a) f + f (minus q a) =
      linear f (corner a) + f (minus (!q) a) := by
  have : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases this with rfl|rfl|rfl <;> cases q <;>
    simp [lo,ray,label,linear,minus,corner] <;> omega

def plus (a : Nat) (xs : Cells) : Cells := xs.map (fun e => (a+e.1,a+e.2))
def p4 : Cells := [(1,10),(6,5), (7,8),(9,6), (8,11),(10,9), (11,12),(16,7)]
def p6 : Cells := [(1,10),(6,5), (7,8),(8,7), (10,9),(13,6),
                    (9,14),(11,12), (12,15),(14,13), (15,16),(20,11)]
def stepP : Cells := [(1,10),(6,5), (7,8),(8,7), (10,9),(13,6), (11,12),(12,11)]
def q4 : Cells := [(4,7),(7,4), (6,9),(9,6), (8,11),(11,8), (10,13),(13,10)]
def q6 : Cells := q4 ++ [(12,15),(15,12), (14,17),(17,14)]
def block (q : Bool) := if q then q4 else stepP
def mid (q : Bool) : Nat → Nat → Cells
  | 0, a => plus a (if q then q4 else p4)
  | 1, a => plus a (if q then q6 else p6)
  | p+2, a => plus a (block q) ++ mid q p (a+8)
def len (p : Nat) := 4+2*p

theorem stepBox (q c : Bool) (a : Nat) (f : Fn) :
    box (plus a (block q)) c f + f (a+8+hole q c) =
    f (a+hole q c) + interval (a+6) 8 f := by
  cases q <;> cases c <;>
    simp [box,linear,proj,hole,plus,block,stepP,q4,interval,S,Nat.add_assoc] <;> omega

theorem joinI (a j k : Nat) (f : Fn) :
    interval a (j+k) f = interval a j f + interval (a+j) k f := by
  unfold interval
  rw [splitS]
  simp only [Nat.add_assoc]

theorem midBox (q c : Bool) (p a : Nat) (f : Fn) :
    box (mid q p a) c f = f (a+hole q c) + interval (a+6) (2*len p-2) f +
      f (a+2*len p+9-hole q c) := by
  induction p,a using mid.induct with
  | case1 a =>
    cases q <;> cases c <;>
      simp [mid,box,linear,proj,hole,plus,p4,q4,interval,len,S,Nat.add_assoc] <;> omega
  | case2 a =>
    cases q <;> cases c <;>
      simp [mid,box,linear,proj,hole,plus,p6,q6,q4,interval,len,S,Nat.add_assoc] <;> omega
  | case3 p a ih =>
    rw [mid,box_app,ih, show 2*len (p+2)-2=8+(2*len p-2) by unfold len; omega,joinI,
        show a+8+6=a+6+8 by omega,
        show a+2*len (p+2)+9=a+8+2*len p+9 by unfold len; omega]
    have := stepBox q c a f
    omega

def signal (a r : Nat) (f : Fn) := 2 * S r (fun i => f (a+a+10+4*i))
theorem drop1 (a x : Nat) : a+(a+(x+1))-1=a+(a+x) := by omega

theorem stepRay (q : Bool) (a : Nat) (f : Fn) :
    ray (plus a (block q)) f = signal a 4 f := by
  cases q <;>
    simp [block,stepP,q4,ray,linear,plus,label,signal,S,Nat.add_assoc,
      Nat.add_left_comm,Nat.add_comm] <;>
      simp only [drop1 a 10,drop1 a 14,drop1 a 18,drop1 a 22] <;> omega

theorem midRay (q : Bool) (p a : Nat) (f : Fn) :
    ray (mid q p a) f = signal a (len p) f := by
  induction p,a using mid.induct with
  | case1 a =>
    cases q <;> simp [mid,plus,p4,q4,ray,linear,label,signal,len,S,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] <;>
      simp only [drop1 a 10,drop1 a 14,drop1 a 18,drop1 a 22] <;> omega
  | case2 a =>
    cases q <;> simp [mid,plus,p6,q6,q4,ray,linear,label,signal,len,S,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] <;>
      simp only [drop1 a 10,drop1 a 14,drop1 a 18,drop1 a 22,drop1 a 26,drop1 a 30] <;> omega
  | case3 p a ih =>
    rw [mid,ray_app,stepRay,ih, show len (p+2)=4+len p by unfold len; omega]
    unfold signal
    rw [splitS,Nat.mul_add]
    congr 2
    apply extS
    intro i _
    congr 1
    omega

theorem signalEq (p a : Nat) (f : Fn) :
    signal a (len p) f = linear f (center (p+4) a) := by
  have h (r t b : Nat) (ht : b = 4*t+2+2*a) :
      linear f (Primitive.pairs t r a) = 2 * S r (fun i => f (b+4*i)) := by
    induction r generalizing t b with
    | zero => simp [Primitive.pairs,linear,S]
    | succ r ih =>
      rw [show Primitive.pairs t (r+1) a = [L a t,L a t] ++ Primitive.pairs (t+1) r a by
        simp [Primitive.pairs,List.range'_succ],lap,ih (t+1) (b+4) (by omega),S]
      have hx : (fun i => f (b+4+4*i))=(fun i => f (b+4*(i+1))) := by
        funext i; rw [show b+4+4*i=b+4*(i+1) by omega]
      rw [hx]
      simp only [linear,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Nat.mul_zero,Nat.add_zero,show L a t=b by unfold L; omega]
      omega
  change signal a (len p) f = linear f (Primitive.pairs 2 (2*(p+4)-4) a)
  rw [h _ 2 (a+a+10) (by omega),show 2*(p+4)-4=len p by unfold len; omega]
  rfl

def hi (q : Bool) (n b : Nat) := (lo q b).map (fun e => (back n e.1,back n e.2))
theorem highBox (q c : Bool) (n b : Nat) (hb : b ≤ 2) (f : Fn) :
    box (hi q n b) c f + f (back n (b+hole q c)) = interval 1 (b+5) (f ∘ back n) := by
  have hx : box (hi q n b) c f = box (lo q b) c (f ∘ back n) := by
    cases c <;> simp only [hi,box,linear,List.map_map] <;> rfl
  rw [hx]
  exact ilo q c b hb (f ∘ back n)

theorem highRay (q : Bool) (n b : Nat) (hn : 16 ≤ n) (hb : b ≤ 2) (f : Fn) :
    ray (hi q n b) f + f (opp n (minus q b)) =
      linear f ((corner b).map (opp n)) + f (opp n (minus (!q) b)) := by
  have eq : ray (hi q n b) f = ray (lo q b) (f ∘ opp n) := by
    simp only [hi,ray,linear,List.map_map]
    congr 1
    apply List.map_congr_left
    intro e he
    simp only [Function.comp_apply,label]
    congr 1
    have h : b=0 ∨ b=1 ∨ b=2 := by omega
    unfold back opp
    rcases h with rfl|rfl|rfl <;> cases q <;> simp [lo] at he <;>
      rcases he with h|h|h|h|h|h <;> (try subst e) <;> simp <;> omega
  rw [eq,show linear f ((corner b).map (opp n)) = linear (f ∘ opp n) (corner b)
       by simp [linear]]
  exact rlo q b hb (f ∘ opp n)

def cells (q : Bool) (p a b : Nat) :=
  lo q a ++ mid q p a ++ hi q (N p a b) b

theorem boxComplete (q c : Bool) (p a b : Nat) (ha : a ≤ 2) (hb : b ≤ 2) (f : Fn) :
    box (cells q p a b) c f = linear f (List.range' 1 (N p a b)) := by
  let d := 2*len p-2
  have e : N p a b = a+5+d+(b+5) := by unfold N d len; omega
  have top : interval (1+(a+5+d)) (b+5) f =
      interval 1 (b+5) (f ∘ back (N p a b)) := by
    apply reverseS
    intro i j h
    simp only [Function.comp_apply]
    congr 1
    unfold back
    omega
  have line : linear f (List.range' 1 (N p a b)) =
      interval 1 (a+5) f + interval (a+6) d f + interval 1 (b+5) (f ∘ back (N p a b)) := by
    rw [seqSum]
    change interval 1 (N p a b) f = _
    conv => lhs; rw [e,joinI,joinI]
    rw [top,show 1+(a+5)=a+6 by omega]
  rw [line,cells,box_app,box_app,midBox,← ilo q c a ha,← highBox q c (N p a b) b hb]
  rw [show back (N p a b) (b+hole q c)=a+2*len p+9-hole q c by
    unfold back N len; have hv : hole q c ≤ 5 := by cases q <;> cases c <;> decide
    omega]
  unfold d
  omega

def Diag (xs : Cells) := xs.map label
def PermBoard (n : Nat) (xs : Cells) : Prop :=
  (xs.map Prod.fst).Perm (List.range' 1 n) ∧ (xs.map Prod.snd).Perm (List.range' 1 n)

theorem hitMap (xs : Cells) (g : Cell → Nat) (i : Nat) :
    linear (hit i ∘ g) xs = (xs.map g).count i := by
  rw [← testCount]; simp [linear]

theorem byBox (q : Bool) (p a b : Nat) (ha : a≤2) (hb : b≤2) :
    PermBoard (N p a b) (cells q p a b) := by
  have aux (c : Bool) : ((cells q p a b).map (proj c)).Perm (List.range' 1 (N p a b)) := by
    rw [List.perm_iff_count]
    intro i
    rw [← hitMap,← testCount]
    exact boxComplete q c p a b ha hb (hit i)
  exact ⟨aux false,aux true⟩

def offset (n a b : Nat) (q : Bool) (f : Fn) :=
   f (minus q a) + f (opp n (minus q b))

theorem byRay (q : Bool) (p a b : Nat) (ha : a≤2) (hb : b≤2) (f : Fn) :
    ray (cells q p a b) f + offset (N p a b) a b q f =
    linear f (labels (p+4) a b) + offset (N p a b) a b (!q) f := by
  rw [cells,ray_app,ray_app,midRay,signalEq,labels,lap,lap]
  have r := rlo q a ha f
  have s := highRay q (N p a b) b (by unfold N;omega) hb f
  unfold offset N at *
  omega

/-- The two outward transfers in P are reversed in Q. -/
def Four (n a b : Nat) (xs : List Nat) (P Q : Cells) : Prop :=
   4+a < 5+a ∧ 5+a < 2*n-(5+b) ∧ 2*n-(5+b) < 2*n-(4+b) ∧
   ∀ i, (Diag P).count i + offset n a b false (hit i) =
      xs.count i + offset n a b true (hit i) ∧
    (Diag Q).count i + offset n a b true (hit i) =
      xs.count i + offset n a b false (hit i)

theorem byFour (p a b : Nat) (ha : a≤2) (hb : b≤2) :
    Four (N p a b) a b (Primitive.sorted (p+4) a b)
      (cells false p a b) (cells true p a b) := by
  have perm : (Primitive.sorted (p+4) a b).Perm (labels (p+4) a b) := by
    unfold Primitive.sorted labels Primitive.high
    apply List.Perm.append_left
    exact List.perm_append_comm.trans ((List.reverse_perm _).append_right _)
  refine ⟨by omega,by unfold N; omega,by unfold N; omega,?_⟩
  intro i
  rw [perm.count_eq,← testCount (labels (p+4) a b) i]
  unfold Diag
  rw [← hitMap,← hitMap]
  exact ⟨byRay false p a b ha hb _,byRay true p a b ha hb _⟩

def Twin (n : Nat) (xs : List Nat) (P Q : Cells) : Prop :=
  PermBoard n P ∧ PermBoard n Q ∧
   ∀ l, (Diag P).count l + (Diag Q).count l = 2*xs.count l

theorem average (p a b : Nat) (ha : a≤2) (hb : b≤2) :
    Twin (N p a b) (Primitive.sorted (p+4) a b) (cells false p a b) (cells true p a b) := by
  refine ⟨byBox _ _ _ _ ha hb,byBox _ _ _ _ ha hb,?_⟩
  intro l
  obtain ⟨u,v⟩ := (byFour p a b ha hb).2.2.2 l
  omega

/-- For X / d on the square, state row, column and antidiagonal sums after
    clearing the common denominator d. Rows outside the square give zero. -/
def Scaled (n d : Nat) (xs : List Nat) (X : Nat → Nat → Nat) : Prop :=
  let vs := List.range' 1 n
  (∀ i, matSum vs X (hit i ∘ Prod.fst) = d * vs.count i) ∧
  (∀ j, matSum vs X (hit j ∘ Prod.snd) = d * vs.count j) ∧
  (∀ l, matSum vs X (hit l ∘ label) = d * xs.count l)

theorem grid (n : Nat) (P : Cells) (hP : PermBoard n P) :
    ∀ e ∈ P, e.1 ∈ List.range' 1 n ∧ e.2 ∈ List.range' 1 n := by
  intro e he
  exact ⟨hP.1.mem_iff.mp (List.mem_map.mpr ⟨e,he,rfl⟩),
         hP.2.mem_iff.mp (List.mem_map.mpr ⟨e,he,rfl⟩)⟩

theorem halves {n : Nat} {xs : List Nat} {P Q : Cells} (t : Twin n xs P Q) :
    Scaled n 2 xs (entry (P++Q)) := by
  have hs : ∀ e ∈ P++Q, e.1 ∈ List.range' 1 n ∧ e.2 ∈ List.range' 1 n := by
    intro e he
    rcases List.mem_append.mp he with h|h
    · exact grid n P t.1 e h
    · exact grid n Q t.2.1 e h
  have val (g : Cell → Nat) (i : Nat) :
      matSum (List.range' 1 n) (entry (P++Q)) (hit i ∘ g) =
      (P.map g).count i+(Q.map g).count i := by
    rw [matrixExpansion _ _ _ (List.nodup_range' 1) hs,lap,hitMap,hitMap]
  unfold Scaled
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i; rw [val,t.1.1.count_eq,t.2.1.1.count_eq,Nat.two_mul]
  · intro i; rw [val,t.1.2.count_eq,t.2.1.2.count_eq,Nat.two_mul]
  · intro i; rw [val]; exact t.2.2 i

def unfoldGrid (vs : List Nat) (X : Nat → Nat → Nat) : Cells :=
  vs.flatMap (fun i => vs.flatMap (fun j => List.replicate (X i j) (i,j)))
theorem linFlat {α β : Type} (vs : List α) (h : α → List β) (g : β → Nat) :
    linear g (vs.flatMap h) = linear (fun i => linear g (h i)) vs := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    rw [List.flatMap_cons,lap,ih]; rfl
theorem integral {n : Nat} {xs : List Nat} {X : Nat → Nat → Nat}
    (h : Scaled n 1 xs X) : Realizable n xs := by
  let vs := List.range' 1 n
  have eval (g : Cell → Nat) (i : Nat) :
      ((unfoldGrid vs X).map g).count i = matSum vs X (hit i ∘ g) := by
    rw [← hitMap,unfoldGrid,linFlat]
    simp only [linFlat,copies,matSum]
  obtain ⟨hr,hc,hl⟩ := h
  refine ⟨unfoldGrid vs X, List.perm_iff_count.mpr ?_,
          List.perm_iff_count.mpr ?_,List.perm_iff_count.mpr ?_⟩
  · intro i; rw [eval,hr,Nat.one_mul]
  · intro i; rw [eval,hc,Nat.one_mul]
  · intro i; rw [eval,hl,Nat.one_mul]

def LeastTwo (n : Nat) (xs : List Nat) : Prop :=
  (∃ X, Scaled n 2 xs X) ∧ ∀ d, 0 < d → (∃ X, Scaled n d xs X) → 2 ≤ d

def Result (n k a b : Nat) (xs : List Nat) : Prop :=
   Witness n k xs ∧ LeastTwo n xs ∧
   ∃ P Q, Twin n xs P Q ∧ Four n a b xs P Q

theorem family (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    Result (4*m+a+b) (kCorner a+kCorner b) a b (Primitive.sorted m a b) := by
  have w := Primitive.full m a b hm ha hb
  have t := average (m-4) a b ha hb
  have z := byFour (m-4) a b ha hb
  unfold N at t z
  rw [show m-4+4=m by omega] at t z
  refine ⟨w,⟨⟨_,halves t⟩,?_⟩,⟨_,_,t,z⟩⟩
  rintro d hd ⟨X,hX⟩
  by_cases h : d=1
  · subst d; exact False.elim (w.2.2.2.2.2 (integral hX))
  · omega

theorem allOrders (n : Nat) (hn : 16 ≤ n) :
    ∃ a b xs, a ≤ 2 ∧ b ≤ 2 ∧ Result n (if n%4=3 then 3 else 2) a b xs := by
  have hm : 4 ≤ n/4 := by omega
  have r : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases r with h|h|h|h
  · have t := family (n/4) 0 0 hm (by decide) (by decide)
    rw [show 4*(n/4)+0+0=n by omega] at t
    rw [if_neg (by omega)]
    exact ⟨0,0,_,by decide,by decide,t⟩
  · have t := family (n/4) 0 1 hm (by decide) (by decide)
    rw [show 4*(n/4)+0+1=n by omega] at t
    rw [if_neg (by omega)]
    exact ⟨0,1,_,by decide,by decide,t⟩
  · have t := family (n/4) 1 1 hm (by decide) (by decide)
    rw [show 4*(n/4)+1+1=n by omega] at t
    rw [if_neg (by omega)]
    exact ⟨1,1,_,by decide,by decide,t⟩
  · have t := family (n/4) 1 2 hm (by decide) (by decide)
    rw [show 4*(n/4)+1+2=n by omega] at t
    rw [if_pos h]
    exact ⟨1,2,_,by decide,by decide,t⟩

#print axioms Midpoint.integral
#print axioms Midpoint.family
#print axioms Midpoint.allOrders
end Midpoint
