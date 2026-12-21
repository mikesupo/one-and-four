import Corners
/- S.A.I.L. | Michael S. Moniz | Return 09
   The explicit fractional half of the X-ray family.
   Each directed cell in the expanded list contributes one eighth.
   Std only. No special-purpose arithmetic axioms. -/
namespace Eighths
open Corners
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
abbrev Fn := Nat → Nat
def S : Nat → Fn → Nat
  | 0, _ => 0
  | p+1, f => f 0 + S p (fun j => f (j+1))

theorem extS {p : Nat} {f g : Fn} (h : ∀ j, j < p → f j = g j) :
    S p f = S p g := by
  induction p generalizing f g with
  | zero => rfl
  | succ p ih =>
    rw [S,S,h 0 (by omega)]
    exact congrArg (_ + ·) (ih (fun j hj => h (j+1) (by omega)))

theorem splitS (p q : Nat) (f : Fn) :
    S (p+q) f = S p f + S q (fun i => f (p+i)) := by
  induction p generalizing f with
  | zero => simp [S]
  | succ p ih =>
    rw [Nat.succ_add, S, S, ih, Nat.add_assoc]
    congr 1
    congr 1
    apply extS
    intro i hi
    congr 1
    omega

theorem snocS (p : Nat) (f : Fn) :
    S (p+1) f = S p f + f p := by
  rw [splitS]; simp [S]

theorem reverseS {p : Nat} {f g : Fn}
    (h : ∀ i j, i+j+1=p → f i = g j) : S p f = S p g := by
  induction p generalizing f g with
  | zero => rfl
  | succ p ih =>
    rw [S, snocS p g,h 0 p (by omega),Nat.add_comm]
    apply congrArg (· + _)
    exact ih (fun i j e => h (i+1) j (by omega))

theorem combineS {p : Nat} {f g h : Fn}
    (q : ∀ i j, i+j+1=p → f i + g j = h i) :
    S p f + S p g = S p h := by
  induction p generalizing f g h with
  | zero => rfl
  | succ p ih =>
    rw [S, snocS p g, S, ← q 0 p (by omega)]
    have hx := ih (f := fun i => f (i+1)) (g := g) (h := fun i => h (i+1))
      (fun i j e => q (i+1) j (by omega))
    omega

theorem scaleS (p c : Nat) (f : Fn) :
    S p (fun i => c * f i) = c * S p f := by
  induction p generalizing f with
  | zero => simp [S]
  | succ p ih => rw [S, S, Nat.mul_add, ← ih]

theorem blockS (p : Nat) (f : Fn) :
    S (4*p) f = S p (fun i => f (4*i)+f (4*i+1)+f (4*i+2)+f (4*i+3)) := by
  induction p with
  | zero => simp [S]
  | succ p ih =>
    rw [Nat.mul_succ, splitS, snocS p, ih]
    simp [S]
    omega

def linear {α : Type} (f : α → Nat) (l : List α) := (l.map f).sum
@[simp] theorem lap {α : Type} (f : α → Nat) (x y : List α) :
    linear f (x++y) = linear f x + linear f y := by
  induction x with
  | nil => simp [linear]
  | cons a x ih => simp [linear] at ih ⊢; rw [ih, Nat.add_assoc]
theorem seqSum (p a : Nat) (f : Fn) :
    linear f (List.range' a p) = S p (fun i => f (a+i)) := by
  induction p generalizing a with
  | zero => simp [linear,S]
  | succ p ih =>
    rw [List.range'_succ,S,show linear f (a :: List.range' (a+1) p) =
      f a + linear f (List.range' (a+1) p) by simp [linear],ih]
    apply congrArg (f a + ·)
    apply extS
    intro i hi
    congr 1
    omega

abbrev Edge := Nat × Nat × Nat
abbrev Edges := List Edge
def deg (xs : Edges) (f : Fn) :=
  linear (fun e : Edge => e.2.2 * (f e.1 + f e.2.1)) xs
def lab (xs : Edges) (f : Fn) :=
  linear (fun e : Edge => e.2.2 * f (e.1+e.2.1-1)) xs
@[simp] theorem degApp (x y : Edges) (f : Fn) :
    deg (x++y) f = deg x f + deg y f := lap _ x y
@[simp] theorem labApp (x y : Edges) (f : Fn) :
    lab (x++y) f = lab x f + lab y f := lap _ x y

def tpl (a : Nat) : Edges :=
  match a with
  | 0 => [(1,4,2),(2,3,2),(1,5,3),(2,4,6),(3,3,3)]
  | 1 => [(1,5,5),(2,4,2),(3,3,1),(1,6,3),(2,5,3),(3,4,6)]
  | _ => [(1,6,5),(2,5,5),(3,4,2),(4,4,3),(1,7,3),(3,5,3),(2,6,3)]
def base (a : Nat) : Edges :=
  [(a+1,a+10,3), (a+5,a+6,5), (a+9,a+6,3)]
def A (a i : Nat) := a+4*i+1
def B (a i : Nat) := a+4*i+2
def Q (a i : Nat) (f : Fn) := f (A a i) + f (B a i)
def L (a t : Nat) := 4*t+2+2*a
def run (a i : Nat) : Nat → Edges
  | 0 => [(A a i,B a i,5)]
  | p+1 => [(A a i,B a i,2),(A a i,B a (i+1),3),(A a (i+1),B a i,3)]
      ++ run a (i+1) p
def half (p a : Nat) := tpl a ++ base a ++ run a 2 p

theorem degRun (a i p : Nat) (f : Fn) :
    deg (run a i p) f = 5 * Q a i f + 8 * S p (fun j => Q a (i+1+j) f) := by
  induction p generalizing i with
  | zero => simp [run,Q,deg,linear,S]
  | succ p ih =>
    rw [run,degApp,ih,S]
    have e : (fun j => Q a (i+1+1+j) f) = (fun j => Q a (i+1+(j+1)) f) := by
      funext j; rw [show i+1+1+j=i+1+(j+1) by omega]
    rw [e]
    simp only [deg,Q,linear,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega

theorem degHalf (p a : Nat) (ha : a ≤ 2) (f : Fn) :
    deg (half p a) f = 8 * (S (a+6) (fun i => f (1+i)) +
      S (p+1) (fun j => Q a (2+j) f)) := by
  rw [half,degApp,degApp,degRun,S.eq_2 (p := p)]
  have eq : (fun j => Q a (2+1+j) f) = (fun j => Q a (2+(j+1)) f) := by
    funext j; rw [show 2+1+j=2+(j+1) by omega]
  rw [eq]
  have h : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases h with h|h|h <;> subst a <;>
    simp [deg,linear,tpl,base,Q,A,B,S] <;> omega

def band (a i : Nat) (f : Fn) := 2*f (L a (2*i)) + 6*f (L a (2*i+1))
theorem labRun (a i p : Nat) (f : Fn) :
    lab (run a i p) f = S p (fun j => band a (i+j) f) + 5*f (L a (2*(i+p))) := by
  induction p generalizing i with
  | zero =>
    simp [run,lab,linear,S]
    rw [show A a i + B a i - 1 = L a (2*i) by unfold A B L; omega]
  | succ p ih =>
    rw [run,labApp,ih,S]
    have e : (fun j => band a (i+1+j) f) = (fun j => band a (i+(j+1)) f) := by
      funext j; rw [show i+1+j=i+(j+1) by omega]
    rw [e,show i+1+p=i+(p+1) by omega]
    simp only [lab,linear,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [show A a i+B a i-1=L a (2*i) by unfold A B L; omega,
        show A a i+B a (i+1)-1=L a (2*i+1) by unfold A B L; omega,
        show A a (i+1)+B a i-1=L a (2*i+1) by unfold A B L; omega]
    unfold band
    omega

theorem labHalf (p a : Nat) (ha : a ≤ 2) (f : Fn) :
    lab (half p a) f = 4 * linear f (corner a) + 8*f (L a 2) + 3*f (L a 3)
      + S p (fun j => band a (2+j) f) + 5*f (L a (2*(2+p))) := by
  rw [half,labApp,labApp,labRun]
  have h : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases h with h|h|h <;> subst a <;>
    simp [lab,linear,tpl,base,corner,L] <;> omega

def N (p a b : Nat) := 4*(p+4)+a+b
def back (n i : Nat) := n+1-i

theorem bothDeg (p a b : Nat) (ha : a ≤ 2) (hb : b ≤ 2) (f : Fn) :
    deg (half p a) f + deg (half p b) (f ∘ back (N p a b)) =
      8 * linear f (List.range' 1 (N p a b)) := by
  let n := N p a b
  have mid : S (p+1) (fun j => Q a (2+j) f) +
      S (p+1) (fun j => Q b (2+j) (f ∘ back n)) =
      S (4*(p+1)) (fun j => f (1+(a+6+j))) := by
    rw [blockS]
    apply combineS
    intro i j e
    simp only [Q, Function.comp_apply]
    rw [show back n (A b (2+j)) = 1+(a+6+(4*i+1)) by unfold back A n N; omega,
        show back n (B b (2+j)) = 1+(a+6+4*i) by unfold back B n N; omega,
        show A a (2+i)=1+(a+6+(4*i+2)) by unfold A; omega,
        show B a (2+i)=1+(a+6+(4*i+3)) by unfold B; omega]
    omega
  have top : S (b+6) (fun i => (f ∘ back n) (1+i)) =
      S (b+6) (fun j => f (1+((a+6+4*(p+1))+j))) := by
    apply reverseS
    intro i j e
    simp only [Function.comp_apply]
    congr 1
    unfold back n N
    omega
  rw [degHalf p a ha,degHalf p b hb,seqSum]
  have line := splitS (a+6+4*(p+1)) (b+6) (fun j => f (1+j))
  rw [splitS (a+6) (4*(p+1)),show a+6+4*(p+1)+(b+6)=N p a b by unfold N; omega] at line
  rw [line,← top,← mid]
  dsimp only [n] at *
  omega

theorem centerSum (r t a : Nat) (f : Fn) :
    linear f ((List.range' t (2*r)).flatMap (fun u => [L a u,L a u])) =
    2 * S r (fun j => f (L a (t+2*j)) + f (L a (t+2*j+1))) := by
  induction r generalizing t with
  | zero => simp [linear,S]
  | succ r ih =>
    rw [Nat.mul_succ,List.range'_succ,List.range'_succ,List.flatMap_cons,List.flatMap_cons,
        lap,lap,ih,S]
    have eq : (fun j => f (L a (t+1+1+2*j)) + f (L a (t+1+1+2*j+1))) =
        (fun j => f (L a (t+2*(j+1))) + f (L a (t+2*(j+1)+1))) := by
      funext j
      rw [show t+1+1+2*j=t+2*(j+1) by omega]
    rw [eq]
    simp only [linear,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      Nat.mul_zero]
    omega

def pair (a i : Nat) (f : Fn) := f (L a (2*i)) + f (L a (2*i+1))

theorem centers (p a : Nat) (f : Fn) :
    linear f (center (p+4) a) =
    2*(f (L a 2)+f (L a 3) + S p (fun j => pair a (2+j) f) +
       (f (L a (2*(2+p))) + f (L a (2*(2+p)+1)))) := by
  unfold center
  rw [show 2*(p+4)-4=2*((p+1)+1) by omega]
  change linear f ((List.range' 2 (2*((p+1)+1))).flatMap (fun u => [L a u,L a u])) = _
  rw [centerSum, snocS (p+1), S]
  have eq : (fun j => f (L a (2+2*(j+1))) + f (L a (2+2*(j+1)+1))) =
      (fun j => pair a (2+j) f) := by
    funext j; unfold pair; rw [show 2+2*(j+1)=2*(2+j) by omega]
  rw [eq, show 2+2*(p+1)=2*(2+p) by omega]

def labels (m a b : Nat) :=
  corner a ++ ((corner b).map (opp (4*m+a+b)) ++ center m a)

theorem bothLab (p a b : Nat) (ha : a ≤ 2) (hb : b ≤ 2) (f : Fn) :
    lab (half p a) f + lab (half p b) (f ∘ opp (N p a b)) =
      4 * linear f (labels (p+4) a b) := by
  let n := N p a b
  have flip (t u : Nat) (e : t+u=2*p+7) : opp n (L b u) = L a t := by
    unfold n opp N L; omega
  have inner : S p (fun j => band a (2+j) f) +
      S p (fun j => band b (2+j) (f ∘ opp n)) =
      8 * S p (fun j => pair a (2+j) f) := by
    rw [← scaleS]
    apply combineS
    intro i j e
    simp only [band,pair,Function.comp_apply]
    rw [flip (2*(2+i)+1) (2*(2+j)) (by omega),flip (2*(2+i)) (2*(2+j)+1) (by omega)]
    omega
  have hi : linear f ((corner b).map (opp (4*(p+4)+a+b))) =
      linear (f ∘ opp n) (corner b) := by
    simp only [linear,List.map_map]; rfl
  rw [labHalf p a ha,labHalf p b hb,labels,lap,lap,hi,centers]
  simp only [Function.comp_apply]
  rw [flip (2*(2+p)+1) 2 (by omega),flip (2*(2+p)) 3 (by omega),
      flip 3 (2*(2+p)) (by omega)]
  dsimp only [n] at *
  omega

def Within (n : Nat) (xs : Edges) :=
  ∀ e ∈ xs, (1 ≤ e.1 ∧ e.1 ≤ n) ∧ (1 ≤ e.2.1 ∧ e.2.1 ≤ n)
theorem inside (p b n : Nat) (hb : b ≤ 2) (hn : 4*(p+4)+b ≤ n) :
    Within n (half p b) := by
  have core (i q : Nat) (hi : i+q = p+2) : Within n (run b i q) := by
    induction q generalizing i with
    | zero =>
      intro e h; simp [run] at h; subst e; simp [A,B]; omega
    | succ q ih =>
      intro e h
      rw [run,List.mem_append] at h
      rcases h with h|h
      · simp at h
        rcases h with h|h|h <;> subst e <;> simp [A,B] <;> omega
      · exact ih (i+1) (by omega) e h
  intro e h
  rw [half,List.mem_append,List.mem_append] at h
  rcases h with (h|h)|h
  · have hb' : b=0 ∨ b=1 ∨ b=2 := by omega
    rcases hb' with hb'|hb'|hb' <;> subst b <;> simp [tpl] at h
    · rcases h with h|h|h|h|h <;> subst e <;> simp <;> omega
    · rcases h with h|h|h|h|h|h <;> subst e <;> simp <;> omega
    · rcases h with h|h|h|h|h|h|h <;> subst e <;> simp <;> omega
  · simp [base] at h
    rcases h with h|h|h <;> subst e <;> simp <;> omega
  · exact core 2 p (by omega) e h

def expand (r : Fn) (es : Edges) : List Cell :=
  es.flatMap (fun e =>
    List.replicate e.2.2 (r e.1,r e.2.1) ++
    List.replicate e.2.2 (r e.2.1,r e.1))
theorem copies {α : Type} (g : α → Nat) (w : Nat) (x : α) :
    linear g (List.replicate w x) = w * g x := by
  induction w with
  | zero => simp [linear]
  | succ w ih =>
    simp only [linear,List.replicate_succ,List.map_cons,List.sum_cons,Nat.succ_mul] at *
    omega

theorem expandSum (g : Cell → Nat) (r : Fn) (es : Edges) :
    linear g (expand r es) =
      linear (fun e : Edge => e.2.2 * (g (r e.1,r e.2.1) + g (r e.2.1,r e.1))) es := by
  induction es with
  | nil => simp [linear,expand]
  | cons e es ih =>
    unfold expand at *
    rw [List.flatMap_cons,lap,ih,lap,copies,copies]
    simp [linear,Nat.mul_add]

theorem rowExp (r : Fn) (es : Edges) (f : Fn) :
    linear (f ∘ Prod.fst) (expand r es) = deg es (f ∘ r) := by
  rw [expandSum]; rfl
theorem colExp (r : Fn) (es : Edges) (f : Fn) :
    linear (f ∘ Prod.snd) (expand r es) = deg es (f ∘ r) := by
  rw [expandSum]
  simp only [linear,deg,Function.comp_apply]
  congr 1
  apply List.map_congr_left
  intro e _
  rw [Nat.add_comm]

theorem diagExp (r d : Fn) (es : Edges) (f : Fn)
    (hr : ∀ e ∈ es, r e.1 + r e.2.1 - 1 = d (e.1+e.2.1-1)) :
    linear (f ∘ label) (expand r es) = 2 * lab es (f ∘ d) := by
  induction es with
  | nil => simp [linear,lab,expand]
  | cons e es ih =>
    have hr' := hr e (by simp)
    have rest := ih (fun z h => hr z (by simp [h]))
    unfold expand at *
    rw [List.flatMap_cons,lap,rest,lap,copies,copies]
    simp only [lab,linear,List.map_cons,List.sum_cons,Function.comp_apply,label]
    rw [Nat.add_comm (r e.2.1) (r e.1),hr']
    omega

def board (p a b : Nat) :=
  expand id (half p a) ++ expand (back (N p a b)) (half p b)
theorem marginals (p a b : Nat) (ha : a ≤ 2) (hb : b ≤ 2) (f : Fn) :
    linear (f ∘ Prod.fst) (board p a b) = 8 * linear f (List.range' 1 (N p a b)) ∧
    linear (f ∘ Prod.snd) (board p a b) = 8 * linear f (List.range' 1 (N p a b)) ∧
    linear (f ∘ label) (board p a b) = 8 * linear f (labels (p+4) a b) := by
  have r : ∀ e ∈ half p b, back (N p a b) e.1 + back (N p a b) e.2.1 - 1 =
      opp (N p a b) (e.1+e.2.1-1) := by
    intro e h
    have hv := inside p b (N p a b) hb (by unfold N; omega) e h
    unfold back opp
    omega
  constructor
  · rw [board,lap,rowExp,rowExp]; exact bothDeg p a b ha hb f
  constructor
  · rw [board,lap,colExp,colExp]; exact bothDeg p a b ha hb f
  · rw [board,lap,diagExp id id _ _ (by intros; rfl),diagExp _ _ _ _ r]
    change 2 * lab (half p a) f + _ = _
    have h := bothLab p a b ha hb f
    omega

/- Passage from repeated cells to an explicit matrix of integer numerators. -/
def hit (i j : Nat) : Nat := if j=i then 1 else 0
theorem testCount (xs : List Nat) (v : Nat) :
    linear (hit v) xs = xs.count v := by
  induction xs with
  | nil => simp [linear]
  | cons x xs ih =>
    by_cases h : x=v <;> simp [linear,hit,h,List.count_cons,Nat.add_comm] at ih ⊢ <;> exact ih

theorem single (xs : List Nat) (v : Nat) (f : Fn) (nd : xs.Nodup) (hv : v ∈ xs) :
    linear (fun i => hit v i * f i) xs = f v := by
  induction xs with
  | nil => simp at hv
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    rcases List.mem_cons.mp hv with h|h
    · subst x
      have allzero : linear (fun i => hit v i * f i) xs = 0 := by
        have h1 : xs.map (fun i => hit v i * f i) = xs.map (fun _ => 0) := by
          apply List.map_congr_left
          intro i hi
          have hne : i ≠ v := by intro e; subst i; exact nd.1 hi
          simp [hit,hne]
        unfold linear
        rw [h1]
        clear ih nd h1
        induction xs with
        | nil => rfl
        | cons a xs ih => simp [ih]
      simp [linear,hit] at allzero ⊢
      exact allzero
    · have hne : x ≠ v := by intro e; subst x; exact nd.1 h
      have ht := ih nd.2 h
      simp [linear,hit,hne] at ht ⊢
      exact ht

theorem one (xs : List Nat) (v : Nat) (nd : xs.Nodup) (hv : v ∈ xs) :
    linear (hit v) xs = 1 := by
  simpa using single xs v (fun _ => 1) nd hv

theorem support {α : Type} (g : α → Nat) (xs : List α) {x : α}
    (hx : x ∈ xs) : 0 < linear (hit (g x) ∘ g) xs := by
  induction xs with
  | nil => simp at hx
  | cons z xs ih =>
    rcases List.mem_cons.mp hx with h|h
    · subst z; simp [linear,hit]; omega
    · have t := ih h
      simp only [linear,List.map_cons,List.sum_cons] at *
      omega

theorem cover {g : Cell → Nat} {xs : List Cell} {vs : List Nat}
    (h : ∀ f : Fn, linear (f ∘ g) xs = 8 * linear f vs) {x : Cell} (hx : x ∈ xs) :
    g x ∈ vs := by
  have t := support g _ hx
  rw [h,testCount] at t
  apply List.count_pos_iff.mp
  omega

def entry (xs : List Cell) (i j : Nat) :=
  linear (fun e : Cell => hit e.1 i * hit e.2 j) xs
def matSum (vs : List Nat) (X : Nat → Nat → Nat) (g : Cell → Nat) :=
  linear (fun i => linear (fun j => X i j * g (i,j)) vs) vs

theorem addL {α : Type} (f g : α → Nat) (vs : List α) :
    linear (fun x => f x + g x) vs = linear f vs + linear g vs := by
  induction vs with
  | nil => simp [linear]
  | cons a l ih =>
    simp only [linear,List.map_cons,List.sum_cons] at *
    omega

theorem zeroL {α : Type} (vs : List α) :
    linear (fun _ => 0) vs = 0 := by
  induction vs with
  | nil => rfl
  | cons a vs ih => simp [linear] at ih ⊢; exact ih

theorem matrixExpansion (vs : List Nat) (xs : List Cell) (g : Cell → Nat)
    (nd : vs.Nodup) (hs : ∀ e ∈ xs, e.1 ∈ vs ∧ e.2 ∈ vs) :
    matSum vs (entry xs) g = linear g xs := by
  induction xs with
  | nil =>
    have hz := zeroL vs
    unfold linear at hz
    simp [matSum,entry,linear,hz]
  | cons x xs ih =>
    have hx := hs x (by simp)
    have ht := ih (fun e he => hs e (by simp [he]))
    have hr (i : Nat) :
        linear (fun j => entry (x::xs) i j * g (i,j)) vs =
        hit x.1 i * g (i,x.2) + linear (fun j => entry xs i j * g (i,j)) vs := by
      have e (j : Nat) : entry (x::xs) i j * g (i,j) =
          hit x.2 j * (hit x.1 i * g (i,j)) + entry xs i j * g (i,j) := by
        simp only [entry,linear,List.map_cons,List.sum_cons,Nat.add_mul,Nat.mul_assoc]
        rw [Nat.mul_left_comm]
      simp only [e]
      rw [addL,single vs x.2 (fun j => hit x.1 i * g (i,j)) nd hx.2]
    unfold matSum at ht ⊢
    simp only [hr]
    rw [addL,single vs x.1 (fun i => g (i,x.2)) nd hx.1,ht]
    rfl

/-- X i j / 8 is the matrix on [1,n] x [1,n]. Each matSum is over the
    entire square with a row, column or antidiagonal indicator. -/
def Matrix8 (n : Nat) (ls : List Nat) (X : Nat → Nat → Nat) : Prop :=
  (∀ i, 1 ≤ i → i ≤ n →
    matSum (List.range' 1 n) X (hit i ∘ Prod.fst) = 8) ∧
  (∀ j, 1 ≤ j → j ≤ n →
    matSum (List.range' 1 n) X (hit j ∘ Prod.snd) = 8) ∧
  (∀ l, matSum (List.range' 1 n) X (hit l ∘ label) = 8 * ls.count l)

theorem fractional (p a b : Nat) (ha : a ≤ 2) (hb : b ≤ 2) :
    Matrix8 (N p a b) (labels (p+4) a b) (entry (board p a b)) := by
  let vs := List.range' 1 (N p a b)
  have nd : vs.Nodup := List.nodup_range' 1
  have hs : ∀ e ∈ board p a b, e.1 ∈ vs ∧ e.2 ∈ vs := by
    intro e he
    exact ⟨cover (g := Prod.fst) (fun f => (marginals p a b ha hb f).1) he,
           cover (g := Prod.snd) (fun f => (marginals p a b ha hb f).2.1) he⟩
  have eq (g) := matrixExpansion vs _ g nd hs
  have mem (i : Nat) (h : 1 ≤ i) (h' : i ≤ N p a b) : i ∈ vs :=
    List.mem_range'.mpr ⟨i-1,by omega,by omega⟩
  unfold Matrix8
  constructor
  · intro i hi h'
    rw [eq,(marginals p a b ha hb _).1,one vs _ nd (mem i hi h')]
  constructor
  · intro j hj h'
    rw [eq,(marginals p a b ha hb _).2.1,one vs _ nd (mem j hj h')]
  · intro l
    rw [eq,(marginals p a b ha hb _).2.2,testCount]

theorem gap (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    (∃ X, Matrix8 (4*m+a+b) (labels m a b) X) ∧
      ¬ Realizable (4*m+a+b) (labels m a b) := by
  refine ⟨⟨entry (board (m-4) a b),?_⟩, Corners.family m a b hm ha hb⟩
  have h := fractional (m-4) a b ha hb
  unfold N at h
  rw [show m-4+4=m by omega] at h
  exact h
#print axioms Eighths.fractional
#print axioms Eighths.gap
end Eighths
