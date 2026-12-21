import Tight
/- One and four | Supplement 05 | Michael S. Moniz, S.A.I.L.
   Astra. A duplicate-free enumeration of all directed cells of H. -/
namespace HCount
open Corners LocalSupport
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

private theorem join {A : Type} {xs ys : List A} (hx : xs.Nodup) (hy : ys.Nodup)
    (sep : ∀ t ∈ xs, t ∉ ys) : (xs++ys).Nodup := by
  apply List.pairwise_append.mpr
  exact ⟨hx,hy,fun t ht u hu he => sep t ht (he.symm ▸ hu)⟩

private theorem inject {A B : Type} {xs : List A} (f : A → B) (h : xs.Nodup)
    (inj : ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i=j) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (fun hi hj ne eq => ne (inj _ hi _ hj eq)) h

def pairs (xs ys : List Nat) : List Cell :=
  xs.flatMap fun i => ys.map fun j => (i,j)

private theorem pairMem (xs ys : List Nat) (e : Cell) :
    e ∈ pairs xs ys ↔ e.1 ∈ xs ∧ e.2 ∈ ys := by
  rcases e with ⟨x,y⟩
  simp [pairs]

private theorem pairsSize (xs ys : List Nat) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons i xs ih =>
    simp only [pairs,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul] at *
    omega

private theorem pairsUnique {xs ys : List Nat} (hx : xs.Nodup) (hy : ys.Nodup) :
    (pairs xs ys).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons i xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hx
    apply join (inject (fun j => (i,j)) hy (fun _ _ _ _ eq => congrArg Prod.snd eq)) (ih ht)
    intro e he hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    exact hn ((pairMem _ _ _).mp hi).1

def flag (a : Nat) := if 0 < a then 1 else 0

def endP (s : Nat) (e : Cell) :=
  let x := (e.1 : Int)-s
  let y := (e.2 : Int)-s
  label e ∈ corner s ∨ extreme s x y ∨ extreme s y x

instance (s : Nat) (e : Cell) : Decidable (endP s e) := by
  unfold endP extreme
  dsimp
  infer_instance

def cap (s : Nat) : List Cell :=
  let l := List.range' 1 13
  (pairs l l).filter fun e => decide (endP s e)

theorem capCount {s : Nat} (hs : s ≤ 2) :
    (cap s).Nodup ∧ (cap s).length = 15+2*s+2*flag s := by
  have cases3 : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases cases3 with rfl|rfl|rfl <;> decide +kernel

private theorem cornerLabel {s l : Nat} (hs : s ≤ 2) (hl : l ∈ corner s) :
    l=4+s ∨ l=5+s := by
  have cases3 : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases cases3 with rfl|rfl|rfl <;> simp [corner] at hl <;> omega

private theorem capBounds {s : Nat} {e : Cell} (hs : s ≤ 2) (hx : 1 ≤ e.1)
    (hy : 1 ≤ e.2) (hp : endP s e) :
    e.1 ≤ 13 ∧ e.2 ≤ 13 ∧ e.1+e.2 ≤ 11+2*s := by
  rcases hp with h|h|h
  · have k := cornerLabel hs h
    unfold label at k
    omega
  · unfold extreme at h; omega
  · unfold extreme at h; omega

theorem capMem {s : Nat} (hs : s ≤ 2) (e : Cell) :
    e ∈ cap s ↔ 1 ≤ e.1 ∧ 1 ≤ e.2 ∧ endP s e := by
  simp only [cap,List.mem_filter,pairMem,List.mem_range'_1,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hx,_⟩,⟨hy,_⟩⟩,he⟩
    exact ⟨hx,hy,he⟩
  · rintro ⟨hx,hy,he⟩
    obtain ⟨u,v,_⟩ := capBounds hs hx hy he
    exact ⟨⟨⟨hx,by omega⟩,⟨hy,by omega⟩⟩,he⟩

def embed (s : Nat) (t : Cell) := (4*t.1+1+s,4*t.2+2+s)
def rect (m s : Nat) :=
  (pairs (List.range' 2 (m-3)) (List.range' 1 (m-2))).map (embed s)
def central (m s : Nat) (e : Cell) :=
  ab m ((e.1:Int)-s) ((e.2:Int)-s)

theorem rectCount (m s : Nat) :
    (rect m s).Nodup ∧ (rect m s).length = (m-3)*(m-2) := by
  constructor
  · apply inject _ (pairsUnique (List.nodup_range' 1) (List.nodup_range' 1))
    rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ eq
    simp only [embed,Prod.mk.injEq] at *
    omega
  · simp [rect,pairsSize]

theorem rectMem {m : Nat} (hm : 4 ≤ m) (s : Nat) (e : Cell) :
    e ∈ rect m s ↔ central m s e := by
  simp only [rect,List.mem_map,pairMem,List.mem_range'_1]
  constructor
  · rintro ⟨⟨i,j⟩,⟨⟨hi,hi'⟩,⟨hj,hj'⟩⟩,rfl⟩
    refine ⟨i,j,?_⟩
    dsimp [embed] at *
    omega
  · rintro ⟨i,j,hi,hj,hx,hy⟩
    refine ⟨(i.toNat,j.toNat),?_⟩
    simp only [embed]
    exact ⟨by omega,Prod.ext (by simp only; omega) (by simp only; omega)⟩

def part (m s : Nat) := cap s ++ (rect m s ++ (rect m s).map Prod.swap)

theorem partMem {m s : Nat} (hm : 4 ≤ m) (hs : s ≤ 2) (e : Cell) :
    e ∈ part m s ↔ (1 ≤ e.1 ∧ 1 ≤ e.2 ∧ endP s e) ∨ central m s e ∨ central m s e.swap := by
  simp only [part,List.mem_append,capMem hs,rectMem hm,List.mem_map]
  have t : (∃ q, central m s q ∧ q.swap=e) ↔ central m s e.swap := by
    constructor
    · rintro ⟨q,h,rfl⟩; exact h
    · intro h; exact ⟨e.swap,h,rfl⟩
  rw [t]

private theorem centralBounds {m s : Nat} {e : Cell} (he : central m s e ∨ central m s e.swap) :
    6+s ≤ e.1 ∧ e.1 ≤ 4*m+s-5 ∧ 6+s ≤ e.2 ∧ e.2 ≤ 4*m+s-5 ∧ 15+2*s ≤ e.1+e.2 := by
  rcases he with ⟨i,j,hi,hj,hx,hy⟩|⟨i,j,hi,hj,hx,hy⟩
  · omega
  · simp only [Prod.fst_swap,Prod.snd_swap] at *; omega

theorem partCount {m s : Nat} (hm : 4 ≤ m) (hs : s ≤ 2) :
    (part m s).Nodup ∧ (part m s).length = 15+2*s+2*flag s+2*((m-3)*(m-2)) := by
  obtain ⟨cr,lr⟩ := rectCount m s
  obtain ⟨cc,lc⟩ := capCount hs
  have cs := inject Prod.swap cr (fun _ _ _ _ eq => congrArg Prod.swap eq)
  constructor
  · apply join cc
    · apply join cr cs
      intro e h1 h2
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h2
      obtain ⟨i,j,_,_,hx,hy⟩ := (rectMem hm _ _).mp h1
      obtain ⟨i',j',_,_,hx',hy'⟩ := (rectMem hm _ _).mp hq
      simp only [Prod.fst_swap,Prod.snd_swap] at *
      omega
    · intro e he ht
      obtain ⟨hx,hy,hp⟩ := (capMem hs _).mp he
      have h := capBounds hs hx hy hp
      have hc : central m s e ∨ central m s e.swap := by
        rcases List.mem_append.mp ht with t|t
        · exact Or.inl ((rectMem hm _ _).mp t)
        · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp t
          exact Or.inr ((rectMem hm _ _).mp hq)
      have := centralBounds hc
      omega
  · simp only [part,List.length_append,List.length_map,lc,lr]
    omega

def box (n : Nat) (e : Cell) := 1 ≤ e.1 ∧ e.1 ≤ n ∧ 1 ≤ e.2 ∧ e.2 ≤ n
def rev (n : Nat) (e : Cell) : Cell := (n+1-e.1,n+1-e.2)
def directed (m a b : Nat) := part m a ++ (part m b).map (rev (4*m+a+b))

private theorem bounds {m s n : Nat} {e : Cell}
    (hm : 4 ≤ m) (hs : s ≤ 2) (hn : 4*m+s ≤ n) (he : e ∈ part m s) :
    box n e ∧ e.1+e.2+13 ≤ 8*m+2*s := by
  unfold box
  rcases (partMem hm hs e).mp he with ⟨h1,h2,h3⟩|h
  · have := capBounds hs h1 h2 h3
    omega
  · have hb := centralBounds h
    rcases h with ⟨i,j,hi,hj,hx,hy⟩|⟨i,j,hi,hj,hx,hy⟩
    · omega
    · simp only [Prod.fst_swap,Prod.snd_swap] at *; omega

private theorem revBox {n : Nat} {e : Cell} (h : box n e) : box n (rev n e) := by
  simp only [box,rev] at *
  omega

private theorem twice {n : Nat} {e : Cell} (h : box n e) : rev n (rev n e) = e := by
  unfold box at h
  apply Prod.ext <;> simp only [rev] <;> omega

private theorem revMem {m a b : Nat} (hm : 4 ≤ m) (hb : b ≤ 2) (e : Cell) :
    e ∈ (part m b).map (rev (4*m+a+b)) ↔ box (4*m+a+b) e ∧ rev (4*m+a+b) e ∈ part m b := by
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    have g := (bounds hm hb (n:=4*m+a+b) (by omega) hq).1
    exact ⟨revBox g, by rw [twice g]; exact hq⟩
  · rintro ⟨h,he⟩
    exact List.mem_map.mpr ⟨_,he,twice h⟩

private theorem highMem {n b : Nat} (hn : 16 ≤ n) (hb : b ≤ 2) {e : Cell} (hg : box n e) :
    label (rev n e) ∈ corner b ↔ label e ∈ Primitive.high n b := by
  simp only [Primitive.high,List.mem_reverse,List.mem_map]
  unfold box at hg
  constructor
  · intro h
    refine ⟨_,h,?_⟩
    simp only [opp,label,rev]
    omega
  · rintro ⟨k,hk,eq⟩
    have hk' := cornerLabel hb hk
    have p : label (rev n e) = k := by
      simp only [opp,label,rev] at *
      omega
    rw [p]
    exact hk

theorem directedMem {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (e : Cell) :
    e ∈ directed m a b ↔ box (4*m+a+b) e ∧ Tight.InH m a b e := by
  rw [directed,List.mem_append,revMem hm hb]
  by_cases g : box (4*m+a+b) e
  · have g' := revBox g
    have hi := highMem (n:=4*m+a+b) (by omega) hb g
    have xx : ((rev (4*m+a+b) e).1 : Int)-b = ref m ((e.1:Int)-a) := by
      simp only [rev,ref,box] at *; omega
    have yy : ((rev (4*m+a+b) e).2 : Int)-b = ref m ((e.2:Int)-a) := by
      simp only [rev,ref,box] at *; omega
    simp only [partMem hm ha,partMem hm hb,g,g.1,g.2.2.1,g'.1,g'.2.2.1,true_and,
      endP,central,Prod.fst_swap,Prod.snd_swap,hi,xx,yy,Tight.InH]
    simp only [or_assoc,or_left_comm,or_comm]
  · have ne : e ∉ part m a := fun h => g (bounds hm ha (by omega) h).1
    simp [g,ne]

private theorem separate {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (e : Cell) (he : e ∈ part m a) : e ∉ (part m b).map (rev (4*m+a+b)) := by
  intro ht
  obtain ⟨g,hq⟩ := (revMem hm hb _).mp ht
  have l := (bounds hm ha (n:=4*m+a+b) (by omega) he).2
  have r := (bounds hm hb (n:=4*m+a+b) (by omega) hq).2
  unfold box at g
  rcases (partMem hm ha _).mp he with ⟨h1,h2,h3⟩|c
  · have := capBounds ha h1 h2 h3
    simp only [rev] at r
    omega
  rcases (partMem hm hb _).mp hq with ⟨h1,h2,h3⟩|c'
  · have t := capBounds hb h1 h2 h3
    simp only [rev] at t
    omega
  rcases c with ⟨i,j,_,_,hx,hy⟩|⟨i,j,_,_,hx,hy⟩ <;>
    rcases c' with ⟨u,v,_,_,hp,hr⟩|⟨u,v,_,_,hp,hr⟩ <;>
    simp only [rev,Prod.fst_swap,Prod.snd_swap] at * <;> omega

theorem directedUnique {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    (directed m a b).Nodup := by
  refine join (partCount hm ha).1 (inject _ (partCount hm hb).1 ?_) (separate hm ha hb)
  intro i hi j hj eq
  have gi := (bounds hm hb (n:=4*m+a+b) (by omega) hi).1
  have gj := (bounds hm hb (n:=4*m+a+b) (by omega) hj).1
  exact (twice gi).symm.trans ((congrArg (rev _) eq).trans (twice gj))

def countD (m a b : Nat) :=
  30 + 2*(a+b) + 2*(flag a+flag b) + 4*((m-3)*(m-2))

theorem directedCount {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    (directed m a b).length = countD m a b := by
  rw [directed,List.length_append,List.length_map,(partCount hm ha).2,(partCount hm hb).2]
  unfold countD
  omega

theorem order19 : (directed 4 1 2).length = 48 :=
  directedCount (by decide) (by decide) (by decide)

#print axioms HCount.capCount
#print axioms HCount.rectCount
#print axioms HCount.partCount
#print axioms HCount.directedMem
#print axioms HCount.directedUnique
#print axioms HCount.directedCount
#print axioms HCount.order19
end HCount
