import Weights
import LocalSupport
/- S.A.I.L. | Michael S. Moniz | One and four, Supplement 02.
   Section 5.1, necessary support for finite mixtures. The prices and
   potentials here have the opposite sign to the manuscript, so their
   magnitudes, totals, and the resulting cell slacks are natural numbers. -/
namespace Tight
open Corners Primitive Midpoint Nearest Weighted
set_option maxHeartbeats 1200000

def tally {α : Type} (f : α → Nat) (xs : List α) := (xs.map f).sum

theorem plus {α : Type} (f : α → Nat) (xs ys : List α) :
    tally f (xs++ys) = tally f xs + tally f ys := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    simp only [tally,List.cons_append,List.map_cons,List.sum_cons] at *
    omega

theorem constant {α : Type} (f : α → Nat) (xs : List α) (k : Nat)
    (e : ∀ x ∈ xs, f x = k) : tally f xs = k*xs.length := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    have q := ih (fun y hy => e y (List.mem_cons_of_mem _ hy))
    simp only [tally,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at *
    rw [e x List.mem_cons_self,q,Nat.add_comm]

def fee (m a i : Nat) := (-LocalSupport.u m ((i : Int) - a)).toNat
def fees (m a : Nat) (e : Cell) := fee m a e.1 + fee m a e.2

private theorem outside (m a i : Nat) (h : i < a+6 ∨ 4*m+a-5 < i) : fee m a i = 0 := by
  have q : ¬LocalSupport.mid m ((i : Int) - a) := by unfold LocalSupport.mid; omega
  simp [fee,LocalSupport.u,q]

private theorem inside (m a i : Nat) (h : a+6 ≤ i) (h' : i ≤ 4*m+a-5) :
    fee m a i = if LocalSupport.sideA ((i : Int)-a) then 1 else 2 := by
  have q : LocalSupport.mid m ((i : Int) - a) := by unfold LocalSupport.mid; omega
  simp only [fee,LocalSupport.u,if_pos q]
  split <;> rfl

private theorem block (m a p : Nat) (ha : a+6 ≤ p) (hb : p+3 ≤ 4*m+a-5)
    (hd : ((p : Int)-a)%4 = 2) :
    tally (fee m a) (List.range' p 4) = 6 := by
  have h : ∀ i, p ≤ i → i ≤ p+3 →
      fee m a i = if LocalSupport.sideA ((i : Int)-a) then 1 else 2 :=
    fun i h1 h2 => inside m a i (by omega) (by omega)
  have h0 : fee m a p = 2 := by
    rw [h p (by omega) (by omega),if_neg (by unfold LocalSupport.sideA; omega)]
  have h1 : fee m a (p+1) = 2 := by
    rw [h (p+1) (by omega) (by omega),if_neg (by unfold LocalSupport.sideA; omega)]
  have h2 : fee m a (p+2) = 1 := by
    rw [h (p+2) (by omega) (by omega),if_pos (by unfold LocalSupport.sideA; omega)]
  have h3 : fee m a (p+3) = 1 := by
    rw [h (p+3) (by omega) (by omega),if_pos (by unfold LocalSupport.sideA; omega)]
  change fee m a p + (fee m a (p+1) + (fee m a (p+2) + (fee m a (p+3) + 0))) = 6
  omega

private theorem blocks (m a k : Nat) (hk : k ≤ m-3) :
    tally (fee m a) (List.range' (a+6) (4*k)) = 6*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,←List.range'_append_1,plus,ih (by omega),
      block m a (a+6+4*k) (by omega) (by omega) (by omega)]
    omega

theorem marginal (m a b : Nat) (hm : 4 ≤ m) :
    tally (fee m a) (List.range' 1 (4*m+a+b)) = 6*m-14 := by
  let p := a+6+4*(m-3)
  have z : tally (fee m a) (List.range' 1 (a+5)) = 0 := by
    rw [constant _ _ 0]
    · exact Nat.zero_mul _
    intro i hi
    obtain ⟨j,hj,e⟩ := List.mem_range'.mp hi
    exact outside m a i (by omega)
  have t : tally (fee m a) (List.range' (p+2) (b+5)) = 0 := by
    rw [constant _ _ 0]
    · exact Nat.zero_mul _
    intro i hi
    obtain ⟨j,hj,e⟩ := List.mem_range'.mp hi
    exact outside m a i (by unfold p at e; omega)
  have p0 : fee m a p = 2 := by
    unfold p
    rw [inside _ _ _ (by omega) (by omega),if_neg (by unfold LocalSupport.sideA; omega)]
  have p1 : fee m a (p+1) = 2 := by
    unfold p
    rw [inside _ _ _ (by omega) (by omega),if_neg (by unfold LocalSupport.sideA; omega)]
  have e : tally (fee m a) (List.range' p 2) = 4 := by
    change fee m a p + (fee m a (p+1) + 0) = 4
    omega
  rw [show 4*m+a+b = (a+5)+(4*(m-3)+(2+(b+5))) by omega,←List.range'_append_1,
    plus,z,show 1+(a+5)=a+6 by omega,←List.range'_append_1,plus,blocks _ _ _ (by omega),
    ←List.range'_append_1,plus,e,t]
  omega

theorem boardCost {m a b : Nat} (hm : 4 ≤ m) {R : Cells} (pr : PermBoard (4*m+a+b) R) :
    tally (fees m a) R = 12*m-28 := by
  have q : ∀ rs : Cells, tally (fees m a) rs =
      tally (fee m a) (rs.map Prod.fst) + tally (fee m a) (rs.map Prod.snd) := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [fees,tally,List.map_cons,List.sum_cons] at *
      omega
  rw [q,show tally (fee m a) (R.map Prod.fst) = 6*m-14 from
    (sameSum (pr.1.map (fee m a))).trans (marginal m a b hm),
    show tally (fee m a) (R.map Prod.snd) = 6*m-14 from
    (sameSum (pr.2.map (fee m a))).trans (marginal m a b hm)]
  omega

def belt (m a l : Nat) := decide (10+2*a ≤ l ∧ l ≤ 8*m-10+2*a)
def inner (m a l : Nat) := decide (10+2*a < l ∧ l < 8*m-10+2*a)
def price (m a l : Nat) :=
  (if belt m a l then 2 else 0) + (if inner m a l then 1 else 0)

theorem targetPrice (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    tally (price m a) (sorted m a b) = 12*m-28 := by
  have left0 : tally (price m a) (corner a) = 0 := by
    rw [constant _ _ 0]
    · exact Nat.zero_mul _
    intro x hx
    have q := lowBounds ha hx
    simp only [price,belt,inner,decide_eq_true_eq]
    repeat' split
    all_goals omega
  have right0 : tally (price m a) (Primitive.high (4*m+a+b) b) = 0 := by
    rw [constant _ _ 0]
    · exact Nat.zero_mul _
    intro x hx
    have q := highBound hb hx
    simp only [price,belt,inner,decide_eq_true_eq]
    repeat' split
    all_goals omega
  have interior3 : tally (price m a) (pairs 3 (2*m-6) a) = 3*(2*(2*m-6)) := by
    rw [constant _ _ 3 _ ,pairLength]
    intro x hx
    obtain ⟨i,hi,e⟩ := List.mem_flatMap.mp hx
    obtain ⟨j,hj,f⟩ := List.mem_range'.mp hi
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self,Eighths.L] at e
    simp only [price,belt,inner,decide_eq_true_eq,if_pos (show 10+2*a ≤ x ∧ x ≤ 8*m-10+2*a by omega),
      if_pos (show 10+2*a < x ∧ x < 8*m-10+2*a by omega)]
  have first2 : price m a (4*2+2+2*a) = 2 := by
    simp only [price,belt,inner,decide_eq_true_eq]
    repeat' split
    all_goals omega
  have last2 : price m a (4*(3+(2*m-6))+2+2*a) = 2 := by
    simp only [price,belt,inner,decide_eq_true_eq]
    repeat' split
    all_goals omega
  have mid : tally (price m a) (center m a) = 12*m-28 := by
    unfold center
    rw [show 2*m-4 = ((2*m-6)+1)+1 by omega,List.range'_succ,List.range'_1_concat,
        List.flatMap_cons,List.flatMap_append,plus,plus]
    change (price m a (4*2+2+2*a) + (price m a (4*2+2+2*a)+0)) +
      (tally (price m a) (pairs 3 (2*m-6) a) + (price m a (4*(3+(2*m-6))+2+2*a) +
        (price m a (4*(3+(2*m-6))+2+2*a)+0))) = 12*m-28
    omega
  rw [sorted,plus,plus,left0,right0,mid]
  omega

theorem splitPrice (m a : Nat) (xs : List Nat) :
    tally (price m a) xs =
      ((xs.filter (belt m a)).length + (xs.filter (belt m a)).length) +
      (xs.filter (inner m a)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : belt m a x <;> cases h : inner m a x <;>
      simp only [tally,price,List.map_cons,List.sum_cons,List.filter_cons,e,h,
        Bool.false_eq_true,if_false,if_true,List.length_cons] at * <;> omega

variable {W : Type} [Zero W] [Add W] [Cone W]
theorem priceMean {m a b : Nat} {ts : TermsW W} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (h : MixW (4*m+a+b) (sorted m a b) ts) :
    lin ts (fun R => tally (price m a) (Diag R)) = times (total ts) (12*m-28) := by
  rw [←targetPrice m a b hm ha hb]
  simp only [splitPrice,timesAdd,linAdd,filtered h]

/-- The allowed cells from the four rows of the table in Section 5.1.
    Arguments of extreme and ab are shifted, the label remains unshifted. -/
def InH (m a b : Nat) (e : Cell) : Prop :=
  let x := (e.1 : Int) - a
  let y := (e.2 : Int) - a
  let x' := LocalSupport.ref m x
  let y' := LocalSupport.ref m y
  (label e ∈ corner a ∨ label e ∈ Primitive.high (4*m+a+b) b) ∨
  (LocalSupport.extreme a x y ∨ LocalSupport.extreme a y x) ∨
  (LocalSupport.extreme b x' y' ∨ LocalSupport.extreme b y' x') ∨
  (LocalSupport.ab m x y ∨ LocalSupport.ab m y x ∨
    LocalSupport.ab m x' y' ∨ LocalSupport.ab m y' x')

private theorem feeSign (m a i : Nat) :
    (fee m a i : Int) = -LocalSupport.u m ((i : Int) - a) := by
  unfold fee LocalSupport.u
  repeat' split
  all_goals decide

theorem cellBound {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (e : Cell) (hx : e.1 ∈ List.range' 1 (4*m+a+b)) (hy : e.2 ∈ List.range' 1 (4*m+a+b))
    (he : label e ∈ sorted m a b) :
    fees m a e ≤ price m a (label e) ∧ (fees m a e = price m a (label e) → InH m a b e) := by
  obtain ⟨i,hi,ei⟩ := List.mem_range'.mp hx
  obtain ⟨j,hj,ej⟩ := List.mem_range'.mp hy
  let x := (e.1 : Int) - a
  let y := (e.2 : Int) - a
  have lx : 1-(a : Int) ≤ x := by unfold x; omega
  have ly : 1-(a : Int) ≤ y := by unfold y; omega
  have ux : x ≤ 4*(m : Int)+b := by unfold x; omega
  have uy : y ≤ 4*(m : Int)+b := by unfold y; omega
  have id : x+y = (label e : Int) + 1 - 2*a := by unfold x y label; omega
  have feeSum : (fees m a e : Int) =
      -(LocalSupport.u m x + LocalSupport.u m y) := by
    unfold fees x y
    rw [Int.natCast_add,feeSign,feeSign]
    omega
  simp only [sorted,List.mem_append] at he
  rcases he with l|c|r
  · have q := lowBounds ha l
    have z := LocalSupport.low m a x y (by omega) lx ly (by omega)
    exact ⟨by omega,fun _ => Or.inl (Or.inl l)⟩
  · obtain ⟨t,ht,hh⟩ := List.mem_flatMap.mp c
    obtain ⟨d,hd,ed⟩ := List.mem_range'.mp ht
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hh
    by_cases f : t = 2
    · have h := LocalSupport.first m a x y (by omega) (by omega) (by omega) lx ly (by omega)
      have z : price m a (label e) = 2 := by
        simp only [price,belt,inner,decide_eq_true_eq]
        repeat' split
        all_goals omega
      refine ⟨by omega,fun eq => Or.inr (Or.inl (h.2.mp ?_))⟩
      omega
    by_cases g : t = 2*m-3
    · have h := LocalSupport.last m b x y (by omega) (by omega) (by omega) ux uy
        (by unfold LocalSupport.ref; omega)
      have z : price m a (label e) = 2 := by
        simp only [price,belt,inner,decide_eq_true_eq]
        repeat' split
        all_goals omega
      refine ⟨by omega,fun eq => Or.inr (Or.inr (Or.inl (h.2.mp ?_)))⟩
      omega
    have h := LocalSupport.interior m t x y (by omega)
    have z : price m a (label e) = 3 := by
      simp only [price,belt,inner,decide_eq_true_eq]
      repeat' split
      all_goals omega
    refine ⟨by omega,fun eq => Or.inr (Or.inr (Or.inr (h.2.mp ?_)))⟩
    omega
  · have z : LocalSupport.u m x + LocalSupport.u m y = 0 := by
      obtain ⟨k,hk,hq⟩ := List.mem_map.mp (List.mem_reverse.mp r)
      have h := lowBounds hb hk
      unfold opp at hq
      exact LocalSupport.high m b x y (by omega) ux uy (by unfold LocalSupport.ref; omega)
    exact ⟨by omega,fun _ => Or.inl (Or.inr r)⟩

def slack (m a : Nat) (e : Cell) := price m a (label e) - fees m a e

private theorem decompose (m a : Nat) (R : Cells)
    (le : ∀ e ∈ R, fees m a e ≤ price m a (label e)) :
    tally (price m a) (Diag R) = tally (fees m a) R + tally (slack m a) R := by
  induction R with
  | nil => rfl
  | cons e R ih =>
    have i := ih (fun x hx => le x (List.mem_cons_of_mem e hx))
    have h := le e List.mem_cons_self
    simp only [tally,Diag,List.map_cons,List.sum_cons,slack] at i ⊢
    omega

private theorem eachZero (g : Cell → Nat) (R : Cells)
    (h : tally g R = 0) (e : Cell) (he : e ∈ R) : g e = 0 := by
  induction R with
  | nil => cases he
  | cons x R ih =>
    change g x + tally g R = 0 at h
    rcases List.mem_cons.mp he with hx|hx
    · subst x; omega
    · exact ih (by omega) hx

/-- A positive contributor uses only cells where the price inequality is an
    equality. There is no distance restriction. Total zero is harmless. -/
theorem tight {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    {ts : TermsW W} (h : MixW (4*m+a+b) (sorted m a b) ts)
    (r : W × Cells) (hr : r ∈ ts) (hp : r.1 ≠ 0) (e : Cell) (he : e ∈ r.2) :
    fees m a e = price m a (label e) ∧ InH m a b e := by
  have cell : ∀ t ∈ ts, t.1 ≠ 0 → ∀ x ∈ t.2,
      fees m a x ≤ price m a (label x) ∧
      (fees m a x = price m a (label x) → InH m a b x) := by
    intro t ht ht0 x hx
    obtain ⟨h1,h2⟩ := grid _ _ (h.1 t ht) x hx
    exact cellBound hm ha hb x h1 h2 (support h t ht ht0 (List.mem_map.mpr ⟨x,hx,rfl⟩))
  have balance : lin ts (fun R => tally (price m a) (Diag R)) =
      lin ts (fun R => 12*m-28 + tally (slack m a) R) := by
    apply congrPositive
    intro t ht ht0
    rw [decompose m a t.2 (fun x hx => (cell t ht ht0 x hx).1),boardCost hm (h.1 t ht)]
  rw [priceMean hm ha hb h,linAdd,linConst] at balance
  have z : lin ts (fun R => tally (slack m a) R) = 0 := by
    apply Cone.cancel (times (total ts) (12*m-28))
    rw [←balance,Cone.comm _ 0,Cone.left]
  have hz := eachZero _ _ (zeroTerms z r hr hp) e he
  have q := cell r hr hp e he
  have eq : fees m a e = price m a (label e) := by
    unfold slack at hz
    omega
  exact ⟨eq,q.2 eq⟩

#print axioms Tight.marginal
#print axioms Tight.boardCost
#print axioms Tight.targetPrice
#print axioms Tight.cellBound
#print axioms Tight.tight
end Tight
