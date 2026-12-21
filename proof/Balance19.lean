import Roster19
/- Michael S. Moniz | One and four | Supplement 04, Astra.
   An exact dual bound and two matching integer certificates at order 19.
   One weight per distinct board, in the canonical enumeration. -/
namespace Balance19
open Corners Midpoint Mixtures Boundary19 Roster19

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def cost (q : Cells) :=
  6 * (Diag q).count 5 + 5 * (Diag q).count 6 + 4 * (Diag q).count 16
def gap (q : Cells) := 38 - cost q
def census (ts : Terms) := ts.map Prod.snd
def lower (ts : Terms) (k : Nat) := ∀ t ∈ ts, k ≤ t.1

theorem table :
    roster.all (fun p => decide (cost p ≤ 38)) = true ∧
    (roster.map gap).sum = 164 := by decide +kernel

theorem linearCost (ts : Terms) :
    weighted ts cost = 6 * weighted ts (fun p => (Diag p).count 5) +
      5 * weighted ts (fun p => (Diag p).count 6) + 4 * weighted ts (fun p => (Diag p).count 16) := by
  induction ts with
  | nil => rfl
  | cons r rs ih =>
    simp only [weighted,List.map_cons,List.sum_cons,cost,Nat.mul_add] at *
    rw [Nat.mul_left_comm r.1 6, Nat.mul_left_comm r.1 5, Nat.mul_left_comm r.1 4]
    omega

theorem balance {ts : Terms} (mx : Mix 19 z ts) :
    weighted ts cost = 35 * weight ts := by
  rw [linearCost,mx.2,mx.2,mx.2]
  rw [show z.count 5 = 2 by decide +kernel, show z.count 6 = 3 by decide +kernel,
    show z.count 16 = 2 by decide +kernel]
  omega

private theorem budget {ts : Terms} {k : Nat} (lo : lower ts k)
    (bd : ∀ p ∈ census ts, cost p ≤ 38) :
    k * ((census ts).map gap).sum + weighted ts cost ≤ 38 * weight ts := by
  induction ts with
  | nil => simp [census,weighted,weight]
  | cons r rs ih =>
    have h := bd r.2 List.mem_cons_self
    have hk := lo r List.mem_cons_self
    have ih' := ih (fun t ht => lo t (List.mem_cons_of_mem _ ht))
      (fun p hp => bd p (List.mem_cons_of_mem _ hp))
    have s : k * gap r.2 + r.1 * cost r.2 ≤ 38 * r.1 := by
      have u := Nat.mul_le_mul_right (gap r.2) hk
      have eq : r.1 * gap r.2 + r.1 * cost r.2 = 38 * r.1 := by
        rw [← Nat.mul_add,show gap r.2 + cost r.2 = 38 by unfold gap; omega,Nat.mul_comm]
      omega
    simp only [census,weighted,weight,List.map_cons,List.sum_cons,Nat.mul_add] at ih' ⊢
    omega

private theorem sumPerm {a b : List Nat} (h : a.Perm b) : a.sum=b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ g k => exact g.trans k

/-- For any weighting, even in a different order, of the 40 canonical boards. -/
theorem floorBound {ts : Terms} {k : Nat} (mx : Mix 19 z ts)
    (allBoards : (census ts).Perm roster) (lo : lower ts k) :
    164*k ≤ 3*weight ts := by
  have bd : ∀ p ∈ census ts, cost p ≤ 38 := fun p h =>
    of_decide_eq_true (List.all_eq_true.mp table.1 p (allBoards.subset h))
  have b := budget lo bd
  rw [sumPerm (allBoards.map gap),table.2,balance mx,Nat.mul_comm k] at b
  omega

theorem atLeast55 {ts : Terms} (mx : Mix 19 z ts)
    (allBoards : (census ts).Perm roster) (lo : lower ts 1) : 55 ≤ weight ts := by
  have := floorBound mx allBoards lo
  omega

def first : Terms := [1,2,1,1,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,9,1,1,1,1,1,1,1,1,1,1,1,1,1,1].zip roster
def fair : Terms := [3,3,3,3,3,15,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,9,3,3,3,29,3,3,3,3,3,3,3,3,3,3,3,3,3,3].zip roster

def good (ts : Terms) (k : Nat) : Bool :=
  ts.all (fun t => decide (k ≤ t.1) && decide ((t.2.map Prod.fst).Perm vertices) &&
    decide ((t.2.map Prod.snd).Perm vertices) && (Diag t.2).all (fun i => i ∈ z)) &&
  [5,6,12,16,20,24,31,32].all (fun i =>
    decide (weighted ts (fun p => (Diag p).count i) = weight ts * z.count i))

theorem certify {ts : Terms} {k : Nat} (h : good ts k = true) : Mix 19 z ts ∧ lower ts k := by
  unfold good at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1,h2⟩ := h
  have each (r) (hr : r ∈ ts) : k ≤ r.1 ∧ PermBoard 19 r.2 ∧ Diag r.2 ⊆ z := by
    have u := List.all_eq_true.mp h1 r hr
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at u
    exact ⟨u.1.1.1,⟨u.1.1.2,u.1.2⟩,fun i hi => u.2 i hi⟩
  refine ⟨⟨fun r hr => (each r hr).2.1,?_⟩, fun r hr => (each r hr).1⟩
  intro i
  by_cases hi : i ∈ z
  · have cov : z.all (fun v => decide (v ∈ [5,6,12,16,20,24,31,32])) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h2 i (of_decide_eq_true (List.all_eq_true.mp cov i hi)))
  · rw [List.count_eq_zero_of_not_mem hi,Nat.mul_zero]
    have zero : ∀ t ∈ ts, (Diag t.2).count i = 0 :=
      fun t ht => List.count_eq_zero_of_not_mem (fun h3 => hi ((each t ht).2.2 h3))
    clear each h1 h2
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [weighted,List.map_cons,List.sum_cons] at *
      rw [zero t List.mem_cons_self,Nat.mul_zero,Nat.zero_add]
      exact ih (fun r hr => zero r (List.mem_cons_of_mem _ hr))

theorem first55 : Mix 19 z first ∧ census first = roster ∧ lower first 1 ∧ weight first = 55 := by
  obtain ⟨h,l⟩ := certify (ts:=first) (k:=1) (by decide +kernel)
  exact ⟨h,rfl,l,rfl⟩

theorem fair164 : Mix 19 z fair ∧ census fair = roster ∧ lower fair 3 ∧ weight fair = 164 := by
  obtain ⟨h,l⟩ := certify (ts:=fair) (k:=3) (by decide +kernel)
  exact ⟨h,rfl,l,rfl⟩

theorem allParticipate (p : Cells) (hp : p ∈ roster) : ∃ t ∈ first, t.2 = p ∧ 0 < t.1 := by
  rw [← first55.2.1] at hp
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
  exact ⟨t,ht,rfl,first55.2.2.1 t ht⟩

#print axioms Balance19.table
#print axioms Balance19.balance
#print axioms Balance19.floorBound
#print axioms Balance19.atLeast55
#print axioms Balance19.first55
#print axioms Balance19.fair164
#print axioms Balance19.allParticipate
end Balance19
