import Floor19
/- One and four, Michael S. Moniz | Supplement 05 | Astra
   Order 19. For any multiplicity k, the minimum total number of slots
   is ceil(164k/3). We aggregate by permutation up to order of cells. -/
namespace Slots19
open Midpoint Corners Mixtures Weighted Balance19 Roster19 Boundary19
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000

def token (p q : Cells) : Nat := if q.Perm p then 1 else 0
def coversAll (k : Nat) (ts : Terms) := ∀ p ∈ roster, k ≤ weighted ts (token p)
def scores (ps : List Cells) (q : Cells) := (ps.map fun p => token p q * gap p).sum

theorem scoreTable : roster.all (fun q => decide (scores roster q = gap q)) = true := by
  decide +kernel

theorem timesNat (x k : Nat) : times x k = x*k := by
  induction k with
  | zero => simp [times]
  | succ k ih => rw [times,ih,Nat.mul_succ]

theorem linNat (ts : Terms) (f : Cells → Nat) : lin ts f = weighted ts f := by
  induction ts with
  | nil => rfl
  | cons r rs ih => simp only [weighted,lin,List.map_cons,List.sum_cons,timesNat] at *; rw [ih]

theorem toCone {ts : Terms} (h : Mix 19 z ts) : MixW 19 z ts := by
  refine ⟨h.1,?_⟩
  intro i
  have tot : total ts = weight ts := by
    rw [Weighted.total,linNat]
    simp [weight,weighted]
  rw [linNat,h.2,tot,timesNat]

private theorem mulWeighted (ts : Terms) (f : Cells → Nat) (d : Nat) :
    weighted ts (fun q => f q * d) = weighted ts f * d := by
  induction ts with
  | nil => simp [weighted]
  | cons r rs ih =>
    simp only [weighted,List.map_cons,List.sum_cons,Nat.add_mul,Nat.mul_assoc] at *
    rw [ih]

private theorem sumSwap (ps : List Cells) (ts : Terms) :
    (ps.map fun p => weighted ts (token p) * gap p).sum = lin ts (scores ps) := by
  induction ps with
  | nil =>
    have e : scores [] = (fun _ => 0) := rfl
    rw [e,linConst]
    rfl
  | cons p ps ih =>
    have eq : scores (p::ps) = fun q => token p q * gap p + scores ps q := by
      funext q
      simp only [scores,List.map_cons,List.sum_cons]
    rw [eq,linAdd,List.map_cons,List.sum_cons,ih,linNat ts (fun q => token p q * gap p),mulWeighted]

theorem aggregate {ts : Terms} (h : Mix 19 z ts) :
    (roster.map fun p => weighted ts (token p) * gap p).sum = 3*weight ts := by
  have hc := toCone h
  have eq : lin ts (scores roster) = lin ts gap := by
    apply congrPositive
    intro r hr hp
    obtain ⟨q,hq,pr⟩ := upper hc r hr hp
    have e : scores roster r.2 = scores roster q := by
      have et : ∀ p, token p r.2 = token p q := by
        intro p
        have iff : r.2.Perm p ↔ q.Perm p := ⟨fun a => pr.symm.trans a,fun a => pr.trans a⟩
        simp only [token,iff]
      simp only [scores,et]
    have g : gap r.2 = gap q := by
      unfold gap cost Diag
      rw [(pr.map label).count_eq,(pr.map label).count_eq,(pr.map label).count_eq]
    rw [e,g]
    exact of_decide_eq_true (List.all_eq_true.mp scoreTable q hq)
  rw [sumSwap,eq,Floor19.slackSum hc,timesNat,Weighted.total,linNat]
  simp [weighted,weight,Nat.mul_comm]

theorem bound {ts : Terms} {k : Nat} (h : Mix 19 z ts) (lo : coversAll k ts) :
    164*k ≤ 3*weight ts := by
  have aux (ps : List Cells) (l : ∀ p ∈ ps, k ≤ weighted ts (token p)) :
      (ps.map gap).sum*k ≤ (ps.map fun p => weighted ts (token p)*gap p).sum := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons,List.sum_cons,Nat.add_mul]
      have hh := Nat.mul_le_mul_right (gap p) (l p List.mem_cons_self)
      rw [Nat.mul_comm k] at hh
      exact Nat.add_le_add hh (ih (fun q hq => l q (List.mem_cons_of_mem _ hq)))
  have t := aux roster lo
  rw [table.2,aggregate h] at t
  exact t

private theorem hit {ts : Terms} {p : Cells} {k : Nat} (lo : lower ts k)
    (h : p ∈ census ts) : k ≤ weighted ts (token p) := by
  induction ts with
  | nil => cases h
  | cons r ts ih =>
    simp only [census,List.map_cons,List.mem_cons] at h
    simp only [weighted,List.map_cons,List.sum_cons] at *
    rcases h with rfl|h
    · simp only [token,if_pos (List.Perm.refl _),Nat.mul_one]
      exact Nat.le_trans (lo r List.mem_cons_self) (Nat.le_add_right _ _)
    · exact Nat.le_trans (ih (fun q hq => lo q (List.mem_cons_of_mem _ hq)) h) (Nat.le_add_left _ _)

def works (k d : Nat) (ts : Terms) :=
  Mix 19 z ts ∧ coversAll k ts ∧ weight ts = d

theorem blocks : works 1 55 first ∧ works 3 164 fair := by
  obtain ⟨h,c,l,t⟩ := first55
  obtain ⟨g,e,u,w⟩ := fair164
  exact ⟨⟨h,fun _ hp => hit l (c.symm ▸ hp),t⟩,⟨g,fun _ hp => hit u (e.symm ▸ hp),w⟩⟩

private theorem appendSum (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]

theorem join {k d j v : Nat} {a b : Terms} (ha : works k d a) (hb : works j v b) :
    works (k+j) (d+v) (a++b) := by
  have plus (f : Cells → Nat) : weighted (a++b) f = weighted a f + weighted b f := by
    simp [weighted,appendSum]
  have tot : weight (a++b) = weight a + weight b := by simp [weight,appendSum]
  refine ⟨⟨?_,?_⟩,?_,by rw [tot,ha.2.2,hb.2.2]⟩
  · intro r hr
    exact (List.mem_append.mp hr).elim (ha.1.1 r) (hb.1.1 r)
  · intro l
    rw [plus,ha.1.2,hb.1.2,tot,Nat.add_mul]
  · intro p hp
    rw [plus]
    exact Nat.add_le_add (ha.2.1 p hp) (hb.2.1 p hp)

def plan : Nat → Terms
  | 0 => []
  | 1 => first
  | 2 => first ++ first
  | k+3 => fair ++ plan k

theorem attain (k : Nat) : works k ((164*k+2)/3) (plan k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => exact ⟨⟨by simp [plan],by simp [plan,weight,weighted]⟩,fun _ _ => Nat.zero_le _,rfl⟩
    | 1 => exact blocks.1
    | 2 => exact join blocks.1 blocks.1
    | j+3 =>
      have t := join blocks.2 (ih j (by omega))
      rw [show 3+j=j+3 by omega, show 164+(164*j+2)/3=(164*(j+3)+2)/3 by omega] at t
      exact t

theorem optimum (k : Nat) :
    works k ((164*k+2)/3) (plan k) ∧
      ∀ ts, Mix 19 z ts → coversAll k ts → (164*k+2)/3 ≤ weight ts := by
  refine ⟨attain k,?_⟩
  intro ts h lo
  have := bound h lo
  omega

#print axioms Slots19.scoreTable
#print axioms Slots19.aggregate
#print axioms Slots19.bound
#print axioms Slots19.blocks
#print axioms Slots19.join
#print axioms Slots19.attain
#print axioms Slots19.optimum
end Slots19
