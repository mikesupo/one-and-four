import Balance19
/- Michael S. Moniz | One and four | Supplement 04, Astra.
   Additive form of the floor bound. A common lower weight is a common
   summand of every board weight. For nonnegative reals this says w ≥ k. -/
namespace Floor19
open Corners Midpoint Weighted Boundary19 Roster19 Balance19
open Weighted.Cone
variable {W : Type} [Zero W] [Add W] [Cone W]
set_option maxHeartbeats 2500000

private theorem multiple (ts : TermsW W) (i n : Nat) (h : MixW 19 z ts) :
    lin ts (fun p => n * (Diag p).count i) = times (total ts) (n * z.count i) := by
  induction n with
  | zero => simp only [Nat.zero_mul,linConst]
  | succ n ih =>
    simp only [Nat.succ_mul]
    rw [linAdd ts (fun p => n * (Diag p).count i) (fun p => (Diag p).count i),
      ih,h.2,timesAdd]

theorem mean {ts : TermsW W} (h : MixW 19 z ts) :
    lin ts cost = times (total ts) 35 := by
  unfold cost
  rw [linAdd ts (fun p => 6*(Diag p).count 5 + 5*(Diag p).count 6)
    (fun p => 4*(Diag p).count 16),
    linAdd ts (fun p => 6*(Diag p).count 5) (fun p => 5*(Diag p).count 6),
    multiple ts 5 6 h, multiple ts 6 5 h, multiple ts 16 4 h,← timesAdd, ← timesAdd]
  rfl

theorem slackSum {ts : TermsW W} (h : MixW 19 z ts) :
    lin ts gap = times (total ts) 3 := by
  have q : lin ts (fun p => cost p + gap p) = lin ts (fun _ => 38) := by
    apply congrPositive
    intro r hr hp
    obtain ⟨p,hm,he⟩ := upper h r hr hp
    have le : cost p ≤ 38 := of_decide_eq_true (List.all_eq_true.mp table.1 p hm)
    have eq : cost r.2 = cost p := by
      unfold cost Diag
      rw [(he.map label).count_eq,(he.map label).count_eq,(he.map label).count_eq]
    change cost r.2 + (38 - cost r.2) = 38
    omega
  rw [linAdd ts cost gap,mean h,linConst] at q
  apply Cone.cancel (times (total ts) 35)
  rw [q,← timesAdd]

private theorem distribute (u v : W) (n : Nat) :
    times (u+v) n = times u n + times v n := by
  induction n with
  | zero => exact (Cone.left _).symm
  | succ n ih =>
    simp only [times,ih]
    rw [
      assoc,← assoc (times v n),comm (times v n) u,assoc u,← assoc]

private theorem sumByPerm {a b : List Nat} (h : a.Perm b) : a.sum=b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ g k => exact g.trans k

private theorem splitFloor {ts : TermsW W} (k : W)
    (lo : ∀ r ∈ ts, ∃ v, r.1=k+v) :
    ∃ w, lin ts gap = times k ((ts.map Prod.snd).map gap).sum + w := by
  induction ts with
  | nil => exact ⟨0,(Cone.left _).symm⟩
  | cons r rs ih =>
    obtain ⟨u,hu⟩ := lo r List.mem_cons_self
    obtain ⟨v,hv⟩ := ih (fun t ht => lo t (List.mem_cons_of_mem _ ht))
    refine ⟨times u (gap r.2) + v,?_⟩
    simp only [lin,List.map_cons,List.sum_cons,hu,distribute,hv,timesAdd]
    rw [assoc,← assoc (times u _),comm (times u _) (times k _),assoc,assoc]

theorem bound {ts : TermsW W} (k : W) (h : MixW 19 z ts)
    (allBoards : (ts.map Prod.snd).Perm roster)
    (lo : ∀ r ∈ ts, ∃ v, r.1=k+v) :
    ∃ w, times (total ts) 3 = times k 164 + w := by
  obtain ⟨w,hw⟩ := splitFloor k lo
  rw [slackSum h,sumByPerm (allBoards.map gap),table.2] at hw
  exact ⟨w,hw⟩

#print axioms Floor19.mean
#print axioms Floor19.slackSum
#print axioms Floor19.bound
end Floor19
