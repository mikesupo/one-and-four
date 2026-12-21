import Shape
/- S.A.I.L. | Michael S. Moniz | Return 15.
   The Q histogram has just one realizing permutation. -/
namespace Anchor
open Rigid Corners Midpoint Eighths Nearest
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

def shift (a x : Nat) := if x%2=a%2 then x+3 else x
def linked (a : Nat) (e : Cell) : Prop :=
  (label e % 4 = (2+2*a)%4 ∧ 0<label e) ∧ shift a e.1 = shift a e.2

theorem links (p a : Nat) (e : Cell) (he : e ∈ mid true p a) : linked a e := by
  induction p,a using mid.induct with
  | case1 a =>
    simp [mid,plus,q4] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [linked,label,shift] <;> split <;> split <;> omega
  | case2 a =>
    simp [mid,plus,q6,q4] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [linked,label,shift] <;> split <;> split <;> omega
  | case3 p a ih =>
    rw [mid] at he
    rcases List.mem_append.mp he with h|h
    · simp [block,plus,q4] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [linked,label,shift] <;> split <;> split <;> omega
    · have w := ih h
      simp only [linked,shift,show (a+8)%2=a%2 by omega] at *
      omega

def sq (x : Nat) := x*x
def left (a : Nat) (i : Nat) := 2*sq (shift a i)
def right (l : Nat) := sq (l+4)

theorem squares (x y : Nat) : sq (x+y) ≤ 2*sq x+2*sq y ∧
    (sq (x+y) = 2*sq x+2*sq y ↔ x=y) := by
  have aux : ∀ a b : Nat, a≤b →
      sq (a+b) ≤ 2*sq a+2*sq b ∧ (sq (a+b) = 2*sq a+2*sq b ↔ a=b) := by
    intro a b le
    obtain ⟨d,rfl⟩ := Nat.le.dest le
    by_cases dz : d=0
    · subst d; simp [sq,Nat.add_mul,Nat.mul_add];omega
    · have hd : 0<d*d := Nat.mul_pos (by omega) (by omega)
      simp only [sq,Nat.add_mul,Nat.mul_add,Nat.mul_comm d a]
      omega
  by_cases h : x≤y
  · exact aux x y h
  · rw [Nat.add_comm x y,Nat.add_comm (2*sq x),eq_comm (a:=x)]
    exact aux y x (by omega)

theorem agreement (a : Nat) (e : Cell) (h : label e % 4=(2+2*a)%4 ∧ 0<label e) :
    right (label e) ≤ left a e.1 + left a e.2 ∧
    (right (label e) = left a e.1 + left a e.2 ↔ linked a e) := by
  have eq : label e+4 = shift a e.1+shift a e.2 := by
    unfold shift label at *
    split <;> split <;> omega
  simp only [right,eq,left,linked,h,true_and]
  exact squares _ _

def price (R : Cells) := linear right (Diag R)
def cost (a : Nat) (R : Cells) :=
  linear (left a) (R.map Prod.fst) + linear (left a) (R.map Prod.snd)

theorem sharp (a : Nat) (R : Cells)
    (hr : ∀ e ∈ R, label e % 4=(2+2*a)%4 ∧ 0<label e) :
    price R ≤ cost a R ∧ (price R = cost a R ↔ ∀ e ∈ R, linked a e) := by
  induction R with
  | nil => simp [price,cost,linear,Diag]
  | cons x xs ih =>
    obtain ⟨le,iff⟩ := ih (fun e he => hr e (by simp [he]))
    obtain ⟨le',iff'⟩ := agreement a x (hr x (by simp))
    have e1 : price (x::xs)=right (label x)+price xs := by simp [price,Diag,linear]
    have e2 : cost a (x::xs)=left a x.1+left a x.2+cost a xs := by
      simp only [cost,linear,List.map_cons,List.sum_cons]; omega
    rw [e1,e2,List.forall_mem_cons,← iff',← iff]; omega

theorem byMiddle {p a : Nat} {U : Cells}
    (nd : ((mid true p a).map Prod.fst).Nodup) (hu : (U.map Prod.fst).Nodup)
    (r : (U.map Prod.fst).Perm ((mid true p a).map Prod.fst))
    (c : (U.map Prod.snd).Perm ((mid true p a).map Prod.snd))
    (d : Diag U = Diag (mid true p a)) : U.Perm (mid true p a) := by
  have e1 : price U=price (mid true p a) := by unfold price; rw [d]
  have e2 : cost a U=cost a (mid true p a) := by
    unfold cost linear
    rw [sameSum (r.map _),sameSum (c.map _)]
  have q := links p a
  have eq := (sharp a _ (fun e he => (q e he).1)).2.mpr q
  have z := (sharp a U (by
    intro e he
    have h : label e ∈ Diag (mid true p a) := by
      rw [← d];exact List.mem_map.mpr ⟨_,he,rfl⟩
    obtain ⟨i,hi,w⟩ := List.mem_map.mp h
    rw [← w]; exact (q i hi).1)).2.mp (e1.trans (eq.trans e2.symm))
  refine smallSubset _ _ nd (by simpa using r.length_eq) hu ?_
  intro e he
  obtain ⟨i,hi,w⟩ := List.mem_map.mp (r.mem_iff.mp (List.mem_map.mpr ⟨e,he,rfl⟩))
  have s := z e he
  have t := q i hi
  have same : i=e := by
    apply Prod.ext w
    simp only [linked,label,shift] at s t
    split at s <;> split at s <;> split at t <;> split at t <;> omega
  exact same ▸ hi

end Anchor
