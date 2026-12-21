import Tight
import Boundary19
/- S.A.I.L. | One and four | Michael S. Moniz | Supplement 04, Astra.
   Exhaustive order-19 participation upper bound. The table and the stated
   roster are data. Kernel checks below verify them. -/
namespace Roster19
open Corners Midpoint Weighted Boundary19

set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def vertices := List.range' 1 19
def rows : List Nat := [10,6,3,4,5,9,13,14,15,2,1,8,12,19,11,7,16,17,18]
def choices : List (List Nat) := [[],[5,6,12],[4,5,11],[3,4],[2,3],[1,2,8],[1,7],[6,10,18],[5,9,17],[8,12],[7,11],[2,10,14],[1,9,13],[12,19],[11,18,19],[17,18],[16,17],[8,15,16],[7,14,15],[13,14]]
def options (i : Nat) := choices[i]?.getD []

def test (i j : Nat) : Bool :=
  decide (label (i,j) ∈ z ∧ Tight.fees 4 1 (i,j) = Tight.price 4 1 (label (i,j)))

theorem checked : vertices.all (fun i => vertices.all
    (fun j => test i j == decide (j ∈ options i))) = true := by decide +kernel

def search : List Nat → List Nat → List Cells
  | [], _ => [[]]
  | i::is, cs => ((options i).filter (fun j => j ∈ cs)).flatMap fun j =>
      (search is (cs.erase j)).map fun q => (i,j)::q

theorem covers {rs cs : List Nat} {p : Cells}
    (hr : (p.map Prod.fst).Perm rs) (hc : (p.map Prod.snd).Perm cs)
    (ok : ∀ e ∈ p, e.2 ∈ options e.1) :
    ∃ q ∈ search rs cs, p.Perm q := by
  induction rs generalizing p cs with
  | nil =>
    have h := hr.eq_nil
    have hp : p = [] := List.map_eq_nil_iff.mp h
    subst p
    exact ⟨[],List.mem_cons_self,List.Perm.refl _⟩
  | cons i is ih =>
    obtain ⟨⟨u,j⟩,he,rfl⟩ := List.mem_map.mp (hr.symm.subset (List.mem_cons_self (a:=i)))
    obtain ⟨tail,pr⟩ : ∃ tail, p.Perm ((u,j)::tail) := ⟨_,List.perm_cons_erase he⟩
    have h1 : (u::tail.map Prod.fst).Perm (u::is) := (pr.map Prod.fst).symm.trans hr
    have h2 : (j::tail.map Prod.snd).Perm cs := (pr.map Prod.snd).symm.trans hc
    have hj : j ∈ cs := h2.subset List.mem_cons_self
    have h3 := h2.erase j
    rw [List.erase_cons_head] at h3
    obtain ⟨q,hq,hp⟩ := ih h1.cons_inv h3 (fun e h => ok e (pr.symm.subset (List.mem_cons_of_mem _ h)))
    refine ⟨(u,j)::q,?_,pr.trans (hp.cons _)⟩
    rw [search]
    exact List.mem_flatMap.mpr ⟨j,List.mem_filter.mpr ⟨ok _ he,by simpa using hj⟩,
      List.mem_map.mpr ⟨q,hq,rfl⟩⟩

def roster : List Cells := [
  rows.zip [7,1,3,2,8,12,19,11,17,4,6,5,9,13,10,18,16,15,14],
  rows.zip [7,1,3,2,8,12,19,11,18,4,5,9,13,14,10,6,17,16,15],
  rows.zip [7,1,3,2,8,12,19,11,18,4,5,17,9,13,10,6,16,15,14],
  rows.zip [7,1,3,2,8,12,19,11,18,4,6,5,9,13,14,10,17,16,15],
  rows.zip [7,1,4,3,2,8,12,19,17,11,6,5,9,13,10,18,16,15,14],
  rows.zip [7,1,4,3,2,8,12,19,18,11,5,9,13,14,10,6,17,16,15],
  rows.zip [7,1,4,3,2,8,12,19,18,11,5,17,9,13,10,6,16,15,14],
  rows.zip [7,1,4,3,2,8,12,19,18,11,6,5,9,13,14,10,17,16,15],
  rows.zip [7,1,4,3,2,8,19,11,18,5,12,9,13,14,10,6,17,16,15],
  rows.zip [7,1,4,3,2,8,19,11,18,5,12,17,9,13,10,6,16,15,14],
  rows.zip [7,1,4,3,2,8,19,18,17,11,12,5,9,13,10,6,16,15,14],
  rows.zip [7,1,4,3,2,12,19,11,17,5,6,9,13,14,10,18,16,8,15],
  rows.zip [7,1,4,3,2,12,19,11,18,5,6,17,9,13,14,10,16,8,15],
  rows.zip [7,1,4,3,2,12,19,18,17,11,5,9,13,14,10,6,16,8,15],
  rows.zip [7,1,4,3,2,12,19,18,17,11,6,5,9,13,14,10,16,8,15],
  rows.zip [7,1,4,3,8,12,19,11,18,5,6,9,13,14,2,10,17,16,15],
  rows.zip [7,1,4,3,8,12,19,11,18,5,6,17,9,13,2,10,16,15,14],
  rows.zip [7,1,4,3,8,12,19,18,17,11,6,5,9,13,2,10,16,15,14],
  rows.zip [11,1,3,2,8,12,19,18,17,4,5,9,13,14,10,6,16,15,7],
  rows.zip [11,1,3,2,8,12,19,18,17,4,6,5,9,13,14,10,16,15,7],
  rows.zip [11,1,4,3,2,8,12,19,17,5,6,9,13,14,10,18,16,15,7],
  rows.zip [11,1,4,3,2,8,12,19,18,5,6,17,9,13,14,10,16,15,7],
  rows.zip [11,1,4,3,2,8,19,18,17,5,12,9,13,14,10,6,16,15,7],
  rows.zip [11,1,4,3,8,12,19,18,17,5,6,9,13,14,2,10,16,15,7],
  rows.zip [11,7,3,2,1,8,12,19,17,4,6,5,9,13,10,18,16,15,14],
  rows.zip [11,7,3,2,1,8,12,19,18,4,5,9,13,14,10,6,17,16,15],
  rows.zip [11,7,3,2,1,8,12,19,18,4,5,17,9,13,10,6,16,15,14],
  rows.zip [11,7,3,2,1,8,12,19,18,4,6,5,9,13,14,10,17,16,15],
  rows.zip [11,7,3,2,1,8,19,18,17,4,12,5,9,13,10,6,16,15,14],
  rows.zip [11,7,3,2,1,12,19,18,17,4,5,9,13,14,10,6,16,8,15],
  rows.zip [11,7,3,2,1,12,19,18,17,4,6,5,9,13,14,10,16,8,15],
  rows.zip [11,7,3,2,8,12,19,18,17,4,5,9,1,13,10,6,16,15,14],
  rows.zip [11,7,4,3,1,8,12,19,18,5,6,9,13,14,2,10,17,16,15],
  rows.zip [11,7,4,3,1,8,12,19,18,5,6,17,9,13,2,10,16,15,14],
  rows.zip [11,7,4,3,1,12,19,18,17,5,6,9,13,14,2,10,16,8,15],
  rows.zip [11,7,4,3,2,8,12,19,17,5,6,9,1,13,10,18,16,15,14],
  rows.zip [11,7,4,3,2,8,12,19,18,5,6,9,1,13,14,10,17,16,15],
  rows.zip [11,7,4,3,2,8,19,18,17,5,12,9,1,13,10,6,16,15,14],
  rows.zip [11,7,4,3,2,12,19,18,17,5,6,9,1,13,14,10,16,8,15],
  rows.zip [11,7,4,3,8,12,19,18,17,5,6,9,1,13,2,10,16,15,14]]

theorem exhaustive : search rows vertices = roster := by decide +kernel
theorem size : roster.length = 40 := rfl
theorem distinct : roster.Pairwise (fun p q => ¬ p.Perm q) := by decide +kernel

theorem upper {W : Type} [Zero W] [Add W] [Cone W] {ts : TermsW W}
    (h : MixW 19 z ts) (r : W × Cells) (hr : r ∈ ts) (hp : r.1 ≠ 0) :
    ∃ q ∈ roster, r.2.Perm q := by
  rw [← exhaustive]
  have pr : vertices.Perm rows := by decide +kernel
  have hh := h.1 r hr
  apply covers (hh.1.trans pr) hh.2
  intro e he
  obtain ⟨hi,hj⟩ := grid _ _ hh e he
  have g := List.all_eq_true.mp (List.all_eq_true.mp checked e.1 hi) e.2 hj
  have h1 := Weighted.support h r hr hp (List.mem_map.mpr ⟨e,he,rfl⟩)
  have h2 := (Tight.tight (m:=4) (a:=1) (b:=2) (by decide) (by decide) (by decide) h r hr hp e he).1
  have eq : test e.1 e.2 = true := decide_eq_true ⟨h1,h2⟩
  rw [eq] at g
  simpa using g

#print axioms Roster19.checked
#print axioms Roster19.covers
#print axioms Roster19.exhaustive
#print axioms Roster19.size
#print axioms Roster19.distinct
#print axioms Roster19.upper
end Roster19
