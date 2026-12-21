import Family
/- S.A.I.L. | Michael S. Moniz | Return 13.
   Saturation of the two corner capacities for a midpoint. -/
namespace Rigid
open Corners Midpoint Nearest
set_option maxHeartbeats 1500000

def lowTest (a l : Nat) := decide (l ≤ 5+a)
def highTest (n b l : Nat) := decide (2*n-(5+b) ≤ l)
def mass (L H : Nat → Bool) (xs : List Nat) :=
  (xs.filter L).length + (xs.filter H).length

def cap (a : Nat) := 4+2*a-extra a

theorem subsetBound (a : Nat) (xs ys : List Nat) (hd : xs.Nodup) (hs : xs ⊆ ys) :
    xs.length + tot a ys ≤ ys.length + tot a xs := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.length_nil,tot]
    clear hd hs
    induction ys with
    | nil => simp [tot]
    | cons b bs ih => simp only [List.length_cons,tot,mark] at *; split <;> omega
  | cons x xs ih =>
    have hp := List.perm_cons_erase (hs List.mem_cons_self)
    have ins : xs ⊆ ys.erase x := by
      intro z hz
      have := hp.mem_iff.mp (hs (List.mem_cons_of_mem x hz))
      rcases List.mem_cons.mp this with rfl|t
      · exact False.elim ((List.nodup_cons.mp hd).1 hz)
      · exact t
    have r := ih (ys.erase x) (List.nodup_cons.mp hd).2 ins
    rw [hp.length_eq,per a hp,List.length_cons,List.length_cons,tot,tot]
    omega

theorem cutLow {n a : Nat} (ha : a≤2) (R : Cells) (h : Board n R)
    (hr : ∀ e ∈ R, label e ≤ 5+a) :
    2*R.length ≤ score a R + cap a ∧
    (2*R.length = score a R + cap a → ¬ (Diag R).Perm (corner a)) := by
  constructor
  · have h1 : R.map Prod.fst ⊆ List.range' 1 (5+a) := by
      intro i hi
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
      have p := h.1 e he
      have q := hr e he
      exact List.mem_range'.mpr ⟨e.1-1,by unfold label at q; omega,by omega⟩
    have h2 : R.map Prod.snd ⊆ List.range' 1 (5+a) := by
      intro i hi
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
      have p := h.1 e he
      have q := hr e he
      exact List.mem_range'.mpr ⟨e.2-1,by unfold label at q; omega,by omega⟩
    have l := subsetBound a _ _ h.2.1 h1
    have r := subsetBound a _ _ h.2.2 h2
    have eq : 2*(5+a)=2*tot a (List.range' 1 (5+a)) + cap a := by
      have : a=0 ∨ a=1 ∨ a=2 := by omega
      rcases this with rfl|rfl|rfl <;> decide
    simp only [List.length_map,List.length_range'] at l r
    unfold score; omega
  · intro he p
    obtain ⟨S,ps,hs⟩ := reorder (corner a) R p
    have hb : Board n S :=
      ⟨fun x hx => h.1 _ (ps.mem_iff.mpr hx),
       (ps.map _).nodup_iff.mp h.2.1,(ps.map _).nodup_iff.mp h.2.2⟩
    have v := low ha S hb hs
    have e : score a R = score a S := by
      unfold score; rw [per a (ps.map Prod.fst),per a (ps.map Prod.snd)]
    have t := p.length_eq
    simp only [Diag,List.length_map,corner_size a ha] at t
    have bound : extra a ≤ 2 := by unfold extra; split <;> omega
    unfold cap at he; omega

theorem cutHigh (m a b : Nat) (ha : a≤2) (hb : b≤2)
    (R : Cells) (h : Board (4*m+a+b) R)
    (hr : ∀ e ∈ R, 2*(4*m+a+b)-(5+b) ≤ label e) :
    2*R.length ≤ score a R + cap b ∧
    (2*R.length = score a R + cap b →
       ¬ (Diag R).Perm ((corner b).map (opp (4*m+a+b)))) := by
  let n := 4*m+a+b
  have z := cutLow hb (R.map (Corners.flip n)) (fboard h) (by
    intro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    have p := h.1 d hd
    have q := hr d hd
    simp only [Corners.flip,label,n] at *
    omega)
  rw [List.length_map,show score b (R.map (Corners.flip n)) = score a R from refl_score m a b ha hb R h] at z
  refine ⟨z.1,?_⟩
  intro eq p
  apply z.2 eq
  have w : Diag (R.map (Corners.flip n)) = (Diag R).map (opp n) := by
    unfold Diag; rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro e he
    have := h.1 e he
    simp only [Function.comp_apply,Corners.flip,opp,label,n]; omega
  rw [w]
  refine (p.map (opp n)).trans ?_
  have size : ∀ i ∈ corner b, i≤2*n := by
    intro i hi
    have := p.mem_iff.mpr (List.mem_map.mpr ⟨i,hi,rfl⟩ :
      opp n i ∈ (corner b).map (opp n))
    obtain ⟨e,he,ee⟩ := List.mem_map.mp this
    have := h.1 e he
    unfold opp label at ee; unfold n at *; omega
  rw [List.map_map]
  have eq' : (corner b).map (opp n ∘ opp n) = corner b := by
    conv => rhs; rw [← List.map_id (corner b)]
    apply List.map_congr_left
    intro i hi
    have := size i hi
    simp only [Function.comp_apply,opp,id_eq]; omega
  change ((corner b).map (opp n ∘ opp n)).Perm _
  rw [eq']

def Allowed (m a b l : Nat) :=
  l=4+a ∨ l=5+a ∨ l=2*(4*m+a+b)-(4+b) ∨ l=2*(4*m+a+b)-(5+b) ∨
  (10+2*a≤l ∧ l≤2*(4*m+a+b)-(10+2*b) ∧ l%4=(2+2*a)%4)

theorem support (m a b : Nat) (ha : a≤2) (hb : b≤2) (l : Nat)
    (h : l ∈ Primitive.sorted m a b) : Allowed m a b l := by
  simp only [Primitive.sorted,Primitive.high,List.mem_append,List.mem_reverse] at h
  unfold Allowed
  rcases h with h|h|h
  · have : a=0 ∨ a=1 ∨ a=2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [corner] at h <;> omega
  · obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp h
    change l ∈ [4*t+2+2*a,4*t+2+2*a] at h
    simp at h
    obtain ⟨i,hi,ht⟩ := List.mem_range'.mp ht
    omega
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    unfold opp
    have : b=0 ∨ b=1 ∨ b=2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [corner] at hj <;> omega

theorem target (m a b : Nat) (hm : 4≤m) (ha : a≤2) (hb : b≤2) :
    let xs := Primitive.sorted m a b
    let L := lowTest a
    let H := highTest (4*m+a+b) b
    xs.filter L = corner a ∧
    (xs.filter H).Perm ((corner b).map (opp (4*m+a+b))) ∧
    mass L H xs = 8+a+b := by
  let n := 4*m+a+b
  let l := lowTest a
  let h := highTest n b
  have lo : ∀ i ∈ corner a, i ≤ 5+a := by
    have : a=0 ∨ a=1 ∨ a=2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [corner] <;> omega
  have hi : ∀ i ∈ Primitive.high n b, 2*n-(5+b) ≤ i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hi)
    have : j≤5+b := by
      have : b=0 ∨ b=1 ∨ b=2 := by omega
      rcases this with rfl|rfl|rfl <;> simp [corner] at hj <;> omega
    unfold opp; omega
  have mi : ∀ i ∈ center m a, 5+a < i ∧ i < 2*n-(5+b) := by
    intro i hi
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hi
    change i ∈ [4*t+2+2*a,4*t+2+2*a] at h
    simp at h
    obtain ⟨j,hj,ht⟩ := List.mem_range'.mp ht
    unfold n; omega
  have hl : (Primitive.sorted m a b).filter l = corner a := by
    unfold Primitive.sorted
    rw [List.filter_append,List.filter_append,
      (List.filter_eq_self (p:=l) (l:=corner a)).mpr (fun i hi => decide_eq_true (lo i hi)),
      (List.filter_eq_nil_iff (p:=l) (l:=center m a)).mpr (by intro i hx; simp [l,lowTest]; exact (mi i hx).1),
      (List.filter_eq_nil_iff (p:=l) (l:=Primitive.high n b)).mpr (by
        intro i hx; have := hi i hx; simp [l,lowTest]; unfold n at this; omega)]
    simp
  have hh : (Primitive.sorted m a b).filter h = Primitive.high n b := by
    unfold Primitive.sorted
    rw [List.filter_append,List.filter_append,
      (List.filter_eq_nil_iff (p:=h) (l:=corner a)).mpr (by
        intro i hx; have := lo i hx; simp [h,highTest,n]; omega),
      (List.filter_eq_nil_iff (p:=h) (l:=center m a)).mpr (by intro i hx; simp [h,highTest]; exact (mi i hx).2),
      (List.filter_eq_self (p:=h) (l:=Primitive.high n b)).mpr (fun i hx => decide_eq_true (hi i hx))]
    simp
  refine ⟨hl,?_,?_⟩
  · change ((Primitive.sorted m a b).filter h).Perm _
    rw [hh]; exact List.reverse_perm _
  · change mass l h (Primitive.sorted m a b) = _
    rw [mass,hl,hh,Primitive.high,List.length_reverse,List.length_map,corner_size a ha,corner_size b hb]
    omega

theorem boardOf {n : Nat} {P : Cells} (h : PermBoard n P) : Board n P := by
  refine ⟨?_,h.1.nodup_iff.mpr (List.nodup_range' 1),h.2.nodup_iff.mpr (List.nodup_range' 1)⟩
  intro e he
  obtain ⟨i,hi,hx⟩ := List.mem_range'.mp (grid n P h e he).1
  obtain ⟨j,hj,hy⟩ := List.mem_range'.mp (grid n P h e he).2
  omega

theorem matchCut (m a b : Nat) (hm : 4≤m) (ha : a≤2) (hb : b≤2)
    (P : Cells) (hp : PermBoard (4*m+a+b) P)
    (hs : Diag P ⊆ Primitive.sorted m a b) :
    let L := lowTest a
    let H := highTest (4*m+a+b) b
    let B := mass L H (Diag P)
    B≤8+a+b ∧ (B=8+a+b →
      ¬ ((Diag P).filter L).Perm ((Primitive.sorted m a b).filter L) ∧
      ¬ ((Diag P).filter H).Perm ((Primitive.sorted m a b).filter H)) := by
  let n := 4*m+a+b
  let f := lowTest a ∘ label
  let g := highTest n b ∘ label
  let X := P.filter f
  let U := P.filter (fun e => !f e)
  let Y := U.filter g
  let Z := U.filter (fun e => !g e)
  have pp : (X ++ (Y ++ Z)).Perm P :=
    ((List.filter_append_perm g U).append_left X).trans (List.filter_append_perm f P)
  have bX := sub (boardOf hp) (List.filter_sublist (p:=f) (l:=P))
  have bU : Board n U := sub (boardOf hp) List.filter_sublist
  have bY : Board n Y := sub bU List.filter_sublist
  have bZ : Board n Z := sub bU List.filter_sublist
  have x := cutLow ha X bX (by
    intro e he; exact of_decide_eq_true (List.mem_filter.mp he).2)
  have y := cutHigh m a b ha hb Y bY (by
    intro e he; exact of_decide_eq_true (List.mem_filter.mp he).2)
  have z := middle ha Z bZ (by
    intro e he
    obtain ⟨eu,eg⟩ := List.mem_filter.mp he
    obtain ⟨ep,ef⟩ := List.mem_filter.mp eu
    have t := support m a b ha hb _ (hs (List.mem_map.mpr ⟨e,ep,rfl⟩))
    simp only [f,g,Function.comp_apply,lowTest,highTest,n,Bool.not_eq_true',decide_eq_false_iff_not] at ef eg
    unfold Allowed at t; omega)
  have sc : score a (X++(Y++Z))=4*m+extra a+extra b := by
    unfold score
    rw [per a ((pp.map Prod.fst).trans hp.1),per a ((pp.map Prod.snd).trans hp.2),
        ← Nat.two_mul,total m a b ha hb]
  rw [score_app,score_app,z] at sc
  have sz := ((pp.map Prod.fst).trans hp.1).length_eq
  simp only [List.length_map,List.length_append,List.length_range'] at sz
  have ce : (Diag P).filter (lowTest a)=Diag X := List.filter_map
  have de : (Diag P).filter (highTest n b)=Diag Y := by
    rw [Diag,List.filter_map]
    have t : Y = P.filter g := by
      unfold Y U; rw [List.filter_filter]
      apply List.filter_congr
      intro e _
      simp [g,f,highTest,lowTest,n]
      omega
    rw [t]; rfl
  have e : mass (lowTest a) (highTest n b) (Diag P)=X.length+Y.length := by
    rw [mass,ce,de,Diag,Diag,List.length_map,List.length_map]
  have bound : 2≤4+2*a ∧ extra a ≤ 2 ∧ extra b ≤ 2 := by
    unfold extra; split <;> split <;> omega
  have xx := x.1
  have yy := y.1
  unfold cap at xx yy
  have ub : X.length+Y.length ≤ 8+a+b := by omega
  obtain ⟨hl,hh,_⟩ := target m a b hm ha hb
  dsimp only
  rw [e]
  refine ⟨ub,fun ht => ⟨?_,?_⟩⟩
  · rw [ce,hl]; exact x.2 (by unfold cap; omega)
  · rw [de]; exact fun h => y.2 (by unfold cap; omega) (h.trans hh)

end Rigid
