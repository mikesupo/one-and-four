import Anchor
/- S.A.I.L. | Michael S. Moniz | Return 15.
   Reassembling the Q board from its X-ray. -/
namespace Anchor
open Rigid Corners Midpoint Eighths Nearest
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem edgeFacts {n s : Nat} (hs : s≤2) (X : Cells) (hb : Board n X)
    (d : Diag X=Diag (lo true s)) :
    4+extra s ≤ score s X ∧ (score s X = 4+extra s → X.Perm (lo true s)) := by
  have l : X.length=4+s := by
    have t := congrArg List.length d
    have : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases this with rfl|rfl|rfl <;> simpa [Diag,lo] using t
  have c := (cutLow hs X hb (by
    intro e he
    have mem : label e ∈ Diag (lo true s) := d ▸ (show label e ∈ Diag X from List.mem_map.mpr ⟨e,he,rfl⟩)
    have : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [lo,Diag,label] at mem <;> unfold label <;> omega)).1
  refine ⟨?_,lowShape hs X hb d⟩
  have : extra s≤2 := by unfold extra;split <;>omega
  unfold cap at c;omega

theorem twice {n : Nat} (X : Cells) (h : Board n X) :
    (X.map (Corners.flip n)).map (Corners.flip n)=X := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id X]
  apply List.map_congr_left
  intro x hx
  have q := h.1 x hx
  simp only [Function.comp_apply,Corners.flip,id_eq];apply Prod.ext <;> simp <;> omega

theorem highFacts (m a b : Nat) (hm : 4≤m) (ha : a≤2) (hb : b≤2)
    (Y : Cells) (hy : Board (4*m+a+b) Y)
    (d : Diag Y=Diag (hi true (4*m+a+b) b)) :
    4+extra b ≤ score a Y ∧ (score a Y=4+extra b → Y.Perm (hi true (4*m+a+b) b)) := by
  let n := 4*m+a+b
  have h0 : Board n (lo true b) := by
    have : b=0 ∨ b=1 ∨ b=2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [Board,lo,n] <;> omega
  have changeD : ∀ R, Board n R →
      Diag (R.map (Corners.flip n))=(Diag R).map (opp n) := by
    intro R hr
    simp only [Diag,List.map_map]
    apply List.map_congr_left
    intro x hx
    have u := hr.1 x hx
    simp only [Function.comp_apply,Corners.flip,opp,label];omega
  have ds : Diag (Y.map (Corners.flip n))=Diag (lo true b) := by
    rw [changeD _ hy,d]
    change (Diag ((lo true b).map (Corners.flip n))).map (opp n) = _
    rw [← changeD _ (fboard h0),twice _ h0]
  have z := edgeFacts hb _ (fboard hy) ds
  rw [refl_score m a b ha hb Y hy] at z
  refine ⟨z.1,?_⟩
  intro eq
  have p := (z.2 eq).map (Corners.flip n)
  change ((Y.map (Corners.flip n)).map (Corners.flip n)).Perm _ at p
  rw [twice _ hy] at p
  exact p

theorem cancel {A B C D U V : Cells} (f : Cell → Nat)
    (h : ((A++U++B).map f).Perm ((C++V++D).map f))
    (ac : A.Perm C) (bd : B.Perm D) :
    (U.map f).Perm (V.map f) := by
  apply List.perm_iff_count.mpr
  intro i
  have t := h.count_eq i
  simp only [List.map_append,List.count_append] at t
  rw [(ac.map f).count_eq,(bd.map f).count_eq] at t
  omega

theorem uniqueQ (p a b : Nat) (ha : a≤2) (hb : b≤2)
    (R : Cells) (hR : PermBoard (N p a b) R)
    (d : (Diag R).Perm (Diag (cells true p a b))) :
    R.Perm (cells true p a b) := by
  let n := N p a b
  let L := lo true a
  let M := mid true p a
  let G := hi true n b
  have hQ : PermBoard n (L++M++G) := byBox true p a b ha hb
  obtain ⟨S,pr,ds⟩ := reorder _ R d
  have hs : PermBoard n S := ⟨(pr.map _).symm.trans hR.1,(pr.map _).symm.trans hR.2⟩
  change S.map label=(L++M++G).map label at ds
  rw [List.map_append,List.map_append] at ds
  obtain ⟨U,Y,es,du,dy⟩ := List.map_eq_append_iff.mp ds
  obtain ⟨X,Z,eu,dx,dz⟩ := List.map_eq_append_iff.mp du
  subst S; subst U
  have sb := boardOf hs
  have leftB := sub sb (List.sublist_append_left _ _)
  have xB := sub leftB (List.sublist_append_left _ _)
  have zB := sub leftB (List.sublist_append_right _ _)
  have yB := sub sb (List.sublist_append_right _ _)
  have fx := edgeFacts ha X xB dx
  have fy := highFacts (p+4) a b (by omega) ha hb Y yB dy
  have midScore := middle ha Z zB (by
    intro e he
    have t : label e ∈ M.map label := dz ▸ (show label e ∈ Z.map label from List.mem_map.mpr ⟨_,he,rfl⟩)
    obtain ⟨j,hj,w⟩ := List.mem_map.mp t
    rw [← w];exact (links p a j hj).1.1)
  have cnt : score a (X++Z++Y)=4*(p+4)+extra a+extra b := by
    unfold score
    rw [per a hs.1,per a hs.2,← Nat.two_mul]
    exact total (p+4) a b ha hb
  have lx : X.length=4+a := by
    have e := congrArg List.length dx
    have : a=0 ∨ a=1 ∨ a=2 := by omega
    unfold L at e
    rcases this with rfl|rfl|rfl <;> simpa [lo] using e
  have ly : Y.length=4+b := by
    have e := congrArg List.length dy
    have : b=0 ∨ b=1 ∨ b=2 := by omega
    unfold G hi at e
    rcases this with rfl|rfl|rfl <;> simpa [lo] using e
  have sum := hs.1.length_eq
  simp only [List.length_map,List.length_range',List.length_append,n,N] at sum
  rw [score_app,score_app,midScore] at cnt
  have t1 := fx.1
  have t2 := fy.1
  have px : X.Perm L := fx.2 (by omega)
  have py : Y.Perm G := fy.2 (by omega)
  have qm := sub (sub (boardOf hQ) (List.sublist_append_left _ _)) (List.sublist_append_right _ _)
  have r := cancel Prod.fst (hs.1.trans hQ.1.symm) px py
  have c := cancel Prod.snd (hs.2.trans hQ.2.symm) px py
  have pz : Z.Perm M := byMiddle qm.2.1 zB.2.1 r c dz
  exact pr.trans ((px.append pz).append py)

/-- The minus profile determines the underlying permutation, up to
    the enumeration order of its cells. No mixture hypothesis is needed. -/
theorem minusProfile (m a b : Nat) (hm : 4≤m) (ha : a≤2) (hb : b≤2)
    (R : Cells) (hR : PermBoard (4*m+a+b) R)
    (h : ∀ i, (Diag R).count i + offset (4*m+a+b) a b true (hit i) =
       (Primitive.sorted m a b).count i + offset (4*m+a+b) a b false (hit i)) :
    R.Perm (cells true (m-4) a b) := by
  obtain ⟨p,hp⟩ := Nat.le.dest hm
  rw [Nat.add_comm] at hp
  subst m
  rw [show p+4-4=p by omega]
  apply uniqueQ p a b ha hb R hR
  apply List.perm_iff_count.mpr
  intro i
  have eq := ((byFour p a b ha hb).2.2.2 i).2
  unfold N at eq
  exact Nat.add_right_cancel ((h i).trans eq.symm)

#print axioms Anchor.uniqueQ
#print axioms Anchor.minusProfile
end Anchor
