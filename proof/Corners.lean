import Std
/- Michael S. Moniz | S.A.I.L. | Return 07
   The integral obstruction in all four residue classes.
   No fractional, positivity or enumeration claims are inferred from it. -/
namespace Corners
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384
abbrev Cell := Nat × Nat
def label (x : Cell) := x.1+x.2-1
def corner (a : Nat) : List Nat :=
  match a with
  | 0 => [4,5,5,5]
  | 1 => [5,5,6,6,6]
  | _ => [6,6,6,7,7,7]
def extra (a : Nat) := if a=0 then 0 else 2
def mark (a i : Nat) := if (i+4-a)%4 < 2 then 1 else 0
def tot (a : Nat) : List Nat → Nat
  | [] => 0
  | i::xs => mark a i + tot a xs
def score (a : Nat) (xs : List Cell) :=
  tot a (xs.map Prod.fst) + tot a (xs.map Prod.snd)
def Board (n : Nat) (xs : List Cell) : Prop :=
  (∀ x ∈ xs, (1 ≤ x.1 ∧ x.1 ≤ n) ∧ (1 ≤ x.2 ∧ x.2 ≤ n)) ∧
    (xs.map Prod.fst).Nodup ∧ (xs.map Prod.snd).Nodup

theorem sub {n : Nat} {xs ys : List Cell} (h : Board n xs) (q : ys.Sublist xs) :
    Board n ys := ⟨fun x hx => h.1 x (q.subset hx),h.2.1.sublist (q.map _),h.2.2.sublist (q.map _)⟩

theorem per (a : Nat) {xs ys : List Nat} (h : xs.Perm ys) : tot a xs = tot a ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [tot,ih]
  | swap => simp only [tot]; omega
  | trans _ _ h k => exact h.trans k

theorem score_cons (a : Nat) (x : Cell) (xs : List Cell) :
    score a (x::xs) = mark a x.1 + mark a x.2 + score a xs := by
  simp only [score,List.map_cons,tot]; omega
theorem score_app (a : Nat) (xs ys : List Cell) :
    score a (xs++ys) = score a xs + score a ys := by
  induction xs with
  | nil => simp [score,tot]
  | cons x xs ih => rw [List.cons_append,score_cons,score_cons,ih]; omega

theorem reorder (ls : List Nat) (xs : List Cell) (h : (xs.map label).Perm ls) :
    ∃ ys, xs.Perm ys ∧ ys.map label = ls := by
  induction ls generalizing xs with
  | nil => exact ⟨xs,List.Perm.refl _,h.eq_nil⟩
  | cons l ls ih =>
    have hl := h.mem_iff.mpr List.mem_cons_self
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hl
    have hp := List.perm_cons_erase hx
    have hq := (hp.map label).symm.trans h
    rw [List.map_cons,he] at hq
    obtain ⟨ys,hy,hz⟩ := ih _ hq.cons_inv
    exact ⟨x::ys,hp.trans (hy.cons x),by rw [List.map_cons,he,hz]⟩

/-- Try every row on each antidiagonal, pruning repeated rows or columns. -/
def test (a target : Nat) : List Nat → List Nat → List Nat → Nat → Bool
  | [], _, _, acc => acc == target
  | l::ls, rr, cc, acc =>
    (List.range l).all fun i =>
      decide (i+1 ∈ rr) || decide (l-i ∈ cc) ||
        test a target ls ((i+1)::rr) ((l-i)::cc) (acc+mark a (i+1)+mark a (l-i))

theorem tested {n a t : Nat} (xs : List Cell) (h : Board n xs)
    (rr cc : List Nat) (acc : Nat)
    (dr : ∀ x ∈ xs, x.1 ∉ rr) (dc : ∀ x ∈ xs, x.2 ∉ cc)
    (check : test a t (xs.map label) rr cc acc = true) :
    acc + score a xs = t := by
  induction xs generalizing rr cc acc with
  | nil => simpa [test,score,tot] using check
  | cons x xs ih =>
    obtain ⟨⟨hx,_⟩,⟨hy,_⟩⟩ := h.1 x (by simp)
    have hi : x.1 - 1 < label x := by unfold label; omega
    rw [List.map_cons,test,List.all_eq_true] at check
    have q := check (x.1-1) (List.mem_range.mpr hi)
    have er := dr x (by simp)
    have ec := dc x (by simp)
    rw [show x.1-1+1=x.1 by omega,show label x-(x.1-1)=x.2 by unfold label; omega] at q
    simp [er,ec] at q
    have r := List.nodup_cons.mp h.2.1
    have c := List.nodup_cons.mp h.2.2
    have tail : Board n xs := ⟨fun y hy => h.1 y (by simp [hy]),r.2,c.2⟩
    have nr : ∀ y ∈ xs, y.1 ∉ x.1::rr := by
      intro y hy e
      rcases List.mem_cons.mp e with e|e
      · exact r.1 (List.mem_map.mpr ⟨y,hy,e⟩)
      · exact dr y (by simp [hy]) e
    have nc : ∀ y ∈ xs, y.2 ∉ x.2::cc := by
      intro y hy e
      rcases List.mem_cons.mp e with e|e
      · exact c.1 (List.mem_map.mpr ⟨y,hy,e⟩)
      · exact dc y (by simp [hy]) e
    have z := ih tail _ _ _ nr nc q
    rw [score_cons]; omega

theorem check_corner (a : Nat) (ha : a ≤ 2) :
    test a (5+extra a) (corner a) [] [] 0 = true := by
  have : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases this with rfl|rfl|rfl <;> decide +kernel

theorem low {n a : Nat} (ha : a ≤ 2) (xs : List Cell)
    (h : Board n xs) (he : xs.map label = corner a) :
    score a xs = 5+extra a := by
  have z := check_corner a ha
  rw [← he] at z
  simpa using tested xs h [] [] 0 (by simp) (by simp) z

def flip (n : Nat) (x : Cell) : Cell := (n+1-x.1,n+1-x.2)
def opp (n l : Nat) := 2*n-l

theorem fboard {n : Nat} {xs : List Cell} (h : Board n xs) :
    Board n (xs.map (flip n)) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have := h.1 y hy
    simp only [flip]; omega
  · unfold List.Nodup
    rw [List.pairwise_map,List.pairwise_map]
    have p := List.pairwise_map.mp h.2.1
    refine p.imp_of_mem ?_
    intro x y hx hy ne
    have xx := h.1 x hx
    have yy := h.1 y hy
    simp only [flip]; omega
  · unfold List.Nodup
    rw [List.pairwise_map,List.pairwise_map]
    have p := List.pairwise_map.mp h.2.2
    refine p.imp_of_mem ?_
    intro x y hx hy ne
    have xx := h.1 x hx
    have yy := h.1 y hy
    simp only [flip]; omega

theorem refl_mark (m a b i : Nat) (ha : a ≤ 2) (hb : b ≤ 2)
    (hi : 1 ≤ i) (hi' : i ≤ 4*m+a+b) :
    mark b (4*m+a+b+1-i) = mark a i := by
  unfold mark
  split <;> split <;> omega

theorem refl_score (m a b : Nat) (ha : a ≤ 2) (hb : b ≤ 2)
    (xs : List Cell) (h : Board (4*m+a+b) xs) :
    score b (xs.map (flip (4*m+a+b))) = score a xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := h.1 x (by simp)
    have subh : Board (4*m+a+b) xs := ⟨fun y hy => h.1 y (by simp [hy]),
       (List.nodup_cons.mp h.2.1).2,(List.nodup_cons.mp h.2.2).2⟩
    rw [List.map_cons,score_cons,score_cons,ih subh]
    simp only [flip,refl_mark m a b _ ha hb hx hx',refl_mark m a b _ ha hb hy hy']

theorem high (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (xs : List Cell) (h : Board (4*m+a+b) xs)
    (lab : xs.map label = (corner b).map (opp (4*m+a+b))) :
    score a xs = 5+extra b := by
  let n := 4*m+a+b
  rw [← refl_score m a b ha hb xs h]
  apply low hb _ (fboard h)
  have equ : (xs.map (flip n)).map label = (xs.map label).map (opp n) := by
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro x hx
    have p := h.1 x hx
    simp only [Function.comp_apply,flip,label,opp,n]
    omega
  change (xs.map (flip n)).map label = corner b
  rw [equ,lab]
  have size : ∀ i ∈ corner b, i ≤ 2*n := by
    have : b=0 ∨ b=1 ∨ b=2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [corner,n] <;> omega
  rw [List.map_map]
  conv => rhs; rw [← List.map_id (corner b)]
  apply List.map_congr_left
  intro i hi
  have := size i hi
  simp only [Function.comp_apply,opp,id_eq,n] at *
  omega

theorem middle {a n : Nat} (ha : a ≤ 2) (xs : List Cell) (h : Board n xs)
    (hm : ∀ x ∈ xs, label x % 4 = (2+2*a)%4) : score a xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail : Board n xs := ⟨fun y hy => h.1 y (by simp [hy]),
      (List.nodup_cons.mp h.2.1).2,(List.nodup_cons.mp h.2.2).2⟩
    have k := hm x (by simp)
    have j := h.1 x (by simp)
    have one : mark a x.1 + mark a x.2 = 1 := by
      unfold label at k
      unfold mark
      split <;> split <;> omega
    rw [score_cons,one,ih tail (fun y hy => hm y (by simp [hy])),List.length_cons,Nat.add_comm]

theorem total (m a b : Nat) (ha : a ≤ 2) (hb : b ≤ 2) :
    2 * tot a (List.range' 1 (4*m+a+b)) = 4*m + extra a + extra b := by
  suffices ∀ k, 2 * tot a (List.range' 1 (a+b+4*k)) = 4*k+extra a+extra b by
    rw [show 4*m+a+b = a+b+4*m by omega]
    exact this m
  intro k
  induction k with
  | zero =>
    have haa : a=0 ∨ a=1 ∨ a=2 := by omega
    have hbb : b=0 ∨ b=1 ∨ b=2 := by omega
    rcases haa with rfl|rfl|rfl <;> rcases hbb with rfl|rfl|rfl <;> decide +kernel
  | succ k ih =>
    have same : ∀ t s : Nat, tot a (List.range' (s+4) t) = tot a (List.range' s t) := by
      intro t
      induction t with
      | zero => intro s; rfl
      | succ t ht =>
        intro s
        rw [List.range'_succ,List.range'_succ,tot,tot,show s+4+1=s+1+4 by omega,ht]
        have : mark a (s+4) = mark a s := by unfold mark; split <;> split <;> omega
        rw [this]
    have four : mark a 1+mark a 2+mark a 3+mark a 4=2 := by
      have : a=0 ∨ a=1 ∨ a=2 := by omega
      rcases this with rfl|rfl|rfl <;> decide +kernel
    rw [show a+b+4*(k+1)=a+b+4*k+4 by omega,List.range'_succ,List.range'_succ,
        List.range'_succ,List.range'_succ]
    simp only [tot]
    have shift := same (a+b+4*k) 1
    change 2*(mark a 1+(mark a 2+(mark a 3+(mark a 4+tot a (List.range' (1+4) (a+b+4*k)))))) = _
    omega

theorem corner_size (a : Nat) (ha : a ≤ 2) : (corner a).length = 4+a := by
  have : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases this with rfl|rfl|rfl <;> rfl

def Realizable (n : Nat) (ls : List Nat) : Prop :=
  ∃ xs : List Cell, (xs.map Prod.fst).Perm (List.range' 1 n) ∧
    (xs.map Prod.snd).Perm (List.range' 1 n) ∧ (xs.map label).Perm ls

/-- The middle labels may vary freely in one residue class. -/
theorem obstruction (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (other : List Nat) (ho : ∀ l ∈ other, l%4=(2+2*a)%4) :
    ¬ Realizable (4*m+a+b) (corner a ++ ((corner b).map (opp (4*m+a+b)) ++ other)) := by
  rintro ⟨old,r,c,l⟩
  obtain ⟨xs,hp,he⟩ := reorder _ _ l
  have r1 := (hp.map Prod.fst).symm.trans r
  have c1 := (hp.map Prod.snd).symm.trans c
  have h : Board (4*m+a+b) xs := by
    refine ⟨?_,r1.nodup_iff.mpr (List.nodup_range' 1),c1.nodup_iff.mpr (List.nodup_range' 1)⟩
    intro x hx
    obtain ⟨i,hi,hi'⟩ := List.mem_range'.mp (r1.mem_iff.mp (List.mem_map.mpr ⟨x,hx,rfl⟩))
    obtain ⟨j,hj,hj'⟩ := List.mem_range'.mp (c1.mem_iff.mp (List.mem_map.mpr ⟨x,hx,rfl⟩))
    omega
  have sc : score a xs = 4*m+extra a+extra b := by
    unfold score
    rw [per a r1,per a c1,← Nat.two_mul,total m a b ha hb]
  have len := r1.length_eq
  simp only [List.length_map,List.length_range'] at len
  obtain ⟨ys,tail,hxs,hy,ht⟩ := List.map_eq_append_iff.mp he
  obtain ⟨zs,ws,htail,hz,hw⟩ := List.map_eq_append_iff.mp ht
  subst xs
  subst tail
  have hlo := sub h (List.sublist_append_left _ _)
  have hrest := sub h (List.sublist_append_right _ _)
  have hhi := sub hrest (List.sublist_append_left _ _)
  have hmi := sub hrest (List.sublist_append_right _ _)
  have v1 := low ha ys hlo hy
  have v2 := high m a b hm ha hb zs hhi hz
  have v3 := middle ha ws hmi (by
    intro x hx
    apply ho
    rw [← hw]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩)
  have n1 := congrArg List.length hy
  have n2 := congrArg List.length hz
  simp only [List.length_map,corner_size a ha,corner_size b hb] at n1 n2
  simp only [List.length_append] at len
  rw [score_app,score_app,v1,v2,v3] at sc
  omega

def center (m a : Nat) : List Nat :=
  ((List.range' 2 (2*m-4)).flatMap (fun t => [4*t+2+2*a,4*t+2+2*a]))

theorem family (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) :
    ¬ Realizable (4*m+a+b)
      (corner a ++ ((corner b).map (opp (4*m+a+b)) ++ center m a)) := by
  apply obstruction m a b hm ha hb
  intro l hl
  obtain ⟨t,_,h⟩ := List.mem_flatMap.mp hl
  change l ∈ [4*t+2+2*a,4*t+2+2*a] at h
  simp at h
  subst l
  rw [Nat.add_assoc, Nat.mul_add_mod]

#print axioms Corners.check_corner
#print axioms Corners.obstruction
#print axioms Corners.family
end Corners
