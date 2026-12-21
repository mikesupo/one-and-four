import Mixtures
/- S.A.I.L. | Michael S. Moniz | Return 15.
   Independent transposes at opposite ends give four distinct P boards. -/
namespace Switch
open Corners Midpoint Eighths Nearest
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

def familyBit (a i : Nat) : Bool :=
  decide ((i+4-a)%4=1 ∨ (i+4-a)%4=2)
def side (p a i : Nat) : Bool :=
  if i≤a+5 then true else if a+4*p+12≤i then false else familyBit a i

def good (p a i : Nat) :=
  a+1≤i ∧ i≤a+4*p+16 ∧
    (i≤a+5 → i=a+1 ∨ i=a+5) ∧ (a+4*p+12≤i → i=a+4*p+12 ∨ i=a+4*p+16)

theorem bandBit (p a i : Nat) (g : good p a i) : side p a i=familyBit a i := by
  unfold side familyBit
  unfold good at g
  split
  · symm; apply decide_eq_true;omega
  · split
    · symm; apply decide_eq_false;omega
    · rfl

theorem band (p a : Nat) (e : Cell) (h : e ∈ mid false p a) :
    good p a e.1 ∧ good p a e.2 ∧ familyBit a e.1=familyBit a e.2 ∧
    10+2*a≤label e ∧ label e≤8*p+22+2*a := by
  induction p,a using mid.induct with
  | case1 a =>
    simp [mid,plus,p4] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [good,familyBit,label,Nat.add_assoc,show ∀ j : Nat, a+j-a=j from fun j => by omega] <;> omega
  | case2 a =>
    simp [mid,plus,p6] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [good,familyBit,label,Nat.add_assoc,show ∀ j : Nat, a+j-a=j from fun j => by omega] <;> omega
  | case3 p a ih =>
    rw [mid] at h
    rcases List.mem_append.mp h with h|h
    · simp [block,plus,stepP] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [good,familyBit,label,Nat.add_assoc,show ∀ j : Nat, a+j-a=j from fun j => by omega] <;> omega
    · obtain ⟨g,k,t,j,l⟩ := ih h
      have same : ∀ i, good p (a+8) i → familyBit a i=familyBit (a+8) i := by
        intro i gi;unfold good at gi
        have : (i+4-a)%4=(i+4-(a+8))%4 := by omega
        unfold familyBit;rw [this]
      rw [same _ g,same _ k,t]
      unfold good at *;simp only [true_and]; omega

def tag (s : Nat) : Cell := (5+s,1)
def oppTag (n s : Nat) : Cell := (n-(4+s),n)

theorem facts (p a b : Nat) (ha : a≤2) (hb : b≤2) :
    let R := cells false p a b
    let n := N p a b
    tag a ∈ R ∧ oppTag n b ∈ R ∧
    ∀ e ∈ R, side p a e.1=side p a e.2 ∧
      e≠(tag a).swap ∧ e≠(oppTag n b).swap := by
  have ha' : a=0 ∨ a=1 ∨ a=2 := by omega
  have hb' : b=0 ∨ b=1 ∨ b=2 := by omega
  refine ⟨?_,?_,?_⟩
  · apply List.mem_append.mpr;left;apply List.mem_append.mpr;left
    rcases ha' with rfl|rfl|rfl <;> decide
  · apply List.mem_append.mpr;right
    refine List.mem_map.mpr ⟨tag b,?_,?_⟩
    · rcases hb' with rfl|rfl|rfl <;> decide
    · simp [back,tag,oppTag,N];omega
  · intro e h
    simp only [cells,List.mem_append] at h
    rcases h with (h|h)|h
    · have low : e.1≤5+a ∧ e.2≤5+a ∧ e≠(tag a).swap := by
        rcases ha' with rfl|rfl|rfl <;> simp [lo] at h <;>
          rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have f : ∀ i, i≤5+a → side p a i=true := by
        intro i hi;rw [side,if_pos (by omega)]
      rw [f _ low.1,f _ low.2.1]
      refine ⟨rfl,low.2.2,?_⟩
      intro he;have v := congrArg Prod.fst he
      simp [oppTag,N] at v;omega
    · obtain ⟨g,k,t,j,l⟩ := band p a _ h
      rw [bandBit _ _ _ g,bandBit _ _ _ k,t]
      refine ⟨rfl,?_,?_⟩ <;> intro e' <;> subst e <;>
        simp [label,tag,oppTag,N] at j l <;> omega
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      have up : u.1≤5+b ∧ u.2≤5+b ∧ u≠(tag b).swap := by
        rcases hb' with rfl|rfl|rfl <;> simp [lo] at hu <;>
          rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have f : ∀ i, i≤5+b → side p a (back (N p a b) i)=false := by
        intro i hi;unfold side back N;rw [if_neg (by omega),if_pos (by omega)]
      refine ⟨(f _ up.1).trans (f _ up.2.1).symm,?_,?_⟩
      · simp [back,tag,N];omega
      · intro he
        have h1 := congrArg Prod.fst he
        have h2 := congrArg Prod.snd he
        simp [back,oppTag,N] at h1 h2
        apply up.2.2
        apply Prod.ext <;>simp [tag] <;>omega

def rotate (g : Nat → Bool) (R : Cells) :=
  R.filter (fun e => !g e.1) ++ (R.filter (fun e => g e.1)).map Prod.swap

theorem rotateOK (g : Nat → Bool) (R : Cells) {n : Nat} (h : PermBoard n R)
    (c : ∀ e ∈ R, g e.1=g e.2) :
    PermBoard n (rotate g R) ∧ (Diag (rotate g R)).Perm (Diag R) := by
  let A := R.filter (fun e => g e.1)
  let B := R.filter (fun e => !g e.1)
  have ab : (B++A).Perm R :=
    List.perm_append_comm.trans (List.filter_append_perm (fun e => g e.1) R)
  have fe : A = R.filter (g ∘ Prod.snd) := by
    apply List.filter_congr
    exact c
  have both : (A.map Prod.fst).Perm (A.map Prod.snd) := by
    have x : A.map Prod.fst = (R.map Prod.fst).filter g := List.filter_map.symm
    have y : A.map Prod.snd = (R.map Prod.snd).filter g := by
      rw [fe,List.filter_map]
    rw [x,y]
    exact (h.1.trans h.2.symm).filter _
  change PermBoard n (B++A.map Prod.swap) ∧ _
  refine ⟨⟨?_,?_⟩,?_⟩
  · have p := (ab.map Prod.fst).trans h.1
    rw [List.map_append] at p
    rw [List.map_append,List.map_map]
    exact (both.symm.append_left _).trans p
  · have p := (ab.map Prod.snd).trans h.2
    rw [List.map_append] at p
    rw [List.map_append,List.map_map]
    exact (both.append_left _).trans p
  · have eq : (A.map Prod.swap).map label=A.map label := by
      rw [List.map_map];apply List.map_congr_left
      intro e _; simp [label,Nat.add_comm]
    change ((B++A.map Prod.swap).map label).Perm _
    rw [List.map_append,eq,← List.map_append];exact ab.map _

theorem keep (g : Nat → Bool) (R : Cells) (e : Cell) (he : e∈R) (no : e.swap∉R) :
    e∈rotate g R ↔ g e.1=false := by
  rw [rotate,List.mem_append]
  constructor
  · rintro (h|h)
    · simpa using (List.mem_filter.mp h).2
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      exact False.elim (no (List.mem_filter.mp hd).1)
  · intro h
    exact Or.inl (List.mem_filter.mpr ⟨he,by simp [h]⟩)

def mix (p a b : Nat) (u v : Bool) :=
  rotate (fun i => if side p a i then u else v) (cells false p a b)

/-- Two independent bits yield four boards. Cell membership in the two
    tag positions reads the bits back, regardless of the order of the list. -/
theorem fourBoards (p a b : Nat) (ha : a≤2) (hb : b≤2) (u v : Bool) :
    PermBoard (N p a b) (mix p a b u v) ∧
    (Diag (mix p a b u v)).Perm (Diag (cells false p a b)) ∧
    (tag a ∈ mix p a b u v ↔ u=false) ∧
    (oppTag (N p a b) b ∈ mix p a b u v ↔ v=false) := by
  obtain ⟨lo,hi,f⟩ := facts p a b ha hb
  let g := fun i => if side p a i then u else v
  have h := rotateOK g _ (byBox false p a b ha hb)
    (fun e he => by unfold g; rw [(f e he).1])
  have x := keep g _ _ lo (fun h => (f _ h).2.1 rfl)
  have y := keep g _ _ hi (fun h => (f _ h).2.2 rfl)
  have xx : g (tag a).1=u := by
    have e : side p a (5+a)=true := by rw [side,if_pos (by omega)]
    simp [g,tag,e]
  have yy : g (oppTag (N p a b) b).1=v := by
    have e : side p a (N p a b-(4+b))=false := by
      unfold side N; rw [if_neg (by omega),if_pos (by omega)]
    simp [g,oppTag,e]
  rw [xx] at x
  rw [yy] at y
  exact ⟨h.1,h.2,x,y⟩

theorem distinct (p a b : Nat) (ha : a≤2) (hb : b≤2) (u v u' v' : Bool)
    (same : (mix p a b u v).Perm (mix p a b u' v')) : u=u' ∧ v=v' := by
  have s := fourBoards p a b ha hb u v
  have t := fourBoards p a b ha hb u' v'
  have x := s.2.2.1.symm.trans (same.mem_iff.trans t.2.2.1)
  have y := s.2.2.2.symm.trans (same.mem_iff.trans t.2.2.2)
  cases u <;> cases v <;> cases u' <;> cases v' <;> simp_all

theorem plusProfile (p a b : Nat) (ha : a≤2) (hb : b≤2) (u v : Bool) :
    Twin (N p a b) (Primitive.sorted (p+4) a b) (mix p a b u v) (cells true p a b) ∧
    Four (N p a b) a b (Primitive.sorted (p+4) a b) (mix p a b u v) (cells true p a b) := by
  obtain ⟨h,k,_⟩ := fourBoards p a b ha hb u v
  have t := average p a b ha hb
  have z := byFour p a b ha hb
  refine ⟨⟨h,t.2.1,?_⟩,z.1,z.2.1,z.2.2.1,?_⟩
  · intro i;rw [k.count_eq i];exact t.2.2 i
  · intro i;rw [k.count_eq i];exact z.2.2.2 i

#print axioms Switch.fourBoards
#print axioms Switch.distinct
#print axioms Switch.plusProfile
end Switch
