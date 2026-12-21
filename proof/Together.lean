import Weights
/- Michael S. Moniz | One and four | Supplement 05 | Astra.
   Pool a finite list of individual witnesses, then normalize only once.
   A witness may include zero terms, repetitions and unrelated cell orders. -/
namespace Together
open Corners Midpoint Weighted

variable {W P : Type} [Zero W] [Add W] [Cone W] {n : Nat} {z : List Nat}

private theorem shuffle (a b c d : W) :
    a + b + (c + d) = a + c + (b + d) := by
  rw [Cone.assoc, ← Cone.assoc b, Cone.comm b c, Cone.assoc c b, ← Cone.assoc]

theorem distribute (u v : W) (k : Nat) : times (u+v) k = times u k + times v k := by
  induction k with
  | zero => exact (Cone.left _).symm
  | succ k ih => simp only [times,ih]; exact shuffle _ _ _ _

theorem linAppend (ts us : TermsW W) (f : Cells → Nat) :
    lin (ts++us) f = lin ts f + lin us f := by
  induction ts with
  | nil => exact (Cone.left _).symm
  | cons r ts ih => simp only [List.cons_append,lin,ih,Cone.assoc]

theorem mixAppend {ts us : TermsW W} (h : MixW n z ts) (g : MixW n z us) :
    MixW n z (ts++us) := by
  constructor
  · intro r hr
    exact (List.mem_append.mp hr).elim (h.1 r) (g.1 r)
  · intro l
    have tot : total (ts++us) = total ts + total us := linAppend _ _ _
    rw [linAppend,tot,distribute,h.2,g.2]

def occurs (q : Cells) (ts : TermsW W) := ∃ r ∈ ts, r.2 = q ∧ r.1 ≠ 0

/-- The premises are supplied one permutation at a time by participates.
    No simultaneous choice of weights is assumed. -/
theorem pool (one : W) (B : P → Cells) (ps : List P)
    (each : ∀ p ∈ ps, ∃ ts : TermsW W, MixW n z ts ∧ total ts=one ∧ occurs (B p) ts) :
    ∃ ts : TermsW W, MixW n z ts ∧ total ts = times one ps.length ∧
      ∀ p ∈ ps, occurs (B p) ts := by
  induction ps with
  | nil =>
    refine ⟨[],⟨by simp,?_⟩,rfl,by simp⟩
    intro l
    exact (timesZero _).symm
  | cons p ps ih =>
    obtain ⟨u,hu,tu,ru,hru,eq,hn⟩ := each p List.mem_cons_self
    obtain ⟨v,hv,tv,hits⟩ := ih (fun q h => each q (List.mem_cons_of_mem _ h))
    refine ⟨v++u,mixAppend hv hu,?_,?_⟩
    · have tot : total (v++u) = total v + total u := linAppend _ _ _
      rw [tot,tv,tu,List.length_cons,times]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · exact ⟨ru,List.mem_append.mpr (Or.inr hru),eq,hn⟩
      · obtain ⟨r,hr,t,hp⟩ := hits q h
        exact ⟨r,List.mem_append.mpr (Or.inl hr),t,hp⟩

def reweight (g : W → W) (ts : TermsW W) : TermsW W := ts.map fun r => (g r.1,r.2)

omit [Cone W] in
theorem linear (g : W → W) (g0 : g 0=0) (add : ∀ u v, g (u+v)=g u+g v)
    (ts : TermsW W) (f : Cells → Nat) : lin (reweight g ts) f = g (lin ts f) := by
  have lt (u : W) (k : Nat) : times (g u) k = g (times u k) := by
    induction k with
    | zero => exact g0.symm
    | succ k ih => simp only [times,ih,add]
  induction ts with
  | nil => exact g0.symm
  | cons r ts ih =>
    simp only [reweight,List.map_cons,lin,lt,add] at *
    rw [ih]

theorem simultaneous (one : W) (B : P → Cells) (ps : List P)
    (each : ∀ p ∈ ps, ∃ ts : TermsW W, MixW n z ts ∧ total ts=one ∧ occurs (B p) ts)
    (g : W → W) (g0 : g 0=0) (add : ∀ u v, g (u+v)=g u+g v)
    (nz : ∀ u, u ≠ 0 → g u ≠ 0) (unit : g (times one ps.length) = one) :
    ∃ ts : TermsW W, MixW n z ts ∧ total ts=one ∧ ∀ p ∈ ps, occurs (B p) ts := by
  obtain ⟨ts,h,tot,hits⟩ := pool one B ps each
  have t : total (reweight g ts) = g (total ts) := linear g g0 add ts _
  refine ⟨reweight g ts,⟨?_,?_⟩,t.trans ((congrArg g tot).trans unit),?_⟩
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact h.1 q hq
  · intro l
    rw [linear g g0 add,h.2,t]
    generalize z.count l = k
    induction k with
    | zero => exact g0
    | succ k ih => simp only [times,add,ih]
  · intro p hp
    obtain ⟨r,hr,he,hn⟩ := hits p hp
    exact ⟨(g r.1,r.2),List.mem_map.mpr ⟨r,hr,rfl⟩,he,nz _ hn⟩

#print axioms Together.mixAppend
#print axioms Together.pool
#print axioms Together.linear
#print axioms Together.simultaneous
end Together
