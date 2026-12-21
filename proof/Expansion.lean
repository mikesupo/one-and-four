import Std

/- S.A.I.L. | One and four | Michael S. Moniz
   Appendix B. A monomial is a list of variable indices, with repeats.
   A polynomial is an expansion with one entry per choice, including ties. -/
namespace Expansion
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
abbrev Row := List Nat
abbrev Poly := List Row

def orders : Nat → Row → Poly
  | 0,_ => [[]]
  | d+1,xs => xs.flatMap fun x => (orders d (xs.erase x)).map (List.cons x)

private theorem consCount (x y : Nat) (ys : Row) (zs : Poly) :
    ((zs.map (List.cons x)).count (y::ys)) =
      if x=y then zs.count ys else 0 := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    by_cases h : x=y
    · subst x
      simp [List.count_cons,ih]
    · simp [List.count_cons,h,ih]

private theorem oneHead (f : Nat → Poly) (xs : Row) (y : Nat) (ys : Row) (hn : xs.Nodup) :
    (xs.flatMap fun x => (f x).map (List.cons x)).count (y::ys) =
      if y ∈ xs then (f y).count ys else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ne,hnd⟩ := List.nodup_cons.mp hn
    rw [List.flatMap_cons,List.count_append,consCount,ih hnd]
    by_cases he : x=y
    · subst x; simp [ne]
    · simp [he,Ne.symm he]

/-- Every bijection is generated exactly once, before combining monomials. -/
theorem exactlyOnce (d : Nat) (xs ys : Row) (hl : xs.length = d) (hn : xs.Nodup) :
    (orders d xs).count ys = if ys.Perm xs then 1 else 0 := by
  induction d generalizing xs ys with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp hl
    subst xs
    cases ys <;> simp [orders,List.count_cons]
  | succ d ih =>
    cases ys with
    | nil =>
      have e : [] ∉ orders (d+1) xs := by simp [orders]
      have h : ¬ ([] : Row).Perm xs := by
        intro p
        have q := p.length_eq
        simp [hl] at q
      rw [List.count_eq_zero_of_not_mem e,if_neg h]
    | cons y ys =>
      rw [orders,oneHead _ _ _ _ hn]
      by_cases e : y ∈ xs
      · have eq : (y :: ys).Perm xs ↔ ys.Perm (xs.erase y) := by
          have p := List.perm_cons_erase e
          exact ⟨fun q => (q.trans p).cons_inv,fun q => (q.cons y).trans p.symm⟩
        simp only [if_pos e,eq]
        exact ih (xs.erase y) ys (by rw [List.length_erase_of_mem e,hl]; omega) (hn.erase y)
      · have h : ¬ (y :: ys).Perm xs := fun p => e (p.mem_iff.mp List.mem_cons_self)
        rw [if_neg e,if_neg h]

theorem omitted (d k : Nat) (hk : k ≤ d) (ys : Row) :
    (orders d ((List.range (d+1)).erase k)).count ys =
    if ys.Perm ((List.range (d+1)).erase k) then 1 else 0 := by
  apply exactlyOnce
  · rw [List.length_erase_of_mem (List.mem_range.mpr (by omega)),List.length_range]
    omega
  · exact List.nodup_range.erase _

def F (d k : Nat) : Poly :=
  (orders d ((List.range (d+1)).erase k)).map fun f =>
    List.zipWith (· + ·) (List.range d) f
def product (P Q : Poly) := P.flatMap fun p => Q.map (fun q => p++q)
def J (d : Nat) := product (F d 0) (F d 1)
def star (d : Nat) (P : Poly) := P.map fun p => p.map (fun i => 2*d-1-i)
def good (d : Nat) (p : Row) := (List.range (2*d)).all (fun i => p.count i == 2)
def coeff (d : Nat) := ((product (J d) (star d (J d))).filter (good d)).length

/-- Coefficients for m=4,5,6. The global board bijection is separate. -/
theorem firstThree : coeff 1 = 1 ∧ coeff 2 = 3 ∧ coeff 3 = 14 := by
  decide +kernel

#print axioms Expansion.omitted
#print axioms Expansion.firstThree
end Expansion
