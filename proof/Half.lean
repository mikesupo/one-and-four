import Mixtures
/- S.A.I.L. | Michael S. Moniz | Return 17. Mass of the unique board. -/
namespace Mixtures
open Midpoint Corners Rigid Nearest Eighths Anchor

noncomputable def isQ (Q R : Cells) : Nat := by
  classical
  exact if R.Perm Q then 1 else 0

private theorem sumIdentity (ts : Terms) (g i : Cells → Nat) (n : Nat)
    (h : ∀ r ∈ ts, 0 < r.1 → g r.2 + 1 = n + 2 * i r.2) :
    weighted ts g + weight ts = weight ts * n + 2 * weighted ts i := by
  induction ts with
  | nil => simp [weighted,weight]
  | cons r rs ih =>
    have u := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have w : r.1 * g r.2 + r.1 = r.1 * n + 2 * (r.1 * i r.2) := by
      by_cases hz : r.1 = 0
      · simp [hz]
      have e := congrArg (fun z => r.1*z) (h r List.mem_cons_self (by omega))
      simp only [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm r.1 2] at e
      exact e
    change r.1 * g r.2 + weighted rs g + (r.1 + weight rs) =
      (r.1 + weight rs) * n + 2 * (r.1 * i r.2 + weighted rs i)
    rw [Nat.add_mul]
    omega

/-- If every positive term is two replacements away, twice the combined
    weight of all copies of the unique minus board equals the total weight. -/
theorem halfWeight (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (ts : Terms) (h : Mix (4*m+a+b) (Primitive.sorted m a b) ts)
    (near : ∀ r ∈ ts, 0 < r.1 → Trade (Primitive.sorted m a b) (Diag r.2) 2) :
    2 * weighted ts (isQ (cells true (m-4) a b)) = weight ts := by
  classical
  have hf := (byFour (m-4) a b ha hb).2.2.2 (4+a)
  unfold N at hf
  rw [show m-4+4=m by omega] at hf
  have e1 : 5+a ≠ 4+a := by omega
  have e2 : 2*(4*m+a+b)-(4+b) ≠ 4+a := by omega
  have e3 : 2*(4*m+a+b)-(5+b) ≠ 4+a := by omega
  simp [offset,minus,opp,hit,e1,e2,e3] at hf
  let g := fun R => (Diag R).count (4+a)
  have point : ∀ r ∈ ts, 0 < r.1 →
      g r.2 + 1 = (Primitive.sorted m a b).count (4+a) +
        2 * isQ (cells true (m-4) a b) r.2 := by
    intro r hr hp
    unfold g isQ
    split
    · next eq =>
        have z : (Diag r.2).Perm (Diag (cells true (m-4) a b)) := eq.map label
        rw [z.count_eq]
        omega
    · next ne =>
        have z := (nearestParticipant m a b hm ha hb ts h r hr hp (near r hr hp)).resolve_right ne
        rw [z.count_eq]
        omega
  have w := sumIdentity ts g _ _ point
  unfold g at w
  rw [h.2 (4+a)] at w
  omega

#print axioms Mixtures.halfWeight
end Mixtures
