import Mathlib.Data.NNReal.Basic
import Scaled

/- Candidate for external replay only. This file is outside the Std build. -/
open scoped NNReal
namespace OFConcrete
open Weighted Midpoint Corners Nearest Eighths Mixtures

local instance nnWeights : Weighted.Cone ℝ≥0 where
  assoc := fun a b c => add_assoc a b c
  comm := fun a b => add_comm a b
  left := fun a => zero_add a
  cancel := fun _ _ _ h => add_left_cancel h
  conical := by
    intro a b h
    have h0 : (0 : ℝ≥0) ≤ b := bot_le
    have h1 : a ≤ a+b := le_add_of_nonneg_right h0
    rw [h] at h1
    exact le_antisymm h1 bot_le

theorem nearestReal (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (ts : Weighted.TermsW ℝ≥0)
    (h : Weighted.MixW (4*m+a+b) (Primitive.sorted m a b) ts)
    (r : ℝ≥0 × Cells) (hr : r ∈ ts) (hp : 0 < r.1)
    (tr : Trade (Primitive.sorted m a b) (Diag r.2) 2) :
    (Diag r.2).Perm (Diag (cells false (m-4) a b)) ∨
    r.2.Perm (cells true (m-4) a b) :=
  Weighted.nearestParticipant m a b hm ha hb ts h r hr (ne_of_gt hp) tr

theorem halfReal (m a b : Nat) (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (ts : Weighted.TermsW ℝ≥0)
    (h : Weighted.MixW (4*m+a+b) (Primitive.sorted m a b) ts)
    (norm : Weighted.total ts = 1)
    (near : ∀ r ∈ ts, 0 < r.1 → Trade (Primitive.sorted m a b) (Diag r.2) 2) :
    Weighted.lin ts (isQ (cells true (m-4) a b)) = (1 : ℝ≥0)/2 := by
  have aux := Weighted.halfWeight m a b hm ha hb ts h
    (fun r hr hn => near r hr (lt_of_le_of_ne (show 0 ≤ r.1 from bot_le) (Ne.symm hn)))
  rw [norm] at aux
  apply (eq_div_iff (two_ne_zero : (2 : ℝ≥0) ≠ 0)).2
  rw [mul_two]
  exact aux

#print axioms OFConcrete.nearestReal
#print axioms OFConcrete.halfReal
end OFConcrete
