import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ClaudeNNReal
import Tight
import Squares
import CornersRank
import ClaudeBridge

/- Claude | S.A.I.L. Return 22 | One and four, Supplement 02, real specializations.
   Lean 4.19.0, Mathlib v4.19.0 (c44e0c8). The supplied modules are imported unchanged.
   (1) Tight.tight with the cone ClaudeNNReal.nnCone, the mixture written as real sums
       through ClaudeNNReal.mixW_real; also for nonnegative real weights.
   (2) Squares.Cancellation and CornersRank.Laws instances for ℝ.
   (3) CornersRank.normalized and Squares.full restated at ℝ and proved by the supplied
       theorems, with no hypothesis added; seedReal gives the converse equations at ℝ.
   (4) ClaudeBridge.kExact at ℝ and at ℤ (kExactReal, kExactInt). -/
open scoped NNReal
namespace ClaudeReal22
open Weighted Midpoint Corners Tight

/-- Tight.tight at nonnegative real masses: the hypotheses are the PermBoard condition and
    the label balance as an equation of real sums. -/
theorem tightNN {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (ts : TermsW ℝ≥0) (perm : ∀ r ∈ ts, PermBoard (4*m+a+b) r.2)
    (bal : ∀ i, (ts.map fun r => (((Diag r.2).count i : ℕ) : ℝ) * (r.1 : ℝ)).sum =
        (ts.map fun r => (r.1 : ℝ)).sum * ((Primitive.sorted m a b).count i : ℝ))
    (r : ℝ≥0 × Cells) (hr : r ∈ ts) (hp : r.1 ≠ 0) (e : Cell) (he : e ∈ r.2) :
    fees m a e = price m a (label e) ∧ InH m a b e :=
  tight hm ha hb ((ClaudeNNReal.mixW_real _ _ ts).mpr ⟨perm, bal⟩) r hr hp e he

/-- The same for real weights that are only assumed nonnegative. -/
theorem tightReal {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (ts : List (ℝ × Cells)) (nonneg : ∀ r ∈ ts, 0 ≤ r.1)
    (perm : ∀ r ∈ ts, PermBoard (4*m+a+b) r.2)
    (bal : ∀ i, (ts.map fun r => (((Diag r.2).count i : ℕ) : ℝ) * r.1).sum =
        (ts.map fun r => r.1).sum * ((Primitive.sorted m a b).count i : ℝ))
    (r : ℝ × Cells) (hr : r ∈ ts) (hp : 0 < r.1) (e : Cell) (he : e ∈ r.2) :
    fees m a e = price m a (label e) ∧ InH m a b e := by
  let ns : TermsW ℝ≥0 := ts.map fun r => (r.1.toNNReal, r.2)
  have c1 : ∀ i, (ns.map fun r => (((Diag r.2).count i : ℕ) : ℝ) * (r.1 : ℝ)) =
      ts.map fun r => (((Diag r.2).count i : ℕ) : ℝ) * r.1 := by
    intro i
    simp only [ns, List.map_map]
    apply List.map_congr_left
    intro x hx
    simp [Real.coe_toNNReal _ (nonneg x hx)]
  have c2 : (ns.map fun r => (r.1 : ℝ)) = ts.map fun r => r.1 := by
    simp only [ns, List.map_map]
    apply List.map_congr_left
    intro x hx
    simp [Real.coe_toNNReal _ (nonneg x hx)]
  refine tightNN hm ha hb ns ?_ ?_ (r.1.toNNReal, r.2) (List.mem_map.mpr ⟨r, hr, rfl⟩) ?_ e he
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact perm y hy
  · intro i
    rw [c1, c2]
    exact bal i
  · intro z
    have := Real.toNNReal_eq_zero.mp z
    linarith

instance cancelReal : Squares.Cancellation ℝ where
  left := fun _ _ _ h => add_left_cancel h
  right := fun _ _ _ h => add_right_cancel h

instance lawsReal : CornersRank.Laws ℝ where
  shift := fun _ _ _ => by ring
  four := fun _ _ h => by linarith
  zeroL := zero_add
  zeroR := add_zero

/-- CornersRank.normalized with T = ℝ. The statement is copied unchanged; the proof is the
    supplied theorem, so no hypothesis is added at the reals. -/
theorem normalizedReal {m a b : Nat} (hm : 4 ≤ m)
    {A B C D W : Nat → ℝ} {L U : Int → ℝ} {β γ p q : ℝ}
    (lo : ∀ i : Int, 1-(a : Int) ≤ i → i ≤ 5 → L i = 0)
    (high : CornersRank.TwoLabels b U p q)
    (seed : Squares.Seed m A B W) (reflSeed : Squares.Seed m C D (Squares.back m W))
    (l1 : L 1 + B 2 = β) (l5 : L 5 + B 1 = β)
    (r1 : U 1 + D 2 = γ) (r5 : U 5 + D 1 = γ)
    (extra : L 4 + D (m-2) = β) :
    (∀ t, 3 ≤ t → t ≤ 2*m-4 → W t = W 3) ∧
    (∀ j, 1 ≤ j → j ≤ m-2 → B j = β ∧ D j = β) ∧
    (∀ i, 2 ≤ i → i ≤ m-2 → A i = A 2 ∧ C i = A 2) ∧
    (∀ i : Int, 1-(b : Int) ≤ i → i ≤ 5 → U i = U 1) ∧
    A 2 + β = W 3 ∧ γ = U 1 + β ∧ p = U 1 + U 1 ∧ q = U 1 + U 1 :=
  CornersRank.normalized hm lo high seed reflSeed l1 l5 r1 r5 extra

theorem fullReal {m : Nat} (hm : 4 ≤ m) {A B C D W : Nat → ℝ}
    (s : Squares.Seed m A B W) (r : Squares.Seed m C D (Squares.back m W))
    (b : B 1 = B 2) (i j : Nat) (hi : 2 ≤ i) (ui : i ≤ m-2) (hj : 1 ≤ j) (uj : j ≤ m-2) :
    A i + B j = W (i+j) ∧ C i + D j = W (2*m-1-(i+j)) ∧
    A i = A 2 ∧ B j = B 1 ∧ C i = C 2 ∧ D j = D 1 :=
  Squares.full hm s r b i j hi ui hj uj

/-- The converse direction of the abstract equations at ℝ: any real β, γ and interior value
    give a seed and its reflection, and constant high-corner values give TwoLabels. -/
theorem seedReal (m : Nat) (α β γ : ℝ) :
    Squares.Seed m (fun _ => α) (fun _ => β) (fun _ => α+β) ∧
    Squares.Seed m (fun _ => α) (fun _ => β) (Squares.back m (fun _ => α+β)) ∧
    (∀ b : Nat, CornersRank.TwoLabels b (fun _ => γ) (γ+γ) (γ+γ)) :=
  ⟨⟨rfl,fun _ _ _ => rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩,
    ⟨rfl,fun _ _ _ => rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩,
    fun _ => ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩⟩

#print axioms ClaudeReal22.tightNN
#print axioms ClaudeReal22.tightReal
#print axioms ClaudeReal22.cancelReal
#print axioms ClaudeReal22.lawsReal
#print axioms ClaudeReal22.normalizedReal
#print axioms ClaudeReal22.fullReal
#print axioms ClaudeReal22.seedReal

/-- The bridge of ClaudeBridge at ℝ and at ℤ: the dependencies on K are exactly the
    five-parameter family. The ℤ case uses the Int instance of CornersRank.Laws. -/
theorem kExactReal {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (u w : Nat → ℝ) :
    (∀ e, ClaudeBridge.Kcell m a b e → ClaudeBridge.Holds u w e) ↔ ∃ α d β C Av : ℝ,
      (∀ i, 1 ≤ i → i ≤ 4*m+a+b → u i = ClaudeBridge.paramU m a α d β C Av i) ∧
      (∀ l, ClaudeBridge.HLabel m a b l → w l = ClaudeBridge.paramW m a b α d β C Av l) :=
  ClaudeBridge.kExact hm ha hb u w

theorem kExactInt {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (u w : Nat → Int) :
    (∀ e, ClaudeBridge.Kcell m a b e → ClaudeBridge.Holds u w e) ↔ ∃ α d β C Av : Int,
      (∀ i, 1 ≤ i → i ≤ 4*m+a+b → u i = ClaudeBridge.paramU m a α d β C Av i) ∧
      (∀ l, ClaudeBridge.HLabel m a b l → w l = ClaudeBridge.paramW m a b α d β C Av l) :=
  ClaudeBridge.kExact hm ha hb u w

#print axioms ClaudeReal22.kExactReal
#print axioms ClaudeReal22.kExactInt
end ClaudeReal22
