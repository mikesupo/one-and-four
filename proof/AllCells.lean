import SeedMatrix
import Tight
/- S.A.I.L. | One and four | Michael S. Moniz | Supplement 04, Astra
   A simultaneous correction on all directed cells of H.
   The transfer from Mathlib's span and the real instance are separate. -/
namespace AllCells
open Corners SeedMatrix
set_option autoImplicit false

theorem flip {m a b : Nat} (e : Cell) :
    Tight.InH m a b e.swap ↔ Tight.InH m a b e := by
  have lab : label e.swap = label e := by
    simp only [label,Prod.fst_swap,Prod.snd_swap]
    omega
  simp only [Tight.InH,lab,Prod.fst_swap,Prod.snd_swap]
  simp only [or_assoc,or_left_comm,or_comm]

variable {R I J : Type} [Zero R] [OfNat R 1] [LT R] [LE R] [Mul R] [Sub R]

/-- Elementary ordered scalar facts. No topology, matrices or span in these assumptions. -/
structure Rules (R : Type) [Zero R] [OfNat R 1] [LT R] [LE R] [Mul R] [Sub R] : Prop where
  one : (0:R) < 1
  irrefl : ¬ (0:R) < 0
  trans : ∀ {x y z : R}, x < y → y < z → x < z
  smaller : ∀ {x y : R}, 0 < x → 0 < y → ∃ t : R, 0 < t ∧ t < x ∧ t < y
  split : ∀ c : R, 0 < c ∨ c ≤ 0
  quotient : ∀ {x c : R}, 0 < x → 0 < c → ∃ d : R, 0 < d ∧ d*c=x
  mono : ∀ {t d c : R}, t < d → 0 < c → t*c < d*c
  nonpos : ∀ {t c : R}, 0 < t → c ≤ 0 → t*c ≤ 0
  lt : ∀ {x u : R}, 0 < x → u ≤ 0 → u < x
  positive : ∀ {x y : R}, y < x → 0 < x-y
  newCell : ∀ t : R, 0 - t*(0-1) = t
  unchanged : ∀ x t y : R, x - t*(y-y) = x

/-- All coordinates that start positive remain positive for one common step.
    The bound 1 is useful again when removing a permutation. -/
theorem small (h : Rules R) (xs : List I) (x c : I → R) :
    ∃ d : R, 0 < d ∧ d < 1 ∧
      ∀ i ∈ xs, 0 < x i → ∀ t : R, 0 < t → t < d → 0 < x i - t*c i := by
  induction xs with
  | nil =>
    obtain ⟨u,hu,hu',_⟩ := h.smaller h.one h.one
    exact ⟨u,hu,hu',by simp⟩
  | cons i is ih =>
    obtain ⟨d,hd,hd',rest⟩ := ih
    have atHead : ∃ e : R, 0 < e ∧ (0 < x i → ∀ t : R, 0 < t → t < e → 0 < x i - t*c i) := by
      by_cases hx : 0 < x i
      · rcases h.split (c i) with hc|hc
        · obtain ⟨e,he,eq⟩ := h.quotient hx hc
          refine ⟨e,he,fun _ _ _ ht => h.positive ?_⟩
          rw [← eq]
          exact h.mono ht hc
        · exact ⟨d,hd,fun _ _ ht _ => h.positive (h.lt hx (h.nonpos ht hc))⟩
      · exact ⟨d,hd,fun hh => (hx hh).elim⟩
    obtain ⟨e,he,head⟩ := atHead
    obtain ⟨u,hu,hud,hue⟩ := h.smaller hd he
    refine ⟨u,hu,h.trans hud hd',?_⟩
    intro j hj hx t ht htu
    rcases List.mem_cons.mp hj with rfl|hj
    · exact head hx t ht (h.trans htu hue)
    · exact rest j hj hx t ht (h.trans htu hud)

/-- Residual remains strictly positive after a small positive subtraction. -/
theorem residual (h : Rules R) (xs : List I) (cover : ∀ i, i ∈ xs)
    (x c : I → R) (hx : ∀ i, 0 < x i) :
    ∃ t : R, 0 < t ∧ t < 1 ∧ ∀ i, 0 < x i - t*c i := by
  obtain ⟨d,hd,hd',good⟩ := small h xs x c
  obtain ⟨t,ht,htd,_⟩ := h.smaller hd hd
  exact ⟨t,ht,h.trans htd hd',fun i => good i (cover i) (hx i) t ht htd⟩

/-- One linear-map identity, coordinate by coordinate. -/
def LinearStep (A : (I → R) → J → R) : Prop :=
  ∀ (x y u : I → R) (t : R) (j : J),
    A (fun i => x i - t*(y i-u i)) j = A x j - t*(A y j - A u j)

/-- y only needs to reproduce the aggregate column sum. No sign constraints
    on y, no splitting into pairs, no averaging and no missing-cell count. -/
theorem fill (h : Rules R) (xs : List I) (cover : ∀ i, i ∈ xs)
    (A : (I → R) → J → R) (lin : LinearStep A)
    (x y : I → R) (supp : ∀ i, 0 < x i ∨ (x i=0 ∧ y i=0))
    (eq : A y = A (fun _ => 1)) :
    ∃ t : R, 0 < t ∧ t < 1 ∧
      ∃ w : I → R, A w = A x ∧ (∀ i, 0 < w i) ∧ (∀ i, x i=0 → w i=t) := by
  let u : I → R := fun _ => 1
  let c := fun i => y i-u i
  obtain ⟨d,hd,hd',good⟩ := small h xs x c
  obtain ⟨t,ht,htd,_⟩ := h.smaller hd hd
  let w := fun i => x i - t*c i
  have missing (i : I) (hz : x i = 0) : w i = t := by
    have hy : y i = 0 := by
      rcases supp i with hp|hp
      · rw [hz] at hp
        exact False.elim ((show ¬ (0:R) < 0 from h.irrefl) hp)
      · exact hp.2
    simp only [w,c,u,hz,hy,h.newCell]
  refine ⟨t,ht,h.trans htd hd',w,?_,?_,missing⟩
  · funext j
    have e : A y = A u := eq
    exact (lin x y u t j).trans (by rw [e,h.unchanged])
  · intro i
    rcases supp i with hx|hx
    · exact good i (cover i) hx t ht htd
    · rw [missing i hx.1]
      exact ht

/-- Instantiation at the seed. Use I = directed H, e = decoding an index,
    cast r = r/16 over the reals, A = directed incidence.
    The last hypothesis is the single required consequence of span equality. -/
theorem fromSeed {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    (h : Rules R) (xs : List I) (cover : ∀ i, i ∈ xs)
    (A : (I → R) → J → R) (lin : LinearStep A)
    (e : I → Cell) (cast : Nat → R) (cz : cast 0 = 0)
    (cp : ∀ k, 0 < k → 0 < cast k)
    (agg : ∃ y : I → R, A y = A (fun _ => 1) ∧
      ∀ i, ¬ (Kcell m a b (e i) ∨ Kcell m a b (e i).swap) → y i=0) :
    ∃ t : R, 0 < t ∧ t < 1 ∧ ∃ w : I → R,
      A w = A (fun i => cast (K16 m a b (e i).1 (e i).2)) ∧
      (∀ i, 0 < w i) ∧ (∀ i, cast (K16 m a b (e i).1 (e i).2)=0 → w i=t) := by
  obtain ⟨y,eq,hy⟩ := agg
  refine fill h xs cover A lin _ y ?_ eq
  intro i
  by_cases hs : 0 < K16 m a b (e i).1 (e i).2
  · exact Or.inl (cp _ hs)
  · have hz : K16 m a b (e i).1 (e i).2=0 := by omega
    exact Or.inr ⟨(congrArg cast hz).trans cz,hy i (fun hk => hs ((kSupport hm ha hb _).mpr hk))⟩

#print axioms AllCells.flip
#print axioms AllCells.small
#print axioms AllCells.residual
#print axioms AllCells.fill
#print axioms AllCells.fromSeed
end AllCells
