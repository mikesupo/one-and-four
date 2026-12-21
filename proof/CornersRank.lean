import Squares

/- S.A.I.L. | Michael S. Moniz | One and four | Supplement 02.
   Corner slopes, the extra Q edge, and the three remaining parameters of
   a normalized dependency. Values are abstract. No division is needed. -/
namespace CornersRank
open Squares
set_option maxHeartbeats 900000
variable {T : Type} [Add T] [Sub T] [Zero T]
class Laws (T : Type) [Add T] [Sub T] [Zero T] : Prop where
  shift : ∀ a b c : T, a + ((b+c) - (a+c)) = b
  four : ∀ x d : T, x+d+d+d+d = x → d = 0
  zeroL : ∀ a : T, 0+a = a
  zeroR : ∀ a : T, a+0 = a

instance : Laws Int where
  shift := by intros; omega
  four := by intros; omega
  zeroL := by intros; omega
  zeroR := by intros; omega

/-- Both antidiagonals in shifted coordinates at a single end. -/
structure TwoLabels (s : Nat) (U : Int → T) (p q : T) : Prop where
  short : ∀ i : Int, 1-(s : Int) ≤ i → i ≤ 4 → U i + U (5-s-i) = p
  long : ∀ i : Int, 1-(s : Int) ≤ i → i ≤ 5 → U i + U (6-s-i) = q

variable [Laws T] {s : Nat} {U : Int → T} {p q : T}

theorem step (h : TwoLabels s U p q) (i : Int) (hi : 1-(s : Int) ≤ i) (hu : i ≤ 4) :
    U (i+1) = U i + (q-p) := by
  have short := h.short i hi hu
  have long := h.long (i+1) (by omega) (by omega)
  rw [show 6-(s : Int)-(i+1) = 5-s-i by omega] at long
  rw [←long,←short,Laws.shift]

theorem flat (h : TwoLabels s U p q) (e : U 1 = U 5) (i : Int)
    (hi : 1-(s : Int) ≤ i) (hu : i ≤ 5) : U i = U 1 := by
  have v : q-p = 0 := by
    apply Laws.four (U 1)
    have a := step h 1 (by omega) (by decide)
    have b := step h 2 (by omega) (by decide)
    have c := step h 3 (by omega) (by decide)
    have d := step h 4 (by omega) (by decide)
    rw [show (1:Int)+1=2 by decide] at a
    rw [show (2:Int)+1=3 by decide] at b
    rw [show (3:Int)+1=4 by decide] at c
    rw [show (4:Int)+1=5 by decide] at d
    rw [←a,←b,←c,←d,e]
  have r : ∀ j : Int, 1-(s : Int) ≤ j → j ≤ 5 → U j = U 5 := by
    suffices aux : ∀ (k : Nat) (j : Int), 1-(s : Int) ≤ j → j+k=5 → U j = U 5 from
      fun j hl ht => aux (5-j).toNat j hl (by omega)
    intro k
    induction k with
    | zero =>
      intro j _ hj
      rw [show j=5 by omega]
    | succ k ih =>
      intro j hl hj
      have st := step h j hl (by omega)
      rw [v,Laws.zeroR] at st
      exact st.symm.trans (ih (j+1) (by omega) (by omega))
  exact (r i hi hu).trans e.symm

/-- A and B are the lower central groups. C and D are their reflections.
    L is the normalized low corner and U the high corner, both shifted.
    The edge (4,7) meets the reflected group D at index m-2. -/
theorem normalized [Cancellation T] {m a b : Nat} (hm : 4 ≤ m)
    {A B C D W : Nat → T} {L : Int → T} {β γ : T}
    (lo : ∀ i : Int, 1-(a : Int) ≤ i → i ≤ 5 → L i = 0)
    (high : TwoLabels b U p q)
    (seed : Seed m A B W) (reflSeed : Seed m C D (back m W))
    (l1 : L 1 + B 2 = β) (l5 : L 5 + B 1 = β)
    (r1 : U 1 + D 2 = γ) (r5 : U 5 + D 1 = γ)
    (extra : L 4 + D (m-2) = β) :
    (∀ t, 3 ≤ t → t ≤ 2*m-4 → W t = W 3) ∧
    (∀ j, 1 ≤ j → j ≤ m-2 → B j = β ∧ D j = β) ∧
    (∀ i, 2 ≤ i → i ≤ m-2 → A i = A 2 ∧ C i = A 2) ∧
    (∀ i : Int, 1-(b : Int) ≤ i → i ≤ 5 → U i = U 1) ∧
    A 2 + β = W 3 ∧ γ = U 1 + β ∧ p = U 1 + U 1 ∧ q = U 1 + U 1 := by
  rw [lo 1 (by omega) (by decide),Laws.zeroL] at l1
  rw [lo 5 (by omega) (by decide),Laws.zeroL] at l5
  rw [lo 4 (by omega) (by decide),Laws.zeroL] at extra
  have b0 := l5.trans l1.symm
  have w := Squares.constant hm seed reflSeed b0
  have h := Squares.full hm seed reflSeed b0
  have d0 : D 1 = β :=
    (h 2 (m-2) (by decide) (by omega) (by omega) (by omega)).2.2.2.2.2.symm.trans extra
  have d2 : D 2 = D 1 := (h 2 2 (by decide) (by omega) (by decide) (by omega)).2.2.2.2.2
  rw [d2] at r1
  have e : U 1 = U 5 := Cancellation.right _ _ _ (r1.trans r5.symm)
  have f := flat high e
  have a0 : A 2 + β = W 3 := by rw [←l5,seed.start]
  have c0 : C 2 + β = W 3 := by
    rw [←d0,reflSeed.start,back,w _ (by omega) (by omega)]
  have ac : C 2 = A 2 := Cancellation.right _ _ _ (c0.trans a0.symm)
  refine ⟨w,?_,?_,f,a0,?_,?_,?_⟩
  · intro j hj uj
    obtain ⟨_,_,_,bj,_,dj⟩ := h 2 j (by decide) (by omega) hj uj
    exact ⟨bj.trans l5,dj.trans d0⟩
  · intro i hi ui
    obtain ⟨_,_,ai,_,ci,_⟩ := h i 1 hi ui (by decide) (by omega)
    exact ⟨ai,ci.trans ac⟩
  · rw [←d0,r1]
  · have s0 := high.short 1 (by omega) (by decide)
    rw [f (5-(b : Int)-1) (by omega) (by omega)] at s0
    exact s0.symm
  · have s0 := high.long 1 (by omega) (by decide)
    rw [f (6-(b : Int)-1) (by omega) (by omega)] at s0
    exact s0.symm

#print axioms CornersRank.step
#print axioms CornersRank.flat
#print axioms CornersRank.normalized
end CornersRank
