import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import CornersRank
import Tight
import SupportChecks

/- Claude | S.A.I.L. Return 22 | One and four, Supplement 02, step 3.
   From the sparse edge equations on K to the normalized dependency calculation.
   Lean 4.19.0, Mathlib v4.19.0 (c44e0c8). The supplied modules are imported unchanged and
   CornersRank.normalized is used as stated.
   Indices are the original ones: vertices 1..n with n = 4m+a+b, label of (i,j) is i+j-1.
   Values lie in any additive commutative group T; CornersRank.Laws T is assumed only where
   normalized is applied (it holds for ℤ, ℚ, ℝ).
   No rank, positivity or dimension formula is assumed anywhere. -/
namespace ClaudeBridge
open Corners Squares CornersRank

variable {T : Type} [AddCommGroup T]

/-! ## Part 1. The affine change of variables (first milestone). -/

/-- The edge equation of a cell: both vertex values against the value of its label. -/
def Holds (u w : Nat → T) (e : Cell) : Prop := u e.1 + u e.2 = w (label e)

/-- Subtract α + i•d from the value of vertex i. -/
def shiftU (u : Nat → T) (α d : T) (i : Nat) : T := u i - (α + i • d)
/-- The matching change of label variables: subtract 2α + (l+1)•d from label l. -/
def shiftW (w : Nat → T) (α d : T) (l : Nat) : T := w l - (α + α + (l+1) • d)

/-- The shift preserves every edge equation, in both directions. -/
theorem holds_iff (u w : Nat → T) (α d : T) (e : Cell) (he : 1 ≤ e.1 + e.2) :
    Holds u w e ↔ Holds (shiftU u α d) (shiftW w α d) e := by
  have k : label e + 1 = e.1 + e.2 := by unfold label; omega
  have D : shiftU u α d e.1 + shiftU u α d e.2 - shiftW w α d (label e) =
      u e.1 + u e.2 - w (label e) := by
    unfold shiftU shiftW; rw [k, add_nsmul]; abel
  unfold Holds
  rw [← sub_eq_zero (a := u e.1 + u e.2), ← sub_eq_zero (a := shiftU u α d e.1 + shiftU u α d e.2), D]

/-- Every cell of the two labels at the low end, 4+a and 5+a. -/
def lowCell (a : Nat) (e : Cell) : Prop := 1 ≤ e.1 ∧ 1 ≤ e.2 ∧ (label e = 4+a ∨ label e = 5+a)

theorem lowSlope {a : Nat} {u w : Nat → T} (h : ∀ e, lowCell a e → Holds u w e)
    (i : Nat) (hi : 1 ≤ i) (hu : i ≤ 4+a) :
    u (i+1) = u i + (w (5+a) - w (4+a)) := by
  have s := h (i, 5+a-i) ⟨hi, by simp; omega, Or.inl (by unfold label; simp; omega)⟩
  have l := h (i+1, 5+a-i) ⟨by simp, by simp; omega, Or.inr (by unfold label; simp; omega)⟩
  unfold Holds at s l
  rw [show label (i, 5+a-i) = 4+a by unfold label; simp; omega] at s
  rw [show label (i+1, 5+a-i) = 5+a by unfold label; simp; omega] at l
  simp only at s l
  rw [← s, ← l]; abel

theorem lowLinear {a : Nat} {u w : Nat → T} (h : ∀ e, lowCell a e → Holds u w e) :
    ∀ k : Nat, k ≤ 4+a → u (1+k) = u 1 + k • (w (5+a) - w (4+a)) := by
  intro k
  induction k with
  | zero => intro _; rw [Nat.add_zero, zero_nsmul, add_zero]
  | succ k ih =>
    intro hk
    rw [show 1 + (k+1) = (1+k) + 1 by omega, lowSlope h (1+k) (by omega) (by omega),
      ih (by omega), succ_nsmul]
    abel

/-- Slope and offset read from the low corner. -/
def slope (a : Nat) (w : Nat → T) : T := w (5+a) - w (4+a)
def offset (a : Nat) (u w : Nat → T) : T := u 1 - slope a w

/-- First milestone: subtracting the affine function offset + i•slope makes the whole low
    corner zero, and (holds_iff) every edge equation is preserved. -/
theorem lowZero {a : Nat} {u w : Nat → T} (h : ∀ e, lowCell a e → Holds u w e) :
    ∀ i, 1 ≤ i → i ≤ 5+a → shiftU u (offset a u w) (slope a w) i = 0 := by
  intro i hi hu
  obtain ⟨k, rfl⟩ : ∃ k, i = 1 + k := ⟨i-1, by omega⟩
  unfold shiftU offset slope
  rw [lowLinear h k (by omega), add_nsmul, one_nsmul]
  abel

/-! ## Part 2. The sparse edges of K, in original indices. -/

/-- Every cell of the two labels at the high end, 2n-4-b and 2n-5-b. -/
def highCell (m a b : Nat) (e : Cell) : Prop :=
  e.1 ≤ 4*m+a+b ∧ e.2 ≤ 4*m+a+b ∧ (label e = 8*m+2*a+b-4 ∨ label e = 8*m+2*a+b-5)

/-- Pairs (i,j) meaning the edge A_i–B_j of E between central groups (page 7):
    (2,1), (i,i) for 2 ≤ i ≤ m-2, (i,i+1) and (i+1,i) for 2 ≤ i ≤ m-3. -/
def pairOK (m i j : Nat) : Prop :=
  (i = 2 ∧ j = 1) ∨ (2 ≤ i ∧ i+2 ≤ m ∧ j = i) ∨ (2 ≤ i ∧ i+3 ≤ m ∧ j = i+1) ∨
  (3 ≤ i ∧ i+2 ≤ m ∧ i = j+1)

/-- The support of E (page 7) in original indices, one orientation per edge: all cells of the
    four corner labels, the first middle edges (1,10),(5,6) in shifted coordinates, their
    reflections, the central pairs A_i–B_j and their reflections A'_i–B'_j. -/
def suppE (m a b : Nat) (e : Cell) : Prop :=
  lowCell a e ∨ highCell m a b e ∨
  (e = (1+a, 10+a) ∨ e = (5+a, 6+a)) ∨
  (e = (4*m+a, 4*m+a-9) ∨ e = (4*m+a-4, 4*m+a-5)) ∨
  (∃ i j, pairOK m i j ∧ e = (4*i+1+a, 4*j+2+a)) ∨
  (∃ i j, pairOK m i j ∧ e = (4*m+a-4*i, 4*m+a-4*j-1))

/-- The sparse equations used: E's support and the edge (4,7) of Q, shifted. -/
def Ksparse (m a b : Nat) (e : Cell) : Prop := suppE m a b e ∨ e = (4+a, 7+a)

section mem
variable {m a b x y : Nat}
theorem ks_low (h1 : 1 ≤ x) (h2 : 1 ≤ y) (h : x+y = 5+a ∨ x+y = 6+a) :
    Ksparse m a b (x,y) := Or.inl (Or.inl ⟨h1, h2, by unfold label; simp; omega⟩)
theorem ks_high (hm : 4 ≤ m) (h1 : x ≤ 4*m+a+b) (h2 : y ≤ 4*m+a+b)
    (h : x+y = 8*m+2*a+b-3 ∨ x+y = 8*m+2*a+b-4) : Ksparse m a b (x,y) :=
  Or.inl (Or.inr (Or.inl ⟨h1, h2, by unfold label; simp; omega⟩))
theorem ks_f1 (hx : x = 1+a) (hy : y = 10+a) : Ksparse m a b (x,y) := by
  subst hx hy; exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inl rfl))))
theorem ks_f5 (hx : x = 5+a) (hy : y = 6+a) : Ksparse m a b (x,y) := by
  subst hx hy; exact Or.inl (Or.inr (Or.inr (Or.inl (Or.inr rfl))))
theorem ks_l1 (hx : x = 4*m+a) (hy : y = 4*m+a-9) : Ksparse m a b (x,y) := by
  subst hx hy; exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl rfl)))))
theorem ks_l5 (hx : x = 4*m+a-4) (hy : y = 4*m+a-5) : Ksparse m a b (x,y) := by
  subst hx hy; exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr rfl)))))
theorem ks_seed (i j : Nat) (hp : pairOK m i j) (hx : x = 4*i+1+a) (hy : y = 4*j+2+a) :
    Ksparse m a b (x,y) := by
  subst hx hy; exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,j,hp,rfl⟩)))))
theorem ks_rseed (i j : Nat) (hp : pairOK m i j) (hx : x = 4*m+a-4*i) (hy : y = 4*m+a-4*j-1) :
    Ksparse m a b (x,y) := by
  subst hx hy; exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,j,hp,rfl⟩)))))
theorem ks_q (hx : x = 4+a) (hy : y = 7+a) : Ksparse m a b (x,y) := by
  subst hx hy; exact Or.inr rfl
end mem

theorem pairBounds {m i j : Nat} (h : pairOK m i j) (hm : 4 ≤ m) :
    2 ≤ i ∧ i+2 ≤ m ∧ 1 ≤ j ∧ j+2 ≤ m := by
  unfold pairOK at h; omega

theorem ks_pos {m a b : Nat} (hm : 4 ≤ m) {e : Cell} (h : Ksparse m a b e) : 1 ≤ e.1 ∧ 1 ≤ e.2 := by
  rcases h with (h|h|h|h|h|h)|h
  · exact ⟨h.1, h.2.1⟩
  · obtain ⟨h1,h2,h3⟩ := h; unfold label at h3; omega
  · rcases h with h|h <;> subst h <;> simp <;> omega
  · rcases h with h|h <;> subst h <;> simp <;> omega
  · obtain ⟨i,j,hp,rfl⟩ := h; simp; omega
  · obtain ⟨i,j,hp,rfl⟩ := h; have := pairBounds hp hm; simp; omega
  · subst h; simp; omega

/-! ## Part 3. The bridge: K's sparse equations give exactly the hypotheses of normalized. -/

/-- The normalized profile on vertices: zero on the low corner, C on the high corner,
    β on B ∪ B' (shifted residues 2, 3 mod 4), Av on A ∪ A' (residues 1, 0). -/
def gv (m a : Nat) (β C Av : T) (i : Nat) : T :=
  if i ≤ 5+a then 0 else if 4*m+a-4 ≤ i then C else
  if (i-a) % 4 = 2 ∨ (i-a) % 4 = 3 then β else Av

/-- The normalized profile on labels: 0 at the low corner, β first middle, Av+β interior,
    C+β last middle, C+C at the high corner. -/
def hv (m a b : Nat) (β C Av : T) (l : Nat) : T :=
  if l ≤ 5+a then 0 else if l = 10+2*a then β else if l = 8*m+2*a-10 then C+β else
  if 8*m+2*a+b-5 ≤ l then C+C else Av+β

/-- The labels that carry an edge of H. -/
def HLabel (m a b l : Nat) : Prop :=
  l = 4+a ∨ l = 5+a ∨ l = 10+2*a ∨ (∃ t, 3 ≤ t ∧ t+4 ≤ 2*m ∧ l = 4*t+2+2*a) ∨
  l = 8*m+2*a-10 ∨ l = 8*m+2*a+b-5 ∨ l = 8*m+2*a+b-4

def paramU (m a : Nat) (α d β C Av : T) (i : Nat) : T := α + i • d + gv m a β C Av i
def paramW (m a b : Nat) (α d β C Av : T) (l : Nat) : T := α + α + (l+1) • d + hv m a b β C Av l

/-- The bridge. Any dependency on the sparse equations of K, after the affine change of
    Part 1, satisfies every hypothesis of CornersRank.normalized; its conclusion then gives
    the stated form with five parameters. -/
theorem kStructure [Laws T] {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2)
    {u w : Nat → T} (dep : ∀ e, Ksparse m a b e → Holds u w e) :
    ∃ α d β C Av : T, (∀ i, 1 ≤ i → i ≤ 4*m+a+b → u i = paramU m a α d β C Av i) ∧
      (∀ l, HLabel m a b l → w l = paramW m a b α d β C Av l) := by
  haveI : Cancellation T := ⟨fun _ _ _ h => add_left_cancel h, fun _ _ _ h => add_right_cancel h⟩
  let d := slope a w
  let α := offset a u w
  let u' := shiftU u α d
  let w' := shiftW w α d
  have z : ∀ i, 1 ≤ i → i ≤ 5+a → u' i = 0 :=
    lowZero (fun e he => dep e (Or.inl (Or.inl he)))
  have get : ∀ x y l, Ksparse m a b (x,y) → x + y = l + 1 → u' x + u' y = w' l := by
    intro x y l hk hs
    have := (holds_iff u w α d (x,y) (by have := ks_pos hm hk; simp at this ⊢; omega)).mp (dep _ hk)
    unfold Holds at this
    rw [show label (x,y) = l by unfold label; simp; omega] at this
    exact this
  have N := CornersRank.normalized (T := T) (m := m) (a := a) (b := b) hm
    (A := fun i => u' (4*i+1+a)) (B := fun j => u' (4*j+2+a))
    (C := fun i => u' (4*m+a-4*i)) (D := fun j => u' (4*m+a-4*j-1))
    (W := fun t => w' (4*t+2+2*a))
    (L := fun x => u' (x + a).toNat) (U := fun x => u' (4*(m:Int)+a+1-x).toNat)
    (β := w' (10+2*a)) (γ := w' (8*m+2*a-10))
    (p := w' (8*m+2*a+b-4)) (q := w' (8*m+2*a+b-5))
    (fun x h1 h2 => z _ (by omega) (by omega))
    ⟨fun i h1 h2 => get _ _ _ (ks_high hm (by omega) (by omega) (by omega)) (by omega),
     fun i h1 h2 => get _ _ _ (ks_high hm (by omega) (by omega) (by omega)) (by omega)⟩
    ⟨get _ _ _ (ks_seed 2 1 (Or.inl ⟨rfl,rfl⟩) rfl rfl) (by omega),
     fun i h1 h2 => get _ _ _ (ks_seed i i (Or.inr (Or.inl ⟨h1, by omega, rfl⟩)) rfl rfl) (by omega),
     fun i h1 h2 => ⟨get _ _ _ (ks_seed i (i+1) (Or.inr (Or.inr (Or.inl ⟨h1, by omega, rfl⟩))) rfl rfl) (by omega),
       get _ _ _ (ks_seed (i+1) i (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩))) rfl rfl) (by omega)⟩⟩
    ⟨get _ _ _ (ks_rseed 2 1 (Or.inl ⟨rfl,rfl⟩) rfl rfl) (by omega),
     fun i h1 h2 => get _ _ _ (ks_rseed i i (Or.inr (Or.inl ⟨h1, by omega, rfl⟩)) rfl rfl) (by omega),
     fun i h1 h2 => ⟨get _ _ _ (ks_rseed i (i+1) (Or.inr (Or.inr (Or.inl ⟨h1, by omega, rfl⟩))) rfl rfl) (by omega),
       get _ _ _ (ks_rseed (i+1) i (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩))) rfl rfl) (by omega)⟩⟩
    (get _ _ _ (ks_f1 (by omega) rfl) (by omega))
    (get _ _ _ (ks_f5 (by omega) rfl) (by omega))
    (get _ _ _ (ks_l1 (by omega) (by omega)) (by omega))
    (get _ _ _ (ks_l5 (by omega) (by omega)) (by omega))
    (get _ _ _ (ks_q (by omega) (by omega)) (by omega))
  obtain ⟨hW, hBD, hAC, hU, hA2, hγ, hp, hq⟩ := N
  simp only at hW hBD hAC hU hA2 hγ hp hq
  have hU1 : u' (4*(m:Int)+a+1-1).toNat = u' (4*m+a) := congrArg u' (by omega)
  refine ⟨α, d, w' (10+2*a), u' (4*m+a), u' (4*2+1+a), ?_, ?_⟩
  · intro i h1 h2
    have e : u i = α + i • d + u' i := by simp only [u', shiftU]; abel
    rw [e]; unfold paramU; congr 1
    unfold gv
    by_cases c1 : i ≤ 5+a
    · rw [if_pos c1]; exact z i h1 c1
    rw [if_neg c1]
    by_cases c2 : 4*m+a-4 ≤ i
    · rw [if_pos c2]
      have hi := hU ((4*(m:Int)+a+1) - i) (by omega) (by omega)
      rw [show (4*(m:Int)+a+1-((4*(m:Int)+a+1) - i)).toNat = i by omega, hU1] at hi
      exact hi
    rw [if_neg c2]
    have r : (i-a) % 4 = 0 ∨ (i-a) % 4 = 1 ∨ (i-a) % 4 = 2 ∨ (i-a) % 4 = 3 := by omega
    rcases r with r|r|r|r
    · rw [if_neg (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, i = 4*m+a-4*k ∧ 2 ≤ k ∧ k ≤ m-2 := ⟨m - (i-a)/4, by omega⟩
      rw [hk.1]; exact (hAC k hk.2.1 hk.2.2).2
    · rw [if_neg (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, i = 4*k+1+a ∧ 2 ≤ k ∧ k ≤ m-2 := ⟨(i-a)/4, by omega⟩
      rw [hk.1]; exact (hAC k hk.2.1 hk.2.2).1
    · rw [if_pos (Or.inl r)]
      obtain ⟨k, hk⟩ : ∃ k, i = 4*k+2+a ∧ 1 ≤ k ∧ k ≤ m-2 := ⟨(i-a)/4, by omega⟩
      rw [hk.1]; exact (hBD k hk.2.1 hk.2.2).1
    · rw [if_pos (Or.inr r)]
      obtain ⟨k, hk⟩ : ∃ k, i = 4*m+a-4*k-1 ∧ 1 ≤ k ∧ k ≤ m-2 := ⟨(4*m+a-1-i)/4, by omega⟩
      rw [hk.1]; exact (hBD k hk.2.1 hk.2.2).2
  · intro l hl
    have e : w l = α + α + (l+1) • d + w' l := by simp only [w', shiftW]; abel
    rw [e]; unfold paramW; congr 1
    unfold hv
    rcases hl with rfl|rfl|rfl|⟨t,t1,t2,rfl⟩|rfl|rfl|rfl
    · rw [if_pos (by omega)]
      have q := get 1 (4+a) (4+a) (ks_low (by omega) (by omega) (by omega)) (by omega)
      rw [z 1 (by omega) (by omega), z (4+a) (by omega) (by omega), add_zero] at q
      exact q.symm
    · rw [if_pos (by omega)]
      have q := get 1 (5+a) (5+a) (ks_low (by omega) (by omega) (by omega)) (by omega)
      rw [z 1 (by omega) (by omega), z (5+a) (by omega) (by omega), add_zero] at q
      exact q.symm
    · rw [if_neg (by omega), if_pos rfl]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        hW t (by omega) (by omega), ← hA2]
    · rw [if_neg (by omega), if_neg (by omega), if_pos rfl, hγ, hU1]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (le_refl _), hq, hU1]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), hp, hU1]

/-! ## Part 4. The converse on all of H, labels of H, and injectivity. -/

section values
variable {m a b : Nat} {β C Av : T}
theorem gv_low {i : Nat} (h1 : i ≤ 5+a) : gv m a β C Av i = 0 := by
  unfold gv; rw [if_pos h1]
theorem gv_high {i : Nat} (h1 : 5+a < i) (h2 : 4*m+a-4 ≤ i) : gv m a β C Av i = C := by
  unfold gv; rw [if_neg (by omega), if_pos h2]
theorem gv_B {i : Nat} (h1 : 5+a < i) (h2 : i < 4*m+a-4) (hr : (i-a)%4 = 2 ∨ (i-a)%4 = 3) :
    gv m a β C Av i = β := by
  unfold gv; rw [if_neg (by omega), if_neg (by omega), if_pos hr]
theorem gv_A {i : Nat} (h1 : 5+a < i) (h2 : i < 4*m+a-4) (hr : (i-a)%4 = 0 ∨ (i-a)%4 = 1) :
    gv m a β C Av i = Av := by
  unfold gv; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem hv_low {l : Nat} (h1 : l ≤ 5+a) : hv m a b β C Av l = 0 := by
  unfold hv; rw [if_pos h1]
theorem hv_first {l : Nat} (h1 : l = 10+2*a) : hv m a b β C Av l = β := by
  unfold hv; rw [if_neg (by omega), if_pos h1]
theorem hv_last {l : Nat} (hm : 4 ≤ m) (h1 : l = 8*m+2*a-10) : hv m a b β C Av l = C+β := by
  unfold hv; rw [if_neg (by omega), if_neg (by omega), if_pos h1]
theorem hv_high {l : Nat} (hm : 4 ≤ m) (h1 : 8*m+2*a+b-5 ≤ l) : hv m a b β C Av l = C+C := by
  unfold hv; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]
theorem hv_mid {l : Nat} (h1 : 5+a < l) (h2 : l ≠ 10+2*a) (h3 : l ≠ 8*m+2*a-10)
    (h4 : l < 8*m+2*a+b-5) : hv m a b β C Av l = Av+β := by
  unfold hv; rw [if_neg (by omega), if_neg h2, if_neg h3, if_neg (by omega)]
end values

theorem cornerLabels {a x : Nat} (ha : a ≤ 2) : x ∈ corner a ↔ (x = 4+a ∨ x = 5+a) := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl <;> simp [corner]

theorem highLabels {n b x : Nat} (hb : b ≤ 2) :
    x ∈ Primitive.high n b ↔ (x = 2*n-(4+b) ∨ x = 2*n-(5+b)) := by
  unfold Primitive.high
  rw [List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := (cornerLabels hb).mp hy
    unfold opp; omega
  · intro hx
    rcases hx with hx|hx
    · exact ⟨4+b, (cornerLabels hb).mpr (Or.inl rfl), by unfold opp; omega⟩
    · exact ⟨5+b, (cornerLabels hb).mpr (Or.inr rfl), by unfold opp; omega⟩

/-- A cell of the n × n board. -/
def Grid (n : Nat) (e : Cell) : Prop := 1 ≤ e.1 ∧ e.1 ≤ n ∧ 1 ≤ e.2 ∧ e.2 ≤ n

/-- On every cell of H the normalized profile satisfies the edge equation. -/
theorem gh {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (β C Av : T) (e : Cell)
    (hg : Grid (4*m+a+b) e) (hH : Tight.InH m a b e) :
    gv m a β C Av e.1 + gv m a β C Av e.2 = hv m a b β C Av (label e) := by
  obtain ⟨g1, g2, g3, g4⟩ := hg
  simp only [Tight.InH, LocalSupport.extreme, LocalSupport.ab, LocalSupport.ref] at hH
  rcases hH with (hc|hc)|(hx|hx)|(hx|hx)|(hab|hab|hab|hab)
  · have := (cornerLabels ha).mp hc
    unfold label at this
    rw [gv_low (by omega), gv_low (by omega), hv_low (by unfold label; omega), add_zero]
  · have := (highLabels hb).mp hc
    unfold label at this
    rw [gv_high (by omega) (by omega), gv_high (by omega) (by omega),
      hv_high hm (by unfold label; omega)]
  · rcases hx with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h0,h1,h2⟩ <;>
    rw [gv_low (by omega), gv_B (by omega) (by omega) (by omega),
      hv_first (by unfold label; omega), zero_add]
  · rcases hx with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h0,h1,h2⟩ <;>
    rw [gv_B (by omega) (by omega) (by omega), gv_low (by omega),
      hv_first (by unfold label; omega), add_zero]
  · rcases hx with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h0,h1,h2⟩ <;>
    rw [gv_high (by omega) (by omega), gv_B (by omega) (by omega) (by omega),
      hv_last hm (by unfold label; omega)]
  · rcases hx with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h0,h1,h2⟩ <;>
    rw [gv_B (by omega) (by omega) (by omega), gv_high (by omega) (by omega),
      hv_last hm (by unfold label; omega), add_comm]
  · obtain ⟨i,j,⟨i1,i2⟩,⟨j1,j2⟩,h1,h2⟩ := hab
    rw [gv_A (by omega) (by omega) (by omega), gv_B (by omega) (by omega) (by omega),
      hv_mid (by unfold label; omega) (by unfold label; omega) (by unfold label; omega)
        (by unfold label; omega)]
  · obtain ⟨i,j,⟨i1,i2⟩,⟨j1,j2⟩,h1,h2⟩ := hab
    rw [gv_B (by omega) (by omega) (by omega), gv_A (by omega) (by omega) (by omega),
      hv_mid (by unfold label; omega) (by unfold label; omega) (by unfold label; omega)
        (by unfold label; omega), add_comm]
  · obtain ⟨i,j,⟨i1,i2⟩,⟨j1,j2⟩,h1,h2⟩ := hab
    rw [gv_A (by omega) (by omega) (by omega), gv_B (by omega) (by omega) (by omega),
      hv_mid (by unfold label; omega) (by unfold label; omega) (by unfold label; omega)
        (by unfold label; omega)]
  · obtain ⟨i,j,⟨i1,i2⟩,⟨j1,j2⟩,h1,h2⟩ := hab
    rw [gv_B (by omega) (by omega) (by omega), gv_A (by omega) (by omega) (by omega),
      hv_mid (by unfold label; omega) (by unfold label; omega) (by unfold label; omega)
        (by unfold label; omega), add_comm]

/-- Converse: for all five parameters, the profile is a dependency on all of H. -/
theorem hConverse {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (α d β C Av : T)
    (e : Cell) (hg : Grid (4*m+a+b) e) (hH : Tight.InH m a b e) :
    Holds (paramU m a α d β C Av) (paramW m a b α d β C Av) e := by
  have k : label e + 1 = e.1 + e.2 := by unfold label; have := hg.1; omega
  unfold Holds paramU paramW
  rw [k, add_nsmul, ← gh hm ha hb β C Av e hg hH]
  abel

/-- Every cell of H carries one of the labels in HLabel. -/
theorem hLabel {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (e : Cell)
    (hg : Grid (4*m+a+b) e) (hH : Tight.InH m a b e) : HLabel m a b (label e) := by
  obtain ⟨g1, g2, g3, g4⟩ := hg
  unfold HLabel
  simp only [Tight.InH, LocalSupport.extreme, LocalSupport.ab, LocalSupport.ref] at hH
  rcases hH with (hc|hc)|(hx|hx)|(hx|hx)|(hab|hab|hab|hab)
  · have := (cornerLabels ha).mp hc; omega
  · have := (highLabels hb).mp hc; omega
  · unfold label; omega
  · unfold label; omega
  · unfold label; omega
  · unfold label; omega
  · obtain ⟨i,j,⟨i1,i2⟩,⟨j1,j2⟩,h1,h2⟩ := hab
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(i+j).toNat, by omega, by omega, by unfold label; omega⟩)))
  · obtain ⟨i,j,⟨i1,i2⟩,⟨j1,j2⟩,h1,h2⟩ := hab
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(i+j).toNat, by omega, by omega, by unfold label; omega⟩)))
  · obtain ⟨i,j,⟨i1,i2⟩,⟨j1,j2⟩,h1,h2⟩ := hab
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨(2*(m:Int)-1-(i+j)).toNat, by omega, by omega, by unfold label; omega⟩)))
  · obtain ⟨i,j,⟨i1,i2⟩,⟨j1,j2⟩,h1,h2⟩ := hab
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨(2*(m:Int)-1-(i+j)).toNat, by omega, by omega, by unfold label; omega⟩)))

/-- The five parameters are determined by the vertex values. -/
theorem paramInj {m a : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (b : Nat) {α d β C Av α' d' β' C' Av' : T}
    (h : ∀ i, 1 ≤ i → i ≤ 4*m+a+b → paramU m a α d β C Av i = paramU m a α' d' β' C' Av' i) :
    α = α' ∧ d = d' ∧ β = β' ∧ C = C' ∧ Av = Av' := by
  have h1 := h 1 (by omega) (by omega)
  have h2 := h 2 (by omega) (by omega)
  unfold paramU at h1 h2
  rw [gv_low (by omega), gv_low (by omega), add_zero, add_zero] at h1
  simp only [one_nsmul] at h1
  rw [gv_low (by omega), gv_low (by omega), add_zero, add_zero, two_nsmul, two_nsmul] at h2
  have hd : d = d' := by
    have e1 : d = (α + (d + d)) - (α + d) := by abel
    have e2 : d' = (α' + (d' + d')) - (α' + d') := by abel
    rw [e1, e2, h1, h2]
  have hα : α = α' := by
    have e1 : α = (α + d) - d := by abel
    rw [e1, h1, hd]; abel
  subst hd hα
  have hb' := h (6+a) (by omega) (by omega)
  have hA := h (9+a) (by omega) (by omega)
  have hC := h (4*m+a) (by omega) (by omega)
  unfold paramU at hb' hA hC
  rw [gv_B (by omega) (by omega) (by omega), gv_B (by omega) (by omega) (by omega)] at hb'
  rw [gv_A (by omega) (by omega) (by omega), gv_A (by omega) (by omega) (by omega)] at hA
  rw [gv_high (by omega) (by omega), gv_high (by omega) (by omega)] at hC
  exact ⟨rfl, rfl, add_left_cancel hb', add_left_cancel hC, add_left_cancel hA⟩

/-! ## Part 5. Exactness: on any edge set between the sparse edges and H, in particular on
    K = supp E ∪ supp P ∪ supp Q and on H, the dependencies are exactly the five-parameter
    family, and the parameters are unique. -/

theorem sparseInH {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (e : Cell)
    (hk : Ksparse m a b e) : Grid (4*m+a+b) e ∧ Tight.InH m a b e := by
  rcases hk with (h|h|h|h|h|h)|h
  · obtain ⟨h1,h2,h3⟩ := h
    unfold label at h3
    refine ⟨⟨h1, by omega, h2, by omega⟩, ?_⟩
    simp only [Tight.InH]
    exact Or.inl (Or.inl ((cornerLabels ha).mpr (by unfold label; omega)))
  · obtain ⟨h1,h2,h3⟩ := h
    unfold label at h3
    refine ⟨⟨by omega, h1, by omega, h2⟩, ?_⟩
    simp only [Tight.InH]
    exact Or.inl (Or.inr ((highLabels hb).mpr (by unfold label; omega)))
  · rcases h with rfl|rfl <;>
    · refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
      simp only [Tight.InH]
      exact Or.inr (Or.inl (Or.inl (by unfold LocalSupport.extreme; omega)))
  · rcases h with rfl|rfl <;>
    · refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
      simp only [Tight.InH]
      exact Or.inr (Or.inr (Or.inl (Or.inl
        (by unfold LocalSupport.extreme LocalSupport.ref; omega))))
  · obtain ⟨i,j,hp,rfl⟩ := h
    have := pairBounds hp hm
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
    simp only [Tight.InH]
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨(i:Int), (j:Int), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩)))
  · obtain ⟨i,j,hp,rfl⟩ := h
    have := pairBounds hp hm
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
    simp only [Tight.InH]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨(i:Int), (j:Int), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        by unfold LocalSupport.ref; omega, by unfold LocalSupport.ref; omega⟩)))))
  · subst h
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
    simp only [Tight.InH]
    exact Or.inr (Or.inl (Or.inl (by unfold LocalSupport.extreme; omega)))

/-- Dependencies on any S with Ksparse ⊆ S ⊆ H (cells of the board) are exactly the
    five-parameter family. -/
theorem between [Laws T] {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (S : Cell → Prop)
    (lo : ∀ e, Ksparse m a b e → S e) (hi : ∀ e, S e → Grid (4*m+a+b) e ∧ Tight.InH m a b e)
    (u w : Nat → T) :
    (∀ e, S e → Holds u w e) ↔ ∃ α d β C Av : T,
      (∀ i, 1 ≤ i → i ≤ 4*m+a+b → u i = paramU m a α d β C Av i) ∧
      (∀ l, HLabel m a b l → w l = paramW m a b α d β C Av l) := by
  constructor
  · intro dep
    exact kStructure hm ha hb (fun e he => dep e (lo e he))
  · rintro ⟨α, d, β, C, Av, hu, hw⟩ e he
    obtain ⟨hg, hH⟩ := hi e he
    have q := hConverse hm ha hb α d β C Av e hg hH
    unfold Holds at q ⊢
    rw [hu e.1 hg.1 hg.2.1, hu e.2 hg.2.2.1 hg.2.2.2, hw _ (hLabel hm ha hb e hg hH)]
    exact q

/-- H itself. -/
theorem hExact [Laws T] {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (u w : Nat → T) :
    (∀ e, Grid (4*m+a+b) e ∧ Tight.InH m a b e → Holds u w e) ↔ ∃ α d β C Av : T,
      (∀ i, 1 ≤ i → i ≤ 4*m+a+b → u i = paramU m a α d β C Av i) ∧
      (∀ l, HLabel m a b l → w l = paramW m a b α d β C Av l) :=
  between hm ha hb _ (sparseInH hm ha hb) (fun _ h => h) u w

/-- The support K of (E + M)/2, with M the midpoint of P and Q: supp E ∪ supp P ∪ supp Q. -/
def Kcell (m a b : Nat) (e : Cell) : Prop :=
  suppE m a b e ∨ e ∈ Midpoint.cells false (m-4) a b ∨ e ∈ Midpoint.cells true (m-4) a b

/-- The shifted edge (4,7) is a cell of Q = cells true, for every m ≥ 4 and a, b. -/
theorem q47 {m a b : Nat} : ((4+a, 7+a) : Cell) ∈ Midpoint.cells true (m-4) a b := by
  have key : ((4+a, 7+a) : Cell) ∈ Midpoint.plus a Midpoint.q4 :=
    List.mem_map.mpr ⟨(4,7), List.mem_cons_self, Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩
  unfold Midpoint.cells
  apply List.mem_append_left
  apply List.mem_append_right
  obtain ⟨p, hp⟩ : ∃ p, m - 4 = p := ⟨_, rfl⟩
  rw [hp]
  rcases p with _|_|p
  · rw [Midpoint.mid.eq_1]
    exact key
  · rw [Midpoint.mid.eq_2]
    show _ ∈ Midpoint.plus a (Midpoint.q4 ++ _)
    unfold Midpoint.plus
    rw [List.map_append]
    exact List.mem_append_left _ key
  · rw [Midpoint.mid.eq_3]
    exact List.mem_append_left _ key

theorem kInH {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (e : Cell)
    (he : Kcell m a b e) : Grid (4*m+a+b) e ∧ Tight.InH m a b e := by
  rcases he with h|h|h
  · exact sparseInH hm ha hb e (Or.inl h)
  · have pb := (Weighted.scaledPair m a b hm ha hb (1:Nat)).1.1 _ List.mem_cons_self
    obtain ⟨g1, g2⟩ := Midpoint.grid _ _ pb e h
    simp only [List.mem_range'_1] at g1 g2
    exact ⟨⟨by omega, by omega, by omega, by omega⟩,
      SupportChecks.canonical (W := Nat) m a b hm ha hb 1 (by decide) e (Or.inl h)⟩
  · have pb := (Weighted.scaledPair m a b hm ha hb (1:Nat)).1.1 _
      (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨g1, g2⟩ := Midpoint.grid _ _ pb e h
    simp only [List.mem_range'_1] at g1 g2
    exact ⟨⟨by omega, by omega, by omega, by omega⟩,
      SupportChecks.canonical (W := Nat) m a b hm ha hb 1 (by decide) e (Or.inr h)⟩

/-- K. The dependencies on the support of the starting point are exactly the five-parameter
    family, the same as on H (hExact), with unique parameters (paramInj). -/
theorem kExact [Laws T] {m a b : Nat} (hm : 4 ≤ m) (ha : a ≤ 2) (hb : b ≤ 2) (u w : Nat → T) :
    (∀ e, Kcell m a b e → Holds u w e) ↔ ∃ α d β C Av : T,
      (∀ i, 1 ≤ i → i ≤ 4*m+a+b → u i = paramU m a α d β C Av i) ∧
      (∀ l, HLabel m a b l → w l = paramW m a b α d β C Av l) := by
  refine between hm ha hb _ ?_ (kInH hm ha hb) u w
  intro e he
  rcases he with h|h
  · exact Or.inl h
  · subst h; exact Or.inr (Or.inr q47)

#print axioms ClaudeBridge.holds_iff
#print axioms ClaudeBridge.lowZero
#print axioms ClaudeBridge.kStructure
#print axioms ClaudeBridge.gh
#print axioms ClaudeBridge.hConverse
#print axioms ClaudeBridge.hLabel
#print axioms ClaudeBridge.paramInj
#print axioms ClaudeBridge.sparseInH
#print axioms ClaudeBridge.between
#print axioms ClaudeBridge.hExact
#print axioms ClaudeBridge.q47
#print axioms ClaudeBridge.kInH
#print axioms ClaudeBridge.kExact
end ClaudeBridge
