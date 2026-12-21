import Std
/- Michael S. Moniz | One and four | Supplement 05 | Astra.
   A segment argument for the smallest face. The parameter type is meant
   to be the open interval (0,1). All hypotheses are explicit. -/
namespace ProjectFace
set_option autoImplicit false
variable {X Y T : Type}

/-- Inside an ambient convex set A, F contains the open segments between
    its points and contains both endpoints of every proper segment in A
    whose interior meets F. Redundant endpoints at t=0,1 are omitted. -/
def Face (seg : T → X → X → X) (A F : X → Prop) : Prop :=
  (∀ x, F x → A x) ∧
  (∀ t x y, F x → F y → F (seg t x y)) ∧
  (∀ t x y, A x → A y → F (seg t x y) → F x ∧ F y)

def image (f : X → Y) (P : X → Prop) (z : Y) := ∃ x, P x ∧ f x = z

/-- Think of A as the doubly stochastic matrices, S as those supported
    on H, f as the X-ray map and u as the positive point on H.
    To reach u from any x in S, take y = (u-t*x)/(1-t) for small t. -/
structure Data (s : T → X → X → X) (r : T → Y → Y → Y)
    (A S : X → Prop) (f : X → Y) (u : X) : Prop where
  convex : ∀ t x y, A x → A y → A (s t x y)
  affine : ∀ t x y, A x → A y → f (s t x y) = r t (f x) (f y)
  support : Face s A S
  point : S u
  fiber : ∀ x, A x → f x = f u → S x
  reach : ∀ x, S x → ∃ t y, A y ∧ s t x y = u

variable {s : T → X → X → X} {r : T → Y → Y → Y}
  {A S : X → Prop} {f : X → Y} {u : X}

/-- Every feasible preimage of a point of f(S) belongs to S. -/
theorem saturated (h : Data s r A S f u) {x : X} (ax : A x) (hx : image f S (f x)) :
    S x := by
  obtain ⟨w,sw,eq⟩ := hx
  obtain ⟨t,y,ay,hit⟩ := h.reach w sw
  have same : f (s t x y) = f u := by
    calc
      f (s t x y) = r t (f x) (f y) := h.affine _ _ _ ax ay
      _ = r t (f w) (f y) := by rw [eq]
      _ = f (s t w y) := (h.affine _ _ _ (h.support.1 _ sw) ay).symm
      _ = f u := congrArg f hit
  exact (h.support.2.2 t x y ax ay (h.fiber _ (h.convex _ _ _ ax ay) same)).1

theorem imageFace (h : Data s r A S f u) : Face r (image f A) (image f S) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,sx,rfl⟩
    exact ⟨x,h.support.1 _ sx,rfl⟩
  · rintro t _ _ ⟨x,sx,rfl⟩ ⟨y,sy,rfl⟩
    exact ⟨s t x y,h.support.2.1 _ _ _ sx sy,h.affine _ _ _ (h.support.1 _ sx) (h.support.1 _ sy)⟩
  · rintro t _ _ ⟨x,ax,rfl⟩ ⟨y,ay,rfl⟩ mem
    rw [← h.affine t x y ax ay] at mem
    have p := saturated h (h.convex t x y ax ay) mem
    obtain ⟨sx,sy⟩ := h.support.2.2 t x y ax ay p
    exact ⟨⟨x,sx,rfl⟩,⟨y,sy,rfl⟩⟩

theorem minimal (h : Data s r A S f u) {F : Y → Prop} (hf : Face r (image f A) F)
    (hz : F (f u)) (z : Y) (hz' : image f S z) : F z := by
  obtain ⟨x,sx,rfl⟩ := hz'
  obtain ⟨t,y,ay,hit⟩ := h.reach x sx
  have ax := h.support.1 x sx
  have mem : F (r t (f x) (f y)) := by
    rw [← h.affine _ _ _ ax ay,hit]
    exact hz
  exact (hf.2.2 t _ _ ⟨x,ax,rfl⟩ ⟨y,ay,rfl⟩ mem).1

/-- Membership in the intersection of all faces containing f(u). -/
theorem smallest (h : Data s r A S f u) (z : Y) :
    image f S z ↔ ∀ F : Y → Prop, Face r (image f A) F → F (f u) → F z := by
  constructor
  · exact fun hz F hf hu => minimal h hf hu z hz
  · intro hh
    exact hh _ (imageFace h) ⟨u,h.point,rfl⟩

#print axioms ProjectFace.saturated
#print axioms ProjectFace.imageFace
#print axioms ProjectFace.minimal
#print axioms ProjectFace.smallest
end ProjectFace
