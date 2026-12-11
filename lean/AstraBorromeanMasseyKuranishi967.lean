import Init.Grind.Ordered.Ring

namespace Astra967
open Lean.Grind Std

-- Only the additive group of the middle cochain module is needed.
def retractLaw := ∀ (U V W : Type) [AddCommGroup V] [Zero U] [Zero W]
    (a : U → V) (b : V → W) (h : V → U) (k : W → V) (p : V → V),
    a 0 = 0 → k 0 = 0 → (∀ u, b (a u) = 0) →
    (∀ v, a (h v) + k (b v) = v - p v) →
    (∀ v, h (p v) = 0) → (∀ u, p (a u) = 0) → (∀ v, b (p v) = 0) →
    (∀ v, p (p v) = p v) ∧ (∀ v, b v = 0 → v - p v = a (h v)) ∧
    (∀ u, a (h (a u)) = a u)

theorem retract : retractLaw := by
  intro U V W _ _ _ a b h k p az kz ba hom hp pa bp
  constructor
  · intro v
    have eq := hom (p v)
    rw [hp, az, bp, kz] at eq
    rw [AddCommMonoid.add_zero] at eq
    exact (AddCommGroup.sub_eq_zero_iff.mp eq.symm).symm
  constructor
  · intro v closed
    have eq := hom v
    rw [closed, kz] at eq
    simpa only [AddCommMonoid.add_zero] using eq.symm
  · intro u
    have eq := hom (a u)
    rw [ba, kz, pa] at eq
    simpa only [AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero, AddCommMonoid.add_zero] using eq

-- For Hodge propagators use G d* at the first degree and d* G at the next.
def nilpotentLaw := ∀ (U V W : Type) [Zero U] (at' : V → U) (bt : W → V)
    (g : U → U) (j : W → W) (h : V → U) (k : W → V),
    (∀ w, at' (bt w) = 0) → g 0 = 0 → (∀ v, h v = g (at' v)) →
    (∀ w, k w = bt (j w)) → ∀ w, h (k w) = 0

theorem propagatorSquare : nilpotentLaw := by
  intro U V W _ at' bt g j h k chain gz left right w
  rw [left, right, chain, gz]

-- Exact truncated path algebra. All products involving degree two vanish.
-- Degree-one basis a,b,c,u,v. Degree-two basis ab,bc,av,uc.
structure One where
  a : Int
  b : Int
  c : Int
  u : Int
  v : Int
deriving DecidableEq

abbrev Two := Int × Int × Int × Int
def d (x : One) : Two := (x.u,x.v,0,0)
def product (x y : One) : Two := (x.a*y.b,x.b*y.c,x.a*y.v,x.u*y.c)
def h (z : Two) : One := ⟨0,0,0,z.1,z.2.1⟩
def harmonic (z : Two) := (z.2.2.1,z.2.2.2)
def seed (a b c : Int) : One := ⟨a,b,c,0,0⟩
def third (x : One) :=
  let u := h (product x x)
  let s := harmonic (product x u)
  let t := harmonic (product u x)
  (-(s.1+t.1),-(s.2+t.2))

def tripleLaw := ∀ a b c i j k : Int,
  d (seed a b c) = (0,0,0,0) ∧
  product (seed a b c) (seed i j k) = d (h (product (seed a b c) (seed i j k))) ∧
  harmonic (product (seed a b c) (seed i j k)) = (0,0) ∧
  third (seed a b c) = (-(a*b*c),-(a*b*c))

theorem cubicFormula : tripleLaw := by
  intro a b c i j k
  simp [d, seed, product, harmonic, h, third, Int.mul_assoc]

def witnessLaw := third (seed 1 1 1) ≠ (0,0)
theorem tripleNonzero : witnessLaw := by unfold witnessLaw; decide

-- Smooth upper model along -gradient. s is the squared gradient norm.
def descentLaw := ∀ (R : Type) [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] (before after t s L : R),
  0 < t → 0 < s → L*t ≤ 1 →
  after ≤ before - t*s + L*t*t*s → after ≤ before

theorem energyDescent : descentLaw := by
  intro R _ _ _ _ _ _ before after t s L ht hs step bound
  have hts := OrderedRing.mul_pos ht hs
  have hslack : 0 ≤ 1 - L*t := by grind
  have hnonneg : 0 ≤ t*s := by grind
  have remainder := OrderedRing.mul_nonneg hslack hnonneg
  grind

-- For rows (1,0,0),(0,y,0), the squared commutator norm is 4*y^2.
def sliceLaw := ∀ (R : Type) [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] (y t : R), 0 < t → 8*t ≤ 1 → 0 < y*y →
  4*(y-t*(8*y))*(y-t*(8*y)) < 4*y*y

theorem commutingSliceDescent : sliceLaw := by
  intro R _ _ _ _ _ _ y t ht step yy
  have s : 0 < 2 - 8*t := by grind
  have pos := OrderedRing.mul_pos (OrderedRing.mul_pos ht s) yy
  grind

-- Acyclic complex Z -> Z² -> Z² -> Z with differentials
-- n |-> (n,0), (x,y) |-> (y,0), (x,y) |-> y. P is zero.
def fakeH (p : Int × Int) : Int × Int := (p.2,p.1)
def add2 (x y : Int × Int) := (x.1+y.1,x.2+y.2)
def badLaw := (∀ x y : Int,
    add2 (x,0) (fakeH (y,0)) = (x,y) ∧ add2 ((fakeH (x,y)).2,0) (0,y) = (x,y)) ∧
    (fakeH (0,1)).1 ≠ 0

theorem contractionAloneInsufficient : badLaw := by
  constructor
  · intro x y
    simp [fakeH,add2]
  · decide

end Astra967
