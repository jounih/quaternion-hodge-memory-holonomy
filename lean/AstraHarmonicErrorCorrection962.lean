import Init.Grind.Ordered.Ring

namespace Astra962
open Lean.Grind Std

structure H (R : Type) where
  a : R
  b : R
  c : R
  d : R
deriving DecidableEq

variable {R : Type} [CommRing R]

def mul (x y : H R) : H R :=
  ⟨x.a*y.a-x.b*y.b-x.c*y.c-x.d*y.d, x.a*y.b+x.b*y.a+x.c*y.d-x.d*y.c,
   x.a*y.c-x.b*y.d+x.c*y.a+x.d*y.b, x.a*y.d+x.b*y.c-x.c*y.b+x.d*y.a⟩

def bimoduleLaw := ∀ (R : Type) [CommRing R] (q x p : H R),
  mul (mul q x) p = mul q (mul x p)

theorem bothActionsCommute : bimoduleLaw := by
  intro R _ q x p
  unfold mul
  congr 1 <;> grind only

def conj (x : H R) : H R := ⟨x.a,-x.b,-x.c,-x.d⟩
def plus (x y : H R) : H R := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def minus (x y : H R) : H R := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩

def oct (x y : H Int × H Int) :=
  (minus (mul x.1 y.1) (mul (conj y.2) x.2), plus (mul y.2 x.1) (mul x.2 (conj y.1)))

def i : H Int := ⟨0,1,0,0⟩
def j : H Int := ⟨0,0,1,0⟩
def one : H Int := ⟨1,0,0,0⟩
def z : H Int := ⟨0,0,0,0⟩
def octLaw := oct (oct (i,z) (j,z)) (z,one) ≠ oct (i,z) (oct (j,z) (z,one))

theorem octWitness : octLaw := by unfold octLaw; decide

-- Orthogonality is expressed by an adjoint identity and Uᵀ U = id.
def normLaw := ∀ (V S : Type) (dot : V → V → S) (u ut : V → V) (m : V),
  (∀ x y, dot (u x) y = dot x (ut y)) → (∀ x, ut (u x) = x) →
  dot (u m) (u m) = dot m m

theorem orthogonalMemory : normLaw := by
  intro V S dot u ut m adj inv
  rw [adj, inv]

def defectLaw := ∀ (R V : Type) [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] (scale : R → V → V) (energy : V → R)
  (a : R) (r s : V), (∀ t v, energy (scale t v) = t*t*energy v) →
  scale (1+a) s = r → 0 < a → 0 < energy s →
  (1+a)*(1+a)*energy s = energy r ∧ energy s < energy r

theorem positiveDefect : defectLaw := by
  intro R V _ _ _ _ _ _ scale energy a r s hom eq ha hs
  have h := hom (1+a) s
  rw [eq] at h
  constructor
  · exact h.symm
  · have hp : 0 < a * energy s := by exact OrderedRing.mul_pos ha hs
    have hpp : 0 < a * (a * energy s) := by exact OrderedRing.mul_pos ha hp
    grind

def checkLaw := ∀ (V W : Type) (add : V → V → V) (sum : W → W → W)
  (zero : W) (check : V → W) (a e : V),
  (∀ x y, check (add x y) = sum (check x) (check y)) →
  (∀ w, sum w zero = w) → check e = zero → check (add a e) = check a

theorem invisibleError : checkLaw := by
  intro V W add sum zero check a e linear rightZero null
  rw [linear, null, rightZero]

-- Scalar part is half the fundamental SU(2) trace.
def traceLaw := ∀ (R : Type) [CommRing R] (g h gi : H R),
  mul gi g = ⟨1,0,0,0⟩ → (mul (mul g h) gi).a = h.a

theorem loopTrace : traceLaw := by
  intro R inst g h gi inv
  have cyc (x y : H R) : (mul x y).a = (mul y x).a := by unfold mul; grind only
  rw [cyc, ← bothActionsCommute R gi g h, inv]
  unfold mul
  grind only

-- Two parallel oriented edges in independently chosen face frames.
-- d(v,w) = (w-v, L(i)(w-v)). Its adjoint vanishes iff x = L(i)y.
def octCycle (x y : H Int × H Int) := x = oct (i,z) y
def ell := (z,one)
def yCycle : H Int × H Int := (j,z)
def xCycle := oct (i,z) yCycle
def leakLaw := octCycle xCycle yCycle ∧ ¬octCycle (oct xCycle ell) (oct yCycle ell)

theorem octCycleLeak : leakLaw := by
  unfold leakLaw octCycle
  constructor
  · rfl
  · decide

def preserveLaw := ∀ (V : Type) (lap gate : V → V) (zero x : V),
  (∀ v, lap (gate v) = gate (lap v)) → gate zero = zero → lap x = zero → lap (gate x) = zero

theorem kernelPreserved : preserveLaw := by
  intro V lap gate zero x commute fixed null
  rw [commute, null, fixed]

def joinLaw := ∀ (R : Type) [CommRing R] (g a t ti b k : H R),
  mul ti t = ⟨1,0,0,0⟩ →
  mul (mul (mul g a) ti) (mul (mul t b) k) = mul (mul g (mul a b)) k

theorem joinGaugePaths : joinLaw := by
  intro R inst g a t ti b k inv
  have unit (x : H R) : mul ⟨1,0,0,0⟩ x = x := by
    cases x
    unfold mul
    congr 1 <;> grind only
  rw [bothActionsCommute R (mul g a) ti, ← bothActionsCommute R ti (mul t b) k,
      ← bothActionsCommute R ti t b, inv, unit, ← bothActionsCommute R (mul g a) b k,
      bothActionsCommute R g a b]

-- Every block of the whitened quaternion Laplacian is a sum of left
-- multiplications: adjoints conjugate the coefficient and products multiply it.
def rowEval (xs : List (H R × H R)) : H R :=
  xs.foldr (fun c acc => plus (mul c.1 c.2) acc) ⟨0,0,0,0⟩

def rowLaw := ∀ (R : Type) [CommRing R] (xs : List (H R × H R)) (p : H R),
  rowEval (xs.map (fun c => (c.1,mul c.2 p))) = mul (rowEval xs) p

theorem localRowCommutes : rowLaw := by
  intro R inst xs p
  have dist (a b : H R) : mul (plus a b) p = plus (mul a p) (mul b p) := by
    unfold mul plus
    congr 1 <;> grind only
  induction xs with
  | nil =>
    change ⟨0,0,0,0⟩ = mul ⟨0,0,0,0⟩ p
    unfold mul
    congr 1 <;> grind only
  | cons c cs ih =>
    change plus (mul c.1 (mul c.2 p)) _ = mul (plus (mul c.1 c.2) (rowEval cs)) p
    rw [dist, bothActionsCommute R c.1 c.2 p, ← ih]
    rfl

end Astra962
