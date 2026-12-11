import Init.Grind.Ordered.Ring
import Init.GrindInstances.Ring.Rat

namespace Astra960

/-- An operator and its transpose between paired spaces. For matrices acting on
column vectors the law is the usual transpose identity for the dot product. -/
structure Adj {R X Y : Type} (dx : X → X → R) (dy : Y → Y → R) where
  op : X → Y
  tr : Y → X
  adjoint : ∀ x y, dx x (tr y) = dy (op x) y

open Lean.Grind Std

section Coordinates
variable {R : Type} [CommRing R]

def total : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n+1, f => total n (fun i => f i.castSucc) + f (Fin.last n)

private theorem totalAdd (n : Nat) (f g : Fin n → R) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp only [total]; grind
  | succ n ih => simp only [total, ih]; grind

private theorem totalLeft (n : Nat) (c : R) (f : Fin n → R) :
    total n (fun i => c * f i) = c * total n f := by
  induction n with
  | zero => simp only [total]; grind
  | succ n ih => simp only [total, ih]; grind

private theorem totalRight (n : Nat) (c : R) (f : Fin n → R) :
    total n (fun i => f i * c) = total n f * c := by
  induction n with
  | zero => simp only [total]; grind
  | succ n ih => simp only [total, ih]; grind

private theorem totalZero (n : Nat) : total n (fun _ => (0:R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; grind

private theorem swap (m n : Nat) (f : Fin m → Fin n → R) :
    total m (fun i => total n (f i)) = total n (fun j => total m (fun i => f i j)) := by
  induction m with
  | zero => exact (totalZero n).symm
  | succ k ih =>
    simp only [total]
    rw [ih (fun i => f i.castSucc), ← totalAdd]

def dot {n : Nat} (x y : Fin n → R) := total n (fun i => x i * y i)
def mv {m n : Nat} (a : Fin m → Fin n → R) (x : Fin n → R) :=
  fun i => total n (fun j => a i j * x j)

def matrixAdj {m n : Nat} (a : Fin m → Fin n → R) :
    Adj (dot (R := R) (n := n)) (dot (R := R) (n := m)) where
  op := mv a
  tr := mv (fun j i => a i j)
  adjoint x y := by
    unfold dot mv
    simp only [← totalLeft, ← totalRight]
    rw [swap]
    congr 1
    funext i
    congr 1
    funext j
    grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem dotNonneg {n : Nat} (x : Fin n → R) : 0 ≤ dot x x := by
  induction n with
  | zero => change (0:R) ≤ 0; grind
  | succ k ih =>
    change 0 ≤ dot (fun i : Fin k => x i.castSucc) (fun i => x i.castSucc) + _ * _
    have := ih (fun i => x i.castSucc)
    have := OrderedRing.sq_nonneg (a := x (Fin.last k))
    grind


private theorem dotZero {n : Nat} (x : Fin n → R) :
    dot x x = 0 ↔ ∀ i, x i = 0 := by
  induction n with
  | zero => simp [dot,total]
  | succ k ih =>
    let y := fun i : Fin k => x i.castSucc
    change dot y y + x (Fin.last k) * x (Fin.last k) = 0 ↔ _
    have hp := dotNonneg y
    have hq := OrderedRing.sq_nonneg (a := x (Fin.last k))
    constructor
    · intro h
      have h1 : dot y y = 0 := by grind
      have h2 : x (Fin.last k) = 0 := by
        by_cases hn : x (Fin.last k) < 0
        · have := OrderedRing.mul_pos_of_neg_of_neg hn hn
          grind
        · by_cases ht : 0 < x (Fin.last k)
          · have := OrderedRing.mul_pos ht ht
            grind
          · grind
      exact Fin.lastCases h2 ((ih y).mp h1)
    · intro h
      rw [(ih y).mpr (fun i => h i.castSucc), h (Fin.last k)]
      grind

def sectionLaw : Prop := ∀ (R : Type) [CommRing R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] {n m : Nat}
  (a : Fin m → Fin n → R) (x : Fin n → R),
  let b := matrixAdj a
  dot x (b.tr (b.op x)) = dot (b.op x) (b.op x) ∧
  0 ≤ dot x (b.tr (b.op x)) ∧
  (dot x (b.tr (b.op x)) = 0 ↔ ∀ i, b.op x i = 0)

theorem globalSection : sectionLaw := by
  intro R _ _ _ _ _ _ n m a x
  let b := matrixAdj a
  exact ⟨b.adjoint x _, (b.adjoint x _) ▸ dotNonneg _, (b.adjoint x _) ▸ dotZero _⟩

end Coordinates

def pathLaw : Prop := ∀ {V X E : Type} [DecidableEq V] (src dst : E → V) (r : E → X → X) (z : V → X),
  (∀ e, r e (z (src e)) = z (dst e)) →
  ∀ (es : List E) (v w : V),
  es.foldlM (fun u e => if u = src e then some (dst e) else none) v = some w →
  es.foldl (fun x e => r e x) (z v) = z w

-- Equality is needed only to validate the combinatorial walk.
theorem transportPath : pathLaw := by
  intro V X E _ src dst r z sectionEq es
  induction es with
  | nil => simp
  | cons e es ih =>
    intro v w h
    by_cases hv : v = src e
    · subst v
      simp [List.foldlM] at h
      simp [List.foldl, sectionEq, ih _ _ h]
    · simp [List.foldlM, hv] at h

def projectionLaw : Prop := ∀ {X R : Type} [CommRing R] [Sub X]
  (dot : X → X → R) (p : X → X),
  (∀ x y z, dot (x-y) z = dot x z - dot y z) →
  (∀ x y, dot x y = dot y x) →
  (∀ x y, dot (p x) y = dot x (p y)) →
  (∀ x, p (p x) = p x) → ∀ x t, p t = t →
  dot (x-t) (x-t) = dot (p x-t) (p x-t) + dot (x-p x) (x-p x)

theorem pythagoras : projectionLaw := by
  intro X R _ _ dot p sub sym adj idem x t ht
  have right (a b c : X) : dot a (b-c) = dot a b - dot a c := by
    rw [sym, sub, sym b a, sym c a]
  have h1 : dot (p x) (p x) = dot x (p x) := by rw [adj, idem]
  have h2 : dot (p x) t = dot x t := by rw [adj, ht]
  simp only [sub,right]
  grind

theorem cycles (a b c d : Rat) :
    (b-a)+(a-b) = 0 ∧ (b-a)+(c-b)-(c-a) = 0 ∧
    (b-a)+(c-b)+(d-c)+(a-d) = 0 := by grind

-- Each cyclic component of the imaginary-quaternion bracket is twice this minor.
section Bracket
variable {R : Type} [CommRing R]
abbrev Pair (R : Type) := R × R
def br (p q : Pair R) := 2*(p.1*q.2-p.2*q.1)
def plus (p q : Pair R) : Pair R := (p.1+q.1,p.2+q.2)
def shift (a p q : Pair R) : Pair R := (a.1+q.1-p.1,a.2+q.2-p.2)
def boundaryTerm (a p q : Pair R) := br p q + br (plus p q) a

def closureLaw : Prop := ∀ {R : Type} [CommRing R] (x y z : Pair R),
  br y z - br (plus x y) z + br x (plus y z) - br x y = 0
theorem closure : closureLaw := by
  intro R _ x y z
  simp only [br, plus]
  grind

def gaugeLaw : Prop := ∀ {R : Type} [CommRing R] (x y p q r : Pair R),
  br (shift x p q) (shift y q r) - br x y =
  boundaryTerm y q r - boundaryTerm (plus x y) p r + boundaryTerm x p q
theorem gauge : gaugeLaw := by
  intro R _ x y p q r
  simp only [br, plus, shift, boundaryTerm]
  grind
end Bracket

-- Figure-eight reduced pencils, expanded in t = 1-u.
theorem figureFlat (t : Rat) :
  (1-(1-t)^2)*(1-4*(1-t)+3*(1-t)^2) = t^2*(0-4+8*t-3*t^2) := by grind
theorem figureTwist (t : Rat) :
  (1-(1-t)^2)^2*(1+3*(1-t)^2)^2 = t^2*((2-t)*(4-6*t+3*t^2))^2 := by grind


-- Coordinate form of the leading-term argument. In an orthonormal eigenbasis
-- of L, its first r diagonal entries vanish. Divide precisely those rows by t.
-- At zero the normalized pencil is upper triangular. State the two standard
-- determinant rules explicitly to keep the coefficient calculation independent
-- of matrix-library conventions.
abbrev Square (n : Nat) (R : Type) := Fin n → Fin n → R

def diagEntry {n : Nat} {R : Type} [Zero R] (v : Fin n → R) : Square n R :=
  fun i j => if i = j then v i else 0

def product {R : Type} [One R] [Mul R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => 1
  | n+1, f => product n (fun i => f i.castSucc) * f (Fin.last n)

private theorem productMul {R : Type} [CommRing R] (n : Nat) (f g : Fin n → R) :
    product n (fun i => f i*g i) = product n f * product n g := by
  induction n with
  | zero => simp [product]; grind
  | succ n ih => simp only [product,ih]; grind

private theorem productPrefix {R : Type} [CommRing R] (n r : Nat) (t : R) :
    product n (fun i => if i.val < r then t else 1) = t^(min n r) := by
  induction n with
  | zero => simp [product]; grind
  | succ n ih =>
    simp only [product, Fin.val_last, Fin.val_castSucc, ih]
    by_cases h : n < r
    · simp only [ite_eq_left h, Nat.min_eq_left (by omega : n+1 ≤ r),
        Nat.min_eq_left (by omega : n ≤ r)]
      grind
    · simp only [ite_eq_right h, Nat.min_eq_right (by omega : r ≤ n+1),
        Nat.min_eq_right (by omega : r ≤ n)]
      grind

def leadingLaw : Prop := ∀ {R : Type} [CommRing R] {n : Nat}
  (det : Square n R → R)
  (_scale : ∀ (f : Fin n → R) (a : Square n R),
    det (fun i j => f i * a i j) = product n f * det a)
  (_tri : ∀ (a : Square n R), (∀ i j, j < i → a i j = 0) →
    det a = product n (fun i => a i i))
  (k r : Nat) (_hr : r ≤ n) (c : R) (lam : Fin n → R)
  (b q : Square n R)
  (_ker : ∀ i : Fin n, i.val < r → lam i = 0)
  (_compression : ∀ i j : Fin n, i.val < r → j.val < r →
    b i j = if i = j then c else 0),
  let pencil := fun (t : R) (i j : Fin n) => diagEntry lam i j + t*b i j + t^2*q i j
  let normal := fun (t : R) (i j : Fin n) => if i.val < r then b i j + t*q i j else pencil t i j
  let tail := fun (t : R) => (2-t)^k * det (normal t)
  (∀ t : R, (1-(1-t)^2)^k * det (pencil t) = t^(k+r)*tail t) ∧
  tail 0 = 2^k*c^r*product n (fun i => if i.val < r then 1 else lam i)

theorem leadingCoefficient : leadingLaw := by
  intro R _ n det scale tri k r hr c lam b q ker comp
  let norm := fun (t : R) (i j : Fin n) =>
    if i.val < r then b i j + t*q i j else diagEntry lam i j + t*b i j + t^2*q i j
  change (∀ t : R, _ = t^(k+r)*((2-t)^k * det (norm t))) ∧ (2-0)^k * det (norm 0) = _
  constructor
  · intro t
    have fac : (fun i j => diagEntry lam i j + t*b i j + t^2*q i j) =
        (fun (i j : Fin n) => (if i.val < r then t else 1)*norm t i j) := by
      funext i j
      by_cases hi : i.val < r
      · simp [norm,diagEntry,hi,ker i hi]
        grind
      · simp [norm,hi]; grind
    dsimp only
    rw [fac, scale, productPrefix, Nat.min_eq_right hr]
    have h : 1-(1-t)^2 = t*(2-t) := by grind
    rw [h, CommSemiring.mul_pow, Semiring.pow_add]
    grind
  · have htri : ∀ i j : Fin n, j < i → norm 0 i j = 0 := by
      intro i j hj
      have hn : i ≠ j := by omega
      by_cases hi : i.val < r
      · have hjr : j.val < r := by omega
        simp [norm, hi, comp i j hi hjr, hn]; grind
      · simp [norm, hi, diagEntry, hn]; grind
    rw [tri _ htri]
    have hd : (fun i => norm 0 i i) = fun (i : Fin n) =>
        (if i.val < r then c else 1)*(if i.val < r then 1 else lam i) := by
      funext i
      by_cases hi : i.val < r
      · simp [norm, hi, comp i i hi hi]; grind
      · simp [norm, hi, diagEntry]; grind
    rw [hd, productMul, productPrefix, Nat.min_eq_right hr]
    rw [show (2:R)-0 = 2 by grind]
    grind

-- Fixed-axis failure can already be saturated by two half turns.
def saturationLaw : Prop := ∀ x y z : Rat,
  (x,-y,-z) = (x,y,z) → (-x,y,-z) = (x,y,z) → x = 0 ∧ y = 0 ∧ z = 0
theorem saturated : saturationLaw := by
  intro x y z h k
  simp at h k
  grind

-- Determinants of the four signed nonbacktracking arcs on a two-loop bouquet.
-- Arc order +a,+b,-a,-b, excluding exactly the inverse of each incoming arc.
def minor3 (a b c d e f g h i : Rat) := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def bouquetDet (u s : Rat) : Rat :=
  let a := 1-u
  let b := -u
  let c := -s*u
  let d := 1-s*u
  a*minor3 d c 0 b a b 0 c d - b*minor3 c c 0 0 a b c c d -
    b*minor3 c d c 0 b a c 0 c

def bouquetLaw : Prop := ∀ u : Rat,
  bouquetDet u 1 = (1-u^2)*(1-4*u+3*u^2) ∧
  bouquetDet u (-1) = (1-u^2)*(1+3*u^2)
theorem bouquetBass : bouquetLaw := by
  intro u
  simp only [bouquetDet, minor3]
  grind


-- A nonzero pivot reconstructs every commuting column along the same axis.
-- Multiplication by an explicitly supplied reciprocal avoids division at zero.
def rankOneLaw : Prop := ∀ {R : Type} [CommRing R] (m : Fin 4 → Fin 3 → R)
  (u : Fin 4) (k : Fin 3) (inv : R), m u k * inv = 1 →
  ((∀ i j k l, m i k * m j l - m i l * m j k = 0) ↔
   (∀ i l, m i l = (m i k * inv) * m u l))
theorem commutingAxis : rankOneLaw := by
  intro R _ m u k inv unit
  constructor
  · intro h i l
    have z := h u i k l
    have eq : m u k * m i l = m u l * m i k := by grind
    calc
      _ = inv * (m u k * m i l) := by grind
      _ = _ := by rw [eq]; grind
  · intro h i j k' l
    rw [h i k', h j l, h i l, h j k']
    grind


-- Paired arc coordinates in the same edge frame: reversal swaps the two
-- copies. Vertex aggregation H and scattering T encode the transports.
-- This reduction uses the ordinary determinant lemma, scaling and the
-- determinant of a direct sum of 2-by-2 swap blocks as explicit premises.
section Bass
abbrev Arcs (e : Nat) (R : Type) := Bool → Fin e → R
abbrev Vert (v : Nat) (R : Type) := Fin v → R
def rev {e : Nat} {R : Type} (x : Arcs e R) : Arcs e R := fun b => x (!b)
def arcS {e : Nat} {R : Type} [CommRing R] (u : R) (x : Arcs e R) : Arcs e R :=
  fun b i => x b i + u * rev x b i
def arcInv {e : Nat} {R : Type} [CommRing R] (u w : R) (x : Arcs e R) : Arcs e R :=
  fun b i => w*(x b i-u*rev x b i)

def bassLaw : Prop := ∀ {R : Type} [CommRing R] {e v k : Nat}, e = v+k →
  ∀ (u w : R), (1-u^2)*w = 1 →
  ∀ (T : Vert v R → Arcs e R) (H : Arcs e R → Vert v R)
  (da : (Arcs e R → Arcs e R) → R) (dv : (Vert v R → Vert v R) → R),
  (∀ (a b : R) (x y : Arcs e R) i,
    H (fun s j => a*x s j + b*y s j) i = a*H x i + b*H y i) →
  (∀ (s inv : Arcs e R → Arcs e R), (∀ x, inv (s x) = x) → (∀ x, s (inv x) = x) →
    da (fun x b i => s x b i - u*T (H x) b i) =
    da s * dv (fun x i => x i - u*H (inv (T x)) i)) →
  da (arcS u) = (1-u^2)^e →
  (∀ (a : R) (f : Vert v R → Vert v R), dv (fun x i => a*f x i) = a^v*dv f) →
  da (fun x b i => x b i - u*(T (H x) b i - rev x b i)) =
    (1-u^2)^k * dv (fun x i => x i-u*H (T x) i+u^2*(H (rev (T x)) i-x i))

theorem bassReduction : bassLaw := by
  intro R _ e v k size u w unit T H da dv lin lemmaDet swapDet scale
  have left (x : Arcs e R) : arcInv u w (arcS u x) = x := by
    funext b i
    simp [arcInv,arcS,rev]
    grind
  have right (x : Arcs e R) : arcS u (arcInv u w x) = x := by
    funext b i
    simp [arcInv,arcS,rev]
    grind
  have arc : (fun (x : Arcs e R) b i => x b i-u*(T (H x) b i-rev x b i)) =
      fun x b i => arcS u x b i-u*T (H x) b i := by
    funext x b i
    simp only [arcS]
    grind
  have vert : (fun (x : Vert v R) i => x i-u*H (arcInv u w (T x)) i) =
      fun x i => w*(x i-u*H (T x) i+u^2*(H (rev (T x)) i-x i)) := by
    funext x i
    have split : arcInv u w (T x) = fun b j => w*T x b j + (-w*u)*rev (T x) b j := by
      funext b j
      simp only [arcInv]
      grind
    rw [split, lin]
    grind
  rw [arc, lemmaDet _ _ left right, swapDet, vert, scale, congrArg (fun l : Nat => (1-u^2)^l) size, Semiring.pow_add]
  have cancel : (1-u^2)^v*w^v = 1 := by
    rw [← CommSemiring.mul_pow,unit]
    exact Semiring.one_pow _
  grind
end Bass


-- Scalar entry of the compressed t derivative on two parallel sections.
-- Connected isometries give the same inner product local at every vertex.
-- The inner product summed over vertices is either 1 or 0 in the chosen basis.
def compressionLaw : Prop := ∀ (n m localPair inner invN : Rat),
  n*invN = 1 → n*localPair = inner →
  (2*n-2*m)*localPair = (-2*(m-n)*invN)*inner
theorem sectionCompression : compressionLaw := by
  intro n m p inner inv hn hp
  grind

-- Apply rank-nullity to the vertex coboundary and its transpose.
theorem firstBetti (vertices edges rank sections first : Nat)
    (h : vertices = rank + sections) (g : edges = rank + first)
    (k : vertices ≤ edges) : first = (edges-vertices) + sections := by omega

end Astra960
