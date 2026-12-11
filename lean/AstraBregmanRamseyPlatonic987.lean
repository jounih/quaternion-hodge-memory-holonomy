import Init

namespace Astra987
open Lean.Grind Std

-- Row-major entries. Polynomial identities apply also to singular matrices.
abbrev M (K : Type) := K × K × K × K
def det [CommRing K] (p : M K) := p.1*p.2.2.2 - p.2.1*p.2.2.1
def tr [CommRing K] (p : M K) := p.1+p.2.2.2
def mul [CommRing K] (p q : M K) : M K :=
  let (a,b,c,d) := p
  let (e,f,g,h) := q
  (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def t (p : M K) : M K := (p.1,p.2.2.1,p.2.1,p.2.2.2)
def Congruence := ∀ (K : Type) [CommRing K] (q p : M K),
  det (mul (mul q p) (t q)) = det q * det q * det p
theorem congruence : Congruence := by
  intro K _ q p
  simp only [det,mul,t]
  grind only

def TraceLaw := ∀ (K : Type) [CommRing K] (q h : M K),
  mul (t q) q = (1,0,0,1) → tr (mul (mul q h) (t q)) = tr h
theorem traceLaw : TraceLaw := by
  intro K _ q h ortho
  simp only [mul,t,Prod.mk.injEq] at ortho
  simp only [tr,mul,t]
  obtain ⟨i,j,_,k⟩ := ortho
  grind only

-- Loop composition in any fiber with invertible local changes of chart.
def CycleLaw := ∀ (V : Type) (a b c qa qb qc ia ib ic : V → V),
  (∀ x, ib (qb x) = x) → (∀ x, ic (qc x) = x) →
  ∀ x, (qa ∘ c ∘ ic) ((qc ∘ b ∘ ib) ((qb ∘ a ∘ ia) x)) = qa (c (b (a (ia x))))
theorem cycleLaw : CycleLaw := by
  intro V a b c qa qb qc ia ib ic hb hc x
  simp only [Function.comp_apply, hb, hc]

def sdet (a b c : Int) := a*c-b*b
def mixed (a b c e f g : Int) := a*g+c*e-2*b*f
def MixedLaw := ∀ a b c e f g, sdet (a+e) (b+f) (c+g) - (sdet a b c+sdet e f g)
    = mixed a b c e f g
theorem mixedLaw : MixedLaw := by intro a b c e f g; unfold sdet mixed; grind only

def ScaleLaw := ∀ (c : Int) (a b d e f g : Int),
  sdet (c*(a+e)) (c*(b+f)) (c*(d+g)) ^ 2 * (sdet a b d * sdet e f g) =
  sdet (a+e) (b+f) (d+g) ^ 2 * (sdet (c*a) (c*b) (c*d) * sdet (c*e) (c*f) (c*g))
theorem scaleLaw : ScaleLaw := by intro c a b d e f g; unfold sdet; grind only

def MinkowskiLaw := ∀ a b c e f g, 0 < a → 0 < e → 0 < sdet a b c → 0 < sdet e f g →
  let m := mixed a b c e f g
  let D := m*m-4*sdet a b c*sdet e f g
  0 < m ∧ 0 ≤ D ∧ (D = 0 ↔ a*f=e*b ∧ a*g=e*c)
theorem minkowski : MinkowskiLaw := by
  intro a b c e f g ha he hA hB
  dsimp only
  let A := sdet a b c
  let B := sdet e f g
  let m := mixed a b c e f g
  let D := m*m-4*A*B
  let x := a*f-e*b
  let y := a*m-2*e*A
  change 0 < m ∧ 0 ≤ D ∧ (D=0 ↔ a*f=e*b ∧ a*g=e*c)
  have sos : a*a*D = y*y+4*A*(x*x) := by unfold D y x m A B mixed sdet; grind only
  have posid : (a*e)*m = (e*e)*A+(a*a)*B+x*x := by unfold m x A B mixed sdet; grind only
  have ident : y = a*(a*g-e*c)-2*b*x := by unfold y x m A mixed sdet; grind only
  have square (z : Int) : 0 ≤ z*z := by
    have eq : z*z=z^2 := by grind only
    rw [eq]
    exact Int.sq_nonneg z
  have hx := square x
  have hy := square y
  change 0 < A at hA
  change 0 < B at hB
  have h1 := Int.mul_pos (Int.mul_pos he he) hA
  have h2 := Int.mul_pos (Int.mul_pos ha ha) hB
  have h3 := Int.mul_nonneg (show 0 ≤ 4*A by omega) hx
  have hm : 0 < (a*e)*m := by omega
  have hd : 0 ≤ a*a*D := by omega
  refine ⟨Int.pos_of_mul_pos_right hm (Int.mul_pos ha he),
    Int.nonneg_of_mul_nonneg_right hd (Int.mul_pos ha ha), ?_⟩
  constructor
  · intro hz
    have hzero : y*y = 0 ∧ 4*A*(x*x)=0 := by rw [hz,Int.mul_zero] at sos; omega
    have yz := Int.mul_eq_zero.mp hzero.1
    have xx : x*x=0 := (Int.mul_eq_zero.mp hzero.2).resolve_left (by omega)
    have xz : x=0 := by have := Int.mul_eq_zero.mp xx; omega
    have yz' : y=0 := by omega
    rw [xz,yz'] at ident
    have az : a*(a*g-e*c)=0 := by omega
    have hz' := (Int.mul_eq_zero.mp az).resolve_left (by omega)
    unfold x at xz
    omega
  · rintro ⟨h,j⟩
    have hx0 : x=0 := by unfold x; omega
    have hy0 : y=0 := by rw [ident,hx0,j]; grind
    rw [hx0,hy0] at sos
    have z : a*a*D=0 := by omega
    exact (Int.mul_eq_zero.mp z).resolve_left (Int.ne_of_gt (Int.mul_pos ha ha))

def AmGm := ∀ (u v : Int), 4*u*v ≤ (u+v)^2 ∧ ((u+v)^2=4*u*v ↔ u=v)
theorem amGm : AmGm := by
  intro u v
  have h := OrderedRing.sq_nonneg (a := u-v)
  have iden : (u+v)^2-4*u*v=(u-v)*(u-v) := by grind only
  have eq : (u-v)^2=(u-v)*(u-v) := by grind only
  rw [eq] at h
  refine ⟨by omega, ?_⟩
  constructor
  · intro e
    have z : (u-v)*(u-v)=0 := by omega
    have := Int.mul_eq_zero.mp z
    omega
  · intro e; rw [e]; grind only

def DelayLaw := ∀ (K : Type) [CommRing K] (c : K), det (0,-1,1,2*c) = 1
theorem delayLaw : DelayLaw := by intro K _ c; simp only [det]; grind only

-- Isotropic moments give the projected least-squares slope from one rotation.
def SlopeLaw := ∀ (K : Type) [Field K] (c s xx px k : K), xx ≠ 0 → px=0 →
  k*xx=c*xx-s*px → k=c
theorem slope : SlopeLaw := by
  intro K _ c s xx px k h z normal
  grind

-- Under 0 < |cos| < 1 the squared projected volume contracts.
def ProjectionLaw := ∀ (n d : Int), 0 ≤ n → n < d → n*n < d*d
theorem projection : ProjectionLaw := by
  intro n d hn hd
  have h := Int.mul_pos (show 0 < d-n by omega) (show 0 < d+n by omega)
  grind

end Astra987
