import Init

namespace Astra989

-- Integer polynomial expressions, interpreted extensionally on Z².
inductive Poly where
  | x | y | c (n : Int) | add (f g : Poly) | mul (f g : Poly)

def Poly.eval (a b : Int) : Poly → Int
  | .x => a
  | .y => b
  | .c n => n
  | .add f g => f.eval a b + g.eval a b
  | .mul f g => f.eval a b * g.eval a b

def Poly.subst (p u v : Poly) : Poly := match p with
  | .x => u
  | .y => v
  | .c n => .c n
  | .add f g => .add (f.subst u v) (g.subst u v)
  | .mul f g => .mul (f.subst u v) (g.subst u v)

theorem subst_eval (p u v : Poly) (a b : Int) :
    (p.subst u v).eval a b = p.eval (u.eval a b) (v.eval a b) := by
  induction p <;> simp [Poly.subst, Poly.eval, *]

-- Both coordinate differences are known polynomial multiples of d.
theorem difference (p u v dx dy : Poly) (d : Int → Int → Int)
    (hx : ∀ a b, a - u.eval a b = d a b * dx.eval a b)
    (hy : ∀ a b, b - v.eval a b = d a b * dy.eval a b) :
    ∃ q : Poly, ∀ a b, p.eval a b - p.eval (u.eval a b) (v.eval a b) =
      d a b * q.eval a b := by
  induction p with
  | x => exact ⟨dx,hx⟩
  | y => exact ⟨dy,hy⟩
  | c n => exact ⟨.c 0, by simp [Poly.eval]⟩
  | add f g hf hg =>
    obtain ⟨s,hs⟩ := hf
    obtain ⟨t,ht⟩ := hg
    exact ⟨.add s t, fun a b => by simp only [Poly.eval]; grind [hs a b, ht a b]⟩
  | mul f g hf hg =>
    obtain ⟨s,hs⟩ := hf
    obtain ⟨t,ht⟩ := hg
    refine ⟨.add (.mul s g) (.mul (f.subst u v) t), fun a b => ?_⟩
    simp only [Poly.eval, subst_eval]
    grind [hs a b, ht a b]

-- Arbitrarily large nodal moduli shared by a value and its difference
-- from the boundary value force that integer boundary value to vanish.
theorem nodal_limit_forces_boundary_zero (z : Int)
    (h : ∀ B : Nat, ∃ m w : Int, B < m.natAbs ∧ m ∣ w ∧ m ∣ w-z) : z = 0 := by
  obtain ⟨m,w,hm,hw,hd⟩ := h z.natAbs
  have hz : m ∣ z := by
    obtain ⟨s,hs⟩ := hw
    obtain ⟨t,ht⟩ := hd
    exact ⟨s-t, by grind⟩
  obtain ⟨t,ht⟩ := hz
  by_cases ht0 : t=0
  · simp [ht,ht0]
  · rw [ht, Int.natAbs_mul] at hm
    have : 0 < t.natAbs := Int.natAbs_pos.mpr ht0
    have := Nat.le_mul_of_pos_right m.natAbs this
    omega

theorem polynomial_congruence (p : Poly) (m a b u v : Int)
    (ha : m ∣ a-u) (hb : m ∣ b-v) : m ∣ p.eval a b - p.eval u v := by
  induction p with
  | x => exact ha
  | y => exact hb
  | c n => exact ⟨0,by simp [Poly.eval]⟩
  | add f g hf hg =>
    obtain ⟨s,hs⟩ := hf
    obtain ⟨t,ht⟩ := hg
    exact ⟨s+t,by simp only [Poly.eval]; grind⟩
  | mul f g hf hg =>
    obtain ⟨s,hs⟩ := hf
    obtain ⟨t,ht⟩ := hg
    exact ⟨s*g.eval a b + f.eval u v*t,by simp only [Poly.eval]; grind⟩

theorem polynomial_nodal_limit (p : Poly) (u v : Int)
    (h : ∀ B : Nat, ∃ m a b : Int,
        B < m.natAbs ∧ m ∣ a-u ∧ m ∣ b-v ∧ m ∣ p.eval a b) : p.eval u v = 0 := by
  apply nodal_limit_forces_boundary_zero
  intro B
  obtain ⟨m,a,b,hm,ha,hb,hp⟩ := h B
  exact ⟨m,p.eval a b,hm,hp,polynomial_congruence p m a b u v ha hb⟩

def Boundary (p : Poly) := (∀ b, p.eval 0 b = 0) ∧
  (∀ a, p.eval a 0 = 0) ∧ (∀ b, p.eval (-b) b = 0)

def FactorLaw := ∀ p : Poly, Boundary p → ∃ q : Poly, ∀ a b,
  p.eval a b = a*b*(a+b)*q.eval a b

theorem three_lines : FactorLaw := by
  intro p ⟨hx,hy,hdiag⟩
  obtain ⟨u,hu⟩ := difference p (.c 0) .y (.c 1) (.c 0) (fun a _ => a)
    (by simp [Poly.eval]) (by simp [Poly.eval])
  obtain ⟨v,hv⟩ := difference u .x (.c 0) (.c 0) (.c 1) (fun _ b => b)
    (by simp [Poly.eval]) (by simp [Poly.eval])
  have eqv (a b : Int) : p.eval a b = a*b*v.eval a b := by
    have h := hu a b
    have h0 := hu a 0
    have h' := hv a b
    simp only [Poly.eval,hx,hy,Int.sub_zero] at h h0 h'
    grind
  obtain ⟨q,hq⟩ := difference v (.mul (.c (-1)) .y) .y (.c 1) (.c 0)
    (fun a b => a+b) (by simp [Poly.eval]) (by simp [Poly.eval])
  refine ⟨q, fun a b => ?_⟩
  have h := hq a b
  simp [Poly.eval] at h
  have h0 := eqv (-b) b
  rw [hdiag] at h0
  by_cases hb : b=0
  · simp [hb,hy]
  · have : v.eval (-b) b = 0 := by
      have := Int.mul_eq_zero.mp h0.symm
      grind [Int.mul_eq_zero]
    grind [eqv a b]

theorem value_bound (p : Poly) (hp : Boundary p) (a b : Int) (hn : p.eval a b ≠ 0) :
    (a*b*(a+b)).natAbs ≤ (p.eval a b).natAbs := by
  obtain ⟨q,h⟩ := three_lines p hp
  rw [h,Int.natAbs_mul (a*b*(a+b))]
  apply Nat.le_mul_of_pos_right
  apply Int.natAbs_pos.mpr
  intro hz
  exact hn (by simp [h,hz])

def CarryLaw := ∀ (p z f : Int), p ≠ 0 → z = 0 → p ∣ f →
  (p ∣ (z-f)/p ↔ p*p ∣ f)

theorem carry_equivalence : CarryLaw := by
  intro p z f hp hz ⟨s,hs⟩
  subst z
  subst f
  rw [Int.zero_sub, ← Int.mul_neg, Int.mul_ediv_cancel_left _ hp]
  constructor
  · intro ⟨t,ht⟩
    exact ⟨-t, by grind⟩
  · intro ⟨t,ht⟩
    have : s = p*t := by apply Int.eq_of_mul_eq_mul_left hp; grind
    exact ⟨-t, by grind⟩

theorem anomaly : ((2:Int)^2-4=0) ∧ ((2:Int)^10-4)%25=20 := by decide
theorem zero_carry : ((3:Int)^2-2^2-2^2-1=0) ∧ ((3:Int)^10-2^10-2^10-1)%25=0 := by decide

-- Coordinates in an arbitrary field, after choosing a basis of the blind space.
section Coordinates
open Lean.Grind
variable {F : Type} [Field F]

def V (F : Type) : Nat → Type
  | 0 => Unit
  | n+1 => F × V F n

-- A direct sum of two coordinate blocks has their summed coordinate count.
def join (b : Nat) : (f : Nat) → V F b → V F f → V F (b+f)
  | 0, x, _ => x
  | f+1, x, y => (y.1, join b f x y.2)

def split (b : Nat) : (f : Nat) → V F (b+f) → V F b × V F f
  | 0, x => (x,())
  | f+1, x => let z := split b f x.2; (z.1,(x.1,z.2))

omit [Field F] in
theorem direct_sum_chart (b f : Nat) :
    (∀ (x : V F b) (y : V F f), split b f (join b f x y) = (x,y)) ∧
    (∀ x : V F (b+f), join b f (split b f x).1 (split b f x).2 = x) := by
  induction f with
  | zero => exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  | succ f ih =>
    constructor
    · intro x y
      simp only [join,split,ih.1]; rfl
    · intro x
      simp only [join,split,ih.2]; rfl

def origin : (n : Nat) → V F n
  | 0 => ()
  | n+1 => (0,origin n)

def dot : (n : Nat) → V F n → V F n → F
  | 0, _, _ => 0
  | n+1, a, x => a.1*x.1 + dot n a.2 x.2

theorem dot_zero (n : Nat) (a : V F n) : dot n a (origin n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot,origin,ih]; grind

def axpy : (n : Nat) → F → V F n → V F n → V F n
  | 0,_,_,_ => ()
  | n+1,t,a,b => (t*a.1+b.1, axpy n t a.2 b.2)

theorem dot_axpy (n : Nat) (t : F) (a b x : V F n) :
    dot n (axpy n t a b) x = t*dot n a x + dot n b x := by
  induction n with
  | zero => simp only [dot]; grind
  | succ n ih => simp only [axpy,dot,ih]; grind

theorem too_few (r : Nat) (rows : List (V F r)) (h : rows.length < r) :
    ∃ x : V F r, x ≠ origin r ∧ ∀ a ∈ rows, dot r a x = 0 := by
  induction r with
  | zero => omega
  | succ n ih =>
    classical
    by_cases allzero : ∀ a ∈ rows, a.1 = 0
    · refine ⟨(1,origin n), ?_, fun a ha => ?_⟩
      · intro he
        exact Field.zero_ne_one (congrArg Prod.fst he).symm
      · simp only [dot,allzero a ha,dot_zero]; grind
    · have pivot : ∃ a ∈ rows, a.1 ≠ 0 := by
        apply Classical.byContradiction
        intro neg
        apply allzero
        intro a ha
        exact Classical.byContradiction (fun hn => neg ⟨a,ha,hn⟩)
      obtain ⟨p,hp,hn⟩ := pivot
      obtain ⟨l,t,he⟩ := List.append_of_mem hp
      let rest := l ++ t
      let reduce := fun a : V F (n+1) => axpy n (-(a.1 * p.1⁻¹)) p.2 a.2
      have short : (rest.map reduce).length < n := by
        simp [rest,he] at h ⊢; omega
      obtain ⟨v,hv,hker⟩ := ih (rest.map reduce) short
      let first := -(p.1⁻¹ * dot n p.2 v)
      refine ⟨(first,v), fun heq => hv (congrArg Prod.snd heq), ?_⟩
      intro a ha
      have cancel := Field.mul_inv_cancel hn
      have killed : ∀ a ∈ rest, dot (n+1) a (first,v) = 0 := by
        intro b hb
        have heq := hker (reduce b) (List.mem_map.mpr ⟨b,hb,rfl⟩)
        simp only [reduce,dot_axpy] at heq
        simp only [dot,first]
        grind
      rw [he] at ha
      simp only [List.mem_append,List.mem_cons] at ha
      rcases ha with hl | heq | ht
      · exact killed a (List.mem_append_left _ hl)
      · subst a
        simp only [dot,first]
        grind
      · exact killed a (List.mem_append_right _ ht)

-- An injective coordinate chart in the blind kernel transfers the witness
-- back into the ambient system. The rows are the oracle restricted to it.
theorem blind_phantom {A B : Type} (r : Nat) (rows : List (V F r))
    (embed : V F r → A) (zeroA : A) (H : A → B) (zeroB : B)
    (chart : ∀ x, embed x = zeroA → x = origin r)
    (blind : ∀ x, H (embed x) = zeroB) (Q : A → List F)
    (oracle : ∀ x, Q (embed x) = rows.map (fun a => dot r a x))
    (short : rows.length < r) :
    ∃ v, v ≠ zeroA ∧ H v = zeroB ∧ ∀ z ∈ Q v, z = 0 := by
  obtain ⟨x,hx,hq⟩ := too_few r rows short
  refine ⟨embed x,fun h => hx (chart x h), blind x, ?_⟩
  intro z hz
  rw [oracle] at hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  exact hq a ha

-- A full set of pivots recovers every coordinate by row operations.
theorem full_pivots (r : Nat) (rows : List (V F r)) (x : V F r)
    (leftInverse : List F → V F r)
    (pivots : ∀ v, leftInverse (rows.map (fun a => dot r a v)) = v)
    (zero : ∀ a ∈ rows, dot r a x = 0) : x = origin r := by
  rw [← pivots x, ← pivots (origin r)]
  apply congrArg leftInverse
  apply List.map_congr_left
  intro a ha
  rw [zero a ha,dot_zero]

-- Echelon rows have one nonzero pivot per coordinate in the chosen basis.
def Echelon : (r : Nat) → List (V F r) → Prop
  | 0, rows => rows = []
  | n+1, rows => ∃ p : V F (n+1), ∃ rest : List (V F n),
      p.1 ≠ 0 ∧ rows = p :: rest.map (fun b => (0,b)) ∧ Echelon n rest

theorem echelon_complete (r : Nat) (rows : List (V F r)) (basis : Echelon r rows) :
    rows.length = r ∧ ∀ x : V F r, (∀ a ∈ rows, dot r a x = 0) → x = origin r := by
  induction r with
  | zero => exact ⟨by rw [show rows=[] from basis]; rfl,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨p,rest,hp,rfl,hr⟩ := basis
    obtain ⟨len,h⟩ := ih rest hr
    refine ⟨by exact congrArg Nat.succ ((List.length_map (f := fun b : V F n => ((0 : F),b)) (as := rest)).trans len), ?_⟩
    intro ⟨t,x⟩ hx
    have hz : x = origin n := by
      apply h
      intro b hb
      have hh := hx (0,b) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b,hb,rfl⟩))
      simp only [dot] at hh
      grind
    subst x
    have hh := hx p (List.mem_cons_self)
    simp only [dot,dot_zero] at hh
    have ht : t = 0 := by
      have := Field.of_mul_eq_zero (show p.1*t=0 by grind)
      grind
    subst t
    rfl

end Coordinates

-- Names for higher-order propositions in the first-order Probe 866 grammar.
def DimensionLaw := ∀ (F : Type) [Lean.Grind.Field F] (r : Nat) (rows : List (V F r)),
  rows.length < r → ∃ x : V F r, x ≠ origin r ∧ ∀ a ∈ rows, dot r a x = 0

theorem query_lower_bound : DimensionLaw := fun _ _ => too_few

def PivotLaw := ∀ (F : Type) [Lean.Grind.Field F] (r : Nat) (rows : List (V F r)),
  Echelon r rows → rows.length = r ∧ ∀ x : V F r, (∀ a ∈ rows, dot r a x = 0) → x = origin r

theorem pivot_bound : PivotLaw := fun _ _ => echelon_complete

def NodalLaw := ∀ z : Int,
  (∀ B : Nat, ∃ m w : Int, B < m.natAbs ∧ m ∣ w ∧ m ∣ w-z) → z = 0

theorem boundary_limit : NodalLaw := nodal_limit_forces_boundary_zero

def WitnessLaw := ((2:Int)^2-4=0 ∧ ((2:Int)^10-4)%25=20) ∧
  ((3:Int)^2-2^2-2^2-1=0 ∧ ((3:Int)^10-2^10-2^10-1)%25=0)

theorem witnesses : WitnessLaw := ⟨anomaly,zero_carry⟩
end Astra989
