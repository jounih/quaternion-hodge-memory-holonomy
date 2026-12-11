import Init

namespace Astra972
open Lean.Grind Std

-- A norm square on any pointed coordinate space, valued in an ordered field.

def KernelLaw : Prop :=
  ∀ (F V : Type) [Field F] [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F]
    [OrderedRing F] (zero : V) (sq : V → F),
    (∀ y, 0 ≤ sq y) → (∀ y, sq y = 0 ↔ y = zero) →
    ∀ rows : List (F × V), (∀ p ∈ rows, 0 < p.1) →
      ((rows.map (fun p => p.1 * sq p.2)).sum = 0 ↔ ∀ p ∈ rows, p.2 = zero)

theorem positiveKernel : KernelLaw := by
  intro F V _ _ _ _ _ _ zero sq hn hz rows
  have nonneg (xs : List (F × V)) (hw : ∀ p ∈ xs, 0 < p.1) :
      0 ≤ (xs.map (fun p => p.1 * sq p.2)).sum := by
    induction xs with
    | nil => simp
    | cons p ps ih =>
      have h := hw p (by simp)
      have t := ih (by grind)
      have s := hn p.2
      have m := OrderedRing.mul_nonneg (Std.le_of_lt h) s
      simp only [List.map_cons, List.sum_cons]
      grind
  induction rows with
  | nil => simp
  | cons p ps ih =>
    intro hw
    have h := hw p (by simp)
    have wt : ∀ z ∈ ps, 0 < z.1 := by grind
    have nt := nonneg ps wt
    have s := hn p.2
    have m := OrderedRing.mul_nonneg (Std.le_of_lt h) s
    have eq := ih wt
    have strict : 0 < sq p.2 → 0 < p.1 * sq p.2 := fun hp => OrderedRing.mul_pos h hp
    simp only [List.map_cons, List.sum_cons]
    grind

def LeverageLaw : Prop :=
  ∀ (F : Type) [Field F] [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F] [OrderedRing F]
    (xs : List F) (m : F), (∀ x ∈ xs, x ≤ m) →
      xs.sum ≤ (OfNat.ofNat xs.length : F) * m

-- This holds for every upper bound, in particular the attained maximum.
theorem capacityFloor : LeverageLaw := by
  intro F _ _ _ _ _ _ xs m
  induction xs with
  | nil => simp; grind
  | cons x xs ih =>
    intro h
    have hx := h x (by simp)
    have ht := ih (by grind)
    rw [List.sum_cons, List.length_cons, Semiring.ofNat_succ]
    grind

abbrev Q := Int × Int × Int × Int
def mul : Q → Q → Q
  | (a,b,c,d), (e,f,g,h) =>
    (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g, a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)
def normSq : Q → Int
  | (a,b,c,d) => a*a+b*b+c*c+d*d
def diff : Q → Q → Q
  | (a,b,c,d), (e,f,g,h) => (a-e,b-f,c-g,d-h)
def U : Q := (3,0,0,4)
def V : Q := (3,0,-4,0)
def comm : Q := diff (mul U V) (mul V U)
def thirtyTwoI : Q := (0,32,0,0)

theorem loopWords : normSq U = 25 ∧ normSq V = 25 ∧ comm = thirtyTwoI := by decide

end Astra972
