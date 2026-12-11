import Init

namespace Astra980
open Lean.Grind Std

-- Flatten any finite collection of matrix entries as (weight, Gram entry).
def total {F : Type} [Field F] (xs : List (F × F)) (f : F → F → F) : F :=
  match xs with
  | [] => 0
  | (w,g)::tail => f w g + total tail f

section
variable {F : Type} [Field F]
abbrev cross (xs : List (F × F)) := total xs (fun w g => w*g)
abbrev ww (xs : List (F × F)) := total xs (fun w _ => w*w)
abbrev gg (xs : List (F × F)) := total xs (fun _ g => g*g)
def scaled (a b : F) (xs : List (F × F)) := xs.map (fun (w,g) => (a*w,b*b*g))

private theorem scaledStats (xs : List (F × F)) (a b : F) :
    cross (scaled a b xs) = a*b*b*cross xs ∧
    ww (scaled a b xs) = a*a*ww xs ∧ gg (scaled a b xs) = b*b*b*b*gg xs := by
  induction xs with
  | nil => simp [scaled, cross, ww, gg, total]; grind
  | cons p ps ih =>
    rcases p with ⟨w,g⟩
    simp only [scaled, List.map_cons, cross, ww, gg, total] at *
    grind

end

def ScaleLaw : Prop := ∀ (F : Type) [Field F] (xs : List (F × F)) (a b : F),
  let ys := scaled a b xs
  cross ys * cross ys * (ww xs * gg xs) = cross xs * cross xs * (ww ys * gg ys)

theorem scaleInvariant : ScaleLaw := by
  intro F _ xs a b
  dsimp only
  obtain ⟨h,j,k⟩ := scaledStats xs a b
  rw [h,j,k]
  grind

section
variable {F : Type} [Field F] [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F] [OrderedRing F]
private theorem residual (xs : List (F × F)) (c : F) :
    let e := gg xs - 2*c*cross xs + c*c*ww xs
    0 ≤ e ∧ (e = 0 ↔ ∀ p ∈ xs, p.2 = c*p.1) := by
  induction xs with
  | nil => simp [total]; grind
  | cons p tail ih =>
    rcases p with ⟨w,g⟩
    dsimp only at *
    have h := OrderedRing.sq_nonneg (a := g-c*w)
    have z : (g-c*w)*(g-c*w) = 0 ↔ g = c*w := by grind
    have add : gg ((w,g)::tail) - 2*c*cross ((w,g)::tail) + c*c*ww ((w,g)::tail) =
        (g-c*w)*(g-c*w) + (gg tail - 2*c*cross tail + c*c*ww tail) := by
      simp only [gg, ww, cross, total]; grind
    rw [add]
    obtain ⟨nt,et⟩ := ih
    refine ⟨by grind, ?_⟩
    rw [List.forall_mem_cons]
    constructor
    · intro he
      exact ⟨z.mp (by grind), et.mp (by grind)⟩
    · rintro ⟨head,tailZero⟩
      rw [z.mpr head, et.mpr tailZero]
      grind
end

def BoundLaw : Prop := ∀ (F : Type) [Field F] [LE F] [LT F] [IsLinearOrder F]
  [LawfulOrderLT F] [OrderedRing F] (xs : List (F × F)), 0 < ww xs →
  cross xs * cross xs ≤ ww xs * gg xs ∧
  (cross xs * cross xs = ww xs * gg xs ↔ ∃ c, ∀ p ∈ xs, p.2 = c*p.1)

theorem boundTight : BoundLaw := by
  intro F _ _ _ _ _ _ xs hw
  let c := cross xs / ww xs
  have hc : c * ww xs = cross xs := Field.div_mul_cancel (by grind)
  obtain ⟨hn,hz⟩ := residual xs c
  have hm := OrderedRing.mul_nonneg (Std.le_of_lt hw) hn
  have iden : ww xs * (gg xs - 2*c*cross xs + c*c*ww xs) =
      ww xs*gg xs - cross xs*cross xs := by rw [← hc]; grind
  rw [iden] at hm
  refine ⟨by grind, ?_⟩
  constructor
  · intro h
    exact ⟨c,hz.mp (by grind)⟩
  · rintro ⟨k,hk⟩
    have eq := (residual xs k).2.mpr hk
    have dotEq : cross xs = k * ww xs := by
      clear eq hz hn hm iden hc hw c
      induction xs with
      | nil => simp [cross,ww,total]; grind
      | cons p ps ih =>
        obtain ⟨w,g⟩ := p
        have h := hk (w,g) (by simp)
        have ht := ih (by grind)
        simp only [cross,ww,total] at *
        grind
    grind

def AnchorLaw : Prop := ∀ (V Y : Type) (anchors : List V) (u : V) (key : V → Y)
  (i : Fin anchors.length), ((anchors ++ [u]).map key)[i.val]? = (anchors.map key)[i.val]?

theorem frozenKey : AnchorLaw := by
  intro V Y anchors u key i
  simp [List.getElem?_append, i.isLt]

abbrev Q (F : Type) := F × F × F × F
def mul {F : Type} [Field F] : Q F → Q F → Q F
  | (a,b,c,d),(e,f,g,h) =>
    (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def dot {F : Type} [Field F] : Q F → Q F → F
  | (a,b,c,d),(e,f,g,h) => a*e+b*f+c*g+d*h
def GateLaw : Prop := ∀ (F : Type) [Field F] (x t y p : Q F), dot p p = 1 →
  dot (mul x p) (mul t (mul y p)) = dot x (mul t y)

theorem rightGate : GateLaw := by
  intro F _ x t y p hp
  have assoc (a b c : Q F) : mul a (mul b c) = mul (mul a b) c := by
    obtain ⟨_,_,_,_⟩ := a
    obtain ⟨_,_,_,_⟩ := b
    obtain ⟨_,_,_,_⟩ := c
    simp [mul]; grind
  have sim (a b k : Q F) : dot (mul a k) (mul b k) = dot a b * dot k k := by
    obtain ⟨_,_,_,_⟩ := a
    obtain ⟨_,_,_,_⟩ := b
    obtain ⟨_,_,_,_⟩ := k
    simp only [mul,dot]; grind
  rw [assoc, sim, hp]
  grind

end Astra980
