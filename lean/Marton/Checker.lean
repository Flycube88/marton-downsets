import Init

/-!
# Integer certificate checker for Lemma 5.3
This file uses only Lean's initial library. Theorems in the analytic modules
prove the meaning of each test. The input trees carry only split directions
and trial values. A failed test cannot be bypassed by a split missing a child.
-/
namespace Marton.Cert

/-- §5.3: the grid, argument and entropy denominators, respectively. -/
def T : Nat := 2^80
def D : Nat := T*T
def R : Nat := 2^144

/-- §5.3: fixed-point odd powers. The first argument is the rounded square.
Each term is rounded down separately as in the original integer check. -/
def steps (v : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, j, w => w/j + steps v k (j+2) (w*v/R)

/-- §5.3: floor approximation to R ln(n/d), d ≤ n ≤ 2d. -/
def lnLower (n d : Nat) : Nat :=
  let y := R*(n-d)/(n+d)
  2 * steps (y*y/R) 50 1 y

def lnTwo : Nat := lnLower 2 1

/-- §5.3: nonnegative bounds for R log₂(D/n). The Python implementation
encloses its negative. Truncating the lower bound at zero preserves it. -/
def logBounds (n : Nat) : Nat × Nat :=
  let e := n.log2
  let w := lnLower n (2^e)
  let a := R*(160-e)
  (a - (R*(w+256)/lnTwo+1), a - R*w/(lnTwo+256))

/-- §5.3: bounds for R h(n/D). Only interior entropy arguments are used. -/
def ent (n : Nat) : Nat × Nat :=
  let a := logBounds n
  let b := logBounds (D-n)
  ((n*a.1+(D-n)*b.1)/D, (n*a.2+(D-n)*b.2)/D+1)

/-- §5.3: three interval bounds, with w in units of R². -/
structure Bounds where
  h : Nat
  f : Nat
  w : Nat

/-- §5.3: upper bounds from two monotonicity estimates and (5.12). -/
def bounds (a b : Nat) : Bounds :=
  let h := (ent (a*T)).1
  let k := (ent (b*T)).2
  let f := R-k
  let m := (ent (2*a*(T-a))).1
  let n := (ent (2*b*(T-b))).1
  let w := min ((2*k-n)*R-h*h) (min ((R-m)*R-f*f) (39*(R-h)^2/100+1))
  ⟨h, f, w⟩

/-- §5.3: the lower and upper bounds for the secants multiplied by R. -/
def loA (b l z : Nat) : Nat :=
  ((ent (b*T+(T-l)*z)).1 - (ent (b*T)).2)*T/(T-l)

def hiB (a r z : Nat) : Nat :=
  ((ent (a*T)).2 - (ent (a*T-r*z)).1)*T/r+1

/-- §5.3: numerator bounding the cost W from below. -/
def coeff (a b l r : Nat) : Nat :=
  (9*T-5*r)*(T-r)*(bounds a b).h + (11*T+5*l)*l*(bounds a b).f

/-- §5.3: numerator bounding G from below, used only when positive. -/
def gain (a b l r z : Nat) : Nat :=
  (27*T+23*r)*loA b l z - 23*r*hiB a r z

/-- (5.3): integer test for a scalar interval. -/
def testSmall (a b : Nat) : Bool :=
  let v := bounds a b
  decide (50*v.w ≤ 11*v.h*v.f ∧ 5*v.w*R ≤ 2*v.h*v.f*v.f)

/-- (5.4): the two shifts are admissible on the entire rectangle.
The strict lower endpoint check avoids an entropy evaluation at zero. -/
def testBoost (a b l r z : Nat) : Bool :=
  decide (0 < z ∧ r*z < a*T ∧ (T-l)*z ≤ (T/2-b)*T ∧
    0 < gain a b l r z ∧ 1000*T^3*(bounds a b).w ≤ coeff a b l r*gain a b l r z)

/-- §5.3: common domain checks. The flag is true for the scalar bound. -/
def accept (scalar : Bool) (a b l r z : Nat) : Bool :=
  decide (0 < a ∧ b ≤ T/2 ∧ r ≤ T ∧ 0 < (bounds a b).f) &&
    if scalar then testSmall a b else testBoost a b l r z

/-- §5.3: binary subdivision data. -/
inductive Tree where
  | leaf (z : Nat)
  | p (left right : Tree)
  | s (left right : Tree)

/-- §5.3: check both children of every split, with a common midpoint. -/
def check (scalar : Bool) : Tree → Nat → Nat → Nat → Nat → Bool
  | .leaf z, a,b,l,r => accept scalar a b l r z
  | .p x y, a,b,l,r => check scalar x a ((a+b)/2) l r && check scalar y ((a+b)/2) b l r
  | .s x y, a,b,l,r => check scalar x a b l ((l+r)/2) && check scalar y a b ((l+r)/2) r

/-- §5.3: allow data to be checked in independent blocks. A concatenation
always contains both children and exactly matches their common boundary. -/
inductive Covered (scalar : Bool) : Nat → Nat → Nat → Nat → Prop where
  | checked {a b l r : Nat} (t : Tree) (h : check scalar t a b l r = true) :
      Covered scalar a b l r
  | p {a b c l r : Nat} (left : Covered scalar a c l r) (right : Covered scalar c b l r) :
      Covered scalar a b l r
  | s {a b l m r : Nat} (left : Covered scalar a b l m) (right : Covered scalar a b m r) :
      Covered scalar a b l r

end Marton.Cert
