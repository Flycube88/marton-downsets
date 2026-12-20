import Init

/-!
# Exact integer computation in Example 3.3
A balanced product of the layer recurrences avoids a linear-depth
proof and shares complete subtrees between neighboring radii. The next
module proves that these integers are the ordinary binomial volumes.
-/
namespace Marton.Bin

/-- Example 3.3: rational new-layer multiplier a/b and total increment c/b. -/
structure Block where
  a : Nat
  b : Nat
  c : Nat

def empty : Block := ⟨1,1,0⟩
def one (n i : Nat) : Block := ⟨n-i,i+1,n-i⟩
def join (u v : Block) : Block :=
  ⟨u.a*v.a, u.b*v.b, u.c*v.b+u.a*v.c⟩

/-- Example 3.3: full block of 2^t transitions starting at layer i. -/
def full (n : Nat) : Nat → Nat → Block
  | 0,i => one n i
  | t+1,i => join (full n t i) (full n t (i+2^t))

/-- Example 3.3: stop the binary subdivision at the target layer r. -/
def untilLayer (n r : Nat) : Nat → Nat → Block
  | 0,i => if i < r then one n i else empty
  | t+1,i => if i+2^t ≤ r then join (full n t i) (untilLayer n r t (i+2^t))
      else untilLayer n r t i

/-- Example 3.3: exact volume up to radius 2^16. -/
def vol (n r : Nat) : Nat :=
  let u := untilLayer n r 16 0
  (u.b+u.c)/u.b

/-- Example 3.3: exact final binomial layer. -/
def layer (n r : Nat) : Nat :=
  let u := untilLayer n r 16 0
  u.a/u.b

/-- Example 3.3: sum over nonzero tail weights. -/
def tails (n m s r : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => tails n m s r j + layer m (j+1)*vol n (s+r-(j+1))

/-- Example 3.3: the integer cardinality a. -/
def sizeA : Nat := vol 65536 32233 + vol 65552 33 - vol 65536 33

/-- Example 3.3: the integer cardinality F. For the large zero-label ball,
use the complementary radius 65536 - 2·32233 - 1 = 1069. -/
def sizeF : Nat := (2^65536 - vol 65536 1069) + tails 65536 16 32233 33 16

set_option maxRecDepth 16384 in
set_option maxHeartbeats 500000000 in
/-- Example 3.3: both strict size comparisons and the ninth-power comparison.
Only natural-number kernel reduction is used. -/
theorem check_example :
    2^65519 < sizeA ∧ sizeA < 2^65520 ∧ sizeA < sizeF ∧ sizeF^9 < 2^160 * sizeA^9 := by
  decide +kernel

end Marton.Bin
