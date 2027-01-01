module
import Mathlib.Tactic.ComputablePolynomial.MvMul
meta import Mathlib.Tactic.ComputablePolynomial.MvMul

/-!
# Tests for multiplication of `MvSparsePoly`

`mulCore` is run through `mulPacked` via `@[implemented_by]`, so these tests compare `mulPacked` and
`mulFast` with the body of `mulCore`. The field width used by `mulPacked` reaches 64 bits when the
largest exponent is between `2 ^ 62` and `2 ^ 63 - 1`.
-/

open MvSparsePoly

namespace MvSparsePolyMulTest

/-- The monomial with exponent vector `v`. -/
meta def deg {n : ℕ} (v : Vector ℕ n) : MvDegrees n where
  degrees := v.toArray
  correct := v.size_toArray
  totalDegree := v.toArray.foldl (· + ·) 0
  totalDegree_eq := rfl

/-- The polynomial with the given exponent vectors and coefficients. -/
meta def poly {n : ℕ} (l : List (Vector ℕ n × ℤ)) : MvSparsePoly ℤ n :=
  ofList (l.map fun t => (deg t.1, t.2))

/-- The body of `mulCore`, without `@[implemented_by mulPacked]`. -/
meta def mulRef {n : ℕ} (x y : MvSparsePoly ℤ n) : MvSparsePoly ℤ n :=
  ofList do
    let (i, a) ← x.terms
    let (j, b) ← y.terms
    return (i + j, a * b)

example {n : ℕ} (x y : MvSparsePoly ℤ n) : mulRef x y = mulCore x y := rfl

/-- The terms of a polynomial, as plain data. -/
meta def data {n : ℕ} (x : MvSparsePoly ℤ n) : List (Array ℕ × ℤ) :=
  x.terms.map fun t => (t.1.degrees, t.2)

/-- `mulPacked`, `mulFast` and the compiled `*` all agree with `mulRef`. -/
meta def agree {n : ℕ} (x y : MvSparsePoly ℤ n) : Bool :=
  let r := data (mulRef x y)
  data (mulPacked x y) == r && data (mulFast x y) == r && data (x * y) == r

-- `(X ^ (2 ^ 62) + 1) * (X + 1)`
#guard data (mulPacked (poly [(#v[2 ^ 62], 1), (#v[0], 1)]) (poly [(#v[1], 1), (#v[0], 1)])) ==
  [(#[2 ^ 62 + 1], 1), (#[2 ^ 62], 1), (#[1], 1), (#[0], 1)]

-- One variable, with exponents around each power of two
#guard (List.range 72).all fun k => [2 ^ k - 1, 2 ^ k, 2 ^ k + 1].all fun e => [1, 5, e].all fun f =>
  agree (poly [(#v[e], 1), (#v[0], 1)]) (poly [(#v[f], 1), (#v[0], -1)])

-- Two variables, where the packed encoding stops being used at exponents near `2 ^ 31`
#guard (List.range 72).all fun k => [2 ^ k - 1, 2 ^ k, 2 ^ k + 1].all fun e =>
  agree (poly [(#v[e, 1], 2), (#v[1, e], 3), (#v[0, 0], -1)]) (poly [(#v[e, e], 1), (#v[0, 1], 5)])

-- No variables
#guard agree (poly [(#v[], 6)]) (poly [(#v[], 7)])

end MvSparsePolyMulTest
