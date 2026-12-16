import Init
open Std Lean.Grind

namespace BlendCoefficients
variable {R : Type} [CommRing R]

/-- Exact residual coefficient `c0` in the suffix Abel-summation elimination
    of the low-slot entropy deficits `x_i` for general `c <= 2` (with
    `mu = (2 - c) / (3 - c)` and `a0 = 1 - 2 * alpha_v * (1 - mu)`). With
    `alpha_star = w1 * lam1star + w2 * lam2 + theta * (2 - a0) - 2 * mu`
    and `c0 = 1 - w1 * lam1star - w2 * lam2 - 2 * theta`, we have
    `1 - theta * a0 - 2 * mu - alpha_star = c0` identically. -/
theorem suffix_abel_residual_identity
    {w1 w2 th lam1star lam2 a0 mu : R} :
    let alphaStar := w1 * lam1star + w2 * lam2 + th * (2 - a0) - 2 * mu
    let c0 := 1 - w1 * lam1star - w2 * lam2 - 2 * th
    1 - th * a0 - 2 * mu - alphaStar = c0 := by
  dsimp
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Information-coefficient balance for the three-way low-word return blend
    `(w1, w2, theta)` with `w1 + w2 + theta = 1`. Writing
    `ceff = w2 * c * lam2 + theta * cret` and
    `lam_prime = w1 * lam1 + w2 * lam2 - ceff + 2 * theta`
    (equivalently `w1 * lam1 - w2 * (c - 1) * lam2 - theta * (cret - 2)`),
    we have the exact identities `2 - lam_prime - ceff = w1 * (2 - lam1) + w2 * (2 - lam2)`
    and `lam_prime >= 0` whenever `w1 * lam1 >= w2 * (c - 1) * lam2 + theta * (cret - 2)`. -/
theorem three_way_blend_identities
    {w1 w2 th lam1 lam2 c cret : R}
    (hsum : w1 + w2 + th = 1)
    (hbal : w2 * (c - 1) * lam2 + th * (cret - 2) ≤ w1 * lam1) :
    let ceff := w2 * c * lam2 + th * cret
    let lamPrime := w1 * lam1 - w2 * (c - 1) * lam2 - th * (cret - 2)
    0 ≤ lamPrime ∧
    2 - lamPrime - ceff = w1 * (2 - lam1) + w2 * (2 - lam2) := by
  dsimp
  grind

/-- Exact generalized `c <= 2` variational gap inequality (Section 6):
    from `T - k * t <= c * z` and `Delta = T - 3 * z`, we obtain
    `(3 - c) * (2 * z + 2 * Delta) <= 2 * k * t + 2 * (2 - c) * Delta`. -/
theorem generalized_c_gap
    {c t T z k : R}
    (hcz : T - k * t ≤ c * z) :
    let Delta := T - 3 * z
    (3 - c) * (2 * z + 2 * Delta) ≤ 2 * k * t + 2 * (2 - c) * Delta := by
  dsimp
  grind

/-- Monotonicity of the low-slot gain `G(B, A + g)` in `A` at fixed
    excess `g >= 0` and positive coverage coefficient `alpha >= 0`:
    if `delta1 <= delta2` (coming from `A1 <= A2` inside `(3A + 3g - 2B)_+`),
    then `G` is nondecreasing. -/
theorem low_gain_monotone_in_coverage
    {base alpha d1 d2 : R}
    (halpha : 0 ≤ alpha) (hd : d1 ≤ d2) :
    base + alpha * d1 ≤ base + alpha * d2 := by
  have h1 : alpha * d1 ≤ alpha * d2 :=
    OrderedRing.mul_le_mul_of_nonneg_left hd halpha
  grind

end BlendCoefficients

#print axioms BlendCoefficients.three_way_blend_identities
#print axioms BlendCoefficients.suffix_abel_residual_identity
#print axioms BlendCoefficients.generalized_c_gap
#print axioms BlendCoefficients.low_gain_monotone_in_coverage
