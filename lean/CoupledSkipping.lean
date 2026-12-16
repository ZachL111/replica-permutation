import Init
open Std Lean.Grind

namespace CoupledSkipping
variable {R : Type} [CommRing R]

/-- Per-slot potential `Psi(xi + u)` in Regime 2 (`0 <= u <= Delta`):
    `Psi(xi + u) = hi + c0 * (xi + u) - (c0 + ceff) * u = hi + c0 * xi - ceff * u`. -/
theorem psi_regime_middle_identity
    {hi c0 ceff xi u : R} :
    hi + c0 * (xi + u) - (c0 + ceff) * u = hi + c0 * xi - ceff * u := by
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Exact algebraic rearrangement of the single-experiment residual
    `c0 * (e + u) - ceff * w = c0 * (e + u + w) - (c0 + ceff) * w`,
    combining the per-slot bounds into the piecewise potential `Psi`. -/
theorem residual_rearrangement
    {Hstar k hi Icnt Gsum c0 ceff e u w sumD sumW : R}
    (hc0 : 0 ≤ c0)
    (hceff : 0 ≤ ceff)
    (hBase : hi * Icnt + Gsum + c0 * (e + u) - ceff * w ≤ Hstar * k)
    (hEUW : sumD ≤ e + u + w)
    (hW : w ≤ sumW) :
    hi * Icnt + Gsum + c0 * sumD - (c0 + ceff) * sumW ≤ Hstar * k := by
  have h1 : c0 * sumD ≤ c0 * (e + u + w) :=
    OrderedRing.mul_le_mul_of_nonneg_left hEUW hc0
  have hsum_nonneg : 0 ≤ c0 + ceff := by grind
  have h2 : (c0 + ceff) * w ≤ (c0 + ceff) * sumW :=
    OrderedRing.mul_le_mul_of_nonneg_left hW hsum_nonneg
  grind

/-- Per-slot potential `Psi(d)` in Regime 1 (`0 <= d <= xi`):
    `I = 1`, `w_slot = 0`, so `Psi(d) = (xi - s/2) + c0 * d >= xi - s/2`. -/
theorem psi_regime_below_xi
    {hi c0 d : R} (hc0 : 0 ≤ c0) (hd : 0 ≤ d) :
    hi ≤ hi + c0 * d := by
  have h1 : 0 ≤ c0 * d := OrderedRing.mul_nonneg hc0 hd
  grind

/-- Pointwise monotonicity of `Psi_{xi + Delta}(xi + u)` in `xi` (hence in `A`)
    at fixed excess `u >= 0` and fixed `Delta > 0`, both when `u <= Delta`
    (writing `half_s := s / 2` so `hi = xi - half_s`) and when `u > Delta`. -/
theorem psi_monotone_in_xi_middle
    {xi1 xi2 half_s c0 ceff u : R}
    (hxi : xi1 ≤ xi2) (hc0 : 0 ≤ c0) :
    (xi1 - half_s) + c0 * xi1 - ceff * u ≤ (xi2 - half_s) + c0 * xi2 - ceff * u := by
  have h1 : c0 * xi1 ≤ c0 * xi2 :=
    OrderedRing.mul_le_mul_of_nonneg_left hxi hc0
  grind

theorem psi_monotone_in_xi_tail
    {xi1 xi2 c0 u : R}
    (hxi : xi1 ≤ xi2) (hc0 : 0 ≤ c0) :
    c0 * (xi1 + u) ≤ c0 * (xi2 + u) := by
  have h1 : xi1 + u ≤ xi2 + u := by grind
  exact OrderedRing.mul_le_mul_of_nonneg_left h1 hc0

/-- Two-experiment convex averaging: if both experiments hold on the same
    slot sets `(H, J)` with weights `p1, p2 >= 0`, `p1 + p2 = 1`, then the
    averaged bound holds with averaged target `p1 * H1 + p2 * H2` and
    averaged potentials. -/
theorem two_experiment_average
    {p1 p2 H1 H2 P1 P2 G1 G2 k : R}
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (h1 : P1 + G1 ≤ H1 * k)
    (h2 : P2 + G2 ≤ H2 * k) :
    (p1 * P1 + p2 * P2) + (p1 * G1 + p2 * G2) ≤ (p1 * H1 + p2 * H2) * k := by
  have ha := OrderedRing.mul_le_mul_of_nonneg_left h1 hp1
  have hb := OrderedRing.mul_le_mul_of_nonneg_left h2 hp2
  grind

end CoupledSkipping

#print axioms CoupledSkipping.residual_rearrangement
#print axioms CoupledSkipping.psi_regime_below_xi
#print axioms CoupledSkipping.psi_regime_middle_identity
#print axioms CoupledSkipping.psi_monotone_in_xi_middle
#print axioms CoupledSkipping.psi_monotone_in_xi_tail
#print axioms CoupledSkipping.two_experiment_average
