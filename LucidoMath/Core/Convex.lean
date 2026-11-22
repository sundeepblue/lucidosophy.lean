/-
# LucidoMath.Core.Convex

The midpoint / AM–GM convexity facts shared across domains. A single lemma here
powers two domain claims: the lucidity AM–GM ceiling and the T28 credit-growth
peak. This is the Core thesis in miniature — promote the shared math once, let
the domains specialise it.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace LucidoMath.Core

/-- **AM–GM / midpoint ceiling.** A product never exceeds the square of the
average of its factors: `x*y ≤ ((x+y)/2)^2`.

Used directly by `Lucidity.Model.lucidity_le_sq_avg`, and — applied to the
factors `(1−M)` and `(M−M_min)`, whose sum is the constant `1−M_min` — it gives
the `Finance.CreditCycle.creditGrowth_peak` maximiser. -/
theorem mul_le_sq_half_add (x y : ℝ) : x * y ≤ ((x + y) / 2) ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

/-- Equality in the midpoint ceiling holds iff the factors are equal: balance
maximises the product for a fixed sum. -/
theorem mul_eq_sq_half_add_iff (x y : ℝ) :
    x * y = ((x + y) / 2) ^ 2 ↔ x = y := by
  constructor
  · intro h
    have hz : (x - y) ^ 2 = 0 := by nlinarith [h]
    have : x - y = 0 := pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp hz
    linarith
  · intro h; subst h; ring

end LucidoMath.Core
