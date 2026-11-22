/-
# LucidoMath.Core.Bounded

Generic facts about quantities confined to the unit interval — the shape of the
lucidity carriers `M, O, λ, ξ ∈ (0,1)` and the finance opacity/ratio quantities
in `[0,1]`. Domain-agnostic; promoted here so each domain consumes one lemma
instead of re-deriving the bound.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace LucidoMath.Core

/-- The open unit interval is closed under multiplication: a product of two
numbers each strictly in `(0,1)` lies strictly in `(0,1)`. Behind the lucidity
boundary bound (`Model.lucidity_mem_Ioo`). -/
theorem mul_mem_Ioo_one {x y : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    0 < x * y ∧ x * y < 1 :=
  ⟨mul_pos hx0 hy0, by nlinarith [mul_lt_mul_of_pos_right hx1 hy0]⟩

end LucidoMath.Core
