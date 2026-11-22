/-
# LucidoMath.Lucidity.Model

Provable properties of the lucidity product M = λ·ξ (the model carrier defined in
appendix B.1.4 of LucidiTao). Per the formalizability-review doctrine, these are
properties *of the model*, never claims about the philosophy.

Sources:
  M = λ·ξ            — latex/luciditao/en/appendices/appendix_b.tex (B.1.4)
  boundary (T1)      — core-axioms-en.tex (D5/T1)
  AM-GM ceiling      — appendix_b.tex (B.13, Cor.5)
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import LucidoMath.Core.Convex
import LucidoMath.Core.Bounded

namespace LucidoMath.Lucidity.Model

/-- Lucidity as the product of Pattern-awareness `λ` and Mystery-awareness `ξ`. -/
def lucidity (lam xi : ℝ) : ℝ := lam * xi

/-- **Boundary bound (T1, model form).** If both aspects are strictly interior,
so is their product: `0<λ<1 ∧ 0<ξ<1 → 0 < λ·ξ < 1`. -/
-- claim: lucidity:model.boundary-bound
theorem lucidity_mem_Ioo {lam xi : ℝ}
    (hl : 0 < lam) (hl1 : lam < 1) (hx : 0 < xi) (hx1 : xi < 1) :
    0 < lucidity lam xi ∧ lucidity lam xi < 1 := by
  unfold lucidity
  exact Core.mul_mem_Ioo_one hl hl1 hx hx1

/-- **Lucidity collapse.** `M = 0` iff one of the two aspects vanishes — the
formal form of "lucidity is lost if either Pattern or Mystery awareness is lost." -/
-- claim: lucidity:model.collapse
theorem lucidity_eq_zero {lam xi : ℝ} :
    lucidity lam xi = 0 ↔ lam = 0 ∨ xi = 0 := mul_eq_zero

/-- **AM-GM ceiling (B.13, Cor.5).** Lucidity is bounded by the square of the
average of its aspects: `λ·ξ ≤ ((λ+ξ)/2)²`. -/
-- claim: lucidity:model.amgm-ceiling
theorem lucidity_le_sq_avg (lam xi : ℝ) :
    lucidity lam xi ≤ ((lam + xi) / 2) ^ 2 := by
  unfold lucidity
  exact Core.mul_le_sq_half_add lam xi

/-- The ceiling is attained iff the two aspects are balanced (`λ = ξ`) — balance
maximizes lucidity for a fixed aspect-sum. -/
theorem lucidity_eq_sq_avg_iff (lam xi : ℝ) :
    lucidity lam xi = ((lam + xi) / 2) ^ 2 ↔ lam = xi := by
  unfold lucidity
  exact Core.mul_eq_sq_half_add_iff lam xi

/-! ### Joint reading (B.1.4 scholium "What the product leaves out")

Read one encounter as a sample point; `a, b, c, d` are the masses of the four
cells `L∩X, L∩Xᶜ, Lᶜ∩X, Lᶜ∩Xᶜ` (summing to 1), so `λ = a+b`, `ξ = a+c`. -/

/-- **Joint probability = product + covariance.** `P(L∩X) − λξ` equals the
cross-product `ad − bc`, the covariance of the two indicators; it vanishes
exactly under independence, so `λξ` is the joint probability only then. -/
-- claim: lucidity:model.joint-cov
theorem joint_sub_lucidity_eq_cov {a b c d : ℝ} (h : a + b + c + d = 1) :
    a - lucidity (a + b) (a + c) = a * d - b * c := by
  unfold lucidity
  have hd : d = 1 - a - b - c := by linarith
  subst hd
  ring

/-- **Disenchantment as a statable question.** With `λ > 0`, understanding lowers
reverence (`P(X|L) < P(X)`) iff the joint falls below the product. -/
-- claim: lucidity:model.disenchantment
theorem cond_lt_iff_joint_lt_lucidity {a b c : ℝ} (hl : 0 < a + b) :
    a / (a + b) < a + c ↔ a < lucidity (a + b) (a + c) := by
  unfold lucidity
  rw [div_lt_iff₀ hl]
  constructor <;> intro h <;> linarith

end LucidoMath.Lucidity.Model
