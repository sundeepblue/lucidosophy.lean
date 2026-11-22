/-
# LucidoMath.Lucidity.AppendixB

Properties of the models in appendix B of Lucidosophy (luciditao v28.40.0), checked
section by section in the 2026-09 proof pass. As in `Model`, these are properties
*of the models*, never claims about the philosophy.

Refutation lemmas (`*_counterexample`, `*_separable`) pin down statements the book
used to make and has since corrected; they guard against those statements coming back.

Sources (all latex/luciditao/en/appendices/appendix_b.tex):
  product bounds, reallocation, uniqueness  B.1.4, B.13
  finite-case ceiling λ ≤ 1/2               B.1.4
  selection raises mean fitness             B.4
  dual-face ceiling falls with n            B.14
  master equation equilibrium, stability    B.15
  pairwise contraction                      B.16
  obscuration game                          B.11
  trust threshold (T8)                      B.18
-/
import Mathlib

namespace LucidoMath.Lucidity.AppendixB

/-! ## B.13 · the lucidity product -/

/-- **Strict quarter ceiling.** With a nonempty unaware region (`λ + ξ < 1`),
lucidity stays strictly below `1/4`. -/
-- claim: lucidity:b13.quarter-ceiling
theorem mul_lt_quarter {lam xi : ℝ} (hl : 0 ≤ lam) (hx : 0 ≤ xi) (h : lam + xi < 1) :
    lam * xi < 1 / 4 := by
  nlinarith [sq_nonneg (lam - xi)]

/-- **Lucidity never exceeds its weaker aspect.** -/
-- claim: lucidity:b13.le-min
theorem mul_le_min {lam xi : ℝ} (hl : 0 ≤ lam) (hl1 : lam ≤ 1) (hx : 0 ≤ xi) (hx1 : xi ≤ 1) :
    lam * xi ≤ min lam xi := by
  rcases le_total lam xi with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

/-- **Euclidean ceiling.** `λξ ≤ (λ² + ξ²)/2`; at `r = 1` this is the half-lucidity
value, which depends on choosing the Euclidean norm and `r = 1`. -/
-- claim: lucidity:b13.euclid-ceiling
theorem mul_le_half_sq (lam xi : ℝ) : lam * xi ≤ (lam ^ 2 + xi ^ 2) / 2 := by
  nlinarith [sq_nonneg (lam - xi)]

/-- **Reallocation favours the weaker aspect.** Moving effort `t` from `λ` to `ξ`
changes lucidity at rate `λ - ξ`, positive exactly when `ξ` is the weaker aspect. -/
-- claim: lucidity:b13.reallocation
theorem reallocation_hasDerivAt (lam xi : ℝ) :
    HasDerivAt (fun t : ℝ => (lam - t) * (xi + t)) (lam - xi) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => lam - t) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub lam
  have h2 : HasDerivAt (fun t : ℝ => xi + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add xi
  convert h1.mul h2 using 1
  ring

/-- **Uniqueness from linear reciprocity.** If the marginal return of `λ` is `c·ξ`
everywhere and lucidity vanishes at `λ = 0`, then `f(λ, ξ) = c·λ·ξ`. The product is
fixed up to the constant `c`; `c = 1` is a normalization. -/
-- claim: lucidity:b13.product-unique
theorem product_unique (f : ℝ → ℝ → ℝ) (c : ℝ)
    (hd : ∀ lam xi, HasDerivAt (fun l => f l xi) (c * xi) lam)
    (h0 : ∀ xi, f 0 xi = 0) (lam xi : ℝ) :
    f lam xi = c * lam * xi := by
  set g : ℝ → ℝ := fun l => f l xi - c * l * xi with hg
  have hgd : ∀ l, HasDerivAt g 0 l := by
    intro l
    have h := (hd l xi).sub ((hasDerivAt_id l).const_mul c |>.mul_const xi)
    simpa [hg, mul_comm, mul_left_comm, mul_assoc] using h
  have hconst : g lam = g 0 :=
    is_const_of_deriv_eq_zero (fun l => (hgd l).differentiableAt) (fun l => (hgd l).deriv) lam 0
  simp [hg, h0] at hconst
  linarith

/-- **Polar separability does not single out the product.** The harmonic mean also
splits into a radial factor times an angular factor. (Refutes the old B.13 argument.) -/
-- claim: lucidity:b13.harmonic-separable
theorem harmonic_mean_separable (r c s : ℝ) (hr : 0 < r) (hcs : 0 < c + s) :
    2 * (r * c) * (r * s) / (r * c + r * s) = r * (2 * c * s / (c + s)) := by
  have : r * c + r * s = r * (c + s) := by ring
  rw [this]
  field_simp

/-! ## B.1.4 · the finite-case ceiling -/

/-- **Finite-case ceiling (arithmetic core).** A proper sub-σ-algebra of a finite
σ-algebra has a cardinality that divides the whole (both are powers of two), so the
counting ratio `|F_a| / |F|` is at most `1/2`. Hence counting alone never yields
values such as `λ = 0.8`. -/
-- claim: lucidity:b1.finite-half
theorem finite_ratio_le_half {a b : ℕ} (ha : 0 < a) (hdvd : a ∣ b) (hne : a ≠ b) :
    (a : ℝ) / b ≤ 1 / 2 := by
  obtain ⟨k, rfl⟩ := hdvd
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · simp
    · simp at hne
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  rw [Nat.cast_mul, div_le_iff₀ (by positivity)]
  nlinarith

/-- The powers-of-two case directly: `2^j / 2^k ≤ 1/2` for `j < k`. -/
theorem pow_two_ratio_le_half {j k : ℕ} (h : j < k) :
    (2 : ℝ) ^ j / 2 ^ k ≤ 1 / 2 := by
  have := finite_ratio_le_half (a := 2 ^ j) (b := 2 ^ k) (by positivity) (pow_dvd_pow 2 h.le)
    (Nat.pow_lt_pow_right (by norm_num) h).ne
  push_cast at this
  exact this

/-! ## B.4 · selection -/

/-- **Selection raises mean fitness.** After one replicator step `p ↦ p·f / ⟨f⟩`,
the mean fitness does not fall: `⟨f⟩ ≤ ⟨f²⟩ / ⟨f⟩`. (What need not fall is entropy:
see the B.4 correction.) -/
-- claim: lucidity:b4.mean-fitness
theorem mean_fitness_le {ι : Type*} (s : Finset ι) (p f : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    (hmean : 0 < ∑ i ∈ s, p i * f i) :
    ∑ i ∈ s, p i * f i ≤ (∑ i ∈ s, p i * f i ^ 2) / ∑ i ∈ s, p i * f i := by
  rw [le_div_iff₀ hmean]
  -- Cauchy–Schwarz with weights p: (Σ p f)² ≤ (Σ p)(Σ p f²)
  have key : (∑ i ∈ s, p i * f i) ^ 2 ≤ (∑ i ∈ s, p i) * ∑ i ∈ s, p i * f i ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (p i))
      (fun i => Real.sqrt (p i) * f i)
    have e1 : ∀ i ∈ s, Real.sqrt (p i) * (Real.sqrt (p i) * f i) = p i * f i := by
      intro i hi; rw [← mul_assoc, Real.mul_self_sqrt (hp i hi)]
    have e2 : ∀ i ∈ s, Real.sqrt (p i) ^ 2 = p i := fun i hi => Real.sq_sqrt (hp i hi)
    have e3 : ∀ i ∈ s, (Real.sqrt (p i) * f i) ^ 2 = p i * f i ^ 2 := by
      intro i hi; rw [mul_pow, Real.sq_sqrt (hp i hi)]
    rwa [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at this
  rw [hsum, one_mul] at key
  nlinarith [key]

/-! ## B.14 · the dual face -/

/-- **The n-face ceiling falls with n.** With the squared ceiling `c n = (r²/n)^n`,
`c (n+1) < c n` for every `n ≥ 1` whenever `0 < r² < 4` (the book's range `r < √2`
is well inside). So `n = 2` is best only among `n ≥ 2`; `n = 1` is excluded on
philosophical grounds, not by the model. -/
-- claim: lucidity:b14.ceiling-decreasing
theorem face_ceiling_decreasing {q : ℝ} (hq : 0 < q) (hq4 : q < 4) {n : ℕ} (hn : 1 ≤ n) :
    (q / (n + 1)) ^ (n + 1) < (q / n) ^ n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  -- (1 + 1/n)^n ≥ 2 (Bernoulli)
  have hb : (2 : ℝ) ≤ (1 + 1 / (n : ℝ)) ^ n := by
    have := one_add_mul_le_pow (a := 1 / (n : ℝ)) (by
      have : (0 : ℝ) ≤ 1 / n := by positivity
      linarith) n
    have hmul : (n : ℝ) * (1 / n) = 1 := by field_simp
    linarith [hmul ▸ this]
  have hratio : (q / (n + 1)) ^ (n + 1) = (q / n) ^ n * (q / (n + 1)) *
      (1 / (1 + 1 / (n : ℝ))) ^ n := by
    have : (1 / (1 + 1 / (n : ℝ))) = n / (n + 1) := by field_simp
    rw [this, pow_succ, div_pow, div_pow, div_pow]
    field_simp
  rw [hratio]
  have hpos : 0 < (q / n) ^ n := by positivity
  have hsmall : q / (n + 1) * (1 / (1 + 1 / (n : ℝ))) ^ n < 1 := by
    rw [one_div_pow, ← div_eq_mul_one_div, div_div, div_lt_one (by positivity)]
    have : (2 : ℝ) * 2 ≤ (n + 1) * (1 + 1 / (n : ℝ)) ^ n := by
      apply mul_le_mul (by linarith) hb (by norm_num) (by linarith)
    linarith
  calc (q / n) ^ n * (q / (n + 1)) * (1 / (1 + 1 / (n : ℝ))) ^ n
      = (q / n) ^ n * (q / (n + 1) * (1 / (1 + 1 / (n : ℝ))) ^ n) := by ring
    _ < (q / n) ^ n * 1 := by exact mul_lt_mul_of_pos_left hsmall hpos
    _ = (q / n) ^ n := mul_one _

/-! ## B.15 · the four-mode master equation -/

/-- Right-hand side of the master equation, `K = sin 2θ` the static ceiling at the
given angle and `s = sin 2θ` the balance factor. -/
noncomputable def master (α γ K s M : ℝ) : ℝ := α * M * (1 - M / K) * s - γ * M

/-- **Equilibrium.** A nonzero rest point satisfies `M* = K·(1 - γ/(α s))`; so `M* < K`,
and the master equation can never settle above the static ceiling of B.13. -/
-- claim: lucidity:b15.equilibrium
theorem master_equilibrium {α γ K s M : ℝ} (hK : K ≠ 0) (has : α * s ≠ 0) (hM : M ≠ 0) :
    master α γ K s M = 0 ↔ M = K * (1 - γ / (α * s)) := by
  have hα : α ≠ 0 := left_ne_zero_of_mul has
  have hs : s ≠ 0 := right_ne_zero_of_mul has
  unfold master
  constructor
  · intro h
    have h' : M * ((1 - M / K) * (α * s) - γ) = 0 := by linarith [h]
    rcases mul_eq_zero.mp h' with h0 | h1
    · exact absurd h0 hM
    · have e : 1 - M / K = γ / (α * s) := by
        rw [eq_div_iff has]; linarith
      rw [← e]; field_simp; ring
  · intro h
    subst h
    field_simp
    ring

/-- The rest point sits strictly below the ceiling when dissipation is positive. -/
theorem master_equilibrium_lt {α γ K s : ℝ} (hK : 0 < K) (has : 0 < α * s) (hγ : 0 < γ) :
    K * (1 - γ / (α * s)) < K := by
  have : 0 < γ / (α * s) := div_pos hγ has
  nlinarith

/-- **Stability.** With `ρ = α s - γ`, the linearization is `ρ` at `0` and `-ρ` at `M*`:
for `ρ > 0` the origin repels and `M*` attracts (a transcritical exchange at `ρ = 0`). -/
-- claim: lucidity:b15.stability
theorem master_deriv (α γ K s M : ℝ) (hK : K ≠ 0) :
    HasDerivAt (master α γ K s) (α * s * (1 - 2 * M / K) - γ) M := by
  have hf : master α γ K s = fun M => (α * s - γ) * M - (α * s / K) * M ^ 2 := by
    funext x; unfold master; field_simp; ring
  rw [hf]
  have := ((hasDerivAt_id M).const_mul (α * s - γ)).sub ((hasDerivAt_pow 2 M).const_mul (α * s / K))
  convert this using 1
  field_simp; ring

theorem master_deriv_zero (α γ K s : ℝ) (hK : K ≠ 0) :
    HasDerivAt (master α γ K s) (α * s - γ) 0 := by
  simpa using master_deriv α γ K s 0 hK

theorem master_deriv_rest (α γ K s : ℝ) (hK : K ≠ 0) (has : α * s ≠ 0) :
    HasDerivAt (master α γ K s) (-(α * s - γ)) (K * (1 - γ / (α * s))) := by
  have hα : α ≠ 0 := left_ne_zero_of_mul has
  have hs : s ≠ 0 := right_ne_zero_of_mul has
  convert master_deriv α γ K s (K * (1 - γ / (α * s))) hK using 1
  field_simp
  ring

/-! ## B.16 · multi-agent dynamics -/

/-- **Pairwise contraction.** For the single-agent field `F(z) = α z (1 - z) s - γ z` and
`0 ≤ y ≤ x`, `F x - F y ≤ (α s - γ)(x - y)`. With diffusive coupling `β` this gives
`d/dt |M_i - M_j| ≤ (β* - β)|M_i - M_j|`, `β* = α s - γ`: a sufficient condition for
uniform contraction, not a critical threshold. -/
-- claim: lucidity:b16.contraction
theorem field_contraction {α s γ x y : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (hy : 0 ≤ y) (hyx : y ≤ x) :
    (α * x * (1 - x) * s - γ * x) - (α * y * (1 - y) * s - γ * y) ≤ (α * s - γ) * (x - y) := by
  have hxy : 0 ≤ x - y := by linarith
  have has : 0 ≤ α * s := mul_nonneg hα hs
  have key : (α * x * (1 - x) * s - γ * x) - (α * y * (1 - y) * s - γ * y)
      = (x - y) * (α * s * (1 - x - y) - γ) := by ring
  rw [key]
  nlinarith [mul_nonneg has (add_nonneg (le_trans hy hyx) hy), mul_nonneg hxy (mul_nonneg has (add_nonneg (le_trans hy hyx) hy))]

/-! ## B.11 · the obscuration game -/

/-- **Strict dominance gives a unique equilibrium.** In a symmetric two-action game
where obscuring (`true`) strictly beats lucid play (`false`) against either reply,
the only pure Nash equilibrium is mutual obscuration. -/
-- claim: lucidity:b11.obscuration-equilibrium
theorem dominant_unique_nash (u : Bool → Bool → ℝ)
    (hdom : ∀ b, u false b < u true b) (a b : Bool)
    (hne : (∀ a', u a' b ≤ u a b) ∧ (∀ b', u b' a ≤ u b a)) :
    a = true ∧ b = true := by
  constructor
  · cases a
    · exact absurd (hne.1 true) (not_le.mpr (hdom b))
    · rfl
  · cases b
    · exact absurd (hne.2 true) (not_le.mpr (hdom a))
    · rfl

/-! ## B.18 · the trust threshold (T8) -/

/-- In the threshold model, cooperation needs `β ξ_j > γ_i` and `β ξ_i > γ_j`. -/
def cooperates (β γi γj ξi ξj : ℝ) : Prop := β * ξj > γi ∧ β * ξi > γj

/-- **T8, sufficient form.** Above `γ_max / min ξ` both conditions hold. -/
-- claim: lucidity:b18.trust-sufficient
theorem trust_sufficient {β γi γj ξi ξj : ℝ} (hγi : 0 ≤ γi)
    (hξi : 0 < ξi) (hξj : 0 < ξj)
    (h : β > max γi γj / min ξi ξj) : cooperates β γi γj ξi ξj := by
  have hm : 0 < min ξi ξj := lt_min hξi hξj
  have hβ : β * min ξi ξj > max γi γj := by
    rwa [gt_iff_lt, div_lt_iff₀ hm] at h
  have hβ0 : 0 ≤ β := by
    by_contra hneg
    push Not at hneg
    have : β * min ξi ξj < 0 := mul_neg_of_neg_of_pos hneg hm
    linarith [le_max_left γi γj]
  constructor
  · have : β * min ξi ξj ≤ β * ξj := mul_le_mul_of_nonneg_left (min_le_right _ _) hβ0
    linarith [le_max_left γi γj]
  · have : β * min ξi ξj ≤ β * ξi := mul_le_mul_of_nonneg_left (min_le_left _ _) hβ0
    linarith [le_max_right γi γj]

/-- **T8 is not necessary when dissipation rates differ.** With `γ = (1, 0.1)` and
`ξ = (0.1, 1)`, coupling `β = 2` already cooperates, although `γ_max / min ξ = 10`.
(Refutes the old "only when" form.) -/
-- claim: lucidity:b18.trust-not-necessary
theorem trust_not_necessary_counterexample :
    cooperates 2 1 (1 / 10) (1 / 10) 1 ∧ (2 : ℝ) < max 1 (1 / 10) / min (1 / 10) 1 := by
  unfold cooperates
  norm_num

/-- With a common, nonnegative dissipation rate the threshold is exact: cooperation iff `β > γ / min ξ`. -/
-- claim: lucidity:b18.trust-common-gamma
theorem trust_iff_common {β γ ξi ξj : ℝ} (hγ : 0 ≤ γ) (hξi : 0 < ξi) (hξj : 0 < ξj) :
    cooperates β γ γ ξi ξj ↔ β > γ / min ξi ξj := by
  have hm : 0 < min ξi ξj := lt_min hξi hξj
  unfold cooperates
  show (γ < β * ξj ∧ γ < β * ξi) ↔ γ / min ξi ξj < β
  rw [div_lt_iff₀ hm]
  rcases le_total ξi ξj with h | h
  · rw [min_eq_left h]
    constructor
    · rintro ⟨_, h2⟩; linarith
    · intro h2
      refine ⟨?_, by linarith⟩
      rcases le_or_gt 0 β with hb | hb
      · nlinarith [mul_le_mul_of_nonneg_left h hb]
      · nlinarith [mul_neg_of_neg_of_pos hb hξi]
  · rw [min_eq_right h]
    constructor
    · rintro ⟨h1, _⟩; linarith
    · intro h1
      refine ⟨by linarith, ?_⟩
      rcases le_or_gt 0 β with hb | hb
      · nlinarith [mul_le_mul_of_nonneg_left h hb]
      · nlinarith [mul_neg_of_neg_of_pos hb hξj]

end LucidoMath.Lucidity.AppendixB
