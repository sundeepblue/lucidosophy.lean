/-
# LucidoMath.Lucidity.AppendixB2

Second batch of Appendix B (Lucidosophy, luciditao v29.0.0) formalization: pure
mathematical derivations in B.6-B.8 and B.13-B.16 that the 2026-09 inventory marked
DER and that the first batch (`AppendixB`) did not cover. As in `AppendixB`, these
are properties *of the models*, never claims about the philosophy.

Source: latex/luciditao/en/appendices/appendix_b.tex
-/
import Mathlib
import LucidoMath.Lucidity.AppendixB

open Real Finset Filter Topology

namespace LucidoMath.Lucidity.AppendixB

/-! ## B.13 · polar form, the π/2 multiplier, the unconstrained ceiling -/

/-- **Polar representation.** With `λ = r cos θ`, `ξ = r sin θ`: `λξ = (r²/2) sin 2θ`. -/
theorem polar_form (r θ : ℝ) :
    (r * cos θ) * (r * sin θ) = r ^ 2 / 2 * sin (2 * θ) := by
  rw [sin_two_mul]; ring

/-- At fixed richness `r`, lucidity never exceeds `r²/2`. -/
theorem polar_max (r θ : ℝ) :
    r ^ 2 / 2 * sin (2 * θ) ≤ r ^ 2 / 2 := by
  have := sin_le_one (2 * θ)
  have h : 0 ≤ r ^ 2 / 2 := by positivity
  nlinarith

/-- **Maximum at balance.** For `r ≠ 0` and `θ ∈ (0, π/2)`, the ceiling `r²/2` is
attained exactly at `θ = π/4`, i.e. `λ = ξ`. -/
-- claim: lucidity:b13.polar-max
theorem polar_max_iff {r θ : ℝ} (hr : r ≠ 0) (h0 : 0 < θ) (h1 : θ < π / 2) :
    r ^ 2 / 2 * sin (2 * θ) = r ^ 2 / 2 ↔ θ = π / 4 := by
  have hr2 : r ^ 2 / 2 ≠ 0 := by positivity
  constructor
  · intro h
    have hs : sin (2 * θ) = 1 := by
      have := mul_left_cancel₀ hr2 (h.trans (mul_one _).symm)
      exact this
    rw [sin_eq_one_iff] at hs
    obtain ⟨k, hk⟩ := hs
    have hk' : (k : ℝ) * (2 * π) = 2 * θ - π / 2 := by linarith
    have hlo : -π / 2 < (k : ℝ) * (2 * π) := by rw [hk']; linarith
    have hhi : (k : ℝ) * (2 * π) < π / 2 := by rw [hk']; linarith
    have hk0 : k = 0 := by
      have hpi := pi_pos
      have a : (-1 : ℝ) < k := by
        by_contra hc; push Not at hc; nlinarith
      have b : (k : ℝ) < 1 := by
        by_contra hc; push Not at hc; nlinarith
      have a' : (-1 : ℤ) < k := by exact_mod_cast a
      have b' : k < (1 : ℤ) := by exact_mod_cast b
      omega
    subst hk0
    simp at hk
    linarith
  · rintro rfl
    have : 2 * (π / 4) = π / 2 := by ring
    rw [this, sin_pi_div_two, mul_one]

/-- **Corollary 3 (π/2 multiplier).** The uniform average of `(r²/2) sin 2θ` over
`θ ∈ (0, π/2)` is `r²/π`; the balanced value `r²/2` is therefore `π/2` times it. -/
-- claim: lucidity:b13.pi-half-multiplier
theorem pi_half_multiplier (r : ℝ) :
    2 / π * ∫ θ in (0:ℝ)..(π / 2), r ^ 2 / 2 * sin (2 * θ) = r ^ 2 / π := by
  have h : ∀ θ, r ^ 2 / 2 * sin (2 * θ) = r ^ 2 * (sin θ * cos θ) := by
    intro θ; rw [sin_two_mul]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_sin_mul_cos₁]
  simp
  field_simp

/-- **The multiplier depends on the averaging measure.** Averaging `λ(S − λ)` uniformly
along `λ + ξ = S` gives `S²/6` (against the balanced `S²/4`: a multiplier of `3/2`). -/
theorem segment_average {S : ℝ} (hS : S ≠ 0) :
    1 / S * ∫ l in (0:ℝ)..S, l * (S - l) = S ^ 2 / 6 := by
  have : ∀ l : ℝ, l * (S - l) = S * l - l ^ 2 := fun l => by ring
  simp_rw [this]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
  · simp [integral_pow]
    field_simp
    ring
  · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
  · exact (continuous_pow 2).intervalIntegrable _ _

/-! ## B.14 · n-face ceilings under the quadratic, linear and box constraints -/

/-- **Unconstrained supremum.** On the whole domain `(0,1)²` that T1 allows, the
supremum of `λξ` is `1` (approached, never attained). -/
-- claim: lucidity:b13.unconstrained-sup
theorem sup_unit_square :
    IsLUB {m : ℝ | ∃ l x : ℝ, 0 < l ∧ l < 1 ∧ 0 < x ∧ x < 1 ∧ m = l * x} 1 := by
  constructor
  · rintro m ⟨l, x, hl, hl1, hx, hx1, rfl⟩
    nlinarith
  · intro b hb
    by_contra hlt
    push Not at hlt
    -- pick t = max (1/2) ((b+1)/2) ... use t with t^2 > b
    set t : ℝ := max (1 / 2) ((1 + max b 0) / 2) with ht
    have hb0 : max b 0 < 1 := max_lt hlt (by norm_num)
    have ht1 : t < 1 := max_lt (by norm_num) (by linarith)
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hmem : t * t ∈ {m : ℝ | ∃ l x : ℝ, 0 < l ∧ l < 1 ∧ 0 < x ∧ x < 1 ∧ m = l * x} :=
      ⟨t, t, ht0, ht1, ht0, ht1, rfl⟩
    have := hb hmem
    have htb : max b 0 < t * t := by
      have h1 : (1 + max b 0) / 2 ≤ t := le_max_right _ _
      have h2 : 0 ≤ max b 0 := le_max_right _ _
      nlinarith
    linarith [le_max_left b 0]

/-- AM-GM in product form: `∏ zᵢ ≤ (Σ zᵢ / n)ⁿ` for nonnegative `zᵢ`. -/
theorem prod_le_mean_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) :
    ∏ i ∈ s, z i ≤ ((∑ i ∈ s, z i) / s.card) ^ s.card := by
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hw : ∑ i ∈ s, (1 / (s.card : ℝ)) = 1 := by
    rw [sum_const, nsmul_eq_mul]; field_simp
  have key := geom_mean_le_arith_mean_weighted s (fun _ => 1 / (s.card : ℝ)) z
    (fun _ _ => by positivity) hw hz
  have hrhs : ∑ i ∈ s, 1 / (s.card : ℝ) * z i = (∑ i ∈ s, z i) / s.card := by
    rw [← Finset.mul_sum]; ring
  rw [hrhs] at key
  have hlhs0 : 0 ≤ ∏ i ∈ s, z i ^ (1 / (s.card : ℝ)) :=
    prod_nonneg fun i hi => rpow_nonneg (hz i hi) _
  have hp := pow_le_pow_left₀ hlhs0 key s.card
  have e : (∏ i ∈ s, z i ^ (1 / (s.card : ℝ))) ^ s.card = ∏ i ∈ s, z i := by
    rw [← prod_pow]
    refine prod_congr rfl fun i hi => ?_
    rw [← rpow_natCast, ← rpow_mul (hz i hi)]
    field_simp
    simp
  rwa [e] at hp

/-- **Dual-face theorem, AM-GM step.** Under `Σ xᵢ² = r²`, `(∏ xᵢ)² ≤ (r²/n)ⁿ`, i.e.
`|𝓜ₙ| ≤ rⁿ / n^{n/2}`. (That the ceiling falls with `n` is `face_ceiling_decreasing`.) -/
-- claim: lucidity:b14.quadratic-ceiling
theorem nface_quadratic_ceiling {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (r : ℝ)
    (hr : ∑ i, x i ^ 2 = r ^ 2) :
    (∏ i, x i) ^ 2 ≤ (r ^ 2 / n) ^ n := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have := prod_le_mean_pow Finset.univ hne (fun i => x i ^ 2) (fun i _ => sq_nonneg _)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  rw [← prod_pow, ← hr]; exact this

/-- **Linear constraint.** Under `Σ xᵢ = S` with `xᵢ ≥ 0`, `∏ xᵢ ≤ (S/n)ⁿ`; this ceiling
falls with `n` for `0 < S < 2` by `face_ceiling_decreasing` (with `q = S`). -/
-- claim: lucidity:b14.linear-ceiling
theorem nface_linear_ceiling {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (S : ℝ)
    (hS : ∑ i, x i = S) :
    ∏ i, x i ≤ (S / n) ^ n := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have := prod_le_mean_pow Finset.univ hne x (fun i _ => hx i)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  rw [← hS]; exact this

/-- **The cap `xᵢ < 1` carries the argument.** Without it, three faces beat two exactly
when `r² > 27/4`, i.e. `r > 3√3/2 ≈ 2.60` (squared ceilings `(q/3)³` vs `(q/2)²`, `q = r²`). -/
-- claim: lucidity:b14.cap-necessary
theorem three_beats_two_iff {q : ℝ} (hq : 0 < q) :
    (q / 2) ^ 2 < (q / 3) ^ 3 ↔ 27 / 4 < q := by
  constructor
  · intro h; nlinarith [sq_nonneg q]
  · intro h; nlinarith [sq_nonneg q, mul_pos hq hq]

/-- **Box constraint.** With only `xᵢ ∈ (0,1)`, `sup ∏ xᵢ = 1` for every `n`: the n-face
ordering does not extend to every symmetric constraint. -/
-- claim: lucidity:b14.box-sup
theorem box_sup (n : ℕ) :
    IsLUB {m : ℝ | ∃ x : Fin n → ℝ, (∀ i, 0 < x i ∧ x i < 1) ∧ m = ∏ i, x i} 1 := by
  constructor
  · rintro m ⟨x, hx, rfl⟩
    exact (Finset.prod_le_one (fun i _ => (hx i).1.le) (fun i _ => (hx i).2.le))
  · intro b hb
    by_contra hlt
    push Not at hlt
    -- t^n → 1 as t → 1⁻
    have hc : Filter.Tendsto (fun t : ℝ => t ^ n) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
      have := ((continuous_pow n : Continuous (fun t : ℝ => t ^ n)).tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
      simpa using this
    have hev : ∀ᶠ t in nhdsWithin (1:ℝ) (Set.Iio 1), b < t ^ n :=
      hc.eventually (lt_mem_nhds hlt)
    have hev2 : ∀ᶠ t in nhdsWithin (1:ℝ) (Set.Iio 1), (1 / 2 : ℝ) < t :=
      (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).eventually
        (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num))
    have hev3 : ∀ᶠ t in nhdsWithin (1:ℝ) (Set.Iio 1), t < 1 := self_mem_nhdsWithin
    obtain ⟨t, h1, h2, h3⟩ := (hev.and (hev2.and hev3)).exists
    have hmem : t ^ n ∈ {m : ℝ | ∃ x : Fin n → ℝ, (∀ i, 0 < x i ∧ x i < 1) ∧ m = ∏ i, x i} :=
      ⟨fun _ => t, fun _ => ⟨by linarith, h3⟩, by simp⟩
    linarith [hb hmem]

/-! ## B.15 · steady state, invariance of the ceiling, closed-form solutions -/

/-- **Logistic form.** With `K = s = sin 2θ`, the master field is `ρM − αM² = ρM(1 − M/M*)`
with `ρ = αs − γ` and `M* = ρ/α = K(1 − γ/(αs))`. -/
-- claim: lucidity:b15.logistic-form
theorem master_logistic_form {α γ s : ℝ} (hα : α ≠ 0) (hs : s ≠ 0) (hρ : α * s - γ ≠ 0) (M : ℝ) :
    master α γ s s M = (α * s - γ) * M - α * M ^ 2 ∧
    master α γ s s M = (α * s - γ) * M * (1 - M / ((α * s - γ) / α)) ∧
    s * (1 - γ / (α * s)) = (α * s - γ) / α := by
  refine ⟨?_, ?_, ?_⟩
  · unfold master; field_simp; ring
  · unfold master; field_simp; ring
  · field_simp

/-- **The ceiling is never crossed upward.** With `K = s > 0`, `α ≥ 0`, `γ > 0`, the field is
strictly negative on `[K, ∞)`; in particular `f(K) = −γK < 0` (`master_at_ceiling`). -/
-- claim: lucidity:b15.ceiling-invariant
theorem master_neg_above_ceiling {α γ s M : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (hγ : 0 < γ)
    (hM : s ≤ M) : master α γ s s M < 0 := by
  unfold master
  have hM0 : 0 < M := lt_of_lt_of_le hs hM
  have h1 : (1 - M / s) * s = s - M := by field_simp
  have : α * M * (1 - M / s) * s = α * M * (s - M) := by rw [mul_assoc, h1]
  rw [this]
  have : α * M * (s - M) ≤ 0 := by
    have := mul_nonneg (mul_nonneg hα hM0.le) (sub_nonneg.mpr hM)
    nlinarith
  nlinarith [mul_pos hγ hM0]

theorem master_at_ceiling (α γ s : ℝ) (hs : s ≠ 0) : master α γ s s s = -γ * s := by
  unfold master; field_simp; ring

/-- **Existence condition.** With `K = s > 0`, `α > 0`: `M* > 0 ⟺ α s > γ`. -/
theorem rest_pos_iff {α γ s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    0 < s * (1 - γ / (α * s)) ↔ γ < α * s := by
  have has : 0 < α * s := mul_pos hα hs
  rw [mul_pos_iff_of_pos_left hs, sub_pos, div_lt_one has]

/-- **B.16 fixed-point table, uniform high vs. low.** `M*₀ > 1/2 ⟺ α sin 2θ > γ + α/2`. -/
-- claim: lucidity:b16.uniform-high
theorem rest_gt_half_iff {α γ s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    1 / 2 < s * (1 - γ / (α * s)) ↔ γ + α / 2 < α * s := by
  have e : s * (1 - γ / (α * s)) = s - γ / α := by field_simp
  rw [e]
  constructor
  · intro h
    have h' : γ / α < s - 1 / 2 := by linarith
    rw [div_lt_iff₀ hα] at h'; linarith
  · intro h
    have h' : γ / α < s - 1 / 2 := by rw [div_lt_iff₀ hα]; linarith
    linarith

/-- **Sigmoid solution.** For `ρ > 0`, `M* > 0`, `M₀ > 0`, the closed form
`M(t) = M*/(1 + (M*/M₀ − 1)e^{−ρt})` satisfies `M' = ρM(1 − M/M*)` for `t ≥ 0`
(`sigmoid_initial`: `M(0) = M₀`; `logistic_max_half`: growth is fastest at `M*/2`). -/
-- claim: lucidity:b15.sigmoid
theorem sigmoid_solves {ρ Mstar M0 t : ℝ} (hρ : 0 < ρ) (hM : 0 < Mstar) (hM0 : 0 < M0)
    (ht : 0 ≤ t) :
    HasDerivAt (fun t => Mstar / (1 + (Mstar / M0 - 1) * exp (-ρ * t)))
      (ρ * (Mstar / (1 + (Mstar / M0 - 1) * exp (-ρ * t))) *
        (1 - (Mstar / (1 + (Mstar / M0 - 1) * exp (-ρ * t))) / Mstar)) t := by
  set c := Mstar / M0 - 1 with hc
  have he : exp (-ρ * t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hepos : 0 < exp (-ρ * t) := exp_pos _
  have hden : 0 < 1 + c * exp (-ρ * t) := by
    have : 0 < Mstar / M0 := div_pos hM hM0
    have : 1 + c * exp (-ρ * t) = (1 - exp (-ρ * t)) + Mstar / M0 * exp (-ρ * t) := by
      rw [hc]; ring
    rw [this]; nlinarith [mul_pos (div_pos hM hM0) hepos]
  have hd : HasDerivAt (fun t => 1 + c * exp (-ρ * t)) (c * (exp (-ρ * t) * (-ρ))) t := by
    have h1 : HasDerivAt (fun t => -ρ * t) (-ρ) t := by
      simpa using (hasDerivAt_id t).const_mul (-ρ)
    exact (h1.exp.const_mul c).const_add 1
  have := (hasDerivAt_const t Mstar).div hd hden.ne'
  convert this using 1
  generalize exp (-ρ * t) = E at hden ⊢
  have hne := hden.ne'
  field_simp
  ring

theorem sigmoid_initial {Mstar M0 ρ : ℝ} (hM0 : M0 ≠ 0) (hM : Mstar ≠ 0) :
    Mstar / (1 + (Mstar / M0 - 1) * exp (-ρ * 0)) = M0 := by
  simp; field_simp

/-- **Inflection.** The growth rate `ρM(1 − M/M*)` is maximal at `M = M*/2`. -/
theorem logistic_max_half {ρ Mstar : ℝ} (hρ : 0 ≤ ρ) (hM : 0 < Mstar) (M : ℝ) :
    ρ * M * (1 - M / Mstar) ≤ ρ * (Mstar / 2) * (1 - (Mstar / 2) / Mstar) := by
  have e1 : ρ * M * (1 - M / Mstar) = ρ * (M * Mstar - M ^ 2) / Mstar := by field_simp
  have e2 : ρ * (Mstar / 2) * (1 - (Mstar / 2) / Mstar) = ρ * (Mstar ^ 2 / 4) / Mstar := by
    field_simp; ring
  rw [e1, e2]
  apply div_le_div_of_nonneg_right _ hM.le
  apply mul_le_mul_of_nonneg_left _ hρ
  nlinarith [sq_nonneg (M - Mstar / 2)]

/-- **Critical angle.** When `α sin 2θ = γ` the field is `−αM²`, solved by the algebraic
decay `M₀/(1 + αM₀t)`. -/
-- claim: lucidity:b15.critical-decay
theorem critical_decay {α M0 t : ℝ} (hα : 0 ≤ α) (hM0 : 0 ≤ M0) (ht : 0 ≤ t) :
    HasDerivAt (fun t => M0 / (1 + α * M0 * t)) (-α * (M0 / (1 + α * M0 * t)) ^ 2) t := by
  have hden : 0 < 1 + α * M0 * t := by
    have := mul_nonneg (mul_nonneg hα hM0) ht; linarith
  have hd : HasDerivAt (fun t => 1 + α * M0 * t) (α * M0) t := by
    simpa using ((hasDerivAt_id t).const_mul (α * M0)).const_add 1
  have := (hasDerivAt_const t M0).div hd hden.ne'
  convert this using 1
  field_simp
  ring

/-- **Numerics (α = 1, γ = 1/2).** `θ = π/12` is exactly critical (`sin 2θ = 1/2 = γ/α`) and
doubles effective dissipation; `θ = π/6` raises it by about 15% (`2/√3`); the stable
points are `M* ≈ 0.366` at `π/6` and `≈ 0.207` at `π/8`. -/
-- claim: lucidity:b15.numerics
theorem b15_numerics :
    sin (2 * (π / 12)) = 1 / 2 ∧
    1 / sin (2 * (π / 12)) = 2 ∧
    (1.15 : ℝ) < 1 / sin (2 * (π / 6)) ∧ 1 / sin (2 * (π / 6)) < 1.16 ∧
    (0.366 : ℝ) < sin (2 * (π / 6)) - 1 / 2 ∧ sin (2 * (π / 6)) - 1 / 2 < 0.367 ∧
    (0.207 : ℝ) < sin (2 * (π / 8)) - 1 / 2 ∧ sin (2 * (π / 8)) - 1 / 2 < 0.208 := by
  have h12 : 2 * (π / 12) = π / 6 := by ring
  have h6 : 2 * (π / 6) = π / 3 := by ring
  have h8 : 2 * (π / 8) = π / 4 := by ring
  rw [h12, h6, h8, sin_pi_div_six, sin_pi_div_three, sin_pi_div_four]
  have s3 : (1.732 : ℝ) < √3 := by
    rw [show (1.732:ℝ) = √(1.732^2) by rw [sqrt_sq]; norm_num]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have s3' : √3 < (1.7321 : ℝ) := by
    rw [show (1.7321:ℝ) = √(1.7321^2) by rw [sqrt_sq]; norm_num]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have s2 : (1.4142 : ℝ) < √2 := by
    rw [show (1.4142:ℝ) = √(1.4142^2) by rw [sqrt_sq]; norm_num]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have s2' : √2 < (1.4143 : ℝ) := by
    rw [show (1.4143:ℝ) = √(1.4143^2) by rw [sqrt_sq]; norm_num]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨rfl, by norm_num, ?_, ?_, by linarith, by linarith, by linarith, by linarith⟩
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-! ## B.16 · contraction with the ceiling K(θ), pairwise gap decay, mean field -/

/-- Linearized growth rate `f'(M) = α(1 − 2M/K) sin 2θ − γ` of the single-agent field. -/
noncomputable def masterRate (α γ K s M : ℝ) : ℝ := α * (1 - 2 * M / K) * s - γ

/-- `masterRate` is the derivative of `master`. -/
theorem master_hasDerivAt_rate (α γ K s M : ℝ) (hK : K ≠ 0) :
    HasDerivAt (master α γ K s) (masterRate α γ K s M) M := by
  convert master_deriv α γ K s M hK using 1
  unfold masterRate; ring

-- claim: lucidity:b16.contraction-ceiling
/-- **Pairwise contraction with the ceiling `K(θ)`.** For `0 ≤ y ≤ x`, `K > 0`, `αs ≥ 0`:
`f(x) − f(y) ≤ β*(x − y)` with `β* = αs − γ`. Generalizes `field_contraction` (the `K = 1`
case) to the current B.16 field. -/
theorem master_contraction {α γ K s x y : ℝ} (has : 0 ≤ α * s) (hK : 0 < K)
    (hy : 0 ≤ y) (hyx : y ≤ x) :
    master α γ K s x - master α γ K s y ≤ (α * s - γ) * (x - y) := by
  unfold master
  have key : α * x * (1 - x / K) * s - γ * x - (α * y * (1 - y / K) * s - γ * y)
      = (x - y) * (α * s - γ) - (x - y) * (α * s * ((x + y) / K)) := by
    field_simp; ring
  rw [key]
  have h1 : 0 ≤ (x - y) * (α * s * ((x + y) / K)) := by
    apply mul_nonneg (by linarith)
    apply mul_nonneg has (div_nonneg (by linarith) hK.le)
  linarith [mul_comm (x - y) (α * s - γ)]

/-- `β* = max_{M ≥ 0} f'(M) = αs − γ` (attained at `M = 0`, `masterRate_zero`). -/
theorem masterRate_le {α γ K s M : ℝ} (has : 0 ≤ α * s) (hK : 0 < K) (hM : 0 ≤ M) :
    masterRate α γ K s M ≤ α * s - γ := by
  unfold masterRate
  have : 0 ≤ α * s * (2 * M / K) := mul_nonneg has (div_nonneg (by linarith) hK.le)
  nlinarith

theorem masterRate_zero (α γ K s : ℝ) : masterRate α γ K s 0 = α * s - γ := by unfold masterRate; simp

/-- **Every pairwise gap decays at least like `e^{−(β−β*)t}`.** Two homogeneous agents
under mean-field coupling, with the ordering `0 ≤ Mⱼ ≤ Mᵢ` kept on `t ≥ 0` (a hypothesis
here; the book's `|Mᵢ − Mⱼ|` covers either order), satisfy
`Mᵢ(t) − Mⱼ(t) ≤ (Mᵢ(0) − Mⱼ(0)) e^{−(β − β*)t}`. -/
-- claim: lucidity:b16.gap-decay
theorem gap_decay {α γ K s β : ℝ} (has : 0 ≤ α * s) (hK : 0 < K)
    (Mi Mj Mbar : ℝ → ℝ)
    (hi : ∀ t, HasDerivAt Mi (master α γ K s (Mi t) + β * (Mbar t - Mi t)) t)
    (hj : ∀ t, HasDerivAt Mj (master α γ K s (Mj t) + β * (Mbar t - Mj t)) t)
    (hord : ∀ t, 0 ≤ t → 0 ≤ Mj t ∧ Mj t ≤ Mi t) {t : ℝ} (ht : 0 ≤ t) :
    Mi t - Mj t ≤ (Mi 0 - Mj 0) * exp (-(β - (α * s - γ)) * t) := by
  set c := β - (α * s - γ) with hc
  set h : ℝ → ℝ := fun u => (Mi u - Mj u) * exp (c * u) with hh
  have hd : ∀ u, HasDerivAt h
      ((master α γ K s (Mi u) + β * (Mbar u - Mi u) - (master α γ K s (Mj u) + β * (Mbar u - Mj u)))
        * exp (c * u) + (Mi u - Mj u) * (exp (c * u) * c)) u := by
    intro u
    have he : HasDerivAt (fun u => exp (c * u)) (exp (c * u) * c) u := by
      simpa using ((hasDerivAt_id u).const_mul c).exp
    exact ((hi u).sub (hj u)).mul he
  have hnonpos : ∀ u ∈ Set.Ici (0:ℝ), deriv h u ≤ 0 := by
    intro u hu
    rw [(hd u).deriv]
    obtain ⟨h0, h1⟩ := hord u hu
    have hc' := master_contraction (α := α) (γ := γ) has hK h0 h1
    have hexp := exp_pos (c * u)
    have : (master α γ K s (Mi u) + β * (Mbar u - Mi u) - (master α γ K s (Mj u) + β * (Mbar u - Mj u)))
        + (Mi u - Mj u) * c ≤ 0 := by
      rw [hc]; nlinarith
    have e : (master α γ K s (Mi u) + β * (Mbar u - Mi u) - (master α γ K s (Mj u) + β * (Mbar u - Mj u)))
        * exp (c * u) + (Mi u - Mj u) * (exp (c * u) * c) =
        ((master α γ K s (Mi u) + β * (Mbar u - Mi u) - (master α γ K s (Mj u) + β * (Mbar u - Mj u)))
        + (Mi u - Mj u) * c) * exp (c * u) := by ring
    rw [e]
    exact mul_nonpos_of_nonpos_of_nonneg this hexp.le
  have hanti : AntitoneOn h (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun u _ => (hd u).continuousAt.continuousWithinAt
    · exact fun u _ => (hd u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      exact hnonpos u (Set.mem_Ici.mpr (le_of_lt hu))
  have hle := hanti (Set.self_mem_Ici) ht ht
  simp only [hh, mul_zero, exp_zero, mul_one] at hle
  have hexp := exp_pos (c * t)
  have : Mi t - Mj t = (Mi t - Mj t) * exp (c * t) * exp (-c * t) := by
    rw [mul_assoc, ← exp_add]; simp
  rw [this]
  have hpos := exp_pos (-c * t)
  calc (Mi t - Mj t) * exp (c * t) * exp (-c * t) ≤ (Mi 0 - Mj 0) * exp (-c * t) :=
        mul_le_mul_of_nonneg_right hle hpos.le
    _ = (Mi 0 - Mj 0) * exp (-(β - (α * s - γ)) * t) := by rw [hc]

/-- **Mean field is exact for uniform coupling:** `(1/n) Σⱼ β(Mⱼ − Mᵢ) = β(M̄ − Mᵢ)`. -/
theorem mean_field_exact {n : ℕ} (hn : 0 < n) (β : ℝ) (M : Fin n → ℝ) (i : Fin n) :
    (1 / (n : ℝ)) * ∑ j, β * (M j - M i) = β * ((1 / (n : ℝ)) * ∑ j, M j - M i) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [Finset.card_univ]
  field_simp

/-! ## B.16 · the exact variance identity (Synchronization Theorem) -/

/-- Pointwise Taylor identity for the quadratic field. -/
lemma master_taylor {α γ K s : ℝ} (hK : K ≠ 0) (m x : ℝ) :
    master α γ K s x = master α γ K s m + masterRate α γ K s m * (x - m) - α * s / K * (x - m) ^ 2 := by
  unfold master masterRate; field_simp; ring

section Population

variable {ι : Type*} [Fintype ι]

/-- Population mean. -/
noncomputable def popMean (x : ι → ℝ) : ℝ := (1 / (Fintype.card ι : ℝ)) * ∑ i, x i

lemma sum_dev_zero (hn : 0 < Fintype.card ι) (x : ι → ℝ) : ∑ i, (x i - popMean x) = 0 := by
  have hn' : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_sub_distrib]
  simp [popMean, Finset.card_univ]
  field_simp
  ring

/-- **Exact variance identity (B.16 Synchronization Theorem).** For homogeneous agents in
the mean-field model, `dσ²/dt = 2[f'(M̄) − β]σ² − (2αs/K) m₃` holds exactly. -/
-- claim: lucidity:b16.variance-identity
theorem variance_identity {α γ K s β : ℝ} (hK : K ≠ 0) (hn : 0 < Fintype.card ι)
    (M : ι → ℝ → ℝ) {t : ℝ}
    (hM : ∀ i, HasDerivAt (M i) (master α γ K s (M i t) + β * (popMean (fun j => M j t) - M i t)) t) :
    HasDerivAt (fun u => popMean (fun i => (M i u - popMean (fun j => M j u)) ^ 2))
      (2 * (masterRate α γ K s (popMean (fun j => M j t)) - β) *
          popMean (fun i => (M i t - popMean (fun j => M j t)) ^ 2)
        - 2 * (α * s / K) * popMean (fun i => (M i t - popMean (fun j => M j t)) ^ 3)) t := by
  set D : ι → ℝ := fun i => master α γ K s (M i t) + β * (popMean (fun j => M j t) - M i t) with hD
  have hbar : HasDerivAt (fun u => popMean (fun j => M j u)) (popMean D) t := by
    unfold popMean
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hM i)).const_mul _
  have hdev : ∀ i, HasDerivAt (fun u => (M i u - popMean (fun j => M j u)) ^ 2)
      (2 * (M i t - popMean (fun j => M j t)) * (D i - popMean D)) t := by
    intro i
    have := ((hM i).sub hbar).pow 2
    convert this using 1
    simp [hD]
  have hsum : HasDerivAt (fun u => popMean (fun i => (M i u - popMean (fun j => M j u)) ^ 2))
      (popMean (fun i => 2 * (M i t - popMean (fun j => M j t)) * (D i - popMean D))) t := by
    unfold popMean
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hdev i)).const_mul _
  refine hsum.congr_deriv ?_
  -- algebra
  set m := popMean (fun j => M j t) with hm
  set mD := popMean D with hmD
  have hd0 : ∑ i, (M i t - m) = 0 := sum_dev_zero hn _
  have hpt : ∀ i, 2 * (M i t - m) * (D i - popMean D) =
      2 * master α γ K s m * (M i t - m) + 2 * (masterRate α γ K s m - β) * (M i t - m) ^ 2
        - 2 * (α * s / K) * (M i t - m) ^ 3 - 2 * mD * (M i t - m) := by
    intro i
    simp only [hD]
    rw [master_taylor hK m (M i t)]
    ring
  unfold popMean
  beta_reduce
  rw [Finset.sum_congr rfl (fun i _ => hpt i)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hd0]
  ring

end Population

/-! ## B.16 · practitioner shift, eigenmodes, graph Laplacian -/

/-- **Practitioner shift.** The linearized equilibrium condition with `k` practitioners,
`−β*Δ + (kβ/n)(M_c − M*₀ − Δ) = 0`, has the unique solution
`Δ = kβ(M_c − M*₀)/(nβ* + kβ)` (`k = 1`: the book's formula). -/
-- claim: lucidity:b16.practitioner
theorem practitioner_shift {n k : ℝ} {β βs Mc M0 Δ : ℝ} (hden : n * βs + k * β ≠ 0) (hn : n ≠ 0) :
    -βs * Δ + k * β / n * (Mc - M0 - Δ) = 0 ↔
      Δ = k * β * (Mc - M0) / (n * βs + k * β) := by
  rw [eq_div_iff hden]
  constructor
  · intro h
    have := congrArg (· * n) h
    simp only at this
    field_simp at this
    linarith
  · intro h
    field_simp
    linarith

/-- The shift rises strictly with the number `k` of practitioners. -/
theorem practitioner_monotone {n β βs c : ℝ} (hn : 0 < n) (hβ : 0 < β) (hβs : 0 < βs)
    (hc : 0 < c) {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (h : k₁ < k₂) :
    k₁ * β * c / (n * βs + k₁ * β) < k₂ * β * c / (n * βs + k₂ * β) := by
  have h1 : 0 < n * βs + k₁ * β := by positivity
  have h2 : 0 < n * βs + k₂ * β := by nlinarith
  rw [div_lt_div_iff₀ h1 h2]
  have : 0 < (k₂ - k₁) * β * c * (n * βs) := by
    have : 0 < k₂ - k₁ := by linarith
    positivity
  nlinarith

/-- At `k = n` the shift is `β/(β* + β)·(M_c − M*₀)`. -/
theorem practitioner_full {n β βs c : ℝ} (hn : n ≠ 0) (hden : βs + β ≠ 0) :
    n * β * c / (n * βs + n * β) = β / (βs + β) * c := by
  have : n * βs + n * β = n * (βs + β) := by ring
  rw [this]; field_simp

/-- Right-hand side of the linearized mean-field system:
`dεᵢ/dt = (f' − β)εᵢ + (β/n) Σⱼ εⱼ`. -/
noncomputable def linOp {n : ℕ} (fp β : ℝ) (ε : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (fp - β) * ε i + β / n * ∑ j, ε j

/-- Uniform mode: eigenvalue `ν₁ = f'(M*)`, independent of the coupling. -/
theorem linOp_uniform {n : ℕ} (hn : 0 < n) (fp β c : ℝ) :
    linOp (n := n) fp β (fun _ => c) = fun _ => fp * c := by
  funext i
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [linOp]
  field_simp
  ring

/-- **Deviation mode** (`Σ εᵢ = 0`): eigenvalue `ν₂ = f'(M*) − β`. -/
-- claim: lucidity:b16.eigenmodes
theorem linOp_deviation {n : ℕ} (fp β : ℝ) (ε : Fin n → ℝ) (h : ∑ j, ε j = 0) :
    linOp fp β ε = fun i => (fp - β) * ε i := by
  funext i; simp [linOp, h]

/-- Graph Laplacian `L = D − W` acting on `x`. -/
def lap {n : ℕ} (w : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (∑ j, w i j) * x i - ∑ j, w i j * x j

/-- `−Σⱼ Lᵢⱼ xⱼ = Σⱼ wᵢⱼ (xⱼ − xᵢ)`. -/
theorem lap_eq_diffusive {n : ℕ} (w : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    -lap w x i = ∑ j, w i j * (x j - x i) := by
  simp only [lap, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  ring

/-- The constant vector is in the kernel (`μ₁ = 0`). -/
theorem lap_const {n : ℕ} (w : Fin n → Fin n → ℝ) (c : ℝ) : lap w (fun _ => c) = 0 := by
  funext i; simp [lap, Finset.sum_mul]

/-- For symmetric `W`: `xᵀLx = ½ Σᵢⱼ wᵢⱼ (xᵢ − xⱼ)²`. -/
theorem lap_quadratic_form {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ i j, w i j = w j i)
    (x : Fin n → ℝ) :
    ∑ i, x i * lap w x i = (1 / 2) * ∑ i, ∑ j, w i j * (x i - x j) ^ 2 := by
  have e1 : ∑ i, ∑ j, w i j * (x i - x j) ^ 2 =
      ∑ i, ∑ j, w i j * x i ^ 2 + ∑ i, ∑ j, w i j * x j ^ 2 - 2 * ∑ i, ∑ j, w i j * x i * x j := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : ∑ i, ∑ j, w i j * x j ^ 2 = ∑ i, ∑ j, w i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hw]
  rw [e1, e2]
  simp only [lap, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  have e3 : ∑ i, ∑ j, x i * (w i j * x i) = ∑ i, ∑ j, w i j * x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
  have e4 : ∑ i, ∑ j, x i * (w i j * x j) = ∑ i, ∑ j, w i j * x i * x j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e3, e4]; ring_nf

/-- **`L` is positive semidefinite** for symmetric nonnegative weights. -/
-- claim: lucidity:b16.laplacian-psd
theorem lap_psd {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ i j, w i j = w j i)
    (hw0 : ∀ i j, 0 ≤ w i j) (x : Fin n → ℝ) : 0 ≤ ∑ i, x i * lap w x i := by
  rw [lap_quadratic_form w hw]
  have : 0 ≤ ∑ i, ∑ j, w i j * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hw0 i j) (sq_nonneg _)
  linarith

/-- **Spectral Gap Theorem, mode form.** If `Lv = μv`, then `ε(t) = e^{−(β*+μ)t} v` solves
the linearization `ε̇ = −(β* I + L) ε`: each mode decays at rate `β* + μ`. -/
-- claim: lucidity:b16.spectral-modes
theorem mode_decay {n : ℕ} (w : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (μ βs : ℝ)
    (hv : lap w v = μ • v) (t : ℝ) :
    HasDerivAt (fun u => exp (-(βs + μ) * u) • v)
      (-(βs • (exp (-(βs + μ) * t) • v) + lap w (exp (-(βs + μ) * t) • v))) t := by
  have he : HasDerivAt (fun u => exp (-(βs + μ) * u)) (exp (-(βs + μ) * t) * (-(βs + μ))) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(βs + μ))).exp
  have := he.smul_const v
  convert this using 1
  set c := exp (-(βs + μ) * t)
  have hl : lap w (c • v) = c • lap w v := by
    funext i
    simp only [lap, Pi.smul_apply, smul_eq_mul]
    have : ∑ j, w i j * (c * v j) = c * ∑ j, w i j * v j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [this]; ring
  rw [hl, hv]
  funext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Complete graph.** Every vector orthogonal to the constants is an eigenvector of
eigenvalue `n`, so `μ₂ = n`. -/
theorem complete_graph_eig {n : ℕ} (x : Fin n → ℝ) (hx : ∑ j, x j = 0) :
    lap (fun i j => if i = j then 0 else 1) x = (n : ℝ) • x := by
  funext i
  have h := lap_eq_diffusive (fun i j => if i = j then (0:ℝ) else 1) x i
  have h2 : ∑ j, (if i = j then (0:ℝ) else 1) * (x j - x i) = ∑ j, (x j - x i) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [h2, Finset.sum_sub_distrib, hx] at h
  simp only [Pi.smul_apply, smul_eq_mul]
  simp at h
  linarith

/-! ## B.16 · the collective functional Ψ -/

/-- Clip to `[0, 1]`. -/
def clip01 (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Synergy `g(a, b) = min(a, b)(1 − |a − b|)`. -/
noncomputable def synergy (a b : ℝ) : ℝ := min a b * (1 - |a - b|)

/-- Unordered pairs `i < j`. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter (fun p => p.1 < p.2)

/-- Normalized synergy `S_W` (denominator replaced by `1` when all `wᵢⱼ = 0`). -/
noncomputable def SW {n : ℕ} (w : Fin n → Fin n → ℝ) (M : Fin n → ℝ) : ℝ :=
  (∑ p ∈ pairs n, w p.1 p.2 * synergy (M p.1) (M p.2)) /
    (if ∑ p ∈ pairs n, |w p.1 p.2| = 0 then 1 else ∑ p ∈ pairs n, |w p.1 p.2|)

/-- Collective lucidity `Ψ = clip(M̄ + η S_W)`. -/
noncomputable def Psi {n : ℕ} (η : ℝ) (w : Fin n → Fin n → ℝ) (M : Fin n → ℝ) : ℝ :=
  clip01 ((1 / (n : ℝ)) * ∑ i, M i + η * SW w M)

/-- **Superadditivity condition.** `S_W > 0`, `η > 0`, `M̄ + ηS_W < 1` give `Ψ > M̄`
(sub-additive mirror: `psi_subadditive`; scale invariance: `SW_scale`). -/
-- claim: lucidity:b16.psi-conditions
theorem psi_superadditive {n : ℕ} {η : ℝ} (w : Fin n → Fin n → ℝ) (M : Fin n → ℝ)
    (hS : 0 < SW w M) (hη : 0 < η) (hsat : (1 / (n : ℝ)) * ∑ i, M i + η * SW w M < 1) :
    (1 / (n : ℝ)) * ∑ i, M i < Psi η w M := by
  unfold Psi clip01
  rw [min_eq_right hsat.le]
  have := mul_pos hη hS
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- **Sub-additivity condition.** `S_W < 0`, `η > 0`, `M̄ + ηS_W > 0` give `Ψ < M̄`. -/
-- claim: lucidity:b16.subadditivity
theorem psi_subadditive {n : ℕ} {η : ℝ} (w : Fin n → Fin n → ℝ) (M : Fin n → ℝ)
    (hS : SW w M < 0) (hη : 0 < η) (hpos : 0 < (1 / (n : ℝ)) * ∑ i, M i + η * SW w M) :
    Psi η w M < (1 / (n : ℝ)) * ∑ i, M i := by
  unfold Psi clip01
  have := mul_neg_of_pos_of_neg hη hS
  have hmin : min 1 ((1 / (n : ℝ)) * ∑ i, M i + η * SW w M) ≤
      (1 / (n : ℝ)) * ∑ i, M i + η * SW w M := min_le_right _ _
  rw [max_lt_iff]
  constructor
  · linarith
  · linarith

/-- **Scale invariance.** Multiplying every weight by the same `c > 0` leaves `S_W`, hence
`Ψ`, unchanged. -/
theorem SW_scale {n : ℕ} (w : Fin n → Fin n → ℝ) (M : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    SW (fun i j => c * w i j) M = SW w M := by
  unfold SW
  have habs : ∑ p ∈ pairs n, |c * w p.1 p.2| = c * ∑ p ∈ pairs n, |w p.1 p.2| := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by rw [abs_mul, abs_of_pos hc]
  have hnum : ∑ p ∈ pairs n, c * w p.1 p.2 * synergy (M p.1) (M p.2) =
      c * ∑ p ∈ pairs n, w p.1 p.2 * synergy (M p.1) (M p.2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
  rw [habs, hnum]
  by_cases h0 : ∑ p ∈ pairs n, |w p.1 p.2| = 0
  · have hnum0 : ∑ p ∈ pairs n, w p.1 p.2 * synergy (M p.1) (M p.2) = 0 := by
      have hw : ∀ p ∈ pairs n, w p.1 p.2 = 0 := by
        intro p hp
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => abs_nonneg (w q.1 q.2))).mp h0 p hp
        exact abs_eq_zero.mp this
      exact Finset.sum_eq_zero fun p hp => by rw [hw p hp, zero_mul]
    simp [h0, hnum0]
  · have hc0 : c * ∑ p ∈ pairs n, |w p.1 p.2| ≠ 0 := mul_ne_zero hc.ne' h0
    rw [if_neg hc0, if_neg h0]
    field_simp

/-- Zero coupling: `Ψ` is the individual mean. -/
theorem psi_zero_coupling {n : ℕ} (η : ℝ) (M : Fin n → ℝ)
    (h0 : 0 ≤ (1 / (n : ℝ)) * ∑ i, M i) (h1 : (1 / (n : ℝ)) * ∑ i, M i ≤ 1) :
    Psi η (fun _ _ => 0) M = (1 / (n : ℝ)) * ∑ i, M i := by
  unfold Psi clip01 SW
  simp only [zero_mul, Finset.sum_const_zero, abs_zero, if_true, zero_div, mul_zero, add_zero]
  rw [min_eq_right h1, max_eq_right h0]

/-- Perfect synchronization: `g(a, a) = a`. -/
theorem synergy_sync (a : ℝ) : synergy a a = a := by simp [synergy]

/-- Complete fragmentation: `g(0, 1) = 0`. -/
theorem synergy_split : synergy 0 1 = 0 := by simp [synergy]

/-! ## B.6 · coarsening and filtering -/

/-- Merging two signals of positive probability strictly lowers entropy (nats). -/
theorem merge_strict {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    negMulLog (a + b) < negMulLog a + negMulLog b := by
  simp only [negMulLog]
  have h1 : log a < log (a + b) := log_lt_log ha (by linarith)
  have h2 : log b < log (a + b) := log_lt_log hb (by linarith)
  nlinarith [mul_lt_mul_of_pos_left h1 ha, mul_lt_mul_of_pos_left h2 hb]

/-- Merging never raises entropy. -/
theorem merge_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negMulLog (a + b) ≤ negMulLog a + negMulLog b := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  rcases hb.eq_or_lt with rfl | hb
  · simp
  exact (merge_strict ha hb).le

/-- Merging any finite family never raises entropy. -/
theorem negMulLog_sum_le {ι : Type*} (s : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) :
    negMulLog (∑ i ∈ s, p i) ≤ ∑ i ∈ s, negMulLog (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hp a (Finset.mem_insert_self a s)
    have h2 : ∀ i ∈ s, 0 ≤ p i := fun i hi => hp i (Finset.mem_insert_of_mem hi)
    calc negMulLog (p a + ∑ i ∈ s, p i) ≤ negMulLog (p a) + negMulLog (∑ i ∈ s, p i) :=
          merge_le h1 (Finset.sum_nonneg h2)
      _ ≤ negMulLog (p a) + ∑ i ∈ s, negMulLog (p i) := by linarith [ih h2]

/-- **Coarsening never raises entropy.** The image of a distribution under a map that
merges signals has entropy at most that of the original. -/
-- claim: lucidity:b6.coarsening
theorem entropy_coarsening {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (f : α → β) :
    ∑ b, negMulLog (∑ a ∈ univ.filter (fun a => f a = b), p a) ≤ ∑ a, negMulLog (p a) := by
  calc ∑ b, negMulLog (∑ a ∈ univ.filter (fun a => f a = b), p a)
      ≤ ∑ b, ∑ a ∈ univ.filter (fun a => f a = b), negMulLog (p a) :=
        Finset.sum_le_sum fun b _ => negMulLog_sum_le _ _ fun a _ => hp a
    _ = ∑ a, negMulLog (p a) := Finset.sum_fiberwise _ _ _

/-- **Filtering is not coarsening.** Restricting `(0.9, 0.05, 0.05)` to its last two
signals gives `(1/2, 1/2)`, whose entropy exceeds the original's, so `𝒪_t < 0`.
(Entropy in nats; the inequality is unit-free.) -/
-- claim: lucidity:b6.filter-negative
theorem filter_raises_entropy :
    negMulLog 0.9 + negMulLog 0.05 + negMulLog 0.05 < negMulLog 0.5 + negMulLog 0.5 ∧
    1 - (negMulLog 0.5 + negMulLog 0.5) / (negMulLog 0.9 + negMulLog 0.05 + negMulLog 0.05) < 0 := by
  have hl2 : (0.6931471803 : ℝ) < log 2 := log_two_gt_d9
  have hhalf : negMulLog 0.5 + negMulLog 0.5 = log 2 := by
    simp only [negMulLog]
    rw [show (0.5 : ℝ) = 2⁻¹ by norm_num, log_inv]; ring
  -- -log 0.9 = log (10/9) ≤ 1/9
  have h09 : -log 0.9 ≤ 1 / 9 := by
    have : log (10 / 9 : ℝ) ≤ 10 / 9 - 1 := log_le_sub_one_of_pos (by norm_num)
    rw [show (0.9 : ℝ) = (10 / 9)⁻¹ by norm_num, log_inv]; linarith
  -- -log 0.05 = log 20 < 5 log 2
  have h005 : -log 0.05 < 5 * log 2 := by
    rw [show (0.05 : ℝ) = 20⁻¹ by norm_num, log_inv, neg_neg,
      show (5 : ℝ) * log 2 = log (2 ^ 5) by rw [log_pow]; norm_num]
    exact log_lt_log (by norm_num) (by norm_num)
  have h09pos : 0 < -log 0.9 := by
    have := log_neg (show (0:ℝ) < 0.9 by norm_num) (by norm_num); linarith
  have h005pos : 0 < -log 0.05 := by
    have := log_neg (show (0:ℝ) < 0.05 by norm_num) (by norm_num); linarith
  have hX : negMulLog 0.9 + negMulLog 0.05 + negMulLog 0.05 = 0.9 * (-log 0.9) + 0.1 * (-log 0.05) := by
    simp only [negMulLog]; ring
  have hlt : negMulLog 0.9 + negMulLog 0.05 + negMulLog 0.05 < negMulLog 0.5 + negMulLog 0.5 := by
    rw [hX, hhalf]; nlinarith
  refine ⟨hlt, ?_⟩
  have hXpos : 0 < negMulLog 0.9 + negMulLog 0.05 + negMulLog 0.05 := by
    rw [hX]; positivity
  rw [sub_neg, one_lt_div hXpos]
  exact hlt

/-! ## B.7 · ethical weight, the human and bat vectors -/

/-- **EP4 formalized.** For strictly increasing `f` with `f(0) ≥ 0`, `‖𝓔(m)‖ > 0` gives
`W(m) = f(‖𝓔(m)‖) > 0`. -/
-- claim: lucidity:b7.ep4
theorem ep4_weight_pos {f : ℝ → ℝ} (hf : StrictMono f) (h0 : 0 ≤ f 0) {x : ℝ} (hx : 0 < x) :
    0 < f x := lt_of_le_of_lt h0 (hf hx)

/-- **Human and bat vectors** `(0.9, 0, 0.6)` and `(0.2, 0.9, 0.4)`: the cosine lies in
`(0.38, 0.39)` (about 67°), the norms in `(1.08, 1.09)` and `(1.004, 1.005)`. -/
-- claim: lucidity:b7.human-bat
theorem human_bat_cosine :
    let c := (0.9 * 0.2 + 0 * 0.9 + 0.6 * 0.4 : ℝ) /
      (√(0.9 ^ 2 + 0 ^ 2 + 0.6 ^ 2) * √(0.2 ^ 2 + 0.9 ^ 2 + 0.4 ^ 2))
    0.38 < c ∧ c < 0.39 ∧
    (1.08 : ℝ) < √(0.9 ^ 2 + 0 ^ 2 + 0.6 ^ 2) ∧ √(0.9 ^ 2 + 0 ^ 2 + 0.6 ^ 2) < 1.09 ∧
    (1.004 : ℝ) < √(0.2 ^ 2 + 0.9 ^ 2 + 0.4 ^ 2) ∧ √(0.2 ^ 2 + 0.9 ^ 2 + 0.4 ^ 2) < 1.005 := by
  intro c
  have sqlt : ∀ a b : ℝ, 0 ≤ a → a ^ 2 < b → a < √b := fun a b ha h => by
    rw [show a = √(a ^ 2) by rw [sqrt_sq ha]]; exact sqrt_lt_sqrt (by positivity) h
  have sqgt : ∀ a b : ℝ, 0 < a → b < a ^ 2 → √b < a := fun a b ha h =>
    (sqrt_lt' ha).mpr h
  have a1 := sqlt 1.08 (0.9 ^ 2 + 0 ^ 2 + 0.6 ^ 2) (by norm_num) (by norm_num)
  have a2 := sqgt 1.09 (0.9 ^ 2 + 0 ^ 2 + 0.6 ^ 2) (by norm_num) (by norm_num)
  have b1 := sqlt 1.004 (0.2 ^ 2 + 0.9 ^ 2 + 0.4 ^ 2) (by norm_num) (by norm_num)
  have b2 := sqgt 1.005 (0.2 ^ 2 + 0.9 ^ 2 + 0.4 ^ 2) (by norm_num) (by norm_num)
  -- sharper bounds for the cosine
  have a1' := sqlt 1.0816 (0.9 ^ 2 + 0 ^ 2 + 0.6 ^ 2) (by norm_num) (by norm_num)
  have a2' := sqgt 1.0817 (0.9 ^ 2 + 0 ^ 2 + 0.6 ^ 2) (by norm_num) (by norm_num)
  have b1' := sqlt 1.0049 (0.2 ^ 2 + 0.9 ^ 2 + 0.4 ^ 2) (by norm_num) (by norm_num)
  have b2' := sqgt 1.005 (0.2 ^ 2 + 0.9 ^ 2 + 0.4 ^ 2) (by norm_num) (by norm_num)
  have hp : 0 < √(0.9 ^ 2 + 0 ^ 2 + 0.6 ^ 2 : ℝ) * √(0.2 ^ 2 + 0.9 ^ 2 + 0.4 ^ 2) := by positivity
  refine ⟨?_, ?_, a1, a2, b1, b2⟩
  · show 0.38 < (0.9 * 0.2 + 0 * 0.9 + 0.6 * 0.4 : ℝ) / _
    rw [lt_div_iff₀ hp]; nlinarith
  · show (0.9 * 0.2 + 0 * 0.9 + 0.6 * 0.4 : ℝ) / _ < 0.39
    rw [div_lt_iff₀ hp]; nlinarith

/-! ## B.8 · finitude and relative contribution -/

/-- **Finite beings.** With `v > 0` integrable on `[0, T]`, `T > 0`: `r(t, T) = v(t)/V(T) > 0`. -/
-- claim: lucidity:b8.finite-positive
theorem relative_contribution_pos {v : ℝ → ℝ} {T t : ℝ} (hT : 0 < T)
    (hv : ∀ u, 0 < v u) (hint : IntervalIntegrable v MeasureTheory.volume 0 T) :
    0 < v t / ∫ u in (0:ℝ)..T, v u :=
  div_pos (hv t) (intervalIntegral.intervalIntegral_pos_of_pos_on hint (fun u _ => hv u) hT)

/-- **Divergent total.** If `v ≥ c > 0` from some time on, `V(T) → ∞` and each fixed
moment's relative weight `v(t)/V(T) → 0`. -/
-- claim: lucidity:b8.divergent
theorem relative_contribution_tendsto_zero {v : ℝ → ℝ} {c t₀ : ℝ} (hc : 0 < c)
    (hvc : ∀ u, t₀ ≤ u → c ≤ v u)
    (hint : ∀ T, IntervalIntegrable v MeasureTheory.volume 0 T) (t : ℝ) :
    Tendsto (fun T => ∫ u in (0:ℝ)..T, v u) atTop atTop ∧
    Tendsto (fun T => v t / ∫ u in (0:ℝ)..T, v u) atTop (𝓝 0) := by
  have t0 : 0 ≤ max t₀ 0 := le_max_right _ _
  have hV : Tendsto (fun T => ∫ u in (0:ℝ)..T, v u) atTop atTop := by
    set a := max t₀ 0
    -- V(T) ≥ V(a) + c (T - a) for T ≥ a
    have hlow : ∀ T, a ≤ T → (∫ u in (0:ℝ)..a, v u) + c * (T - a) ≤ ∫ u in (0:ℝ)..T, v u := by
      intro T hT
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint a)
        ((hint a).symm.trans (hint T))]
      have : c * (T - a) ≤ ∫ u in a..T, v u := by
        have := intervalIntegral.integral_mono_on hT (by simp : IntervalIntegrable (fun _ => c) _ a T)
          ((hint a).symm.trans (hint T)) (fun u hu => hvc u (le_trans (le_max_left _ _) hu.1))
        simpa [mul_comm] using this
      linarith
    have hg : Tendsto (fun T => ((∫ u in (0:ℝ)..a, v u) - c * a) + c * T) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hc)
    refine tendsto_atTop_mono' atTop ?_ hg
    filter_upwards [eventually_ge_atTop a] with T hT
    have := hlow T hT
    linarith
  exact ⟨hV, tendsto_const_nhds.div_atTop hV⟩

end LucidoMath.Lucidity.AppendixB
