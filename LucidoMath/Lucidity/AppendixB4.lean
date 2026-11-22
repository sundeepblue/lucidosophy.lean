/-
# LucidoMath.Lucidity.AppendixB4

Fourth batch of Appendix B (Lucidosophy, luciditao v29.4): the numbered results of
the appendix that had no Lean statement yet and can be formalized as stated.

* `mystery_cardinality` — Proposition B.1.5.
* `l2Share_iii`, `l2Share_lt_one_iff`, `l2Share_iv_witness` — Lemma B.1.24 (iii)-(iv)
  ((i)-(ii) and the existence half of (iii) are in `Foundations.AccessibleAlgebra`).
* `bayes` — Theorem B.4.1.
* `selection_convergence`, `selection_weak`, `selection_convergence_finite` —
  Theorem B.4.3 (b) and (a).
* `relative_weight_tendsto_zero_of_divergent` — Proposition B.8.6 (general divergent total).
* `halting` — Theorem B.9.3.
* `Repeated.values`, `Repeated.repeated_threshold`, `Repeated.grim_spe` — Proposition B.11.4.
* `obscuration_dominant` — Proposition B.11.5.
* `collective_threshold`, `collective_threshold_replicator` — Proposition B.11.6.
* `gradient_theorem` — Theorem B.12.6.
* `emergence_inequality` — Proposition B.16.2.
* `silence_criterion` — Proposition B.17.4.
* `dark_forest` — Theorem B.17.5.

As elsewhere in `Lucidity`, these are properties of the models, never claims about the
philosophy.

Source: latex/luciditao/en/appendices/appendix_b.tex
-/
import Mathlib
import LucidoMath.Lucidity.AppendixB2
import LucidoMath.Foundations.AccessibleAlgebra

open MeasureTheory Set Filter Topology ProbabilityTheory Cardinal Metric Finset
open scoped symmDiff

universe u

namespace LucidoMath.Lucidity.AppendixB

open LucidoMath.Foundations.AccessibleAlgebra

/-- **Theorem B.4.1 (Bayes).** `P(H | E) = P(E | H) P(H) / P(E)`. In `ℝ≥0∞` the identity
needs no side condition; the book's `P(E) > 0` is where both sides are the ordinary
quotient. -/
-- claim: lucidity:b4.bayes
theorem bayes {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {H E : Set Ω} (hH : MeasurableSet H) (hE : MeasurableSet E) :
    P[H | E] = P[E | H] * P H / P E := by
  rw [cond_eq_inv_mul_cond_mul hE hH, div_eq_mul_inv]
  ring

/-- **Theorem B.12.6 (Gradient Theorem).** For `M(λ, ξ) = λ ξ`: `∂M/∂λ = ξ`,
`∂M/∂ξ = λ`, and the derivative of `M` at `(λ, ξ)` is `ξ dλ + λ dξ`, i.e. `∇M = (ξ, λ)`. -/
-- claim: lucidity:b12.gradient
theorem gradient_theorem (lam xi : ℝ) :
    HasDerivAt (fun l => l * xi) xi lam ∧ HasDerivAt (fun x => lam * x) lam xi ∧
    HasFDerivAt (fun p : ℝ × ℝ => p.1 * p.2)
      (xi • ContinuousLinearMap.fst ℝ ℝ ℝ + lam • ContinuousLinearMap.snd ℝ ℝ ℝ) (lam, xi) := by
  refine ⟨by simpa using (hasDerivAt_id lam).mul_const xi,
    by simpa using (hasDerivAt_id xi).const_mul lam, ?_⟩
  have := (hasFDerivAt_fst (𝕜 := ℝ) (p := (lam, xi)) (E := ℝ) (F := ℝ)).mul
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (lam, xi)) (E := ℝ) (F := ℝ))
  simpa [add_comm] using this

/-- **Proposition B.16.2 (Emergence inequality).** When `η S_W ≠ 0` and `Ψ` is not
clipped (`0 ≤ M̄ + η S_W ≤ 1`), collective lucidity differs from the individual mean. -/
-- claim: lucidity:b16.emergence-inequality
theorem emergence_inequality {n : ℕ} {η : ℝ} (w : Fin n → Fin n → ℝ) (M : Fin n → ℝ)
    (hne : η * SW w M ≠ 0)
    (h0 : 0 ≤ (1 / (n : ℝ)) * ∑ i, M i + η * SW w M)
    (h1 : (1 / (n : ℝ)) * ∑ i, M i + η * SW w M ≤ 1) :
    Psi η w M ≠ (1 / (n : ℝ)) * ∑ i, M i := by
  unfold Psi clip01
  rw [min_eq_right h1, max_eq_right h0]
  intro h; exact hne (by linarith)

/-- **Proposition B.17.4 (conditional criterion for T6).** With `D = λ E`, `λ, E > 0`:
`dD/dt = D (λ̇/λ + Ė/E)`; if `Ė/E < -λ̇/λ` for all `t > t*`, then `dD/dt < 0` there and
`D` is strictly decreasing on `(t*, ∞)`. -/
-- claim: lucidity:b17.silence-criterion
theorem silence_criterion {lam E dl dE : ℝ → ℝ} {tstar : ℝ}
    (hl : ∀ t, HasDerivAt lam (dl t) t) (hE : ∀ t, HasDerivAt E (dE t) t)
    (hlpos : ∀ t, 0 < lam t) (hEpos : ∀ t, 0 < E t) :
    (∀ t, HasDerivAt (fun s => lam s * E s)
      (lam t * E t * (dl t / lam t + dE t / E t)) t) ∧
    ((∀ t, tstar < t → dE t / E t < -(dl t / lam t)) →
      (∀ t, tstar < t → lam t * E t * (dl t / lam t + dE t / E t) < 0) ∧
      StrictAntiOn (fun s => lam s * E s) (Ioi tstar)) := by
  have hD : ∀ t, HasDerivAt (fun s => lam s * E s)
      (lam t * E t * (dl t / lam t + dE t / E t)) t := by
    intro t
    have := (hl t).mul (hE t)
    convert this using 1
    field_simp [(hlpos t).ne', (hEpos t).ne']
  refine ⟨hD, fun hc => ?_⟩
  have hneg : ∀ t, tstar < t → lam t * E t * (dl t / lam t + dE t / E t) < 0 := by
    intro t ht
    exact mul_neg_of_pos_of_neg (mul_pos (hlpos t) (hEpos t)) (by linarith [hc t ht])
  refine ⟨hneg, strictAntiOn_of_deriv_neg (convex_Ioi tstar) ?_ ?_⟩
  · exact fun t _ => (hD t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(hD t).deriv]; exact hneg t ht

/-- **Theorem B.9.3 (halting problem, Turing 1936).** No computable decision procedure
says, for every program-input pair `(c, n)`, whether `c` halts on `n`. -/
-- claim: lucidity:b9.halting
theorem halting :
    ¬ ComputablePred (fun p : Nat.Partrec.Code × ℕ => (p.1.eval p.2).Dom) := by
  rintro ⟨inst, hc⟩
  apply ComputablePred.halting_problem 0
  refine ⟨fun c => inst (c, 0), ?_⟩
  have := hc.comp (Computable.pair Computable.id (Computable.const 0))
  simpa using this

/-- **Proposition B.1.5 (the cardinal excess of Mystery, conditional).** If `F` is
generated by countably many sets and `|Ω| ≥ 𝔠`, then `|F| ≤ 𝔠 < 2^𝔠 ≤ |P(Ω)|`, the
non-measurable sets have the cardinality of `P(Ω)`, and the same holds inside every
subregion `V` with `|V| ≥ 𝔠`. ("Describable by finite means" is not needed: countable
generation suffices.) -/
-- claim: lucidity:b1.mystery-cardinality
theorem mystery_cardinality {Ω : Type u} (S : Set (Set Ω)) (hS : S.Countable)
    (hΩ : 𝔠 ≤ #Ω) :
    #{B : Set Ω | MeasurableSet[MeasurableSpace.generateFrom S] B} ≤ 𝔠 ∧
    (𝔠 : Cardinal.{u}) < 2 ^ 𝔠 ∧ 2 ^ 𝔠 ≤ #(Set Ω) ∧
    #{B : Set Ω | ¬ MeasurableSet[MeasurableSpace.generateFrom S] B} = #(Set Ω) ∧
    ∀ V : Set Ω, 𝔠 ≤ #V →
      #{A : Set V | ¬ MeasurableSet[MeasurableSpace.generateFrom S] (Subtype.val '' A)} =
        #(Set V) := by
  have hF : #{B : Set Ω | MeasurableSet[MeasurableSpace.generateFrom S] B} ≤ 𝔠 :=
    MeasurableSpace.cardinal_measurableSet_le_continuum
      (hS.le_aleph0.trans aleph0_le_continuum)
  have hlt : (𝔠 : Cardinal.{u}) < 2 ^ 𝔠 := cantor _
  have key : ∀ (α : Type u), 𝔠 ≤ #α → ∀ s : Set (Set α), #s ≤ 𝔠 → #(sᶜ : Set (Set α)) = #(Set α) := by
    intro α hα s hs
    have hP : 2 ^ 𝔠 ≤ #(Set α) := by rw [mk_set]; exact power_le_power_left two_ne_zero hα
    haveI : Infinite (Set α) := Cardinal.infinite_iff.2
      ((aleph0_le_continuum.trans hlt.le).trans hP)
    exact mk_compl_of_infinite s (hs.trans_lt (hlt.trans_le hP))
  refine ⟨hF, hlt, by rw [mk_set]; exact power_le_power_left two_ne_zero hΩ, key Ω hΩ _ hF, ?_⟩
  intro V hV
  refine key V hV {A : Set V | MeasurableSet[MeasurableSpace.generateFrom S] (Subtype.val '' A)} ?_
  refine le_trans ?_ hF
  refine mk_le_of_injective (f := fun A => (⟨Subtype.val '' A.1, A.2⟩ :
    {B : Set Ω | MeasurableSet[MeasurableSpace.generateFrom S] B})) ?_
  intro A B h
  simp only [Subtype.mk.injEq] at h
  exact Subtype.ext (Subtype.val_injective.image_injective h)

/-- Obscuration Game payoff (Definition B.11.2), own action first, `true` = Lucidity. -/
def obsPayoff (R S T P cL ζ : ℝ) : Bool → Bool → ℝ
  | true, true => R - cL
  | true, false => S - cL
  | false, true => T + ζ
  | false, false => P + ζ

/-- Expected payoff when one plays L with probability `p` and the other with `q`. -/
def obsMixed (R S T P cL ζ : ℝ) (p q : ℝ) : ℝ :=
  p * q * obsPayoff R S T P cL ζ true true + p * (1 - q) * obsPayoff R S T P cL ζ true false +
  (1 - p) * q * obsPayoff R S T P cL ζ false true +
  (1 - p) * (1 - q) * obsPayoff R S T P cL ζ false false

/-- A (mixed) Nash equilibrium of the symmetric game. -/
def obsNash (R S T P cL ζ : ℝ) (p q : ℝ) : Prop :=
  (∀ p' ∈ Icc (0:ℝ) 1, obsMixed R S T P cL ζ p' q ≤ obsMixed R S T P cL ζ p q) ∧
  (∀ q' ∈ Icc (0:ℝ) 1, obsMixed R S T P cL ζ q' p ≤ obsMixed R S T P cL ζ q p)

/-- **Proposition B.11.5.** In the one-shot Obscuration Game (`T > R > P > S`,
`c_L > 0`, `ζ > 0`), O strictly dominates L, and `(O, O)` is the unique Nash
equilibrium, mixed strategies included. -/
-- claim: lucidity:b11.obscuration-dominant
theorem obscuration_dominant {R S T P cL ζ : ℝ} (hTR : R < T) (_hRP : P < R) (hPS : S < P)
    (hc : 0 < cL) (hζ : 0 < ζ) :
    (∀ b, obsPayoff R S T P cL ζ true b < obsPayoff R S T P cL ζ false b) ∧
    (∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1, obsNash R S T P cL ζ p q ↔ p = 0 ∧ q = 0) := by
  have hdom : ∀ b, obsPayoff R S T P cL ζ true b < obsPayoff R S T P cL ζ false b := by
    intro b; cases b <;> simp [obsPayoff] <;> linarith
  -- the gain from switching L to O against q
  have hsplit : ∀ p q, obsMixed R S T P cL ζ p q = obsMixed R S T P cL ζ 0 q -
      p * (q * (T + ζ - (R - cL)) + (1 - q) * (P + ζ - (S - cL))) := by
    intro p q; simp only [obsMixed, obsPayoff]; ring
  have hΔ : ∀ q ∈ Icc (0:ℝ) 1, 0 < q * (T + ζ - (R - cL)) + (1 - q) * (P + ζ - (S - cL)) := by
    rintro q ⟨h0, h1⟩
    nlinarith
  refine ⟨hdom, fun p hp q hq => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩⟩
  · have e1 := h1 0 ⟨le_rfl, zero_le_one⟩
    have e2 := h2 0 ⟨le_rfl, zero_le_one⟩
    rw [hsplit p q] at e1; rw [hsplit q p] at e2
    have d1 := hΔ q hq; have d2 := hΔ p hp
    constructor
    · by_contra hne
      have : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm hne)
      nlinarith [mul_pos this d1]
    · by_contra hne
      have : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm hne)
      nlinarith [mul_pos this d2]
  · rintro ⟨rfl, rfl⟩
    have := hΔ 0 ⟨le_rfl, zero_le_one⟩
    refine ⟨fun p' hp' => ?_, fun q' hq' => ?_⟩
    · rw [hsplit p' 0]; nlinarith [mul_nonneg hp'.1 this.le]
    · rw [hsplit q' 0]; nlinarith [mul_nonneg hq'.1 this.le]

/-- A pure-strategy Nash equilibrium. -/
def IsPureNash {ι A : Type*} [DecidableEq ι] (u : ι → (ι → A) → ℝ) (σ : ι → A) : Prop :=
  ∀ i x, u i (Function.update σ i x) ≤ u i σ

/-- **Theorem B.17.5 (T7, Dark Forest).** Each civilization chooses
`(broadcast, armed) : Bool × Bool`. Hypothesis 4 (read for every profile of the others
and either arming choice): silence strictly beats broadcasting; hypothesis 5 (read the
same way): arming strictly beats not arming. Then `(silent, armed)` for all is the unique
pure-strategy Nash equilibrium. Hypotheses 1-3 describe the setting and, as the book
says, take no part in the derivation. -/
-- claim: lucidity:b17.dark-forest
theorem dark_forest {ι : Type*} [DecidableEq ι] (u : ι → (ι → Bool × Bool) → ℝ)
    (h4 : ∀ i σ a, u i (Function.update σ i (true, a)) < u i (Function.update σ i (false, a)))
    (h5 : ∀ i σ b, u i (Function.update σ i (b, false)) < u i (Function.update σ i (b, true)))
    (σ : ι → Bool × Bool) :
    IsPureNash u σ ↔ σ = fun _ => (false, true) := by
  constructor
  · intro hN
    funext i
    have hself : Function.update σ i (σ i) = σ := Function.update_eq_self i σ
    rcases hσi : σ i with ⟨b, a⟩
    have hb : b = false := by
      by_contra hb
      rw [Bool.not_eq_false] at hb
      subst hb
      have := h4 i σ a
      rw [← hσi, hself] at this
      exact absurd (hN i (false, a)) (not_le.2 this)
    have ha : a = true := by
      by_contra ha
      rw [Bool.not_eq_true] at ha
      subst ha
      have := h5 i σ b
      rw [← hσi, hself] at this
      exact absurd (hN i (b, true)) (not_le.2 this)
    rw [hb, ha]
  · rintro rfl i ⟨b, a⟩
    have step1 : u i (Function.update (fun _ => (false, true)) i (b, a)) ≤
        u i (Function.update (fun _ => (false, true)) i (false, a)) := by
      cases b
      · exact le_rfl
      · exact (h4 i _ a).le
    have step2 : u i (Function.update (fun _ => (false, true)) i (false, a)) ≤
        u i (Function.update (fun _ => (false, true)) i (false, true)) := by
      cases a
      · exact (h5 i _ false).le
      · exact le_rfl
    have e : Function.update (fun _ : ι => (false, true)) i (false, true) = fun _ => (false, true) :=
      Function.update_eq_self_iff.2 rfl
    rw [e] at step2
    exact step1.trans step2

/-- **Proposition B.8.6 (indefinitely extended beings).** For `v > 0` locally integrable
with `∫_0^∞ v = ∞`: `V(T) → ∞` and `r(t, T) = v(t)/V(T) → 0` for every fixed `t`. -/
-- claim: lucidity:b8.divergent-total
theorem relative_weight_tendsto_zero_of_divergent {v : ℝ → ℝ} (hv : ∀ u, 0 < v u)
    (hint : ∀ T, IntervalIntegrable v volume 0 T)
    (hdiv : ∫⁻ u in Ioi 0, ENNReal.ofReal (v u) = ⊤) (t : ℝ) :
    Tendsto (fun T => ∫ u in (0:ℝ)..T, v u) atTop atTop ∧
    Tendsto (fun T => v t / ∫ u in (0:ℝ)..T, v u) atTop (𝓝 0) := by
  have hmono : Monotone (fun T => ∫ u in (0:ℝ)..T, v u) := by
    intro a b hab
    have hab' : IntervalIntegrable v volume a b := (hint a).symm.trans (hint b)
    simp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint a) hab']
    have : 0 ≤ ∫ u in a..b, v u := intervalIntegral.integral_nonneg hab (fun u _ => (hv u).le)
    linarith
  have hV : Tendsto (fun T => ∫ u in (0:ℝ)..T, v u) atTop atTop := by
    refine hmono.tendsto_atTop_atTop fun b => ?_
    by_contra hcon
    push Not at hcon
    have hI : IntegrableOn v (Ioi 0) := by
      refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (μ := volume) (l := atTop)
        (b := id) b 0 (fun i => (hint i).1) tendsto_id (Eventually.of_forall fun i => ?_)
      have : (∫ x in (0:ℝ)..id i, ‖v x‖) = ∫ x in (0:ℝ)..i, v x := by
        congr 1; funext x; exact Real.norm_of_nonneg (hv x).le
      rw [this]; exact (hcon i).le
    have := hI.lintegral_lt_top
    rw [hdiv] at this
    exact lt_irrefl _ this
  exact ⟨hV, tendsto_const_nhds.div_atTop hV⟩

section L2Share

variable {Ω : Type*} {m₁ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- If every event has detection gap zero, every `X ∈ L²` agrees a.s. with an
`m₁`-measurable function (its conditional expectation). -/
lemma ae_eq_condExp_of_gap_zero (hm : m₁ ≤ mΩ)
    (h0 : ∀ C, MeasurableSet C → gap m₁ P C = 0) {X : Ω → ℝ} (hX : Integrable X P) :
    X =ᵐ[P] P[X | m₁] := by
  have hle : AEle mΩ m₁ P := by
    intro C hC
    obtain ⟨B, hB, hB0⟩ := ((gap_eq_zero_iff (P := P) hm hC).1).1 (h0 C hC)
    exact ⟨B, hB, by rwa [symmDiff_comm]⟩
  have h1 := condExp_ae_eq_of_aeLe hm le_rfl hle hX
  have h2 : P[X | mΩ] =ᵐ[P] X := by
    haveI : SigmaFinite (P.trim (le_refl mΩ)) := by rw [trim_eq_self]; infer_instance
    exact condExp_of_aestronglyMeasurable' le_rfl hX.aestronglyMeasurable hX
  exact (h2.symm.trans h1).symm.symm

/-- **Lemma B.1.24 (iii).** Assumption B.1.17 holds for `m₁` iff some `X` with
`Var X > 0` has share below 1, iff some `X` with `Var X > 0` has share 0. -/
-- claim: lucidity:b1.l2-share.equivalence
theorem l2Share_iii (hm : m₁ ≤ mΩ) :
    ((∃ C, MeasurableSet C ∧ 0 < gap m₁ P C) ↔
      ∃ X : Ω → ℝ, MemLp X 2 P ∧ 0 < variance X P ∧ l2Share m₁ P X < 1) ∧
    ((∃ C, MeasurableSet C ∧ 0 < gap m₁ P C) ↔
      ∃ X : Ω → ℝ, MemLp X 2 P ∧ 0 < variance X P ∧ l2Share m₁ P X = 0) := by
  have h31 : (∃ C, MeasurableSet C ∧ 0 < gap m₁ P C) →
      ∃ X : Ω → ℝ, MemLp X 2 P ∧ 0 < variance X P ∧ l2Share m₁ P X = 0 := by
    rintro ⟨C, hC, hd⟩; exact l2Share_exists_zero hm hC hd
  have h21 : (∃ X : Ω → ℝ, MemLp X 2 P ∧ 0 < variance X P ∧ l2Share m₁ P X < 1) →
      ∃ C, MeasurableSet C ∧ 0 < gap m₁ P C := by
    rintro ⟨X, hX, hV, hs⟩
    by_contra hcon
    push Not at hcon
    have h0 : ∀ C, MeasurableSet C → gap m₁ P C = 0 :=
      fun C hC => le_antisymm (hcon C hC) (gap_nonneg _ _ _)
    have hae := ae_eq_condExp_of_gap_zero hm h0 (hX.integrable one_le_two)
    have h1 := ((l2Share_basic hm hm hX hV).2.1).2 ⟨_, stronglyMeasurable_condExp, hae⟩
    linarith
  refine ⟨⟨fun h => ?_, h21⟩, ⟨h31, fun ⟨X, hX, hV, h0⟩ => h21 ⟨X, hX, hV, by linarith⟩⟩⟩
  obtain ⟨X, hX, hV, h0⟩ := h31 h
  exact ⟨X, hX, hV, by linarith⟩

/-- **Lemma B.1.24 (iv), first half.** For a given `X`, a share below 1 is equivalent to
`X` not being determined by the accessible structure. -/
-- claim: lucidity:b1.l2-share.given
theorem l2Share_lt_one_iff (hm : m₁ ≤ mΩ) {X : Ω → ℝ} (hX : MemLp X 2 P)
    (hV : 0 < variance X P) :
    l2Share m₁ P X < 1 ↔ ¬ ∃ g, StronglyMeasurable[m₁] g ∧ X =ᵐ[P] g := by
  obtain ⟨⟨_, h1⟩, he, _⟩ := l2Share_basic hm hm hX hV
  rw [← he]
  exact ⟨fun h e => by linarith, fun h => lt_of_le_of_ne h1 h⟩

end L2Share

namespace ShareWitness

/-- Two fair coins. -/
noncomputable def P₂ : Measure (Bool × Bool) := (PMF.uniformOfFintype (Bool × Bool)).toMeasure

instance : IsProbabilityMeasure P₂ := by unfold P₂; infer_instance

/-- The agent sees the first coin only. -/
@[reducible] def F₁ : MeasurableSpace (Bool × Bool) := MeasurableSpace.comap Prod.fst ⊤

lemma F₁_le : F₁ ≤ (inferInstance : MeasurableSpace (Bool × Bool)) := measurable_fst.comap_le

lemma hall (s : Set (Bool × Bool)) : MeasurableSet s := s.toFinite.measurableSet

/-- Flip the second coin. -/
def flip₂ : Bool × Bool → Bool × Bool := fun ω => (ω.1, !ω.2)

lemma flip₂_inv : Function.Involutive flip₂ := fun ⟨a, b⟩ => by simp [flip₂]

lemma P₂_invariant (s : Set (Bool × Bool)) : P₂ (flip₂ ⁻¹' s) = P₂ s := by
  unfold P₂
  rw [PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype]
  have : ∀ x, (flip₂ ⁻¹' s).indicator (PMF.uniformOfFintype (Bool × Bool)) x =
      s.indicator (PMF.uniformOfFintype (Bool × Bool)) (flip₂_inv.toPerm flip₂ x) := fun x => by
    simp only [Function.Involutive.coe_toPerm, indicator, PMF.uniformOfFintype_apply]
    by_cases h : flip₂ x ∈ s <;> simp [h]
  simp_rw [this]
  exact Equiv.sum_comp (flip₂_inv.toPerm flip₂) _

lemma F₁_le_inv : F₁ ≤ invMS flip₂ := by
  rintro _ ⟨t, -, rfl⟩
  ext ω; simp [flip₂]

/-- The second coin's event. -/
def C₂ : Set (Bool × Bool) := Prod.snd ⁻¹' {true}

lemma gap_C₂ : gap F₁ P₂ C₂ = 1 / 2 :=
  gap_eq_half_of_swap hall flip₂ P₂_invariant F₁_le_inv (by ext ⟨a, b⟩; cases b <;> simp [C₂, flip₂])

/-- The first coin's indicator. -/
noncomputable def X₁ : Bool × Bool → ℝ := (Prod.fst ⁻¹' {true}).indicator fun _ => 1

lemma X₁_memLp : MemLp X₁ 2 P₂ := (memLp_const (1 : ℝ)).indicator (hall _)

lemma X₁_sm : StronglyMeasurable[F₁] X₁ :=
  stronglyMeasurable_const.indicator ⟨{true}, trivial, rfl⟩

lemma P₂_singleton (ω : Bool × Bool) : P₂ {ω} ≠ 0 := by
  unfold P₂; simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω)]

lemma X₁_var_pos : 0 < variance X₁ P₂ := by
  refine lt_of_le_of_ne (variance_nonneg _ _) (fun h => ?_)
  have hae := ae_eq_integral_of_variance_eq_zero X₁_memLp h.symm
  have hpt : ∀ ω, X₁ ω = ∫ x, X₁ x ∂P₂ := by
    intro ω
    by_contra hne
    have : P₂ {x | ¬ X₁ x = ∫ x, X₁ x ∂P₂} = 0 := ae_iff.1 hae
    exact P₂_singleton ω (measure_mono_null (by simpa using hne) this)
  have h1 := hpt (true, true); have h0 := hpt (false, true)
  simp [X₁] at h1 h0
  linarith

end ShareWitness

open ShareWitness in
/-- **Lemma B.1.24 (iv), second half.** Assumption B.1.17 says nothing about every `X`:
two fair coins, the agent seeing the first; the assumption holds, the first coin's
indicator has share 1 and a centred indicator of the second has share 0. -/
-- claim: lucidity:b1.l2-share.witness
theorem l2Share_iv_witness :
    (∃ C, MeasurableSet C ∧ 0 < gap F₁ P₂ C) ∧
    (∃ X : Bool × Bool → ℝ, MemLp X 2 P₂ ∧ 0 < variance X P₂ ∧ l2Share F₁ P₂ X = 1) ∧
    (∃ Y : Bool × Bool → ℝ, MemLp Y 2 P₂ ∧ 0 < variance Y P₂ ∧ l2Share F₁ P₂ Y = 0) := by
  have hC : ∃ C, MeasurableSet C ∧ 0 < gap F₁ P₂ C := ⟨C₂, hall _, by rw [gap_C₂]; norm_num⟩
  refine ⟨hC, ⟨X₁, X₁_memLp, X₁_var_pos, ?_⟩, ?_⟩
  · exact ((l2Share_basic F₁_le F₁_le X₁_memLp X₁_var_pos).2.1).2 ⟨X₁, X₁_sm, ae_eq_refl _⟩
  · obtain ⟨C, hCm, hd⟩ := hC
    exact l2Share_exists_zero F₁_le hCm hd

section Selection

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The mass that `P_n = P_0 s^n / Z_n` puts on `A`. -/
noncomputable def selMass (P₀ : Measure X) (s : X → ℝ) (n : ℕ) (A : Set X) : ℝ :=
  (∫ x in A, s x ^ n ∂P₀) / ∫ x, s x ^ n ∂P₀

/-- **Theorem B.4.3 (b), mass form.** On a compact metric trait space, `s ≥ 0`
continuous with unique maximizer `x*`, `P₀` charging every ball around `x*` and
`Z₁ > 0`: the mass `P_n` places farther than `r` from `x*` tends to 0. -/
-- claim: lucidity:b4.selection-convergence
theorem selection_convergence [CompactSpace X] (P₀ : Measure X) [IsFiniteMeasure P₀]
    {s : X → ℝ} (hs : Continuous s) (hs0 : ∀ x, 0 ≤ s x) {xs : X}
    (hmax : ∀ x, x ≠ xs → s x < s xs) (hP₀ : ∀ ε > 0, 0 < P₀ (ball xs ε))
    (hZ : 0 < ∫ x, s x ∂P₀) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => selMass P₀ s n {x | r < dist x xs}) atTop (𝓝 0) := by
  set M := s xs
  have hint : ∀ n : ℕ, Integrable (fun x => s x ^ n) P₀ := by
    intro n
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hs.pow n).continuousOn
    exact Integrable.of_bound (hs.pow n).aestronglyMeasurable C
      (Eventually.of_forall fun x => hC x (mem_univ x))
  have hM : 0 < M := by
    by_contra hM
    push Not at hM
    have hz : (fun x => s x) = fun _ => (0 : ℝ) := by
      funext x
      by_cases hx : x = xs
      · subst hx; exact le_antisymm hM (hs0 _)
      · exact le_antisymm ((hmax x hx).le.trans hM) (hs0 x)
    rw [hz] at hZ; simp at hZ
  -- the supremum of `s` away from `xs`
  set K := {x | r ≤ dist x xs}
  have hKc : IsCompact K := (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  obtain ⟨m, hm0, hmM, hmK⟩ : ∃ m, 0 ≤ m ∧ m < M ∧ ∀ x ∈ K, s x ≤ m := by
    by_cases hK : K.Nonempty
    · obtain ⟨y, hy, hymax⟩ := hKc.exists_isMaxOn hK hs.continuousOn
      have hy' : y ≠ xs := by
        intro h; have : r ≤ dist y xs := hy; rw [h, dist_self] at this; linarith
      exact ⟨s y, hs0 y, hmax y hy', fun x hx => hymax hx⟩
    · exact ⟨0, le_rfl, hM, fun x hx => absurd ⟨x, hx⟩ hK⟩
  set ρ := (m + M) / 2
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  have hmρ : m < ρ := by simp only [ρ]; linarith
  -- a neighbourhood of `xs` where `s > ρ`
  set N := {x | ρ < s x}
  have hNo : IsOpen N := isOpen_lt continuous_const hs
  have hNm : MeasurableSet N := hNo.measurableSet
  obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.1 hNo xs (show ρ < M by simp only [ρ]; linarith)
  have hcpos : 0 < P₀.real N := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos ((hP₀ ε hε).trans_le (measure_mono hεN)).ne' (measure_ne_top _ _)
  set c := P₀.real N
  set U := P₀.real univ
  have hlow : ∀ n : ℕ, ρ ^ n * c ≤ ∫ x, s x ^ n ∂P₀ := by
    intro n
    have h1 : ∫ x in N, ρ ^ n ∂P₀ ≤ ∫ x in N, s x ^ n ∂P₀ :=
      setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) (hint n).integrableOn hNm
        fun x hx => pow_le_pow_left₀ hρ.le (le_of_lt hx) n
    have h2 : ∫ x in N, s x ^ n ∂P₀ ≤ ∫ x, s x ^ n ∂P₀ :=
      setIntegral_le_integral (hint n) (Eventually.of_forall fun x => pow_nonneg (hs0 x) n)
    rw [setIntegral_const, smul_eq_mul] at h1
    linarith [mul_comm c (ρ ^ n)]
  have hup : ∀ n : ℕ, ∫ x in {x | r < dist x xs}, s x ^ n ∂P₀ ≤ m ^ n * U := by
    intro n
    have hA : MeasurableSet {x | r < dist x xs} :=
      measurableSet_lt measurable_const (continuous_id.dist continuous_const).measurable
    have h1 : ∫ x in {x | r < dist x xs}, s x ^ n ∂P₀ ≤ ∫ x in {x | r < dist x xs}, m ^ n ∂P₀ :=
      setIntegral_mono_on (hint n).integrableOn (integrableOn_const (measure_ne_top _ _)) hA
        fun x hx => pow_le_pow_left₀ (hs0 x) (hmK x (show r ≤ dist x xs from le_of_lt hx)) n
    rw [setIntegral_const, smul_eq_mul] at h1
    have h2 : P₀.real {x | r < dist x xs} ≤ U := measureReal_mono (subset_univ _)
    nlinarith [pow_nonneg hm0 n]
  have hnum0 : ∀ n : ℕ, 0 ≤ ∫ x in {x | r < dist x xs}, s x ^ n ∂P₀ :=
    fun n => setIntegral_nonneg_of_ae (Eventually.of_forall fun x => pow_nonneg (hs0 x) n)
  have hbound : ∀ n : ℕ, selMass P₀ s n {x | r < dist x xs} ≤ (U / c) * (m / ρ) ^ n := by
    intro n
    have hZn : 0 < ∫ x, s x ^ n ∂P₀ := lt_of_lt_of_le (mul_pos (pow_pos hρ n) hcpos) (hlow n)
    unfold selMass
    rw [div_le_iff₀ hZn, div_pow]
    calc ∫ x in {x | r < dist x xs}, s x ^ n ∂P₀ ≤ m ^ n * U := hup n
      _ = U / c * (m ^ n / ρ ^ n) * (ρ ^ n * c) := by
          field_simp
      _ ≤ U / c * (m ^ n / ρ ^ n) * ∫ x, s x ^ n ∂P₀ :=
          mul_le_mul_of_nonneg_left (hlow n) (by positivity)
  have hgeo : Tendsto (fun n : ℕ => (U / c) * (m / ρ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hm0 hρ.le)
      ((div_lt_one hρ).2 hmρ)).const_mul (U / c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeo (fun n => ?_) hbound
  exact div_nonneg (hnum0 n) (integral_nonneg fun x => pow_nonneg (hs0 x) n)

/-- **Theorem B.4.3 (b), weak convergence.** Under the same hypotheses
`∫ f dP_n → f(x*)` for every continuous `f`, i.e. `P_n → ε_{x*}` weakly. -/
-- claim: lucidity:b4.selection-weak
theorem selection_weak [CompactSpace X] (P₀ : Measure X) [IsFiniteMeasure P₀]
    {s : X → ℝ} (hs : Continuous s) (hs0 : ∀ x, 0 ≤ s x) {xs : X}
    (hmax : ∀ x, x ≠ xs → s x < s xs) (hP₀ : ∀ ε > 0, 0 < P₀ (ball xs ε))
    (hZ : 0 < ∫ x, s x ∂P₀) {f : X → ℝ} (hf : Continuous f) :
    Tendsto (fun n => (∫ x, f x * s x ^ n ∂P₀) / ∫ x, s x ^ n ∂P₀) atTop (𝓝 (f xs)) := by
  have hint : ∀ n : ℕ, Integrable (fun x => s x ^ n) P₀ := by
    intro n
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hs.pow n).continuousOn
    exact Integrable.of_bound (hs.pow n).aestronglyMeasurable C
      (Eventually.of_forall fun x => hC x (mem_univ x))
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB xs (mem_univ _))
  -- `Z_n > 0`
  have hZn : ∀ n : ℕ, 0 < ∫ x, s x ^ n ∂P₀ := by
    intro n
    have hM : 0 < s xs := by
      by_contra hM
      push Not at hM
      have hz : (fun x => s x) = fun _ => (0 : ℝ) := by
        funext x
        by_cases hx : x = xs
        · subst hx; exact le_antisymm hM (hs0 _)
        · exact le_antisymm ((hmax x hx).le.trans hM) (hs0 x)
      rw [hz] at hZ; simp at hZ
    obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hs) xs
      (show s xs / 2 < s xs by linarith)
    have hNm : MeasurableSet {x | s xs / 2 < s x} := (isOpen_lt continuous_const hs).measurableSet
    have hc : 0 < P₀.real {x | s xs / 2 < s x} := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos ((hP₀ ε hε).trans_le (measure_mono hεN)).ne' (measure_ne_top _ _)
    have h1 : ∫ x in {x | s xs / 2 < s x}, (s xs / 2) ^ n ∂P₀ ≤
        ∫ x in {x | s xs / 2 < s x}, s x ^ n ∂P₀ :=
      setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) (hint n).integrableOn hNm
        fun x hx => pow_le_pow_left₀ (by linarith) (le_of_lt hx) n
    have h2 : ∫ x in {x | s xs / 2 < s x}, s x ^ n ∂P₀ ≤ ∫ x, s x ^ n ∂P₀ :=
      setIntegral_le_integral (hint n) (Eventually.of_forall fun x => pow_nonneg (hs0 x) n)
    rw [setIntegral_const, smul_eq_mul] at h1
    have : 0 < P₀.real {x | s xs / 2 < s x} * (s xs / 2) ^ n := mul_pos hc (pow_pos (by linarith) n)
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuous_iff.1 hf xs (ε / 2) (by linarith)
  have hmass := selection_convergence P₀ hs hs0 hmax hP₀ hZ (r := δ / 2) (by linarith)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hmass (ε / (4 * (B + 1))) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hm := hN n hn
  rw [Real.dist_eq, sub_zero] at hm
  set A := {x | δ / 2 < dist x xs}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const (continuous_id.dist continuous_const).measurable
  set Z := ∫ x, s x ^ n ∂P₀
  have hZ' := hZn n
  have hg : Integrable (fun x => (f x - f xs) * s x ^ n) P₀ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((hf.sub continuous_const).mul (hs.pow n)).continuousOn
    exact Integrable.of_bound ((hf.sub continuous_const).mul (hs.pow n)).aestronglyMeasurable C
      (Eventually.of_forall fun x => hC x (mem_univ x))
  have hfs : Integrable (fun x => f x * s x ^ n) P₀ := by
    have := hg.add ((hint n).const_mul (f xs))
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  have hdiff : (∫ x, f x * s x ^ n ∂P₀) / Z - f xs = (∫ x, (f x - f xs) * s x ^ n ∂P₀) / Z := by
    rw [eq_div_iff hZ'.ne', sub_mul, div_mul_cancel₀ _ hZ'.ne']
    have : ∫ x, (f x - f xs) * s x ^ n ∂P₀ = ∫ x, f x * s x ^ n ∂P₀ - f xs * Z := by
      rw [← integral_const_mul, ← integral_sub hfs ((hint n).const_mul _)]
      congr 1; funext x; ring
    rw [this]
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hZ', div_lt_iff₀ hZ']
  -- split the error over `A` and its complement
  have hsplit := integral_add_compl hA hg
  have hin : |∫ x in Aᶜ, (f x - f xs) * s x ^ n ∂P₀| ≤ (ε / 2) * Z := by
    calc |∫ x in Aᶜ, (f x - f xs) * s x ^ n ∂P₀| ≤ ∫ x in Aᶜ, |(f x - f xs) * s x ^ n| ∂P₀ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in Aᶜ, (ε / 2) * s x ^ n ∂P₀ := by
          refine setIntegral_mono_on hg.abs.integrableOn ((hint n).const_mul _).integrableOn
            hA.compl fun x hx => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg (hs0 x) n)]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (hs0 x) n)
          have : dist x xs < δ := by
            have : ¬ δ / 2 < dist x xs := hx
            linarith
          exact (hfδ x this).le
      _ ≤ (ε / 2) * Z := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (hint n)
            (Eventually.of_forall fun x => pow_nonneg (hs0 x) n)) (by linarith)
  have hout : |∫ x in A, (f x - f xs) * s x ^ n ∂P₀| ≤ (2 * B) * ∫ x in A, s x ^ n ∂P₀ := by
    calc |∫ x in A, (f x - f xs) * s x ^ n ∂P₀| ≤ ∫ x in A, |(f x - f xs) * s x ^ n| ∂P₀ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in A, (2 * B) * s x ^ n ∂P₀ := by
          refine setIntegral_mono_on hg.abs.integrableOn ((hint n).const_mul _).integrableOn
            hA fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg (hs0 x) n)]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (hs0 x) n)
          have h1 := hB x (mem_univ _); have h2 := hB xs (mem_univ _)
          rw [Real.norm_eq_abs] at h1 h2
          calc |f x - f xs| ≤ |f x| + |f xs| := abs_sub _ _
            _ ≤ 2 * B := by linarith
      _ = (2 * B) * ∫ x in A, s x ^ n ∂P₀ := integral_const_mul _ _
  have hAm : ∫ x in A, s x ^ n ∂P₀ ≤ ε / (4 * (B + 1)) * Z := by
    have h0 : 0 ≤ ∫ x in A, s x ^ n ∂P₀ :=
      setIntegral_nonneg_of_ae (Eventually.of_forall fun x => pow_nonneg (hs0 x) n)
    have := hm
    unfold selMass at this
    rw [abs_of_nonneg (div_nonneg h0 hZ'.le), div_lt_iff₀ hZ'] at this
    exact this.le
  have hBB : (2 * B) * (ε / (4 * (B + 1)) * Z) < (ε / 2) * Z := by
    have : (2 * B) * (ε / (4 * (B + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have := mul_lt_mul_of_pos_right this hZ'
    linarith
  rw [← hsplit]
  calc |(∫ x in A, (f x - f xs) * s x ^ n ∂P₀) + ∫ x in Aᶜ, (f x - f xs) * s x ^ n ∂P₀|
      ≤ |∫ x in A, (f x - f xs) * s x ^ n ∂P₀| + |∫ x in Aᶜ, (f x - f xs) * s x ^ n ∂P₀| :=
        abs_add_le _ _
    _ ≤ (2 * B) * (ε / (4 * (B + 1)) * Z) + (ε / 2) * Z := by
        have := mul_le_mul_of_nonneg_left hAm (by linarith : (0:ℝ) ≤ 2 * B)
        linarith
    _ < ε * Z := by linarith

/-- **Theorem B.4.3 (a).** A finite trait space (any metric), `P₀(x*) > 0`,
`s(x) < s(x*)` for `x ≠ x*`: both conclusions. -/
-- claim: lucidity:b4.selection-finite
theorem selection_convergence_finite [Finite X] (P₀ : Measure X) [IsFiniteMeasure P₀]
    {s : X → ℝ} (hs0 : ∀ x, 0 ≤ s x) {xs : X} (hmax : ∀ x, x ≠ xs → s x < s xs)
    (hP : 0 < P₀ {xs}) (hZ : 0 < ∫ x, s x ∂P₀) :
    (∀ r > 0, Tendsto (fun n => selMass P₀ s n {x | r < dist x xs}) atTop (𝓝 0)) ∧
    (∀ f : X → ℝ,
      Tendsto (fun n => (∫ x, f x * s x ^ n ∂P₀) / ∫ x, s x ^ n ∂P₀) atTop (𝓝 (f xs))) := by
  have hball : ∀ ε > 0, 0 < P₀ (ball xs ε) := fun ε hε =>
    hP.trans_le (measure_mono (singleton_subset_iff.2 (mem_ball_self hε)))
  exact ⟨fun r hr => selection_convergence P₀ continuous_of_discreteTopology hs0 hmax hball hZ hr,
    fun f => selection_weak P₀ continuous_of_discreteTopology hs0 hmax hball hZ
      continuous_of_discreteTopology⟩

end Selection

section Threshold

/-- One basin: a trajectory of `ṗ = p(1-p)k(p)` that starts in `(0, c)`, where `k < 0`,
stays there and tends to `0`. -/
lemma replicator_to_zero {k : ℝ → ℝ} {c : ℝ} (hc1 : c ≤ 1) (hk : ContinuousOn k (Icc 0 1))
    (hneg : ∀ x ∈ Ioo 0 c, k x < 0) {p : ℝ → ℝ} (hp0 : p 0 ∈ Ioo 0 c)
    (hode : ∀ t, 0 ≤ t → HasDerivAt p (p t * (1 - p t) * k (p t)) t) :
    (∀ t, 0 ≤ t → p t ∈ Ioo 0 c) ∧ Tendsto p atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
  have hK' : ∀ x ∈ Icc (0:ℝ) 1, |k x| ≤ K := fun x hx => by simpa using hK x hx
  have hpc : ContinuousOn p (Ici 0) := fun t ht => (hode t ht).continuousAt.continuousWithinAt
  -- the derivative is nonpositive and at least `-K p` while `p ∈ (0, c)`
  have hdn : ∀ x ∈ Ioo 0 c, x * (1 - x) * k x ≤ 0 := by
    intro x hx
    have : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
    exact (mul_neg_of_pos_of_neg this (hneg x hx)).le
  have hdl : ∀ x ∈ Ioo 0 c, -(K * x) ≤ x * (1 - x) * k x := by
    intro x hx
    have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le, by linarith [hx.2]⟩
    have hb := hK' x hx1
    have h1 : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
    have h2 : x * (1 - x) ≤ x := by nlinarith [hx.1]
    have : -(x * (1 - x) * K) ≤ x * (1 - x) * k x := by
      have := neg_abs_le (k x)
      nlinarith
    have hK0 : 0 ≤ K := (abs_nonneg _).trans hb
    nlinarith
  -- stays in `(0, c)`
  have hstay : ∀ t, 0 ≤ t → p t ∈ Ioo 0 c := by
    by_contra hcon
    push Not at hcon
    set E := Ici (0:ℝ) ∩ p ⁻¹' (Ioo 0 c)ᶜ
    have hEne : E.Nonempty := by
      obtain ⟨t, ht, hpt⟩ := hcon; exact ⟨t, ht, hpt⟩
    have hEc : IsClosed E := hpc.preimage_isClosed_of_isClosed isClosed_Ici isOpen_Ioo.isClosed_compl
    have hEb : BddBelow E := ⟨0, fun t ht => ht.1⟩
    set t₀ := sInf E
    have ht₀ : t₀ ∈ E := hEc.csInf_mem hEne hEb
    have hbefore : ∀ t, 0 ≤ t → t < t₀ → p t ∈ Ioo 0 c := by
      intro t ht htt
      by_contra hpt
      exact absurd (csInf_le hEb ⟨ht, hpt⟩) (not_le.2 htt)
    have ht₀pos : 0 < t₀ := by
      rcases (mem_Ici.1 ht₀.1).eq_or_lt with h | h
      · exact absurd (show p t₀ ∈ Ioo 0 c by rw [← h]; exact hp0) ht₀.2
      · exact h
    have hint : interior (Icc 0 t₀) = Ioo 0 t₀ := interior_Icc
    have hco : ContinuousOn p (Icc 0 t₀) := hpc.mono fun t ht => ht.1
    have hdiff : DifferentiableOn ℝ p (interior (Icc 0 t₀)) := by
      rw [hint]; exact fun t ht => (hode t ht.1.le).differentiableAt.differentiableWithinAt
    have hanti : AntitoneOn p (Icc 0 t₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₀) hco hdiff fun t ht => ?_
      rw [hint] at ht
      rw [(hode t ht.1.le).deriv]
      exact hdn _ (hbefore t ht.1.le ht.2)
    have hup : p t₀ < c := lt_of_le_of_lt
      (hanti ⟨le_rfl, ht₀pos.le⟩ ⟨ht₀pos.le, le_rfl⟩ ht₀pos.le) hp0.2
    -- `p e^{Kt}` does not decrease
    set q := fun t => p t * Real.exp (K * t)
    have hq : ∀ t, 0 ≤ t → HasDerivAt q
        (p t * (1 - p t) * k (p t) * Real.exp (K * t) + p t * (Real.exp (K * t) * K)) t := by
      intro t ht
      have he : HasDerivAt (fun t => Real.exp (K * t)) (Real.exp (K * t) * K) t := by
        simpa using ((hasDerivAt_id t).const_mul K).exp
      exact (hode t ht).mul he
    have hmono : MonotoneOn q (Icc 0 t₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀)
        (fun t ht => (hq t ht.1).continuousAt.continuousWithinAt)
        (by rw [hint]; exact fun t ht => (hq t ht.1.le).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      rw [hint] at ht
      rw [(hq t ht.1.le).deriv]
      have hpt := hbefore t ht.1.le ht.2
      have := hdl _ hpt
      have he := Real.exp_pos (K * t)
      nlinarith
    have hlow : 0 < p t₀ := by
      have h := hmono ⟨le_rfl, ht₀pos.le⟩ ⟨ht₀pos.le, le_rfl⟩ ht₀pos.le
      simp only [q, mul_zero, Real.exp_zero, mul_one] at h
      have hq0 : 0 < p t₀ * Real.exp (K * t₀) := lt_of_lt_of_le hp0.1 h
      exact pos_of_mul_pos_left hq0 (Real.exp_pos _).le
    exact ht₀.2 ⟨hlow, hup⟩
  refine ⟨hstay, ?_⟩
  -- monotone decrease on `[0, ∞)`
  have hanti : AntitoneOn p (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hpc ?_ fun t ht => ?_
    · rw [interior_Ici]; exact fun t ht => (hode t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(hode t (le_of_lt ht)).deriv]
      exact hdn _ (hstay t (le_of_lt ht))
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hcon
  push Not at hcon
  -- then `p ≥ ε` throughout
  have hge : ∀ t, 0 ≤ t → ε ≤ p t := by
    intro t ht
    by_contra hlt
    push Not at hlt
    obtain ⟨t', ht', hd⟩ := hcon (max t 0)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hstay t' ((le_max_right _ _).trans ht')).1] at hd
    have := hanti ht ((le_max_right _ _).trans ht') ((le_max_left _ _).trans ht')
    linarith
  have hε0 : ε ≤ p 0 := hge 0 le_rfl
  -- a uniform negative bound on the velocity on `[ε, p 0]`
  set φ := fun x => x * (1 - x) * k x
  have hφc : ContinuousOn φ (Icc ε (p 0)) := by
    refine ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul
      (hk.mono fun x hx => ⟨?_, ?_⟩))
    · linarith [hx.1]
    · linarith [hx.2, hp0.2]
  obtain ⟨x₁, hx₁, hx₁max⟩ := isCompact_Icc.exists_isMaxOn ⟨ε, le_rfl, hε0⟩ hφc
  have hx₁' : x₁ ∈ Ioo 0 c := ⟨by linarith [hx₁.1], by linarith [hx₁.2, hp0.2]⟩
  have ha : φ x₁ < 0 := mul_neg_of_pos_of_neg (mul_pos hx₁'.1 (by linarith [hx₁'.2]))
    (hneg _ hx₁')
  set a := -φ x₁
  have hD : ∀ t, 0 ≤ t → HasDerivAt (fun t => p t + a * t) (p t * (1 - p t) * k (p t) + a) t :=
    fun t ht => by simpa using (hode t ht).add ((hasDerivAt_id' t).const_mul a)
  have hh : AntitoneOn (fun t => p t + a * t) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (hpc.add (continuousOn_const.mul continuousOn_id)) ?_ fun t ht => ?_
    · rw [interior_Ici]
      exact fun t ht => (hD t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(hD t (le_of_lt ht)).deriv]
      have hpt : p t ∈ Icc ε (p 0) :=
        ⟨hge t (le_of_lt ht), hanti (mem_Ici.2 le_rfl) (mem_Ici.2 (le_of_lt ht)) (le_of_lt ht)⟩
      have := hx₁max hpt
      change φ (p t) + a ≤ 0
      simp only [a]
      linarith [show φ (p t) ≤ φ x₁ from this]
  have ha' : 0 < a := by simp only [a]; linarith
  set T := p 0 / a + 1
  have hT : 0 ≤ T := by
    have := div_nonneg hp0.1.le ha'.le
    simp only [T]; linarith
  have h1 := hh (mem_Ici.2 le_rfl) (mem_Ici.2 hT) hT
  simp only [mul_zero, add_zero] at h1
  have h2 := hge T hT
  have : a * T = p 0 + a := by
    simp only [T]; rw [mul_add, mul_div_cancel₀ _ ha'.ne', mul_one]
  nlinarith

/-- **Proposition B.11.6 (critical threshold).** `g` continuous and strictly increasing
on `[0,1]` with `g(0) < 0 < g(1)` has exactly one zero `p* ∈ (0,1)`, negative below and
positive above. For any dynamics `ṗ = p(1-p) k(p)` that moves toward the better-paying
strategy (`k` continuous with the sign of `g` on `(0,1)`), a trajectory from
`p(0) ∈ (0,1)` tends to 0 if `p(0) < p*` and to 1 if `p(0) > p*`. -/
-- claim: lucidity:b11.collective-threshold
theorem collective_threshold {g : ℝ → ℝ} (hgc : ContinuousOn g (Icc 0 1))
    (hgm : StrictMonoOn g (Icc 0 1)) (hg0 : g 0 < 0) (hg1 : 0 < g 1) :
    ∃ ps ∈ Ioo (0:ℝ) 1, g ps = 0 ∧ (∀ q ∈ Icc (0:ℝ) 1, g q = 0 → q = ps) ∧
      (∀ x ∈ Ico 0 ps, g x < 0) ∧ (∀ x ∈ Ioc ps 1, 0 < g x) ∧
      ∀ k : ℝ → ℝ, ContinuousOn k (Icc 0 1) →
        (∀ x ∈ Ioo (0:ℝ) 1, g x < 0 → k x < 0) → (∀ x ∈ Ioo (0:ℝ) 1, 0 < g x → 0 < k x) →
        ∀ p : ℝ → ℝ, p 0 ∈ Ioo (0:ℝ) 1 →
          (∀ t, 0 ≤ t → HasDerivAt p (p t * (1 - p t) * k (p t)) t) →
          (p 0 < ps → Tendsto p atTop (𝓝 0)) ∧ (ps < p 0 → Tendsto p atTop (𝓝 1)) := by
  obtain ⟨ps, hps, hgps⟩ := intermediate_value_Icc zero_le_one hgc ⟨hg0.le, hg1.le⟩
  have hps0 : ps ≠ 0 := by rintro rfl; linarith
  have hps1 : ps ≠ 1 := by rintro rfl; linarith
  have hpsI : ps ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hps.1 (Ne.symm hps0), lt_of_le_of_ne hps.2 hps1⟩
  have hbelow : ∀ x ∈ Ico 0 ps, g x < 0 := fun x hx =>
    hgps ▸ hgm ⟨hx.1, by linarith [hx.2, hps.2]⟩ hps hx.2
  have habove : ∀ x ∈ Ioc ps 1, 0 < g x := fun x hx =>
    hgps ▸ hgm hps ⟨by linarith [hx.1, hps.1], hx.2⟩ hx.1
  refine ⟨ps, hpsI, hgps, fun q hq hq0 => hgm.injOn hq hps (hq0.trans hgps.symm),
    hbelow, habove, fun k hk hkn hkp p hp0 hode => ⟨fun hlt => ?_, fun hgt => ?_⟩⟩
  · exact (replicator_to_zero hpsI.2.le hk
      (fun x hx => hkn x ⟨hx.1, hx.2.trans hpsI.2⟩ (hbelow x ⟨hx.1.le, hx.2⟩))
      ⟨hp0.1, hlt⟩ hode).2
  · -- `q = 1 - p` solves `q̇ = q(1-q)h(q)` with `h(x) = -k(1-x)`
    set h := fun x => -k (1 - x)
    have hh : ContinuousOn h (Icc 0 1) := by
      refine (hk.comp (continuousOn_const.sub continuousOn_id) fun x hx => ?_).neg
      simp only [id]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hhn : ∀ x ∈ Ioo 0 (1 - ps), h x < 0 := by
      intro x hx
      have : 0 < k (1 - x) := hkp _ ⟨by linarith [hx.2, hpsI.1], by linarith [hx.1]⟩
        (habove _ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      simp only [h]; linarith
    have hq := replicator_to_zero (c := 1 - ps) (p := fun t => 1 - p t) (by linarith [hpsI.1])
      hh hhn ⟨by linarith [hp0.2], by linarith⟩ (fun t ht => by
        have := (hode t ht).const_sub 1
        convert this using 1
        simp only [h]; ring_nf)
    have := hq.2.const_sub 1
    simp only [sub_sub_cancel, sub_zero] at this
    exact this

/-- **Proposition B.11.6, replicator dynamics** `ṗ = p(1-p) g(p)`. -/
-- claim: lucidity:b11.collective-threshold.replicator
theorem collective_threshold_replicator {g : ℝ → ℝ} (hgc : ContinuousOn g (Icc 0 1))
    (hgm : StrictMonoOn g (Icc 0 1)) (hg0 : g 0 < 0) (hg1 : 0 < g 1) :
    ∃ ps ∈ Ioo (0:ℝ) 1, g ps = 0 ∧
      ∀ p : ℝ → ℝ, p 0 ∈ Ioo (0:ℝ) 1 →
        (∀ t, 0 ≤ t → HasDerivAt p (p t * (1 - p t) * g (p t)) t) →
        (p 0 < ps → Tendsto p atTop (𝓝 0)) ∧ (ps < p 0 → Tendsto p atTop (𝓝 1)) := by
  obtain ⟨ps, hps, hg, -, -, -, hdyn⟩ := collective_threshold hgc hgm hg0 hg1
  exact ⟨ps, hps, hg, hdyn g hgc (fun _ _ h => h) (fun _ _ h => h)⟩

end Threshold

/-! ## B.11.4 · the repeated Prisoner's Dilemma -/

namespace Repeated

/-- Stage payoff, own action first; `true` = cooperate. -/
def stage (R S T P : ℝ) : Bool → Bool → ℝ
  | true, true => R
  | true, false => S
  | false, true => T
  | false, false => P

/-- A history: past action pairs `(player 1, player 2)`, most recent first. -/
abbrev History := List (Bool × Bool)

/-- A strategy maps a history to an action. -/
abbrev Strategy := History → Bool

/-- Every past round was mutual cooperation. -/
def clean (h : History) : Bool := h.all fun x => x.1 && x.2

/-- Grim trigger: cooperate while every past round was mutual cooperation. -/
abbrev grim : Strategy := clean

lemma grim_apply (h : History) : grim h = clean h := rfl

/-- The history after `t` rounds of play from `h`. -/
def hist (σ₁ σ₂ : Strategy) (h : History) : ℕ → History
  | 0 => h
  | t + 1 => (σ₁ (hist σ₁ σ₂ h t), σ₂ (hist σ₁ σ₂ h t)) :: hist σ₁ σ₂ h t

/-- Player 1's discounted payoff from `h`. -/
noncomputable def U₁ (R S T P ρ : ℝ) (σ₁ σ₂ : Strategy) (h : History) : ℝ :=
  ∑' t, ρ ^ t * stage R S T P (σ₁ (hist σ₁ σ₂ h t)) (σ₂ (hist σ₁ σ₂ h t))

/-- Player 2's discounted payoff from `h`. -/
noncomputable def U₂ (R S T P ρ : ℝ) (σ₁ σ₂ : Strategy) (h : History) : ℝ :=
  ∑' t, ρ ^ t * stage R S T P (σ₂ (hist σ₁ σ₂ h t)) (σ₁ (hist σ₁ σ₂ h t))

/-- Subgame perfection: after every history, no strategy of either player does better. -/
def IsSPE (R S T P ρ : ℝ) (σ₁ σ₂ : Strategy) : Prop :=
  ∀ h, (∀ τ, U₁ R S T P ρ τ σ₂ h ≤ U₁ R S T P ρ σ₁ σ₂ h) ∧
    (∀ τ, U₂ R S T P ρ σ₁ τ h ≤ U₂ R S T P ρ σ₁ σ₂ h)

lemma clean_cons (x : Bool × Bool) (h : History) : clean (x :: h) = ((x.1 && x.2) && clean h) := by
  simp [clean, List.all_cons]

variable {R S T P ρ : ℝ}

lemma summable_disc (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (x : ℕ → Bool × Bool) :
    Summable fun t => ρ ^ t * stage R S T P (x t).1 (x t).2 := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ0 hρ1).mul_left
    (|R| + |S| + |T| + |P|)) fun t => ?_
  rw [norm_mul, norm_pow, Real.norm_of_nonneg hρ0, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0 t)
  rw [Real.norm_eq_abs]
  rcases x t with ⟨_ | _, _ | _⟩ <;> simp [stage] <;>
    linarith [abs_nonneg R, abs_nonneg S, abs_nonneg T, abs_nonneg P]

lemma tsum_const_disc (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (c : ℝ) :
    ∑' t : ℕ, ρ ^ t * c = c / (1 - ρ) := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_inv_mul]

lemma tsum_dev_disc (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (a c : ℝ) :
    ∑' t : ℕ, ρ ^ t * (if t = 0 then a else c) = a + ρ * c / (1 - ρ) := by
  have hs : Summable fun t : ℕ => ρ ^ t * (if t = 0 then a else c) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ0 hρ1).mul_left
      (|a| + |c|)) fun t => ?_
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hρ0, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0 t)
    split_ifs <;> simp [Real.norm_eq_abs]
  rw [hs.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, if_true, Nat.add_one_ne_zero, if_false]
  have : ∑' t : ℕ, ρ ^ (t + 1) * c = ρ * c / (1 - ρ) := by
    simp_rw [pow_succ, mul_comm _ ρ, mul_assoc]
    rw [tsum_mul_left, tsum_const_disc hρ0 hρ1, mul_div_assoc]
  rw [this]

lemma hist_add (σ₁ σ₂ : Strategy) (h : History) (a b : ℕ) :
    hist σ₁ σ₂ h (a + b) = hist σ₁ σ₂ (hist σ₁ σ₂ h a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← add_assoc, hist, ih, hist]

lemma clean_false_persists (σ₁ σ₂ : Strategy) {h : History} (hc : clean h = false) (t : ℕ) :
    clean (hist σ₁ σ₂ h t) = false := by
  induction t with
  | zero => exact hc
  | succ t ih => rw [hist, clean_cons, ih, Bool.and_false]

lemma grim_clean_persists {h : History} (hc : clean h = true) (t : ℕ) :
    clean (hist grim grim h t) = true := by
  induction t with
  | zero => exact hc
  | succ t ih => rw [hist, clean_cons]; simp [grim_apply, ih]

/-- **Proposition B.11.4, the two values.** Cooperation forever is worth
`V_C = R/(1-ρ)`; defecting at once against grim trigger, then mutual defection forever,
is worth `V_D = T + ρP/(1-ρ)`. -/
-- claim: lucidity:b11.repeated.values
theorem values (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    U₁ R S T P ρ grim grim [] = R / (1 - ρ) ∧
    U₁ R S T P ρ (fun _ => false) grim [] = T + ρ * P / (1 - ρ) := by
  constructor
  · unfold U₁
    rw [← tsum_const_disc hρ0 hρ1 R]
    congr 1; funext t
    have := grim_clean_persists (h := []) rfl t
    simp [grim_apply, this, stage]
  · unfold U₁
    rw [← tsum_dev_disc hρ0 hρ1 T P]
    congr 1; funext t
    rcases t with _ | t
    · simp [hist, grim, clean, stage]
    · have h1 : clean (hist (fun _ => false) grim [] 1) = false := by simp [hist, grim, clean]
      have := clean_false_persists (fun _ => false) grim h1 t
      rw [add_comm, hist_add] at *
      simp [grim_apply, this, stage]

/-- **No deviation pays against grim trigger.** -/
theorem grim_best_reply (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hPS : S < P)
    (hthr : T - R ≤ ρ * (T - P)) (τ : Strategy) (h : History) :
    U₁ R S T P ρ τ grim h ≤ U₁ R S T P ρ grim grim h := by
  have hsτ := summable_disc (R := R) (S := S) (T := T) (P := P) hρ0 hρ1
    (fun t => (τ (hist τ grim h t), grim (hist τ grim h t)))
  unfold U₁
  cases hc : clean h with
  | false =>
    -- punishment phase: the opponent defects forever
    have e : ∀ t, ρ ^ t * stage R S T P (grim (hist grim grim h t)) (grim (hist grim grim h t)) =
        ρ ^ t * P := fun t => by
      simp [grim_apply, clean_false_persists grim grim hc t, stage]
    rw [tsum_congr e]
    refine Summable.tsum_le_tsum (fun t => ?_) hsτ
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_right P)
    simp only [grim_apply, clean_false_persists τ grim hc t]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0 t)
    cases τ (hist τ grim h t) <;> simp [stage]; linarith
  | true =>
    have e : ∀ t, ρ ^ t * stage R S T P (grim (hist grim grim h t)) (grim (hist grim grim h t)) =
        ρ ^ t * R := fun t => by
      simp [grim_apply, grim_clean_persists hc t, stage]
    rw [tsum_congr e]
    by_cases hall : ∀ t, τ (hist τ grim h t) = true
    · have hcl : ∀ t, clean (hist τ grim h t) = true := by
        intro t
        induction t with
        | zero => exact hc
        | succ t ih => rw [hist, clean_cons, hall t]; simp [grim_apply, ih]
      refine le_of_eq (tsum_congr fun t => ?_)
      simp [grim_apply, hcl t, hall t, stage]
    · push Not at hall
      have hex : ∃ t, τ (hist τ grim h t) = false := by
        obtain ⟨t, ht⟩ := hall; exact ⟨t, by simpa using ht⟩
      classical
      set k := Nat.find hex
      have hk : τ (hist τ grim h k) = false := Nat.find_spec hex
      have hmin : ∀ t < k, τ (hist τ grim h t) = true := fun t ht => by
        have := Nat.find_min hex ht; simpa using this
      have hcl : ∀ t ≤ k, clean (hist τ grim h t) = true := by
        intro t
        induction t with
        | zero => exact fun _ => hc
        | succ t ih =>
          intro ht
          rw [hist, clean_cons, hmin t (by omega)]
          simp [grim_apply, ih (by omega)]
      have hdirty : ∀ j, clean (hist τ grim h (k + 1 + j)) = false := by
        intro j
        rw [hist_add]
        refine clean_false_persists τ grim ?_ j
        rw [hist, clean_cons, hk]; simp
      set y : ℕ → ℝ := fun t => if t < k then R else if t = k then T else P
      have hy : Summable fun t => ρ ^ t * y t := by
        refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ0 hρ1).mul_left
          (|R| + |T| + |P|)) fun t => ?_
        rw [norm_mul, norm_pow, Real.norm_of_nonneg hρ0, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0 t)
        simp only [y]
        split_ifs <;> simp [Real.norm_eq_abs] <;>
          linarith [abs_nonneg R, abs_nonneg T, abs_nonneg P]
      have hle : ∀ t, ρ ^ t * stage R S T P (τ (hist τ grim h t)) (grim (hist τ grim h t)) ≤
          ρ ^ t * y t := by
        intro t
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0 t)
        simp only [y]
        rcases lt_trichotomy t k with htk | rfl | htk
        · simp [htk, hmin t htk, grim, hcl t htk.le, stage]
        · simp [hk, grim, hcl _ le_rfl, stage]
        · obtain ⟨j, rfl⟩ : ∃ j, t = k + 1 + j := ⟨t - (k + 1), by omega⟩
          have h1 : ¬ (k + 1 + j < k) := by omega
          have h2 : ¬ (k + 1 + j = k) := by omega
          simp only [h1, h2, if_false, grim, hdirty j]
          cases τ (hist τ grim h (k + 1 + j)) <;> simp [stage]; linarith
      refine (Summable.tsum_le_tsum hle hsτ hy).trans ?_
      have hR := (summable_geometric_of_lt_one hρ0 hρ1).mul_right R
      rw [← hy.sum_add_tsum_nat_add k, ← hR.sum_add_tsum_nat_add k]
      have hpre : ∑ i ∈ range k, ρ ^ i * y i = ∑ i ∈ range k, ρ ^ i * R :=
        sum_congr rfl fun i hi => by simp [y, mem_range.1 hi]
      have htail : ∑' i, ρ ^ (i + k) * y (i + k) = ρ ^ k * (T + ρ * P / (1 - ρ)) := by
        rw [← tsum_dev_disc hρ0 hρ1 T P, ← tsum_mul_left]
        congr 1; funext i
        have h1 : ¬ (i + k < k) := by omega
        simp only [y, h1, if_false, pow_add]
        rcases i with _ | i
        · simp
        · simp; ring
      have htailR : ∑' i, ρ ^ (i + k) * R = ρ ^ k * (R / (1 - ρ)) := by
        rw [← tsum_const_disc hρ0 hρ1 R, ← tsum_mul_left]
        congr 1; funext i; rw [pow_add]; ring
      rw [hpre, htail, htailR]
      have h1ρ : 0 < 1 - ρ := by linarith
      have : T + ρ * P / (1 - ρ) ≤ R / (1 - ρ) := by
        have e2 : T + ρ * P / (1 - ρ) = (T * (1 - ρ) + ρ * P) / (1 - ρ) := by
          field_simp
        rw [e2, div_le_div_iff_of_pos_right h1ρ]
        nlinarith
      have := mul_le_mul_of_nonneg_left this (pow_nonneg hρ0 k)
      linarith

/-- Swap the two coordinates of every round. -/
def swapH (h : History) : History := h.map Prod.swap

lemma swapH_swapH (h : History) : swapH (swapH h) = h := by
  simp [swapH, List.map_map]

lemma grim_swapH (h : History) : grim (swapH h) = grim h := by
  simp only [grim, clean, swapH, List.all_map]
  congr 1; funext x; simp [Bool.and_comm]

lemma hist_swap (σ₁ σ₂ : Strategy) (h : History) (t : ℕ) :
    swapH (hist σ₁ σ₂ h t) = hist (σ₂ ∘ swapH) (σ₁ ∘ swapH) (swapH h) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [hist, hist, ← ih]
    simp [swapH, List.map_map, Function.comp_def]

lemma U₂_eq (σ₁ σ₂ : Strategy) (h : History) :
    U₂ R S T P ρ σ₁ σ₂ h = U₁ R S T P ρ (σ₂ ∘ swapH) (σ₁ ∘ swapH) (swapH h) := by
  unfold U₁ U₂
  congr 1; funext t
  rw [← hist_swap]
  simp [swapH_swapH]

/-- **Proposition B.11.4, the threshold.** `V_C > V_D ⟺ R > (1-ρ)T + ρP ⟺
ρ(T-P) > T-R ⟺ ρ > (T-R)/(T-P)`, a threshold in `(0,1)`. -/
-- claim: lucidity:b11.repeated.threshold
theorem repeated_threshold (hTR : R < T) (hRP : P < R) (hρ1 : ρ < 1) :
    (T + ρ * P / (1 - ρ) < R / (1 - ρ) ↔ (1 - ρ) * T + ρ * P < R) ∧
    ((1 - ρ) * T + ρ * P < R ↔ T - R < ρ * (T - P)) ∧
    (T - R < ρ * (T - P) ↔ (T - R) / (T - P) < ρ) ∧
    0 < (T - R) / (T - P) ∧ (T - R) / (T - P) < 1 := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hTP : 0 < T - P := by linarith
  have e2 : T + ρ * P / (1 - ρ) = ((1 - ρ) * T + ρ * P) / (1 - ρ) := by field_simp
  refine ⟨by rw [e2, div_lt_div_iff_of_pos_right h1ρ], ⟨fun h => by linarith,
    fun h => by linarith⟩, by rw [div_lt_iff₀ hTP], div_pos (by linarith) hTP,
    (div_lt_one hTP).2 (by linarith)⟩

/-- **Proposition B.11.4, subgame perfection.** Above the threshold, mutual grim trigger is a
subgame-perfect equilibrium: after every history, no strategy of either player
(one-shot or not) improves on grim trigger. -/
-- claim: lucidity:b11.repeated.grim-spe
theorem grim_spe (hTR : R < T) (hRP : P < R) (hPS : S < P) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hthr : (T - R) / (T - P) < ρ) : IsSPE R S T P ρ grim grim := by
  have hc : T - R ≤ ρ * (T - P) :=
    ((repeated_threshold hTR hRP hρ1).2.2.1.2 hthr).le
  have hgs : grim ∘ swapH = grim := funext grim_swapH
  intro h
  refine ⟨fun τ => grim_best_reply hρ0.le hρ1 hPS hc τ h, fun τ => ?_⟩
  rw [U₂_eq, U₂_eq, hgs]
  exact grim_best_reply hρ0.le hρ1 hPS hc _ _

end Repeated

end LucidoMath.Lucidity.AppendixB
