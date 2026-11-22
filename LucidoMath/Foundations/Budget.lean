/-
# LucidoMath.Foundations.Budget

The finite rival budget and its dilution identity, shared by domains: the
feasible set `budgetSet` of luciditao Assumption B.8.7 and the dilution lemma
B.8.8 (ii), `E[∑_{i ∈ V} x_i] = κ E[∑ x_i] ≤ κ τ` whenever `P(i ∈ V | F_a) = κ`.
Promoted from `LucidoMath.Lucidity.AppendixB3` so that domains other than
`Lucidity` (Politics, PolT9) can use it without importing another domain.

Source: latex/luciditao/en/appendices/appendix_b.tex
-/
import Mathlib
import LucidoMath.Foundations.AccessibleAlgebra

open MeasureTheory Set Filter ProbabilityTheory

namespace LucidoMath.Foundations.Budget

open LucidoMath.Foundations.AccessibleAlgebra

variable {ι : Type*} [Fintype ι]

/-- The feasible set `X = {x : x_i ≥ m_i, ∑ x_i ≤ τ}` of Assumption B.8.7. -/
def budgetSet (τ : ℝ) (floor : ι → ℝ) : Set (ι → ℝ) :=
  {x | (∀ i, floor i ≤ x i) ∧ ∑ i, x i ≤ τ}

/-- Pull-out for an `m`-measurable weight bounded almost surely:
`∫ f · 1_M = ∫ f · P(M | m)`. -/
lemma integral_mul_indicator_eq_ae {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {M : Set Ω} (hM : MeasurableSet M)
    {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) {c : ℝ} (hc : ∀ᵐ x ∂P, ‖f x‖ ≤ c) :
    ∫ x, f x * M.indicator (fun _ => (1 : ℝ)) x ∂P = ∫ x, f x * condProb m P M x ∂P := by
  have hI := integrable_indicator_one (P := P) hM
  have hfI : Integrable (f * M.indicator (fun _ => (1 : ℝ))) P :=
    hI.bdd_mul (hf.mono hm).aestronglyMeasurable hc
  have h := integral_condExp hm (μ := P) (f := f * M.indicator (fun _ => (1 : ℝ)))
  simp only [Pi.mul_apply] at h
  rw [← h]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hf hfI hI)

/-- **Dilution under a finite budget** (Lemma B.8.8 (ii) of the luciditao Appendix B;
the Lucidity statement is `LucidoMath.Lucidity.AppendixB.budget_dilution`). `n` items
(`ι`, at least one), floors `0`, a random subset `V` (each `{i ∈ V}` an event), and an `F_a`-measurable allocation
`x` lying in `X_a` almost surely. If `P(i ∈ V | F_a) = κ` almost surely for every
`i` and one constant `κ`, then `E[∑_{i ∈ V} x_i] = κ E[∑ x_i] ≤ κ τ`.

`[Nonempty ι]` (`n ≥ 1`) is needed only for the inequality: with no items the
hypothesis on `κ` is vacuous, and a negative `κ` would make `0 ≤ κ τ` fail. -/
theorem budget_dilution [Nonempty ι] {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {τ : ℝ} (_hτ : 0 < τ) (V : Ω → Finset ι) (hV : ∀ i, MeasurableSet {ω | i ∈ V ω})
    (x : Ω → ι → ℝ) (hx : ∀ i, StronglyMeasurable[m] (fun ω => x ω i))
    (hX : ∀ᵐ ω ∂P, x ω ∈ budgetSet τ (fun _ => 0))
    (κ : ℝ) (hκ : ∀ i, condProb m P {ω | i ∈ V ω} =ᵐ[P] fun _ => κ) :
    ∫ ω, ∑ i ∈ V ω, x ω i ∂P = κ * ∫ ω, ∑ i, x ω i ∂P ∧
      κ * ∫ ω, ∑ i, x ω i ∂P ≤ κ * τ := by
  have hb : ∀ i, ∀ᵐ ω ∂P, ‖x ω i‖ ≤ τ := fun i => hX.mono fun ω hω => by
    have h0 : 0 ≤ x ω i := hω.1 i
    have h1 : x ω i ≤ τ := (Finset.single_le_sum (fun j _ => hω.1 j)
      (Finset.mem_univ i)).trans hω.2
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hint : ∀ i, Integrable (fun ω => x ω i) P := fun i =>
    (integrable_const τ).mono' ((hx i).mono hm).aestronglyMeasurable (hb i)
  have hterm : ∀ i, Integrable (fun ω => x ω i * {ω | i ∈ V ω}.indicator (fun _ => (1 : ℝ)) ω) P :=
    fun i => (integrable_indicator_one (P := P) (hV i)).bdd_mul
      ((hx i).mono hm).aestronglyMeasurable (hb i)
  have hsplit : ∀ ω, ∑ i ∈ V ω, x ω i =
      ∑ i, x ω i * {ω | i ∈ V ω}.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    simp only [Set.indicator, Set.mem_setOf_eq, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    congr 1; ext i; simp
  have hpull : ∀ i, ∫ ω, x ω i * {ω | i ∈ V ω}.indicator (fun _ => (1 : ℝ)) ω ∂P =
      κ * ∫ ω, x ω i ∂P := by
    intro i
    rw [integral_mul_indicator_eq_ae hm (hV i) (hx i) (hb i), ← integral_const_mul]
    refine integral_congr_ae ((hκ i).mono fun ω hω => ?_)
    show x ω i * condProb m P {ω | i ∈ V ω} ω = κ * x ω i
    rw [hω, mul_comm]
  have hκ0 : 0 ≤ κ := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    have h0 : 0 ≤ᵐ[P] condProb m P {ω | i ∈ V ω} :=
      condExp_nonneg (Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    obtain ⟨ω, hω⟩ := (h0.and (hκ i)).exists
    simp only [Pi.zero_apply] at hω
    linarith [hω.1, hω.2.symm.le, hω.2.le]
  refine ⟨?_, ?_⟩
  · simp_rw [hsplit]
    rw [integral_finsetSum _ (fun i _ => hterm i), integral_finsetSum _ (fun i _ => hint i),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hpull i
  · refine mul_le_mul_of_nonneg_left ?_ hκ0
    have : ∫ ω, ∑ i, x ω i ∂P ≤ ∫ _ω, τ ∂P :=
      integral_mono_ae (integrable_finsetSum _ fun i _ => hint i) (integrable_const τ)
        (hX.mono fun ω hω => hω.2)
    simpa using this


/-! ## Finite rival budget and crowding out (Lemma B.8.8 (i), Corollary B.8.9)

Promoted from `LucidoMath.Lucidity.AppendixB3` so that other domains (AI, C-IP10.1)
can use them without importing `Lucidity`; the Lucidity claims restate them. -/

/-- **Assumption B.8.7 (finite rival budget).** A budget `τ ∈ (0, ∞)` and floors
`m_i ≥ 0` with `∑ m_i ≤ τ`, shared by finitely many uses (`ι` finite). -/
structure FiniteBudget (ι : Type*) [Fintype ι] where
  τ : ℝ
  floor : ι → ℝ
  τ_pos : 0 < τ
  floor_nonneg : ∀ i, 0 ≤ floor i
  floor_sum_le : ∑ i, floor i ≤ τ

namespace FiniteBudget

variable (B : FiniteBudget ι)

/-- The feasible set `X_a`. -/
def feasible : Set (ι → ℝ) := budgetSet B.τ B.floor

lemma floor_mem : B.floor ∈ B.feasible := ⟨fun _ => le_rfl, B.floor_sum_le⟩

lemma le_tau_of_mem {x : ι → ℝ} (hx : x ∈ B.feasible) (i : ι) : x i ≤ B.τ :=
  (Finset.single_le_sum (fun j _ => (B.floor_nonneg j).trans (hx.1 j))
    (Finset.mem_univ i)).trans hx.2

lemma floor_le_tau (i : ι) : B.floor i ≤ B.τ := B.le_tau_of_mem B.floor_mem i

/-- `X_a` is non-empty and compact (stated in Assumption B.8.7). -/
lemma feasible_nonempty_compact : B.feasible.Nonempty ∧ IsCompact B.feasible := by
  refine ⟨⟨_, B.floor_mem⟩, ?_⟩
  have hcl : IsClosed B.feasible := by
    have : B.feasible = (⋂ i, {x : ι → ℝ | B.floor i ≤ x i}) ∩ {x | ∑ i, x i ≤ B.τ} := by
      ext x; simp [feasible, budgetSet]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine (isCompact_Icc (a := B.floor) (b := fun _ => B.τ)).of_isClosed_subset hcl ?_
  intro x hx
  exact ⟨fun i => hx.1 i, fun i => B.le_tau_of_mem hx i⟩

end FiniteBudget

/-- `J` does not depend on the components with indices in `U` (on `X`). -/
def IgnoresOn (J : (ι → ℝ) → ℝ) (U : Set ι) (X : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, (∀ i, i ∉ U → x i = x' i) → J x = J x'

/-- `J` is strictly increasing on `X` in the component `r`. -/
def StrictMonoInOn (J : (ι → ℝ) → ℝ) (r : ι) (X : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, (∀ i, i ≠ r → x i = y i) → x r < y r → J x < J y

/-- `x` maximizes `J` over `X`. -/
def IsMaximizer (J : (ι → ℝ) → ℝ) (X : Set (ι → ℝ)) (x : ι → ℝ) : Prop :=
  x ∈ X ∧ ∀ y ∈ X, J y ≤ J x


/-- **Lemma B.8.8 (i), crowding out.** Under Assumption B.8.7, let `J` not depend on
the components in `U` and be strictly increasing on `X_a` in `x_r` for some
`r ∉ U`. Then every maximizer of `J` has `x_k = m_k` for every `k ∈ U`; if `J` is
continuous (on `X_a`), a maximizer exists. -/
theorem crowdingOut [DecidableEq ι] (B : FiniteBudget ι) {J : (ι → ℝ) → ℝ}
    {U : Set ι} {r : ι} (hJU : IgnoresOn J U B.feasible) (hr : r ∉ U)
    (hJr : StrictMonoInOn J r B.feasible) :
    (∀ x, IsMaximizer J B.feasible x → ∀ k ∈ U, x k = B.floor k) ∧
    (ContinuousOn J B.feasible → ∃ x, IsMaximizer J B.feasible x) := by
  refine ⟨fun x hx k hk => ?_, fun hc => ?_⟩
  · by_contra hne
    have hlt : B.floor k < x k := lt_of_le_of_ne (hx.1.1 k) (Ne.symm hne)
    have hrk : r ≠ k := fun h => hr (h ▸ hk)
    set c := x k - B.floor k with hcdef
    -- `x''`: move component `k` down to its floor; `x'`: put the freed amount on `r`.
    let x'' : ι → ℝ := fun j => x j + if j = k then -c else 0
    let x' : ι → ℝ := fun j => x'' j + if j = r then c else 0
    have hc0 : 0 < c := by simp [c]; linarith
    have hx''k : x'' k = B.floor k := by simp [x'', c]
    have hx''j : ∀ j, j ≠ k → x'' j = x j := fun j hj => by simp [x'', hj]
    have hsum'' : ∑ j, x'' j = ∑ j, x j - c := by
      simp only [x'', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
    have hsum' : ∑ j, x' j = ∑ j, x j := by
      simp only [x', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        hsum'']
      ring
    have hmem'' : x'' ∈ B.feasible := by
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = k
        · subst hj; rw [hx''k]
        · rw [hx''j j hj]; exact hx.1.1 j
      · rw [hsum'']; linarith [hx.1.2]
    have hmem' : x' ∈ B.feasible := by
      refine ⟨fun j => ?_, ?_⟩
      · have := hmem''.1 j
        by_cases hj : j = r
        · simp [x', hj] at this ⊢; linarith
        · simpa [x', hj] using this
      · rw [hsum']; exact hx.1.2
    have e1 : J x'' = J x :=
      hJU x'' hmem'' x hx.1 (fun i hi => hx''j i (fun h => hi (h ▸ hk)))
    have e2 : J x'' < J x' :=
      hJr x'' hmem'' x' hmem' (fun i hi => by simp [x', hi])
        (by simp [x']; exact hc0)
    have e3 := hx.2 x' hmem'
    linarith
  · obtain ⟨hne, hK⟩ := B.feasible_nonempty_compact
    obtain ⟨x, hxX, hmax⟩ := hK.exists_isMaxOn hne hc
    exact ⟨x, hxX, fun y hy => hmax hy⟩

/-- **Corollary B.8.9 (lucidity cost of crowding out).** Let use `u` be
understanding: the input `x_u ∈ [m_u, τ]` determines `λ(x_u), ξ(x_u) ∈ [0,1]`, both
non-decreasing, and lucidity is `M = λ · ξ`. If `J` does not depend on `x_u` and
is strictly increasing in some `x_r`, `r ≠ u`, then every maximizer has
`x_u = m_u`, and for every `y ∈ [m_u, τ]`
`M(y) - M(m_u) ≥ ξ(m_u) [λ(y) - λ(m_u)] ≥ 0`, with equality on the left when `ξ`
does not vary with `x_u`. -/
theorem crowdingCost [DecidableEq ι] (B : FiniteBudget ι) {J : (ι → ℝ) → ℝ} {u r : ι}
    (hJu : IgnoresOn J {u} B.feasible) (hru : r ≠ u) (hJr : StrictMonoInOn J r B.feasible)
    (lam xi : ℝ → ℝ)
    (hlam01 : ∀ y ∈ Icc (B.floor u) B.τ, lam y ∈ Icc (0 : ℝ) 1)
    (hxi01 : ∀ y ∈ Icc (B.floor u) B.τ, xi y ∈ Icc (0 : ℝ) 1)
    (hlam : MonotoneOn lam (Icc (B.floor u) B.τ)) (hxi : MonotoneOn xi (Icc (B.floor u) B.τ)) :
    (∀ x, IsMaximizer J B.feasible x → x u = B.floor u) ∧
    ∀ y ∈ Icc (B.floor u) B.τ,
      xi (B.floor u) * (lam y - lam (B.floor u)) ≤
          lam y * xi y - lam (B.floor u) * xi (B.floor u) ∧
        0 ≤ xi (B.floor u) * (lam y - lam (B.floor u)) ∧
        ((∀ z ∈ Icc (B.floor u) B.τ, xi z = xi (B.floor u)) →
          lam y * xi y - lam (B.floor u) * xi (B.floor u) =
            xi (B.floor u) * (lam y - lam (B.floor u))) := by
  refine ⟨fun x hx => (crowdingOut B hJu (by simpa using hru) hJr).1 x hx u rfl,
    fun y hy => ?_⟩
  have h0 : B.floor u ∈ Icc (B.floor u) B.τ := ⟨le_rfl, B.floor_le_tau u⟩
  have hl : lam (B.floor u) ≤ lam y := hlam h0 hy hy.1
  have hx : xi (B.floor u) ≤ xi y := hxi h0 hy hy.1
  have hly : 0 ≤ lam y := (hlam01 y hy).1
  have hx0 : 0 ≤ xi (B.floor u) := (hxi01 _ h0).1
  -- `M(y) - M(m_u) = ξ(m_u)[λ(y) - λ(m_u)] + λ(y)[ξ(y) - ξ(m_u)]`
  have hdec : lam y * xi y - lam (B.floor u) * xi (B.floor u) =
      xi (B.floor u) * (lam y - lam (B.floor u)) + lam y * (xi y - xi (B.floor u)) := by ring
  refine ⟨?_, mul_nonneg hx0 (by linarith), fun hc => ?_⟩
  · rw [hdec]; nlinarith [mul_nonneg hly (sub_nonneg.2 hx)]
  · rw [hdec, hc y hy]; ring

end LucidoMath.Foundations.Budget
