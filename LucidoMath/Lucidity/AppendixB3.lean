/-
# LucidoMath.Lucidity.AppendixB3

Third batch of Appendix B (Lucidosophy, luciditao v29.3.0): the results the
v29.3.0 revision added to B.8 (the second face of finitude, read as a finite
rival budget) and to B.11 (who answers for a loss).

* `FiniteBudget` — Assumption B.8.7 (finite rival budget). It, its feasible set
  `budgetSet`, and the proofs of Lemma B.8.8 (i) and Corollary B.8.9 live in
  `LucidoMath.Foundations.Budget` (promoted so that the AI book can use them).
* `budget_crowdingOut` — Lemma B.8.8 (i): an objective that ignores the uses in
  `U` and strictly gains from some use outside `U` leaves every use in `U` at
  its floor; a continuous objective has a maximizer.
* `budget_dilution` — Lemma B.8.8 (ii): `E[∑_{i ∈ V} x_i] = κ E[∑ x_i] ≤ κ τ`
  (proved in `LucidoMath.Foundations.Budget`, restated here).
* `budget_dilution_uniform` — Lemma B.8.8 (ii), uniform case: `κ = n_V / n`.
* `crowding_cost` — Corollary B.8.9.
* `DecisionStructure`, `avertable` — Definition B.11.8.
* `placement_*` — Lemma B.11.9 (i)-(iii).
* `rule_residue`, `rule_adopter` — Corollary B.11.10 (i)-(ii).

As elsewhere in `Lucidity`, these are properties of the models, never claims
about the philosophy.

Source: latex/luciditao/en/appendices/appendix_b.tex
-/
import Mathlib
import LucidoMath.Foundations.AccessibleAlgebra
import LucidoMath.Foundations.Budget

open MeasureTheory Set Filter ProbabilityTheory
open scoped symmDiff

namespace LucidoMath.Lucidity.AppendixB

open LucidoMath.Foundations.AccessibleAlgebra LucidoMath.Foundations.Budget

set_option linter.unusedSectionVars false

/-! ## B.8 · A finite rival budget -/

section Budget

variable {ι : Type*} [Fintype ι]

/-- **Lemma B.8.8 (i), crowding out.** Under Assumption B.8.7, let `J` not depend on
the components in `U` and be strictly increasing on `X_a` in `x_r` for some
`r ∉ U`. Then every maximizer of `J` has `x_k = m_k` for every `k ∈ U`; if `J` is
continuous (on `X_a`), a maximizer exists. -/
-- claim: lucidity:b8.budget.crowding-out
theorem budget_crowdingOut [DecidableEq ι] (B : FiniteBudget ι) {J : (ι → ℝ) → ℝ}
    {U : Set ι} {r : ι} (hJU : IgnoresOn J U B.feasible) (hr : r ∉ U)
    (hJr : StrictMonoInOn J r B.feasible) :
    (∀ x, IsMaximizer J B.feasible x → ∀ k ∈ U, x k = B.floor k) ∧
    (ContinuousOn J B.feasible → ∃ x, IsMaximizer J B.feasible x) :=
  crowdingOut B hJU hr hJr

/-- **Lemma B.8.8 (ii), dilution.** `n` items (`ι`, at least one), floors `0`, a
random subset `V` (each `{i ∈ V}` an event), and an `F_a`-measurable allocation
`x` lying in `X_a` almost surely. If `P(i ∈ V | F_a) = κ` almost surely for every
`i` and one constant `κ`, then `E[∑_{i ∈ V} x_i] = κ E[∑ x_i] ≤ κ τ`.

`[Nonempty ι]` (`n ≥ 1`) is needed only for the inequality: with no items the
hypothesis on `κ` is vacuous, and a negative `κ` would make `0 ≤ κ τ` fail. -/
-- claim: lucidity:b8.budget.dilution
theorem budget_dilution [Nonempty ι] {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {τ : ℝ} (_hτ : 0 < τ) (V : Ω → Finset ι) (hV : ∀ i, MeasurableSet {ω | i ∈ V ω})
    (x : Ω → ι → ℝ) (hx : ∀ i, StronglyMeasurable[m] (fun ω => x ω i))
    (hX : ∀ᵐ ω ∂P, x ω ∈ budgetSet τ (fun _ => 0))
    (κ : ℝ) (hκ : ∀ i, condProb m P {ω | i ∈ V ω} =ᵐ[P] fun _ => κ) :
    ∫ ω, ∑ i ∈ V ω, x ω i ∂P = κ * ∫ ω, ∑ i, x ω i ∂P ∧
      κ * ∫ ω, ∑ i, x ω i ∂P ≤ κ * τ :=
  LucidoMath.Foundations.Budget.budget_dilution hm _hτ V hV x hx hX κ hκ

/-- The `k+1`-subsets of `ι` containing `i` are as many as the `k`-subsets of the
other `n - 1` items. -/
lemma card_subsets_mem [DecidableEq ι] (i : ι) (k : ℕ) :
    (Finset.univ.filter (fun t : Finset ι => i ∈ t ∧ t.card = k + 1)).card =
      (Fintype.card ι - 1).choose k := by
  rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ i),
    ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun t => t.erase i) (fun u => insert i u) ?_ ?_ ?_ ?_ <;>
    intro t ht <;>
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard] at ht ⊢
  · refine ⟨Finset.erase_subset_erase _ (Finset.subset_univ _), ?_⟩
    rw [Finset.card_erase_of_mem ht.1, ht.2]; rfl
  · have hiu : i ∉ t := fun h => by simpa using ht.1 h
    exact ⟨Finset.mem_insert_self _ _, by rw [Finset.card_insert_of_notMem hiu, ht.2]⟩
  · exact Finset.insert_erase ht.1
  · exact Finset.erase_insert fun h => by simpa using ht.1 h

/-- **Lemma B.8.8 (ii), uniform case.** If `V` is a uniformly random subset of
`n_V` of the `n` items (`P(V = s) = 1 / C(n, n_V)` for `|s| = n_V`, `0` otherwise)
and independent of `F_a`, then `P(i ∈ V | F_a) = n_V / n` almost surely for every
`i`; so the dilution identity holds with `κ = n_V / n`. -/
-- claim: lucidity:b8.budget.uniform
theorem budget_dilution_uniform {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (V : Ω → Finset ι) (hVm : ∀ s, MeasurableSet (V ⁻¹' {s})) (nV : ℕ)
    (hunif : ∀ s, P.real (V ⁻¹' {s}) =
      if s.card = nV then (((Fintype.card ι).choose nV : ℕ) : ℝ)⁻¹ else 0)
    (hind : Indep (MeasurableSpace.comap V ⊤) m P) (i : ι) :
    condProb m P {ω | i ∈ V ω} =ᵐ[P] fun _ => (nV : ℝ) / Fintype.card ι := by
  classical
  -- every event `V⁻¹'(S)` is a finite union of fibres
  have hpre : ∀ S : Finset (Finset ι), P.real (⋃ s ∈ S, V ⁻¹' {s}) =
      ∑ s ∈ S, P.real (V ⁻¹' {s}) := fun S =>
    measureReal_biUnion_finset (fun a _ b _ hab => by
      simp only [Function.onFun]
      exact Set.disjoint_left.2 fun ω h1 h2 => hab (h1.symm.trans h2)) (fun s _ => hVm s)
  have hle : MeasurableSpace.comap V ⊤ ≤ mΩ := by
    rintro _ ⟨S, -, rfl⟩
    have : V ⁻¹' S = ⋃ s ∈ (Set.toFinite S).toFinset, V ⁻¹' {s} := by ext; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun s _ => hVm s
  set A : Set Ω := {ω | i ∈ V ω}
  have hA : MeasurableSet[MeasurableSpace.comap V ⊤] A := ⟨{s | i ∈ s}, trivial, rfl⟩
  have hce := condExp_indep_eq hle hm
    ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hA) hind
  refine (show condProb m P A =ᵐ[P] _ from hce).trans (Eventually.of_forall fun _ => ?_)
  simp only
  rw [integral_indicator (hle _ hA), setIntegral_const, smul_eq_mul, mul_one]
  -- `P(i ∈ V) = #{s ∋ i, |s| = n_V} / C(n, n_V) = n_V / n`
  set c : ℕ := (Fintype.card ι).choose nV
  have hAeq : A = ⋃ s ∈ Finset.univ.filter (fun t : Finset ι => i ∈ t), V ⁻¹' {s} := by
    ext ω; simp [A]
  have hcount : P.real A =
      ((Finset.univ.filter (fun t : Finset ι => i ∈ t ∧ t.card = nV)).card : ℝ) * (c : ℝ)⁻¹ := by
    rw [hAeq, hpre]
    simp_rw [hunif]
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : c ≠ 0 := by
    intro h0
    have htot : P.real (⋃ s ∈ (Finset.univ : Finset (Finset ι)), V ⁻¹' {s}) = 1 := by
      have : (⋃ s ∈ (Finset.univ : Finset (Finset ι)), V ⁻¹' {s}) = Set.univ := by
        ext; simp
      rw [this, probReal_univ]
    rw [hpre] at htot
    simp_rw [hunif, h0] at htot
    simp at htot
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  rcases nV with _ | k
  · have : (Finset.univ.filter (fun t : Finset ι => i ∈ t ∧ t.card = 0)) = ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and, Finset.card_eq_zero]
      rintro h rfl; simp at h
    rw [hcount, this]; simp
  · rw [hcount, card_subsets_mem i k]
    obtain ⟨n, hn'⟩ : ∃ n, Fintype.card ι = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hn).symm⟩
    simp only [c, hn'] at hc ⊢
    have key : ((n.choose k : ℕ) : ℝ) * (n + 1) = (((n + 1).choose (k + 1) : ℕ) : ℝ) * (k + 1) := by
      have := Nat.add_one_mul_choose_eq n k
      rw [mul_comm] at this
      exact_mod_cast this
    have hc' : (((n + 1).choose (k + 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hc
    rw [Nat.add_sub_cancel]
    field_simp
    push_cast
    linear_combination key

/-- **Corollary B.8.9 (lucidity cost of crowding out).** Let use `u` be
understanding: the input `x_u ∈ [m_u, τ]` determines `λ(x_u), ξ(x_u) ∈ [0,1]`, both
non-decreasing, and lucidity is `M = λ · ξ`. If `J` does not depend on `x_u` and
is strictly increasing in some `x_r`, `r ≠ u`, then every maximizer has
`x_u = m_u`, and for every `y ∈ [m_u, τ]`
`M(y) - M(m_u) ≥ ξ(m_u) [λ(y) - λ(m_u)] ≥ 0`, with equality on the left when `ξ`
does not vary with `x_u`. -/
-- claim: lucidity:b8.crowding-cost
theorem crowding_cost [DecidableEq ι] (B : FiniteBudget ι) {J : (ι → ℝ) → ℝ} {u r : ι}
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
            xi (B.floor u) * (lam y - lam (B.floor u))) :=
  crowdingCost B hJu hru hJr lam xi hlam01 hxi01 hlam hxi

end Budget

/-! ## B.11 · Who answers for a loss -/

section Placement

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Nonempty (S i)]

/-- **Definition B.11.8 (decision structure).** Finitely many parties `ι`, each with
a non-empty option set `S i`, and an expected loss `ℓ ≥ 0` on profiles. -/
structure DecisionStructure (ι : Type*) [Fintype ι] (S : ι → Type*) [∀ i, Nonempty (S i)] where
  loss : (∀ i, S i) → ℝ
  loss_nonneg : ∀ s, 0 ≤ loss s

namespace DecisionStructure

variable (D : DecisionStructure ι S)

/-- **Avertable loss** (Eq. avertable-loss):
`Δ_i(s) = ℓ(s) - inf_{s_i'} ℓ(s_i', s_{-i})`. -/
noncomputable def avertable (i : ι) (s : ∀ k, S k) : ℝ :=
  D.loss s - ⨅ t : S i, D.loss (Function.update s i t)

/-- Party `i` is answerable at `s` when `Δ_i(s) > 0`. -/
def Answerable (i : ι) (s : ∀ k, S k) : Prop := 0 < D.avertable i s

/-- `t` is a zero option of `i` at `s`: `ℓ(t, s_{-i}) = 0`. -/
def ZeroOption (i : ι) (s : ∀ k, S k) (t : S i) : Prop := D.loss (Function.update s i t) = 0

lemma bddBelow_range (i : ι) (s : ∀ k, S k) :
    BddBelow (Set.range fun t : S i => D.loss (Function.update s i t)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact D.loss_nonneg _⟩

/-- `Δ_i(s) ≥ 0`, because `s_i` itself is among the options (Definition B.11.8). -/
-- claim: lucidity:b11.avertable-loss.nonneg
theorem avertable_nonneg (i : ι) (s : ∀ k, S k) : 0 ≤ D.avertable i s := by
  have := ciInf_le (D.bddBelow_range i s) (s i)
  rw [Function.update_eq_self] at this
  unfold avertable; linarith

/-- `i` is answerable iff some option open to `i` would have lowered the loss. -/
theorem answerable_iff (i : ι) (s : ∀ k, S k) :
    D.Answerable i s ↔ ∃ t : S i, D.loss (Function.update s i t) < D.loss s := by
  unfold Answerable avertable
  rw [sub_pos]
  exact ciInf_lt_iff (D.bddBelow_range i s)

/-- **Lemma B.11.9 (i).** A mechanism (an entity whose option set is a single
point) has avertable loss zero. -/
-- claim: lucidity:b11.placement.mechanism
theorem placement_mechanism (i : ι) [Subsingleton (S i)] (s : ∀ k, S k) :
    D.avertable i s = 0 := by
  have h : ∀ t : S i, Function.update s i t = s := fun t => by
    rw [Subsingleton.elim t (s i), Function.update_eq_self]
  simp only [avertable, h, ciInf_const, sub_self]

/-- **Lemma B.11.9 (ii).** A party with a zero option has avertable loss exactly
`ℓ(s)`; so while `ℓ(s) > 0` and some party has a zero option, someone is
answerable for the whole of it. -/
-- claim: lucidity:b11.placement.zero-option
theorem placement_zeroOption :
    (∀ (i : ι) (s : ∀ k, S k) (t : S i), D.ZeroOption i s t → D.avertable i s = D.loss s) ∧
    ∀ s : ∀ k, S k, 0 < D.loss s → (∃ i t, D.ZeroOption i s t) →
      ∃ i, D.avertable i s = D.loss s ∧ D.Answerable i s := by
  have key : ∀ (i : ι) (s : ∀ k, S k) (t : S i), D.ZeroOption i s t →
      D.avertable i s = D.loss s := by
    intro i s t ht
    have : (⨅ t' : S i, D.loss (Function.update s i t')) = 0 :=
      le_antisymm ((ciInf_le (D.bddBelow_range i s) t).trans_eq ht)
        (le_ciInf fun _ => D.loss_nonneg _)
    rw [avertable, this, sub_zero]
  refine ⟨key, fun s hpos ⟨i, t, ht⟩ => ⟨i, key i s t ht, ?_⟩⟩
  unfold Answerable; rw [key i s t ht]; exact hpos

/-- **Lemma B.11.9 (iii).** (a) An arrangement that changes no option set and leaves
`ℓ` as it was (naming a "responsible party", compensation, insurance) changes no
`Δ_i`: the avertable loss is computed from the option sets and `ℓ` alone. (b) The
hand-over: `i` hands to `j ≠ i` the decision whether to act; `i` could have kept
the decision and not acted (whatever `j` would have decided), `j` can decline to
act, and no action means no loss. Then `Δ_i(s) = Δ_j(s) = ℓ(s)`. -/
-- claim: lucidity:b11.placement.hand-over
theorem placement_handOver :
    (∀ D' : DecisionStructure ι S, (∀ s, D'.loss s = D.loss s) →
      ∀ i s, D'.avertable i s = D.avertable i s) ∧
    ∀ {i j : ι}, i ≠ j → ∀ (act : (∀ k, S k) → Prop), (∀ t, ¬ act t → D.loss t = 0) →
      ∀ (keep : S i), (∀ t : ∀ k, S k, t i = keep → ¬ act t) →
      ∀ (s : ∀ k, S k) (decline : S j),
        (∀ t : ∀ k, S k, t i = s i → t j = decline → ¬ act t) →
        D.avertable i s = D.loss s ∧ D.avertable j s = D.loss s := by
  refine ⟨fun D' h i s => ?_, fun {i j} hij act hno keep hkeep s decline hdecl => ?_⟩
  · have : D'.loss = D.loss := funext h
    simp only [avertable, this]
  · refine ⟨D.placement_zeroOption.1 i s keep (hno _ (hkeep _ (by simp))),
      D.placement_zeroOption.1 j s decline (hno _ (hdecl _ ?_ (by simp)))⟩
    exact Function.update_of_ne hij _ _

end DecisionStructure

end Placement

section RuleAnswerability

variable {Ω : Type*}

/-- The bound behind Corollary B.11.10 (i), for any algebra `F`. -/
lemma rule_bound {F : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hF : F ≤ mΩ) {C : Set Ω} (hC : MeasurableSet[mΩ] C) {L₀ : ℝ}
    (hL₀ : 0 < L₀) (B : Set Ω) (hB : MeasurableSet[F] B) (L : Ω → ℝ) (hL : Integrable L P)
    (hLM : ∀ᵐ ω ∂P, L₀ * (B ∆ C).indicator (fun _ => (1 : ℝ)) ω ≤ L ω) :
    gap F P C ≤ P.real (B ∆ C) ∧ L₀ * gap F P C ≤ ∫ ω, L ω ∂P := by
  have h1 : gap F P C ≤ P.real (B ∆ C) := gap_le hB
  have hM : MeasurableSet[mΩ] (B ∆ C) := (hF _ hB).symmDiff hC
  have h2 : ∫ ω, L₀ * (B ∆ C).indicator (fun _ => (1 : ℝ)) ω ∂P = L₀ * P.real (B ∆ C) := by
    rw [integral_const_mul, integral_indicator hM, setIntegral_const, smul_eq_mul, mul_one]
  have h3 : ∫ ω, L₀ * (B ∆ C).indicator (fun _ => (1 : ℝ)) ω ∂P ≤ ∫ ω, L ω ∂P :=
    integral_mono_ae ((integrable_indicator_one hM).const_mul L₀) hL hLM
  exact ⟨h1, by nlinarith⟩

/-- **Corollary B.11.10 (i).** A rule written in advance is a decision `B ∈ F_D`;
it errs on `M = B ∆ C`, each error costing at least `L₀ > 0` (a loss `L ≥ L₀ 1_M`).
Then `P(M) ≥ d_{F_D}(C)` and the expected loss is at least `L₀ d_{F_D}(C)`. A
reviewer with `F_b ⊆ F_D` modulo `P` leaves the bound in place: every reviewed
decision `B' ∈ F_D ∨ F_b` obeys the same two bounds. -/
-- claim: lucidity:b11.rule-answerability.residue
theorem rule_residue {FD Fb : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hFD : FD ≤ mΩ) (hFb : Fb ≤ mΩ)
    {C : Set Ω} (hC : MeasurableSet[mΩ] C) {L₀ : ℝ} (hL₀ : 0 < L₀) :
    (∀ (B : Set Ω), MeasurableSet[FD] B → ∀ L : Ω → ℝ, Integrable L P →
      (∀ᵐ ω ∂P, L₀ * (B ∆ C).indicator (fun _ => (1 : ℝ)) ω ≤ L ω) →
      gap FD P C ≤ P.real (B ∆ C) ∧ L₀ * gap FD P C ≤ ∫ ω, L ω ∂P) ∧
    (AEle Fb FD P → ∀ (B' : Set Ω), MeasurableSet[FD ⊔ Fb] B' → ∀ L : Ω → ℝ, Integrable L P →
      (∀ᵐ ω ∂P, L₀ * (B' ∆ C).indicator (fun _ => (1 : ℝ)) ω ≤ L ω) →
      gap FD P C ≤ P.real (B' ∆ C) ∧ L₀ * gap FD P C ≤ ∫ ω, L ω ∂P) := by
  refine ⟨rule_bound hFD hC hL₀, fun hle B' hB' L hL hLM => ?_⟩
  have hJ := (complementary_nested (Fa := FD) (Fb := Fb) (P := P) hle).2.2 C
  rw [← hJ]
  exact rule_bound (sup_le hFD hFb) hC hL₀ B' hB' L hL hLM

/-- **Corollary B.11.10 (ii).** In a decision structure whose adopter `a` has a zero
option (not deploying), `Δ_a = ℓ` at every profile, whatever any reviewer chooses
(a reviewer can lower `ℓ` and moves none of it away from `a`); a reviewer is
answerable whenever an option open to it would lower `ℓ`. If, at every profile at
which `a` deploys, `ℓ` is the expected loss of a decision in force lying in
`F_D ∨ F_b` and costing at least `L₀` per error, `d_{F_D}(C) > 0`, and the reviewer
sees nothing beyond `F_D` (`F_b ⊆ F_D` modulo `P`), then at every such profile the
adopter is answerable for at least `L₀ d_{F_D}(C)`. -/
-- claim: lucidity:b11.rule-answerability.adopter
theorem rule_adopter {FD Fb : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Nonempty (S i)] (D : DecisionStructure ι S) (a : ι) (abstain : S a)
    (habst : ∀ s, D.loss (Function.update s a abstain) = 0) :
    (∀ s, D.avertable a s = D.loss s) ∧
    (∀ b s, (∃ t : S b, D.loss (Function.update s b t) < D.loss s) → D.Answerable b s) ∧
    (FD ≤ mΩ → Fb ≤ mΩ → ∀ {C : Set Ω}, MeasurableSet[mΩ] C →
      ∀ {L₀ : ℝ}, 0 < L₀ →
      ∀ (dec : (∀ k, S k) → Set Ω) (L : (∀ k, S k) → Ω → ℝ),
      (∀ s, s a ≠ abstain → MeasurableSet[FD ⊔ Fb] (dec s)) →
      (∀ s, s a ≠ abstain → Integrable (L s) P) →
      (∀ s, s a ≠ abstain →
        ∀ᵐ ω ∂P, L₀ * (dec s ∆ C).indicator (fun _ => (1 : ℝ)) ω ≤ L s ω) →
      (∀ s, s a ≠ abstain → D.loss s = ∫ ω, L s ω ∂P) →
      AEle Fb FD P → 0 < gap FD P C →
      ∀ s, s a ≠ abstain → L₀ * gap FD P C ≤ D.avertable a s ∧ D.Answerable a s) := by
  have hΔ : ∀ s, D.avertable a s = D.loss s := fun s =>
    D.placement_zeroOption.1 a s abstain (habst s)
  refine ⟨hΔ, fun b s h => (D.answerable_iff b s).2 h, ?_⟩
  intro hFD hFb C hC L₀ hL₀ dec L hdec hint hLM hloss hle hgap s hs
  have hb := ((rule_residue (P := P) hFD hFb hC hL₀).2 hle (dec s) (hdec s hs) (L s)
    (hint s hs) (hLM s hs)).2
  rw [hΔ s, hloss s hs]
  exact ⟨hb, by unfold DecisionStructure.Answerable; rw [hΔ s, hloss s hs]; nlinarith⟩

end RuleAnswerability

end LucidoMath.Lucidity.AppendixB
