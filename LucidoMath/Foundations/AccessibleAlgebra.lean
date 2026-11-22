/-
# LucidoMath.Foundations.AccessibleAlgebra

Lemmas on accessible σ-algebras: Appendix B.1.10 of the Lucidosophy mother
volume (luciditao, `latex/luciditao/en/appendices/appendix_b.tex`,
Assumption B.1.17 and Definition/Lemmas B.1.18-B.1.24).

Setting. `P` is a probability measure on `(Ω, mΩ)`; an agent's accessible
structure is a sub-σ-algebra `m ≤ mΩ`. For an event `C` we write
`p = P(C | m)` for the conditional expectation of its indicator.

* `gap m P C` — the detection gap `d_m(C) = inf_{B ∈ m} P(B ∆ C)` (B.1.18).
* `gap_eq_integral_min` / `gap_attained` — B.1.18 remark (i):
  `d = E[min(p, 1-p)]`, attained at `{p > 1/2}`.
* `gap_eq_zero_iff` — B.1.18 remark (ii).
* `gap_anti` — B.1.18 remark (iii).
* `selfAudit_*` — B.1.20 (i)-(iv).
* `complementary_*` — B.1.21 (i), (ii), (iii) and the counterexample (iv).
* `credal_*` — B.1.22 (Łoś–Marczewski, single event), for an arbitrary
  sub-σ-algebra, with the extension built from the outer measure.
* `sharedFloor_*` — B.1.23.
* `l2Share_*` — B.1.24.

These are properties of the probability model, never claims about the
philosophy. Shared by the mother volume and the child books (prediction
markets, finance, politics, economics), hence in `Foundations`.
-/
import Mathlib

open MeasureTheory Set Filter
open scoped symmDiff ENNReal

namespace LucidoMath.Foundations.AccessibleAlgebra

set_option linter.unusedSectionVars false

variable {Ω : Type*}

/-! ## B.1.18 · Detection gap -/

/-- The error probabilities with which events of `m` can stand in for `C`. -/
def errSet (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (C : Set Ω) : Set ℝ :=
  {x | ∃ B, MeasurableSet[m] B ∧ x = P.real (B ∆ C)}

/-- **Detection gap** (Definition B.1.18): `d_m(C) = inf_{B ∈ m} P(B ∆ C)`. -/
noncomputable def gap (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (C : Set Ω) : ℝ :=
  sInf (errSet m P C)

/-- `P(C | m)`, the conditional expectation of the indicator of `C`. -/
noncomputable def condProb (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (C : Set Ω) : Ω → ℝ :=
  P[C.indicator (fun _ => (1 : ℝ)) | m]

lemma errSet_nonempty (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (C : Set Ω) :
    (errSet m P C).Nonempty :=
  ⟨_, ∅, @MeasurableSet.empty _ m, rfl⟩

lemma errSet_bddBelow (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (C : Set Ω) :
    BddBelow (errSet m P C) :=
  ⟨0, by rintro _ ⟨B, -, rfl⟩; exact measureReal_nonneg⟩

lemma gap_le {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {C B : Set Ω} (hB : MeasurableSet[m] B) :
    gap m P C ≤ P.real (B ∆ C) :=
  csInf_le (errSet_bddBelow m P C) ⟨B, hB, rfl⟩

lemma gap_nonneg (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (C : Set Ω) : 0 ≤ gap m P C :=
  le_csInf (errSet_nonempty m P C) (by rintro _ ⟨B, -, rfl⟩; exact measureReal_nonneg)

/-- **B.1.18 remark (iii).** Enlarging the algebra cannot raise the detection gap. -/
-- claim: lucidity:b1.detection-gap-mono
theorem gap_anti {m m' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (h : m ≤ m') (P : Measure Ω) (C : Set Ω) :
    gap m' P C ≤ gap m P C :=
  csInf_le_csInf (errSet_bddBelow m' P C) (errSet_nonempty m P C)
    (by rintro _ ⟨B, hB, rfl⟩; exact ⟨B, h B hB, rfl⟩)

section Gap

variable {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {C : Set Ω}

lemma integrable_condProb : Integrable (condProb m P C) P := integrable_condExp

lemma integrable_indicator_one (hC : MeasurableSet C) :
    Integrable (C.indicator (fun _ => (1 : ℝ))) P :=
  (integrable_const (1 : ℝ)).indicator hC

/-- The integral identity behind B.1.18 (i): for `B ∈ m`,
`P(B ∆ C) = ∫_B (1 - p) + ∫_{Bᶜ} p`. -/
lemma measureReal_symmDiff_eq_integral (hm : m ≤ mΩ) (hC : MeasurableSet C) {B : Set Ω}
    (hB : MeasurableSet[m] B) :
    P.real (B ∆ C) = (∫ x in B, (1 - condProb m P C x) ∂P) +
      ∫ x in Bᶜ, condProb m P C x ∂P := by
  have hB' : MeasurableSet B := hm B hB
  have hp := integrable_condProb (m := m) (P := P) (C := C)
  have key : ∀ S, MeasurableSet[m] S → ∫ x in S, condProb m P C x ∂P = P.real (S ∩ C) := by
    intro S hS
    rw [condProb, setIntegral_condExp hm (integrable_indicator_one hC) hS,
      setIntegral_indicator hC, setIntegral_const, smul_eq_mul, mul_one]
  rw [measureReal_symmDiff_eq hB' hC, integral_sub (integrable_const _).integrableOn hp.integrableOn,
    setIntegral_const, smul_eq_mul, mul_one, key B hB, key Bᶜ hB.compl]
  have h1 : P.real (B \ C) = P.real B - P.real (B ∩ C) := by
    rw [← measureReal_diff_add_inter (s := B) hC, add_sub_cancel_right]
  rw [h1, diff_eq, inter_comm C]

/-- **B.1.18 remark (i).** `d_m(C) = E[min(p, 1-p)]`: it is the least error
probability, attained at `B* = {p > 1/2}`. -/
theorem gap_isLeast (hm : m ≤ mΩ) (hC : MeasurableSet C) :
    IsLeast (errSet m P C) (∫ x, min (condProb m P C x) (1 - condProb m P C x) ∂P) ∧
    P.real ({x | 1 / 2 < condProb m P C x} ∆ C) =
      ∫ x, min (condProb m P C x) (1 - condProb m P C x) ∂P := by
  set p := condProb m P C with hpdef
  have hp : Integrable p P := integrable_condProb
  have h1p : Integrable (fun x => 1 - p x) P := (integrable_const 1).sub hp
  have hmin : Integrable (fun x => min (p x) (1 - p x)) P := hp.inf h1p
  have hpm : Measurable[m] p := stronglyMeasurable_condExp.measurable
  have hBs : MeasurableSet[m] {x | 1 / 2 < p x} := hpm measurableSet_Ioi
  have split : ∀ B, MeasurableSet[m] B → ∫ x, min (p x) (1 - p x) ∂P =
      (∫ x in B, min (p x) (1 - p x) ∂P) + ∫ x in Bᶜ, min (p x) (1 - p x) ∂P :=
    fun B hB => (integral_add_compl (hm B hB) hmin).symm
  have attained : P.real ({x | 1 / 2 < p x} ∆ C) = ∫ x, min (p x) (1 - p x) ∂P := by
    rw [measureReal_symmDiff_eq_integral hm hC hBs, split _ hBs]
    congr 1
    · refine setIntegral_congr_fun (hm _ hBs) (fun x hx => ?_)
      simp only [mem_setOf_eq] at hx
      exact (min_eq_right (by linarith)).symm
    · refine setIntegral_congr_fun (hm _ hBs.compl) (fun x hx => ?_)
      simp only [mem_compl_iff, mem_setOf_eq, not_lt] at hx
      exact (min_eq_left (by linarith)).symm
  refine ⟨⟨⟨_, hBs, attained.symm⟩, ?_⟩, attained⟩
  rintro _ ⟨B, hB, rfl⟩
  rw [measureReal_symmDiff_eq_integral hm hC hB, split B hB]
  gcongr ?_ + ?_
  · exact setIntegral_mono hmin.integrableOn h1p.integrableOn (fun x => min_le_right _ _)
  · exact setIntegral_mono hmin.integrableOn hp.integrableOn (fun x => min_le_left _ _)

/-- **B.1.18 remark (i)**, as an equation: `d_m(C) = E[min(p, 1-p)]`. -/
-- claim: lucidity:b1.detection-gap-bayes
theorem gap_eq_integral_min (hm : m ≤ mΩ) (hC : MeasurableSet C) :
    gap m P C = ∫ x, min (condProb m P C x) (1 - condProb m P C x) ∂P ∧
    P.real ({x | 1 / 2 < condProb m P C x} ∆ C) = gap m P C := by
  have h := gap_isLeast (P := P) hm hC
  have e : gap m P C = _ := h.1.csInf_eq
  exact ⟨e, h.2.trans e.symm⟩

/-- The infimum defining the detection gap is attained by an event of `m`. -/
lemma gap_attained (hm : m ≤ mΩ) (hC : MeasurableSet C) :
    ∃ B, MeasurableSet[m] B ∧ P.real (B ∆ C) = gap m P C :=
  ⟨_, (stronglyMeasurable_condExp (m := m) (μ := P)
    (f := C.indicator (fun _ => (1 : ℝ)))).measurable measurableSet_Ioi,
    (gap_eq_integral_min (P := P) hm hC).2⟩

/-- **B.1.18 remark (ii).** `d_m(C) = 0` iff `C` agrees almost surely with an
event of `m`, iff `p ∈ {0, 1}` almost surely. -/
-- claim: lucidity:b1.detection-gap-zero
theorem gap_eq_zero_iff (hm : m ≤ mΩ) (hC : MeasurableSet C) :
    (gap m P C = 0 ↔ ∃ B, MeasurableSet[m] B ∧ P (B ∆ C) = 0) ∧
    (gap m P C = 0 ↔ ∀ᵐ x ∂P, condProb m P C x = 0 ∨ condProb m P C x = 1) := by
  set p := condProb m P C
  have hp : Integrable p P := integrable_condProb
  refine ⟨⟨fun h => ?_, fun ⟨B, hB, h0⟩ => ?_⟩, ?_⟩
  · obtain ⟨B, hB, hBe⟩ := gap_attained (P := P) hm hC
    refine ⟨B, hB, ?_⟩
    rw [h, measureReal_eq_zero_iff] at hBe
    exact hBe
  · exact le_antisymm ((gap_le hB).trans (by rw [measureReal_def, h0]; simp))
      (gap_nonneg m P C)
  · have h0 : ∀ᵐ x ∂P, 0 ≤ p x := by
      have := condExp_nonneg (m := m) (μ := P)
        (f := C.indicator (fun _ => (1 : ℝ))) (Eventually.of_forall fun x => by
          by_cases hx : x ∈ C <;> simp [hx])
      exact this
    have h1 : ∀ᵐ x ∂P, p x ≤ 1 := by
      have hmono := condExp_mono (m := m) (μ := P) (integrable_indicator_one hC)
        (integrable_const (1 : ℝ)) (Eventually.of_forall fun x => by
          by_cases hx : x ∈ C <;> simp [hx])
      rw [condExp_const hm] at hmono
      exact hmono
    have hmin : Integrable (fun x => min (p x) (1 - p x)) P :=
      hp.inf ((integrable_const 1).sub hp)
    have hnn : 0 ≤ᵐ[P] fun x => min (p x) (1 - p x) := by
      filter_upwards [h0, h1] with x a b
      exact le_min a (by simp only [Pi.zero_apply]; linarith)
    rw [(gap_eq_integral_min (P := P) hm hC).1, integral_eq_zero_iff_of_nonneg_ae hnn hmin]
    constructor
    · intro h
      filter_upwards [h, h0, h1] with x hx a b
      simp only [Pi.zero_apply] at hx
      rcases min_choice (p x) (1 - p x) with e | e <;> rw [e] at hx
      · exact Or.inl hx
      · exact Or.inr (by linarith)
    · intro h
      filter_upwards [h] with x hx
      rcases hx with hx | hx <;> simp [hx]

/-! ## B.1.17 · Non-degeneracy of cognitive finitude -/

/-- **Assumption B.1.17, first equivalence.** Some event has positive error
probability against every event of `m` iff some event has a positive detection
gap. The direction `⇐` is the attainment of the infimum (B.1.18 (i)). -/
-- claim: lucidity:b1.nondegenerate
theorem nondegenerate_iff (hm : m ≤ mΩ) :
    (∃ C, MeasurableSet C ∧ ∀ B, MeasurableSet[m] B → 0 < P.real (B ∆ C)) ↔
    (∃ C, MeasurableSet C ∧ 0 < gap m P C) := by
  constructor
  · rintro ⟨C, hC, h⟩
    obtain ⟨B, hB, hBe⟩ := gap_attained (P := P) hm hC
    exact ⟨C, hC, hBe ▸ h B hB⟩
  · rintro ⟨C, hC, h⟩
    exact ⟨C, hC, fun B hB => h.trans_le (gap_le hB)⟩

/-! ## B.1.20 · Self-audit -/

/-- **B.1.20 (i).** For a decision `B ∈ m`, the error event `B ∆ C` lies in `m`
iff `C` does, and it has the same detection gap as `C` (so, modulo `P`,
`d(M) = 0 ↔ d(C) = 0`). The equality of gaps needs no measure-theoretic
input: `B' ↦ B' ∆ B` permutes the events of `m`. -/
-- claim: lucidity:b1.self-audit.passes
theorem selfAudit_passes {B : Set Ω} (hB : MeasurableSet[m] B) (C : Set Ω) :
    (MeasurableSet[m] (B ∆ C) ↔ MeasurableSet[m] C) ∧ gap m P (B ∆ C) = gap m P C := by
  refine ⟨⟨fun h => ?_, fun h => hB.symmDiff h⟩, ?_⟩
  · have := hB.symmDiff h
    rwa [symmDiff_symmDiff_cancel_left] at this
  · unfold gap
    congr 1
    ext x
    constructor
    · rintro ⟨B', hB', rfl⟩
      exact ⟨B' ∆ B, hB'.symmDiff hB, by rw [symmDiff_assoc]⟩
    · rintro ⟨B', hB', rfl⟩
      refine ⟨B' ∆ B, hB'.symmDiff hB, ?_⟩
      rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left]

/-- Pull-out for a bounded `m`-measurable weight: `∫ f · 1_M = ∫ f · P(M | m)`. -/
lemma integral_mul_indicator_eq (hm : m ≤ mΩ) {M : Set Ω} (hM : MeasurableSet M) {f : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) {c : ℝ} (hc : ∀ x, ‖f x‖ ≤ c) :
    ∫ x, f x * M.indicator (fun _ => (1 : ℝ)) x ∂P = ∫ x, f x * condProb m P M x ∂P := by
  have hI := integrable_indicator_one (P := P) hM
  have hfI : Integrable (f * M.indicator (fun _ => (1 : ℝ))) P :=
    hI.bdd_mul (hf.mono hm).aestronglyMeasurable (Eventually.of_forall hc)
  have h := integral_condExp hm (μ := P) (f := f * M.indicator (fun _ => (1 : ℝ)))
  simp only [Pi.mul_apply] at h
  rw [← h]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hf hfI hI)

/-- **B.1.20 (ii).** Every self-audit `π : Ω → [0,1]`, `m`-measurable, has
false-flag plus missed-flag mass `E[π 1_{Mᶜ}] + E[(1-π) 1_M] ≥ d_m(M) = d_m(C)`,
whatever the decision `B ∈ m` (`M = B ∆ C`). -/
-- claim: lucidity:b1.self-audit.audit
theorem selfAudit_audit (hm : m ≤ mΩ) (hC : MeasurableSet C) {B : Set Ω}
    (hB : MeasurableSet[m] B) {π : Ω → ℝ} (hπ : StronglyMeasurable[m] π)
    (h0 : ∀ x, 0 ≤ π x) (h1 : ∀ x, π x ≤ 1) :
    gap m P (B ∆ C) ≤ (∫ x, π x * (B ∆ C)ᶜ.indicator (fun _ => (1 : ℝ)) x ∂P) +
      ∫ x, (1 - π x) * (B ∆ C).indicator (fun _ => (1 : ℝ)) x ∂P ∧
    gap m P (B ∆ C) = gap m P C := by
  refine ⟨?_, (selfAudit_passes hB C).2⟩
  set M := B ∆ C
  have hM : MeasurableSet M := (hm B hB).symmDiff hC
  set q := condProb m P M
  have hq : Integrable q P := integrable_condProb
  have hbd : ∀ x, ‖π x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [h0 x], h1 x⟩
  have hbd' : ∀ x, ‖1 - π x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [h1 x], by linarith [h0 x]⟩
  have hπ' : StronglyMeasurable[m] (fun x => 1 - π x) := stronglyMeasurable_const.sub hπ
  have hπI : Integrable π P :=
    (integrable_const (1 : ℝ)).mono' (hπ.mono hm).aestronglyMeasurable
      (Eventually.of_forall hbd)
  have hπq : Integrable (fun x => π x * q x) P :=
    hq.bdd_mul (hπ.mono hm).aestronglyMeasurable (Eventually.of_forall hbd)
  have hπq' : Integrable (fun x => (1 - π x) * q x) P :=
    hq.bdd_mul (hπ'.mono hm).aestronglyMeasurable (Eventually.of_forall hbd')
  have hcompl : ∀ x, π x * Mᶜ.indicator (fun _ => (1 : ℝ)) x =
      π x - π x * M.indicator (fun _ => (1 : ℝ)) x := fun x => by
    by_cases hx : x ∈ M <;> simp [hx]
  have e1 : ∫ x, π x * Mᶜ.indicator (fun _ => (1 : ℝ)) x ∂P = ∫ x, π x * (1 - q x) ∂P := by
    have hπM : Integrable (fun x => π x * M.indicator (fun _ => (1 : ℝ)) x) P :=
      (integrable_indicator_one hM).bdd_mul (hπ.mono hm).aestronglyMeasurable
        (Eventually.of_forall hbd)
    simp_rw [hcompl, mul_sub, mul_one]
    rw [integral_sub hπI hπM, integral_sub hπI hπq,
      integral_mul_indicator_eq hm hM hπ hbd]
  have e2 : ∫ x, (1 - π x) * M.indicator (fun _ => (1 : ℝ)) x ∂P =
      ∫ x, (1 - π x) * q x ∂P := integral_mul_indicator_eq hm hM hπ' hbd'
  have hπ1q : Integrable (fun x => π x * (1 - q x)) P :=
    ((integrable_const 1).sub hq).bdd_mul (hπ.mono hm).aestronglyMeasurable
      (Eventually.of_forall hbd)
  rw [e1, e2, ← integral_add hπ1q hπq', (gap_eq_integral_min (P := P) hm hM).1]
  refine integral_mono (hq.inf ((integrable_const 1).sub hq)) (hπ1q.add hπq')
    (fun x => ?_)
  simp only
  rcases le_total (q x) (1 - q x) with h | h
  · rw [min_eq_left h]; nlinarith [h0 x, h1 x]
  · rw [min_eq_right h]; nlinarith [h0 x, h1 x]

/-- If no event of `m` does better than flagging nothing (`P(D ∆ M) ≥ P(M)`
for all `D ∈ m`), then `P(M | m) ≤ 1/2` almost surely. -/
lemma condProb_le_half (hm : m ≤ mΩ) {M : Set Ω} (hM : MeasurableSet M)
    (h : ∀ D, MeasurableSet[m] D → P.real M ≤ P.real (D ∆ M)) :
    ∀ᵐ x ∂P, condProb m P M x ≤ 1 / 2 := by
  set q := condProb m P M
  have hq : Integrable q P := integrable_condProb
  have hqm : Measurable[m] q := stronglyMeasurable_condExp.measurable
  set D := {x | 1 / 2 < q x}
  have hD : MeasurableSet[m] D := hqm measurableSet_Ioi
  have hD' : MeasurableSet D := hm D hD
  have hPM : P.real M = (∫ x in D, q x ∂P) + ∫ x in Dᶜ, q x ∂P := by
    rw [integral_add_compl hD' hq]
    simp only [q, condProb]
    rw [integral_condExp hm, integral_indicator hM, setIntegral_const, smul_eq_mul, mul_one]
  have hDM := h D hD
  rw [measureReal_symmDiff_eq_integral hm hM hD, hPM] at hDM
  have hle : ∫ x in D, (2 * q x - 1) ∂P ≤ 0 := by
    rw [integral_sub ((hq.const_mul 2).integrableOn) (integrable_const _).integrableOn,
      integral_const_mul, setIntegral_const, smul_eq_mul, mul_one]
    rw [integral_sub (integrable_const _).integrableOn hq.integrableOn, setIntegral_const,
      smul_eq_mul, mul_one] at hDM
    linarith
  have hnn : 0 ≤ᵐ[P.restrict D] fun x => 2 * q x - 1 := by
    rw [EventuallyLE, ae_restrict_iff' hD']
    exact Eventually.of_forall fun x hx => by
      simp only [D, mem_setOf_eq] at hx; simp only [Pi.zero_apply]; linarith
  have hz := (setIntegral_eq_zero_iff_of_nonneg_ae hnn
    ((hq.const_mul 2).sub (integrable_const 1)).integrableOn).1
    (le_antisymm hle (setIntegral_nonneg_of_ae_restrict hnn))
  rw [EventuallyEq, ae_restrict_iff' hD'] at hz
  filter_upwards [hz] with x hx
  by_contra hc
  push Not at hc
  have := hx hc
  simp only [Pi.zero_apply] at this
  linarith

/-- **B.1.20 (iii).** If `a` decides by `B = {p_a > 1/2}`, then `P(M) = d_a(C)`,
every flagged set `D ∈ m` has `P(D ∆ M) ≥ P(M)` (the best audit flags nothing),
and `q = P(M | m) ≤ 1/2` almost surely; `P(M) > 0` when `d_a(C) > 0`. -/
-- claim: lucidity:b1.self-audit.best
theorem selfAudit_best (hm : m ≤ mΩ) (hC : MeasurableSet C) :
    let M := {x | 1 / 2 < condProb m P C x} ∆ C
    P.real M = gap m P C ∧ (∀ D, MeasurableSet[m] D → P.real M ≤ P.real (D ∆ M)) ∧
    (∀ᵐ x ∂P, condProb m P M x ≤ 1 / 2) ∧ (0 < gap m P C → 0 < P.real M) := by
  intro M
  have hB : MeasurableSet[m] {x | 1 / 2 < condProb m P C x} :=
    (stronglyMeasurable_condExp (m := m) (μ := P)
      (f := C.indicator (fun _ => (1 : ℝ)))).measurable measurableSet_Ioi
  have hPM : P.real M = gap m P C := (gap_eq_integral_min (P := P) hm hC).2
  have hflag : ∀ D, MeasurableSet[m] D → P.real M ≤ P.real (D ∆ M) := fun D hD => by
    rw [hPM, ← (selfAudit_passes (P := P) hB C).2]; exact gap_le hD
  exact ⟨hPM, hflag, condProb_le_half hm ((hm _ hB).symmDiff hC) hflag,
    fun h => hPM ▸ h⟩

end Gap

/-- `m₁ ⊆ m₂` modulo `P`: every event of `m₁` coincides, outside a null set,
with an event of `m₂`. -/
def AEle (m₁ m₂ : MeasurableSpace Ω) {_ : MeasurableSpace Ω} (P : Measure Ω) : Prop :=
  ∀ D, MeasurableSet[m₁] D → ∃ D', MeasurableSet[m₂] D' ∧ P (D ∆ D') = 0

/-- **B.1.20 (iv).** If `F_b ⊆ F_a` modulo `P` and the best audit of `a` flags
nothing, then the best flagged set of `b` is empty as well and
`P(M | F_b) ≤ 1/2` almost surely; contrapositively, for `b` to find an error of
`a` more likely than not on an event of positive probability,
`F_b ⊄ F_a` modulo `P` is necessary. -/
-- claim: lucidity:b1.self-audit.downstream
theorem selfAudit_downstream {m mb : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {C : Set Ω} (hm : m ≤ mΩ) (hmb : mb ≤ mΩ)
    (hC : MeasurableSet C) :
    let M := {x | 1 / 2 < condProb m P C x} ∆ C
    (AEle mb m P →
      (∀ D, MeasurableSet[mb] D → P.real M ≤ P.real (D ∆ M)) ∧
      ∀ᵐ x ∂P, condProb mb P M x ≤ 1 / 2) ∧
    (0 < P {x | 1 / 2 < condProb mb P M x} → ¬ AEle mb m P) := by
  intro M
  have hM : MeasurableSet M := by
    have hB : MeasurableSet[m] {x | 1 / 2 < condProb m P C x} :=
      (stronglyMeasurable_condExp (m := m) (μ := P)
        (f := C.indicator (fun _ => (1 : ℝ)))).measurable measurableSet_Ioi
    exact (hm _ hB).symmDiff hC
  have main : AEle mb m P →
      (∀ D, MeasurableSet[mb] D → P.real M ≤ P.real (D ∆ M)) ∧
      ∀ᵐ x ∂P, condProb mb P M x ≤ 1 / 2 := by
    intro hle
    have hflag : ∀ D, MeasurableSet[mb] D → P.real M ≤ P.real (D ∆ M) := by
      intro D hD
      obtain ⟨D', hD', h0⟩ := hle D hD
      have h1 := (selfAudit_best (P := P) hm hC).2.1 D' hD'
      have h2 : P.real (D' ∆ M) ≤ P.real (D' ∆ D) + P.real (D ∆ M) :=
        measureReal_symmDiff_le _
      have h3 : P.real (D' ∆ D) = 0 := by
        rw [symmDiff_comm, measureReal_def, h0]; simp
      linarith
    exact ⟨hflag, condProb_le_half hmb hM hflag⟩
  refine ⟨main, fun hpos hle => ?_⟩
  have h := (main hle).2
  have : P {x | 1 / 2 < condProb mb P M x} = 0 := by
    have := ae_iff.1 (h.mono fun x hx => not_lt.2 hx)
    simpa using this
  exact hpos.ne' this

/-! ## B.1.22 · Credal width (after Łoś and Marczewski)

The evaluator knows a probability `μ` on its algebra `H` (no ambient measure is
needed: only `P|_H` enters). The credal set lives on `σ(H ∪ {T})`. -/

section Credal

variable {Ω : Type*} {H : MeasurableSpace Ω}

/-- `σ(H ∪ {T})`. -/
@[reducible] def joinT (H : MeasurableSpace Ω) (T : Set Ω) : MeasurableSpace Ω :=
  H ⊔ MeasurableSpace.generateFrom {T}

/-- Values `Q(T)` over the credal set: probability measures on `σ(H ∪ {T})`
agreeing with `μ` on `H`. -/
def credalValues (H : MeasurableSpace Ω) (μ : Measure[H] Ω) (T : Set Ω) : Set ℝ :=
  {x | ∃ Q : Measure[joinT H T] Ω, IsProbabilityMeasure Q ∧
    (∀ B, MeasurableSet[H] B → Q B = μ B) ∧ x = (Q T).toReal}

/-- Inner probability `P_*(T) = sup {P(B) : B ∈ H, B ⊆ T}`. -/
noncomputable def lowerP (H : MeasurableSpace Ω) (μ : Measure[H] Ω) (T : Set Ω) : ℝ :=
  sSup {x | ∃ B, MeasurableSet[H] B ∧ B ⊆ T ∧ x = μ.real B}

/-- Outer probability `P^*(T) = inf {P(B) : B ∈ H, B ⊇ T}`. -/
noncomputable def upperP (H : MeasurableSpace Ω) (μ : Measure[H] Ω) (T : Set Ω) : ℝ :=
  sInf {x | ∃ B, MeasurableSet[H] B ∧ T ⊆ B ∧ x = μ.real B}

variable (μ : Measure[H] Ω) [IsProbabilityMeasure μ]

/-- Measurable cover: `T* ∈ H`, `T ⊆ T*`, `P(T*) = P^*(T)` (the inf is attained). -/
lemma upperP_spec (T : Set Ω) :
    IsLeast {x | ∃ B, MeasurableSet[H] B ∧ T ⊆ B ∧ x = μ.real B} (μ T).toReal := by
  refine ⟨⟨toMeasurable μ T, measurableSet_toMeasurable μ T, subset_toMeasurable μ T, ?_⟩, ?_⟩
  · rw [measureReal_def, measure_toMeasurable]
  · rintro _ ⟨B, -, hTB, rfl⟩
    exact ENNReal.toReal_mono (measure_ne_top μ B) (measure_mono hTB)

/-- Measurable kernel: `T_* ∈ H`, `T_* ⊆ T`, `P(T_*) = P_*(T) = 1 - P^*(Tᶜ)`. -/
lemma lowerP_spec (T : Set Ω) :
    IsGreatest {x | ∃ B, MeasurableSet[H] B ∧ B ⊆ T ∧ x = μ.real B} (1 - (μ Tᶜ).toReal) := by
  have hK : MeasurableSet[H] (toMeasurable μ Tᶜ)ᶜ := (measurableSet_toMeasurable μ Tᶜ).compl
  refine ⟨⟨(toMeasurable μ Tᶜ)ᶜ, hK, ?_, ?_⟩, ?_⟩
  · intro x hx; by_contra h; exact hx (subset_toMeasurable μ Tᶜ h)
  · rw [measureReal_compl (measurableSet_toMeasurable μ Tᶜ), probReal_univ, measureReal_def,
      measure_toMeasurable]
  · rintro _ ⟨B, hB, hBT, rfl⟩
    have h2 : μ.real Tᶜ ≤ μ.real Bᶜ := measureReal_mono (compl_subset_compl.2 hBT)
    rw [measureReal_compl hB, probReal_univ] at h2
    rw [← measureReal_def]; linarith

lemma upperP_eq (T : Set Ω) : upperP H μ T = (μ T).toReal := (upperP_spec μ T).csInf_eq

lemma lowerP_eq (T : Set Ω) : lowerP H μ T = 1 - (μ Tᶜ).toReal := (lowerP_spec μ T).csSup_eq


end Credal

section CredalExt

variable {Ω : Type*} {M H : MeasurableSpace Ω} (μ : Measure[H] Ω) [IsProbabilityMeasure μ]

/-- The outer-measure extension: for `U` and a target algebra `M` with
`H ≤ M ≤ σ(H ∪ {U})`, a probability on `M` that agrees with `μ` on `H` and
gives `U` its outer probability `μ U` (the upper end of Łoś–Marczewski). The
measure is `B ↦ μ^*(B ∩ U) + μ(B \ U*)`, `U*` a measurable cover of `U`. -/
lemma exists_extension_upper (U : Set Ω) (hHM : H ≤ M)
    (hM : M ≤ H ⊔ MeasurableSpace.generateFrom {U}) (hUM : MeasurableSet[M] U) :
    ∃ Q : Measure[M] Ω, IsProbabilityMeasure Q ∧
      (∀ B, MeasurableSet[H] B → Q B = μ B) ∧ Q U = μ U := by
  set Us := toMeasurable μ U
  set S := Usᶜ
  have hUs : MeasurableSet[H] Us := measurableSet_toMeasurable μ U
  have hUUs : U ⊆ Us := subset_toMeasurable μ U
  have hSU : S ⊆ Uᶜ := compl_subset_compl.2 hUUs
  let O : OuterMeasure Ω :=
    OuterMeasure.restrict U μ.toOuterMeasure + OuterMeasure.restrict S μ.toOuterMeasure
  have hO : ∀ t, O t = μ (t ∩ U) + μ (t ∩ S) := fun t => by
    simp only [O, OuterMeasure.coe_add, Pi.add_apply, OuterMeasure.restrict_apply]; rfl
  have hcar : H ⊔ MeasurableSpace.generateFrom {U} ≤ O.caratheodory := by
    refine sup_le (fun B hB => ?_) (MeasurableSpace.generateFrom_le ?_)
    · rw [OuterMeasure.isCaratheodory_iff]
      intro t
      rw [hO, hO, hO, ← measure_inter_add_diff (t ∩ U) hB,
        ← measure_inter_add_diff (t ∩ S) hB, inter_right_comm t B U, inter_right_comm t B S,
        diff_inter_right_comm, diff_inter_right_comm]
      ring
    · intro t' ht'
      rw [mem_singleton_iff.1 ht', OuterMeasure.isCaratheodory_iff]
      intro t
      have e1 : t ∩ U ∩ U = t ∩ U := by rw [inter_assoc, inter_self]
      have e2 : t ∩ U ∩ S = ∅ := by
        ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
        exact fun ⟨⟨_, h1⟩, h2⟩ => hSU h2 h1
      have e3 : (t \ U) ∩ U = ∅ := by ext x; simp
      have e4 : (t \ U) ∩ S = t ∩ S := by
        ext x; simp only [mem_inter_iff, mem_diff]
        exact ⟨fun ⟨⟨a, _⟩, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨⟨a, hSU c⟩, c⟩⟩
      rw [hO, hO, hO, e1, e2, e3, e4, measure_empty, add_zero, zero_add]
  let Q : Measure[M] Ω := @OuterMeasure.toMeasure Ω M O (hM.trans hcar)
  have hQ : ∀ B, MeasurableSet[M] B → Q B = O B := fun B hB =>
    @toMeasure_apply Ω M O (hM.trans hcar) B hB
  have key : ∀ B, MeasurableSet[H] B → μ (B ∩ U) = μ (B ∩ Us) := by
    intro B hB
    refine le_antisymm (measure_mono (inter_subset_inter_right _ hUUs)) ?_
    have h1 := measure_inter_add_diff (μ := μ) U hB
    have h2 := measure_inter_add_diff (μ := μ) Us hB
    rw [measure_toMeasurable] at h2
    have h3 : μ (U \ B) ≤ μ (Us \ B) := measure_mono (diff_subset_diff_left hUUs)
    rw [inter_comm B U, inter_comm B Us]
    refine ENNReal.le_of_add_le_add_right (measure_ne_top μ (Us \ B)) ?_
    rw [h2, ← h1]
    gcongr
  have hagree : ∀ B, MeasurableSet[H] B → Q B = μ B := by
    intro B hB
    rw [hQ B (hHM B hB), hO, key B hB]
    exact measure_inter_add_diff B hUs
  refine ⟨Q, ⟨by rw [hagree univ MeasurableSet.univ, measure_univ]⟩, hagree, ?_⟩
  have e2 : U ∩ S = ∅ := by
    ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    exact fun ⟨h1, h2⟩ => hSU h2 h1
  rw [hQ U hUM, hO, inter_self, e2, measure_empty, add_zero]

/-- **B.1.22 (i)** (Łoś–Marczewski for one event). The values `Q(T)` over all
probabilities `Q` on `σ(H ∪ {T})` that agree with `μ` on `H` fill exactly
`[P_*(T), P^*(T)]`, both ends attained. -/
-- claim: lucidity:b1.credal-width.interval
theorem credal_interval (T : Set Ω) :
    credalValues H μ T = Icc (lowerP H μ T) (upperP H μ T) ∧
    lowerP H μ T ∈ credalValues H μ T ∧ upperP H μ T ∈ credalValues H μ T := by
  have hHJ : H ≤ joinT H T := le_sup_left
  have hTJ : MeasurableSet[joinT H T] T :=
    le_sup_right (a := H) _ (MeasurableSpace.measurableSet_generateFrom (mem_singleton T))
  -- upper end
  obtain ⟨Q1, hQ1p, hQ1a, hQ1T⟩ := exists_extension_upper (M := joinT H T) μ T hHJ le_rfl hTJ
  -- lower end, from the cover of `Tᶜ`
  have hJc : joinT H T ≤ H ⊔ MeasurableSpace.generateFrom {Tᶜ} := by
    refine sup_le le_sup_left (MeasurableSpace.generateFrom_le ?_)
    intro t ht
    rw [mem_singleton_iff.1 ht]
    have := (le_sup_right (a := H) _
      (MeasurableSpace.measurableSet_generateFrom (mem_singleton Tᶜ))).compl
    rwa [compl_compl] at this
  obtain ⟨Q0, hQ0p, hQ0a, hQ0T⟩ :=
    exists_extension_upper (M := joinT H T) μ Tᶜ hHJ hJc hTJ.compl
  have v1 : (Q1 T).toReal = upperP H μ T := by rw [hQ1T, upperP_eq]
  have v0 : (Q0 T).toReal = lowerP H μ T := by
    rw [lowerP_eq, ← hQ0T]
    have := @measureReal_compl Ω (joinT H T) Q0 T _ hTJ
    rw [@probReal_univ Ω (joinT H T) Q0 hQ0p] at this
    simp only [measureReal_def] at this
    linarith
  -- every credal value lies in the interval
  have inside : ∀ Q : Measure[joinT H T] Ω, IsProbabilityMeasure Q →
      (∀ B, MeasurableSet[H] B → Q B = μ B) →
      lowerP H μ T ≤ (Q T).toReal ∧ (Q T).toReal ≤ upperP H μ T := by
    intro Q hQp hQa
    constructor
    · obtain ⟨⟨K, hK, hKT, hKe⟩, -⟩ := lowerP_spec μ T
      rw [lowerP_eq, hKe, measureReal_def, ← hQa K hK]
      exact ENNReal.toReal_mono (measure_ne_top Q T) (measure_mono hKT)
    · obtain ⟨⟨K, hK, hTK, hKe⟩, -⟩ := upperP_spec μ T
      rw [upperP_eq, hKe, measureReal_def, ← hQa K hK]
      exact ENNReal.toReal_mono (measure_ne_top Q K) (measure_mono hTK)
  have hlohi : lowerP H μ T ≤ upperP H μ T := by
    obtain ⟨a, b⟩ := inside Q1 hQ1p hQ1a; linarith
  refine ⟨?_, ⟨Q0, hQ0p, hQ0a, v0.symm⟩, ⟨Q1, hQ1p, hQ1a, v1.symm⟩⟩
  ext x
  constructor
  · rintro ⟨Q, hQp, hQa, rfl⟩
    exact inside Q hQp hQa
  · rintro ⟨hx0, hx1⟩
    -- mixture `(1 - s) Q0 + s Q1`
    obtain ⟨s, hs0, hs1, hsx⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
        x = (1 - s) * lowerP H μ T + s * upperP H μ T := by
      rcases eq_or_lt_of_le hlohi with h | h
      · exact ⟨0, le_rfl, zero_le_one, by rw [h] at hx0; linarith⟩
      · refine ⟨(x - lowerP H μ T) / (upperP H μ T - lowerP H μ T),
          div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).2 (by linarith), ?_⟩
        field_simp
        ring
    let Q : Measure[joinT H T] Ω := ENNReal.ofReal (1 - s) • Q0 + ENNReal.ofReal s • Q1
    have hsum : ENNReal.ofReal (1 - s) + ENNReal.ofReal s = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) hs0]; simp
    have hQa : ∀ B, MeasurableSet[H] B → Q B = μ B := by
      intro B hB
      simp only [Q, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hQ0a B hB, hQ1a B hB]
      rw [← add_mul, hsum, one_mul]
    refine ⟨Q, ⟨by rw [hQa univ MeasurableSet.univ, measure_univ]⟩, hQa, ?_⟩
    simp only [Q, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hs0, v0, v1,
      hsx]

/-- **B.1.22 (ii).** Every point estimate `t` has worst-case error at least
`w/2` over the credal set (`w = P^*(T) - P_*(T)`), attained at an end; the
midpoint has worst-case error exactly `w/2`. -/
-- claim: lucidity:b1.credal-width.midpoint
theorem credal_worstCase (T : Set Ω) :
    (∀ t : ℝ, ∃ x ∈ credalValues H μ T, (upperP H μ T - lowerP H μ T) / 2 ≤ |t - x|) ∧
    (∀ t : ℝ, (upperP H μ T - lowerP H μ T) / 2 ≤
      sSup ((fun x => |t - x|) '' credalValues H μ T)) ∧
    sSup ((fun x => |(lowerP H μ T + upperP H μ T) / 2 - x|) '' credalValues H μ T) =
      (upperP H μ T - lowerP H μ T) / 2 := by
  obtain ⟨hI, hlo, hhi⟩ := credal_interval μ T
  set lo := lowerP H μ T
  set hi := upperP H μ T
  have hle : lo ≤ hi := by
    have := hI ▸ hlo; exact this.2
  have hbdd : ∀ t : ℝ, BddAbove ((fun x => |t - x|) '' credalValues H μ T) := by
    intro t
    refine ⟨|t - lo| + (hi - lo), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hI] at hx
    calc |t - x| ≤ |t - lo| + |lo - x| := abs_sub_le _ _ _
      _ ≤ _ := by
        have : |lo - x| ≤ hi - lo := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
        linarith
  have far : ∀ t : ℝ, ∃ x ∈ credalValues H μ T, (hi - lo) / 2 ≤ |t - x| := by
    intro t
    by_cases h : t ≤ (lo + hi) / 2
    · exact ⟨hi, hhi, by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith⟩
    · push Not at h
      exact ⟨lo, hlo, by rw [abs_of_nonneg (by linarith)]; linarith⟩
  refine ⟨far, fun t => ?_, ?_⟩
  · obtain ⟨x, hx, h⟩ := far t
    exact h.trans (le_csSup (hbdd t) ⟨x, hx, rfl⟩)
  · refine le_antisymm (csSup_le ⟨_, lo, hlo, rfl⟩ ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [hI] at hx
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    · obtain ⟨x, hx, h⟩ := far ((lo + hi) / 2)
      exact h.trans (le_csSup (hbdd _) ⟨x, hx, rfl⟩)

end CredalExt

/-- **B.1.22 (iii).** In the ambient setting (`P` on `mΩ`, evaluator algebra
`H ≤ mΩ`, known restriction `P|_H`), `w(T) ≥ 2 d_H(T)`. -/
-- claim: lucidity:b1.credal-width.gap
theorem credal_width_ge_gap {Ω : Type*} {H : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hH : H ≤ mΩ) {T : Set Ω} (hT : MeasurableSet T) :
    haveI : IsProbabilityMeasure (P.trim hH) :=
      ⟨by rw [trim_measurableSet_eq hH MeasurableSet.univ, measure_univ]⟩
    2 * gap H P T ≤ upperP H (P.trim hH) T - lowerP H (P.trim hH) T := by
  haveI : IsProbabilityMeasure (P.trim hH) :=
    ⟨by rw [trim_measurableSet_eq hH MeasurableSet.univ, measure_univ]⟩
  obtain ⟨⟨K, hK, hTK, hKe⟩, -⟩ := upperP_spec (P.trim hH) T
  obtain ⟨⟨L, hL, hLT, hLe⟩, -⟩ := lowerP_spec (P.trim hH) T
  rw [upperP_eq, lowerP_eq, hKe, hLe]
  have tK : (P.trim hH).real K = P.real K := by
    rw [measureReal_def, measureReal_def, trim_measurableSet_eq hH hK]
  have tL : (P.trim hH).real L = P.real L := by
    rw [measureReal_def, measureReal_def, trim_measurableSet_eq hH hL]
  rw [tK, tL]
  have g1 := gap_le (P := P) (C := T) hK
  have g2 := gap_le (P := P) (C := T) hL
  have e1 : K ∆ T = K \ T := by
    rw [symmDiff_def, diff_eq_empty.2 hTK]; exact Set.union_empty _
  have e2 : L ∆ T = T \ L := by
    rw [symmDiff_def, diff_eq_empty.2 hLT]; exact Set.empty_union _
  rw [e1, measureReal_diff hTK hT] at g1
  rw [e2, measureReal_diff hLT (hH L hL)] at g2
  linarith

/-- **B.1.22 (iii), the converse fails.** With `H` trivial, `P(T) = 1` and
`T ≠ Ω`: width `1`, detection gap `0`. (`Ω = Bool`, `P = δ_true`,
`T = {true}`.) -/
-- claim: lucidity:b1.credal-width.converse-fails
theorem credal_width_converse_fails :
    haveI : IsProbabilityMeasure ((Measure.dirac true : Measure Bool).trim bot_le) :=
      ⟨by rw [trim_measurableSet_eq bot_le MeasurableSet.univ, measure_univ]⟩
    (Measure.dirac true : Measure Bool) {true} = 1 ∧ ({true} : Set Bool) ≠ univ ∧
    upperP ⊥ ((Measure.dirac true : Measure Bool).trim bot_le) {true} -
      lowerP ⊥ ((Measure.dirac true : Measure Bool).trim bot_le) {true} = 1 ∧
    gap ⊥ (Measure.dirac true : Measure Bool) {true} = 0 := by
  haveI : IsProbabilityMeasure ((Measure.dirac true : Measure Bool).trim bot_le) :=
    ⟨by rw [trim_measurableSet_eq bot_le MeasurableSet.univ, measure_univ]⟩
  refine ⟨by simp, fun h => ?_, ?_, ?_⟩
  · have : false ∈ ({true} : Set Bool) := h ▸ mem_univ false
    simp at this
  · have hu1 : ((Measure.dirac true : Measure Bool).trim bot_le).real univ = 1 :=
      @probReal_univ Bool ⊥ _ this
    have hu : upperP ⊥ ((Measure.dirac true : Measure Bool).trim bot_le) {true} = 1 := by
      unfold upperP
      have e : {x | ∃ B, MeasurableSet[⊥] B ∧ ({true} : Set Bool) ⊆ B ∧
          x = ((Measure.dirac true : Measure Bool).trim bot_le).real B} = {1} := by
        ext x; constructor
        · rintro ⟨B, hB, hTB, rfl⟩
          rcases MeasurableSpace.measurableSet_bot_iff.1 hB with rfl | rfl
          · exact absurd (hTB rfl) id
          · exact hu1
        · rintro rfl
          exact ⟨univ, @MeasurableSet.univ Bool ⊥, subset_univ _, hu1.symm⟩
      rw [e, csInf_singleton]
    have hl : lowerP ⊥ ((Measure.dirac true : Measure Bool).trim bot_le) {true} = 0 := by
      unfold lowerP
      have e : {x | ∃ B, MeasurableSet[⊥] B ∧ B ⊆ ({true} : Set Bool) ∧
          x = ((Measure.dirac true : Measure Bool).trim bot_le).real B} = {0} := by
        ext x; constructor
        · rintro ⟨B, hB, hBT, rfl⟩
          rcases MeasurableSpace.measurableSet_bot_iff.1 hB with rfl | rfl
          · exact measureReal_empty
          · exact absurd (hBT (mem_univ false)) (by simp)
        · rintro rfl
          exact ⟨∅, @MeasurableSet.empty Bool ⊥, empty_subset _, measureReal_empty.symm⟩
      rw [e, csSup_singleton]
    rw [hu, hl]; norm_num
  · refine le_antisymm ?_ (gap_nonneg _ _ _)
    refine (gap_le (B := univ) MeasurableSet.univ).trans (le_of_eq ?_)
    rw [measureReal_def]
    have : (univ : Set Bool) ∆ {true} = {false} := by
      ext b; cases b <;> simp [symmDiff_def]
    rw [this]; simp

/-! ## Agreement modulo `P` -/

section AEClosure

variable {Ω : Type*}

/-- The events that agree almost surely with some event of `m`; a σ-algebra. -/
@[reducible] def aeClosure (m : MeasurableSpace Ω) {_ : MeasurableSpace Ω} (P : Measure Ω) :
    MeasurableSpace Ω where
  MeasurableSet' s := ∃ t, MeasurableSet[m] t ∧ P (s ∆ t) = 0
  measurableSet_empty := ⟨∅, @MeasurableSet.empty _ m, by simp⟩
  measurableSet_compl s := by
    rintro ⟨t, ht, h⟩
    exact ⟨tᶜ, ht.compl, by rwa [compl_symmDiff_compl]⟩
  measurableSet_iUnion f hf := by
    choose t ht h using hf
    refine ⟨⋃ i, t i, MeasurableSet.iUnion ht, ?_⟩
    refine measure_mono_null ?_ (measure_iUnion_null h)
    intro x hx
    simp only [mem_symmDiff, mem_iUnion, not_exists] at hx ⊢
    rcases hx with ⟨⟨i, hi⟩, hn⟩ | ⟨⟨i, hi⟩, hn⟩
    · exact ⟨i, Or.inl ⟨hi, hn i⟩⟩
    · exact ⟨i, Or.inr ⟨hi, hn i⟩⟩

lemma aeLe_iff_le_aeClosure {m₁ m₂ : MeasurableSpace Ω} {_ : MeasurableSpace Ω}
    (P : Measure Ω) : AEle m₁ m₂ P ↔ m₁ ≤ aeClosure m₂ P := Iff.rfl

lemma le_aeClosure (m : MeasurableSpace Ω) {_ : MeasurableSpace Ω} (P : Measure Ω) :
    m ≤ aeClosure m P := fun s hs => ⟨s, hs, by simp⟩

end AEClosure

/-! ## B.1.23 · Shared floor (`L²` projection) -/

section SharedFloor

variable {Ω : Type*} {ι : Type*} {J H S m₁ m₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- `r = Y - E[Y | J]` is orthogonal to every square-integrable `J`-measurable `g`. -/
lemma integral_mul_residual_eq_zero (hJ : J ≤ mΩ) {Y g : Ω → ℝ} (hY : MemLp Y 2 P)
    (hg : StronglyMeasurable[J] g) (hg2 : MemLp g 2 P) :
    ∫ x, g x * (Y x - P[Y | J] x) ∂P = 0 := by
  have hgY : Integrable (fun x => g x * Y x) P := hg2.integrable_mul hY
  have hgy : Integrable (fun x => g x * P[Y | J] x) P := hg2.integrable_mul hY.condExp
  have h1 : ∫ x, g x * Y x ∂P = ∫ x, g x * P[Y | J] x ∂P := by
    have h := integral_condExp hJ (μ := P) (f := g * Y)
    simp only [Pi.mul_apply] at h
    rw [← h]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hg (hg2.integrable_mul hY)
      (hY.integrable one_le_two))
  simp_rw [mul_sub]
  rw [integral_sub hgY hgy, h1, sub_self]

/-- **Pythagoras.** For square-integrable `J`-measurable `Z`,
`E[(Z - Y)²] = E[(Z - ŷ)²] + E[(Y - ŷ)²]`, `ŷ = E[Y | J]`. -/
lemma pythagoras (hJ : J ≤ mΩ) {Y Z : Ω → ℝ} (hY : MemLp Y 2 P)
    (hZ : StronglyMeasurable[J] Z) (hZ2 : MemLp Z 2 P) :
    ∫ x, (Z x - Y x) ^ 2 ∂P =
      (∫ x, (Z x - P[Y | J] x) ^ 2 ∂P) + ∫ x, (Y x - P[Y | J] x) ^ 2 ∂P := by
  have hy2 : MemLp (P[Y | J]) 2 P := hY.condExp
  have hu : MemLp (fun x => Z x - P[Y | J] x) 2 P := hZ2.sub hy2
  have hr : MemLp (fun x => Y x - P[Y | J] x) 2 P := hY.sub hy2
  have hum : StronglyMeasurable[J] (fun x => Z x - P[Y | J] x) :=
    hZ.sub stronglyMeasurable_condExp
  have orth := integral_mul_residual_eq_zero hJ hY hum hu
  have hpt : ∀ x, (Z x - Y x) ^ 2 = (Z x - P[Y | J] x) ^ 2 -
      2 * ((Z x - P[Y | J] x) * (Y x - P[Y | J] x)) + (Y x - P[Y | J] x) ^ 2 :=
    fun x => by ring
  simp_rw [hpt]
  have i1 := hu.integrable_sq
  have i2 := hr.integrable_sq
  have i3 : Integrable (fun x => (Z x - P[Y | J] x) * (Y x - P[Y | J] x)) P :=
    hu.integrable_mul hr
  have i4 : Integrable (fun x => (Z x - P[Y | J] x) ^ 2 -
      2 * ((Z x - P[Y | J] x) * (Y x - P[Y | J] x))) P := i1.sub (i3.const_mul 2)
  rw [integral_add i4 i2, integral_sub i1 (i3.const_mul 2),
    integral_const_mul, orth]
  ring

/-- Cross moments: for square-integrable `J`-measurable `u, v`,
`E[(u - Y)(v - Y)] = E[(u - ŷ)(v - ŷ)] + E[(Y - ŷ)²]`, `ŷ = E[Y | J]`. -/
lemma cross_moment (hJ : J ≤ mΩ) {Y u v : Ω → ℝ} (hY : MemLp Y 2 P)
    (hu : StronglyMeasurable[J] u) (hu2 : MemLp u 2 P)
    (hv : StronglyMeasurable[J] v) (hv2 : MemLp v 2 P) :
    ∫ x, (u x - Y x) * (v x - Y x) ∂P =
      (∫ x, (u x - P[Y | J] x) * (v x - P[Y | J] x) ∂P) + ∫ x, (Y x - P[Y | J] x) ^ 2 ∂P := by
  have hy2 : MemLp (P[Y | J]) 2 P := hY.condExp
  have hU : MemLp (fun x => u x - P[Y | J] x) 2 P := hu2.sub hy2
  have hV : MemLp (fun x => v x - P[Y | J] x) 2 P := hv2.sub hy2
  have hr : MemLp (fun x => Y x - P[Y | J] x) 2 P := hY.sub hy2
  have oi : ∫ x, (u x - P[Y | J] x) * (Y x - P[Y | J] x) ∂P = 0 :=
    integral_mul_residual_eq_zero hJ hY (hu.sub stronglyMeasurable_condExp) hU
  have oj : ∫ x, (v x - P[Y | J] x) * (Y x - P[Y | J] x) ∂P = 0 :=
    integral_mul_residual_eq_zero hJ hY (hv.sub stronglyMeasurable_condExp) hV
  have hpt : ∀ x, (u x - Y x) * (v x - Y x) =
      (u x - P[Y | J] x) * (v x - P[Y | J] x) - (u x - P[Y | J] x) * (Y x - P[Y | J] x) -
        (v x - P[Y | J] x) * (Y x - P[Y | J] x) + (Y x - P[Y | J] x) ^ 2 := fun x => by ring
  simp_rw [hpt]
  have a1 : Integrable (fun x => (u x - P[Y | J] x) * (v x - P[Y | J] x)) P := hU.integrable_mul hV
  have a2 : Integrable (fun x => (u x - P[Y | J] x) * (Y x - P[Y | J] x)) P := hU.integrable_mul hr
  have a3 : Integrable (fun x => (v x - P[Y | J] x) * (Y x - P[Y | J] x)) P := hV.integrable_mul hr
  have a4 : Integrable (fun x => (u x - P[Y | J] x) * (v x - P[Y | J] x) -
      (u x - P[Y | J] x) * (Y x - P[Y | J] x)) P := a1.sub a2
  have a5 : Integrable (fun x => (u x - P[Y | J] x) * (v x - P[Y | J] x) -
      (u x - P[Y | J] x) * (Y x - P[Y | J] x) - (v x - P[Y | J] x) * (Y x - P[Y | J] x)) P :=
    a4.sub a3
  rw [integral_add a5 hr.integrable_sq, integral_sub a4 a3, integral_sub a1 a2, oi, oj]
  ring

/-- `E[(Y - E[Y | H])²] = 0` iff `Y` agrees a.s. with an `H`-measurable function. -/
lemma residual_eq_zero_iff (hJ : J ≤ mΩ) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    ∫ x, (Y x - P[Y | J] x) ^ 2 ∂P = 0 ↔
      ∃ g, StronglyMeasurable[J] g ∧ Y =ᵐ[P] g := by
  have hr : MemLp (fun x => Y x - P[Y | J] x) 2 P := hY.sub hY.condExp
  rw [integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hr.integrable_sq]
  constructor
  · intro h
    refine ⟨P[Y | J], stronglyMeasurable_condExp, ?_⟩
    filter_upwards [h] with x hx
    simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero, sub_eq_zero] at hx
    exact hx
  · rintro ⟨g, hg, hYg⟩
    have h1 : P[Y | J] =ᵐ[P] P[g | J] := condExp_congr_ae hYg
    have h2 : P[g | J] = g :=
      condExp_of_stronglyMeasurable hJ hg ((hY.integrable one_le_two).congr hYg)
    filter_upwards [h1, hYg] with x a b
    simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
    rw [a, h2, b]

variable (F : ι → MeasurableSpace Ω)

/-- **B.1.23 (i)-(ii).** Agents `i` with accessible algebras `F i` estimate
`Y ∈ L²` by `b_i = E[Y | F_i]`; `J = ⋁ F_i`, `ŷ = E[Y | J]`, `r = Y - ŷ`,
`R_J = E[r²]`.
(i) every `J`-measurable `Z ∈ L²` has `E[(Z - Y)²] = E[(Z - ŷ)²] + R_J ≥ R_J`;
(ii) `e_i = b_i - Y = u_i - r` with `u_i = b_i - ŷ` `J`-measurable, `r` orthogonal
to every `J`-measurable `L²` function, and `E[e_i e_j] = E[u_i u_j] + R_J`. -/
-- claim: lucidity:b1.shared-floor.floor
theorem sharedFloor_floor_common (hF : ∀ i, F i ≤ mΩ) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    (∀ Z : Ω → ℝ, StronglyMeasurable[⨆ i, F i] Z → MemLp Z 2 P →
      ∫ x, (Z x - Y x) ^ 2 ∂P =
        (∫ x, (Z x - P[Y | ⨆ i, F i] x) ^ 2 ∂P) + ∫ x, (Y x - P[Y | ⨆ i, F i] x) ^ 2 ∂P ∧
      ∫ x, (Y x - P[Y | ⨆ i, F i] x) ^ 2 ∂P ≤ ∫ x, (Z x - Y x) ^ 2 ∂P) ∧
    (∀ g : Ω → ℝ, StronglyMeasurable[⨆ i, F i] g → MemLp g 2 P →
      ∫ x, g x * (Y x - P[Y | ⨆ i, F i] x) ∂P = 0) ∧
    (∀ i j, ∫ x, (P[Y | F i] x - Y x) * (P[Y | F j] x - Y x) ∂P =
      (∫ x, (P[Y | F i] x - P[Y | ⨆ i, F i] x) * (P[Y | F j] x - P[Y | ⨆ i, F i] x) ∂P) +
        ∫ x, (Y x - P[Y | ⨆ i, F i] x) ^ 2 ∂P) := by
  have hJ : (⨆ i, F i) ≤ mΩ := iSup_le hF
  set yh := P[Y | ⨆ i, F i]
  have hy2 : MemLp yh 2 P := hY.condExp
  refine ⟨fun Z hZ hZ2 => ?_, fun g hg hg2 => integral_mul_residual_eq_zero hJ hY hg hg2,
    fun i j => ?_⟩
  · have h := pythagoras hJ hY hZ hZ2
    refine ⟨h, ?_⟩
    rw [h]
    exact le_add_of_nonneg_left (integral_nonneg fun x => sq_nonneg _)
  · have hb : ∀ k, StronglyMeasurable[⨆ i, F i] (P[Y | F k]) := fun k =>
      stronglyMeasurable_condExp.mono (le_iSup F k)
    exact cross_moment hJ hY (hb i) hY.condExp (hb j) hY.condExp

/-- **B.1.23 (iii).** A common upstream `H ⊇ F_i` for every `i`: every
`J`-measurable aggregate `Z ∈ L²` has `E[(Z - Y)²] ≥ R_H`, whatever the number
of agents, and `R_H > 0` iff `Y` does not agree a.s. with an `H`-measurable
function. -/
-- claim: lucidity:b1.shared-floor.upstream
theorem sharedFloor_upstream (hH : H ≤ mΩ) (hFH : ∀ i, F i ≤ H)
    {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    (∀ Z : Ω → ℝ, StronglyMeasurable[⨆ i, F i] Z → MemLp Z 2 P →
      ∫ x, (Y x - P[Y | H] x) ^ 2 ∂P ≤ ∫ x, (Z x - Y x) ^ 2 ∂P) ∧
    (0 < ∫ x, (Y x - P[Y | H] x) ^ 2 ∂P ↔ ¬ ∃ g, StronglyMeasurable[H] g ∧ Y =ᵐ[P] g) := by
  refine ⟨fun Z hZ hZ2 => ?_, ?_⟩
  · have hZH : StronglyMeasurable[H] Z := hZ.mono (iSup_le hFH)
    rw [pythagoras hH hY hZH hZ2]
    exact le_add_of_nonneg_left (integral_nonneg fun x => sq_nonneg _)
  · rw [← residual_eq_zero_iff hH hY]
    exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _)
      (Ne.symm h)⟩

/-- **B.1.23 (iv).** Shared knowledge makes no shared bias: for `S ≤ F_i`,
`E[b_i - Y | S] = 0` almost surely. -/
-- claim: lucidity:b1.shared-floor.no-bias
theorem sharedFloor_noBias (hF : ∀ i, F i ≤ mΩ) (i : ι) (hS : S ≤ F i) {Y : Ω → ℝ}
    (hY : Integrable Y P) :
    P[fun x => P[Y | F i] x - Y x | S] =ᵐ[P] 0 := by
  have h1 := condExp_sub (m := S) (μ := P) (integrable_condExp (m := F i) (f := Y)) hY
  have h2 : P[P[Y | F i] | S] =ᵐ[P] P[Y | S] := condExp_condExp_of_le hS (hF i)
  filter_upwards [h1, h2] with x a b
  simp only [Pi.zero_apply]
  rw [show (fun x => P[Y | F i] x - Y x) = P[Y | F i] - Y from rfl, a, Pi.sub_apply, b,
    sub_self]

/-- Conditional expectations w.r.t. algebras that agree modulo `P` coincide a.s.:
if `m₁ ≤ m₂` and `m₂ ≤ m₁` modulo `P`, then `E[Y | m₂] = E[Y | m₁]` a.s. -/
lemma condExp_ae_eq_of_aeLe (h₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ)
    (hle : AEle m₂ m₁ P) {Y : Ω → ℝ} (hY : Integrable Y P) :
    P[Y | m₂] =ᵐ[P] P[Y | m₁] := by
  have hm₁ : m₁ ≤ mΩ := h₁₂.trans hm₂
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm₂ hY
    (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
    (stronglyMeasurable_condExp.mono h₁₂).aestronglyMeasurable).symm
  obtain ⟨t, ht, h0⟩ := hle s hs
  have hst : s =ᵐ[P] t := measure_symmDiff_eq_zero_iff.1 h0
  rw [setIntegral_congr_set hst, setIntegral_condExp hm₁ hY ht, ← setIntegral_congr_set hst]

/-- **B.1.23 (v).** The gain from aggregation:
`E[(b_1 - Y)²] - R_J = E[(b_1 - ŷ)²]`; it is zero iff `b_1 = ŷ` a.s.; and it is
zero when every `F_i` lies in `F_{i₀}` modulo `P` (in particular when all the
`F_i` agree modulo `P`). -/
-- claim: lucidity:b1.shared-floor.gain
theorem sharedFloor_gain (hF : ∀ i, F i ≤ mΩ) (i₀ : ι) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    (∫ x, (P[Y | F i₀] x - Y x) ^ 2 ∂P) - ∫ x, (Y x - P[Y | ⨆ i, F i] x) ^ 2 ∂P =
      ∫ x, (P[Y | F i₀] x - P[Y | ⨆ i, F i] x) ^ 2 ∂P ∧
    (∫ x, (P[Y | F i₀] x - P[Y | ⨆ i, F i] x) ^ 2 ∂P = 0 ↔
      P[Y | F i₀] =ᵐ[P] P[Y | ⨆ i, F i]) ∧
    ((∀ i, AEle (F i) (F i₀) P) →
      ∫ x, (P[Y | F i₀] x - P[Y | ⨆ i, F i] x) ^ 2 ∂P = 0) := by
  have hJ : (⨆ i, F i) ≤ mΩ := iSup_le hF
  have hb : StronglyMeasurable[⨆ i, F i] (P[Y | F i₀]) :=
    stronglyMeasurable_condExp.mono (le_iSup F i₀)
  have hd : MemLp (fun x => P[Y | F i₀] x - P[Y | ⨆ i, F i] x) 2 P :=
    hY.condExp.sub hY.condExp
  have hzero : ∫ x, (P[Y | F i₀] x - P[Y | ⨆ i, F i] x) ^ 2 ∂P = 0 ↔
      P[Y | F i₀] =ᵐ[P] P[Y | ⨆ i, F i] := by
    rw [integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hd.integrable_sq]
    constructor
    · intro h; filter_upwards [h] with x hx
      simpa [sub_eq_zero] using hx
    · intro h; filter_upwards [h] with x hx
      simp [hx]
  refine ⟨?_, hzero, fun hall => hzero.2 ?_⟩
  · rw [pythagoras hJ hY hb hY.condExp]; ring
  · have hle : AEle (⨆ i, F i) (F i₀) P :=
      (aeLe_iff_le_aeClosure P).2 (iSup_le fun i => (aeLe_iff_le_aeClosure P).1 (hall i))
    exact (condExp_ae_eq_of_aeLe (le_iSup F i₀) hJ hle (hY.integrable one_le_two)).symm

/-- A detection gap is zero iff the indicator agrees a.s. with an
`m`-measurable function. -/
lemma gap_eq_zero_iff_indicator (hm : m₁ ≤ mΩ) {C : Set Ω}
    (hC : MeasurableSet C) :
    gap m₁ P C = 0 ↔ ∃ g, StronglyMeasurable[m₁] g ∧ C.indicator (fun _ => (1 : ℝ)) =ᵐ[P] g := by
  constructor
  · intro h
    obtain ⟨B, hB, h0⟩ := ((gap_eq_zero_iff (P := P) hm hC).1).1 h
    refine ⟨B.indicator (fun _ => (1 : ℝ)), stronglyMeasurable_const.indicator hB, ?_⟩
    exact indicator_ae_eq_of_ae_eq_set (measure_symmDiff_eq_zero_iff.1 h0).symm
  · rintro ⟨g, hg, hCg⟩
    have hB : MeasurableSet[m₁] {x | 1 / 2 < g x} := hg.measurable measurableSet_Ioi
    refine le_antisymm ((gap_le hB).trans (le_of_eq ?_)) (gap_nonneg _ _ _)
    rw [measureReal_def, measure_symmDiff_eq_zero_iff.2]; · simp
    filter_upwards [hCg] with x hx
    show (x ∈ {x | 1 / 2 < g x}) = (x ∈ C)
    by_cases hxC : x ∈ C <;> simp only [hxC, indicator_of_mem, indicator_of_notMem,
      not_false_eq_true] at hx <;> simp only [mem_setOf_eq, ← hx, hxC, eq_iff_iff, iff_true,
      iff_false, not_lt] <;> norm_num

/-- With `Y = 1_S`: `R_H > 0` iff `d_H(S) > 0` (used by PMT28(d), C-PMT28.1). -/
lemma residual_indicator_pos_iff (hH : H ≤ mΩ) {S : Set Ω} (hS : MeasurableSet S) :
    0 < ∫ x, (S.indicator (fun _ => (1 : ℝ)) x -
      P[S.indicator (fun _ => (1 : ℝ)) | H] x) ^ 2 ∂P ↔ 0 < gap H P S := by
  have hY : MemLp (S.indicator (fun _ => (1 : ℝ))) 2 P :=
    (memLp_const (1 : ℝ)).indicator hS
  have hpos : (0 < ∫ x, (S.indicator (fun _ => (1 : ℝ)) x -
      P[S.indicator (fun _ => (1 : ℝ)) | H] x) ^ 2 ∂P) ↔
      ¬ (∫ x, (S.indicator (fun _ => (1 : ℝ)) x -
      P[S.indicator (fun _ => (1 : ℝ)) | H] x) ^ 2 ∂P = 0) :=
    ⟨fun h => h.ne', fun h => lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _) (Ne.symm h)⟩
  rw [hpos, residual_eq_zero_iff hH hY, ← gap_eq_zero_iff_indicator hH hS]
  exact ⟨fun h => lt_of_le_of_ne (gap_nonneg _ _ _) (Ne.symm h), fun h => h.ne'⟩

/-! ## B.1.24 · `L²` share -/

/-- The share of `X` that `m` can account for: `Var(E[X | m]) / Var X`. -/
noncomputable def l2Share (m : MeasurableSpace Ω) {_ : MeasurableSpace Ω} (P : Measure Ω)
    (X : Ω → ℝ) : ℝ :=
  ProbabilityTheory.variance (P[X | m]) P / ProbabilityTheory.variance X P

/-- `Var X = Var(E[X | m]) + E[(X - E[X | m])²]`. -/
lemma variance_decomp (hm : m₁ ≤ mΩ) {X : Ω → ℝ} (hX : MemLp X 2 P) :
    ProbabilityTheory.variance X P = ProbabilityTheory.variance (P[X | m₁]) P +
      ∫ x, (X x - P[X | m₁] x) ^ 2 ∂P := by
  have h := pythagoras hm hX (stronglyMeasurable_const (b := ∫ x, X x ∂P)) (memLp_const _)
  rw [ProbabilityTheory.variance_eq_integral hX.aestronglyMeasurable.aemeasurable,
    ProbabilityTheory.variance_eq_integral
      (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable.aemeasurable,
    integral_condExp hm]
  have e1 : ∫ x, (X x - ∫ y, X y ∂P) ^ 2 ∂P = ∫ x, ((∫ y, X y ∂P) - X x) ^ 2 ∂P := by
    congr 1; ext x; ring
  have e2 : ∫ x, (P[X | m₁] x - ∫ y, X y ∂P) ^ 2 ∂P =
      ∫ x, ((∫ y, X y ∂P) - P[X | m₁] x) ^ 2 ∂P := by
    congr 1; ext x; ring
  rw [e1, e2, h]

/-- **B.1.24 (i)-(ii).** For `Var X > 0`: `s_m(X) ∈ [0,1]`; `s_m(X) = 1` iff `X`
agrees a.s. with an `m`-measurable function; and `m₁ ≤ m₂ → s_{m₁} ≤ s_{m₂}`. -/
-- claim: lucidity:b1.l2-share.basic
theorem l2Share_basic (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) {X : Ω → ℝ} (hX : MemLp X 2 P)
    (hV : 0 < ProbabilityTheory.variance X P) :
    (0 ≤ l2Share m₁ P X ∧ l2Share m₁ P X ≤ 1) ∧
    (l2Share m₁ P X = 1 ↔ ∃ g, StronglyMeasurable[m₁] g ∧ X =ᵐ[P] g) ∧
    (m₁ ≤ m₂ → l2Share m₁ P X ≤ l2Share m₂ P X) := by
  have d1 := variance_decomp hm₁ hX
  have d2 := variance_decomp hm₂ hX
  have R1 : 0 ≤ ∫ x, (X x - P[X | m₁] x) ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
  have V1 := ProbabilityTheory.variance_nonneg (P[X | m₁]) P
  unfold l2Share
  refine ⟨⟨div_nonneg V1 hV.le, (div_le_one hV).2 (by linarith)⟩, ?_, fun h12 => ?_⟩
  · rw [div_eq_one_iff_eq hV.ne', ← residual_eq_zero_iff hm₁ hX]
    constructor <;> intro h <;> linarith
  · -- the residual shrinks on the larger algebra
    have hZ : StronglyMeasurable[m₂] (P[X | m₁]) := stronglyMeasurable_condExp.mono h12
    have hp := pythagoras hm₂ hX hZ hX.condExp
    have e : ∫ x, (P[X | m₁] x - X x) ^ 2 ∂P = ∫ x, (X x - P[X | m₁] x) ^ 2 ∂P := by
      congr 1; ext x; ring
    have hR : ∫ x, (X x - P[X | m₂] x) ^ 2 ∂P ≤ ∫ x, (X x - P[X | m₁] x) ^ 2 ∂P := by
      rw [← e, hp]; exact le_add_of_nonneg_left (integral_nonneg fun x => sq_nonneg _)
    exact div_le_div_of_nonneg_right (by linarith) hV.le

/-- **B.1.24 (iii), existence part.** Under Assumption B.1.17 (some event has a
positive detection gap) there is `X ∈ L²` with `Var X > 0` and `s_m(X) = 0`
(namely `X = 1_C - P(C | m)`); a fortiori some `X` has `s_m(X) < 1`. -/
-- claim: lucidity:b1.l2-share.exists
theorem l2Share_exists_zero (hm : m₁ ≤ mΩ) {C : Set Ω} (hC : MeasurableSet C)
    (hd : 0 < gap m₁ P C) :
    ∃ X : Ω → ℝ, MemLp X 2 P ∧ 0 < ProbabilityTheory.variance X P ∧ l2Share m₁ P X = 0 := by
  set I := C.indicator (fun _ => (1 : ℝ))
  set p := P[I | m₁]
  have hI : MemLp I 2 P := (memLp_const (1 : ℝ)).indicator hC
  have hp : MemLp p 2 P := hI.condExp
  refine ⟨fun x => I x - p x, hI.sub hp, ?_, ?_⟩
  · have hX : MemLp (fun x => I x - p x) 2 P := hI.sub hp
    rw [variance_decomp hm hX]
    have hzero : P[fun x => I x - p x | m₁] =ᵐ[P] 0 := by
      have h1 := condExp_sub (m := m₁) (μ := P) (hI.integrable one_le_two)
        (hp.integrable one_le_two)
      have h2 : P[p | m₁] = p :=
        condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp (hp.integrable one_le_two)
      filter_upwards [h1] with x hx
      rw [show (fun x => I x - p x) = I - p from rfl, hx, Pi.sub_apply, h2, sub_self]; rfl
    rw [ProbabilityTheory.variance_congr hzero, ProbabilityTheory.variance_zero, zero_add]
    refine lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _) (fun h => ?_)
    obtain ⟨g, hg, hXg⟩ := (residual_eq_zero_iff hm hX).1 h.symm
    have : gap m₁ P C = 0 := by
      refine (gap_eq_zero_iff_indicator hm hC).2 ⟨fun x => g x + p x,
        hg.add stronglyMeasurable_condExp, ?_⟩
      filter_upwards [hXg] with x hx
      have hx' : I x - p x = g x := hx
      show I x = g x + p x
      linarith
    exact hd.ne' this
  · unfold l2Share
    have hzero : P[fun x => I x - p x | m₁] =ᵐ[P] 0 := by
      have h1 := condExp_sub (m := m₁) (μ := P) (hI.integrable one_le_two)
        (hp.integrable one_le_two)
      have h2 : P[p | m₁] = p :=
        condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp (hp.integrable one_le_two)
      filter_upwards [h1] with x hx
      rw [show (fun x => I x - p x) = I - p from rfl, hx, Pi.sub_apply, h2, sub_self]; rfl
    rw [ProbabilityTheory.variance_congr hzero, ProbabilityTheory.variance_zero, zero_div]

end SharedFloor

/-! ## B.1.21 · Complementary visibility -/

section Complementary

variable {Ω : Type*} {Fa Fb : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **B.1.21 (i).** Nested views add nothing: if `F_b ⊆ F_a` modulo `P`, then
`F_a ∨ F_b` agrees with `F_a` modulo `P`, and `d_{F_a ∨ F_b}(C) = d_a(C)` for
every `C`. -/
-- claim: lucidity:b1.complementary.nested
theorem complementary_nested (hle : AEle Fb Fa P) :
    AEle (Fa ⊔ Fb) Fa P ∧ (Fa ≤ Fa ⊔ Fb) ∧ ∀ C : Set Ω, gap (Fa ⊔ Fb) P C = gap Fa P C := by
  have hJ : AEle (Fa ⊔ Fb) Fa P :=
    (aeLe_iff_le_aeClosure P).2 (sup_le (le_aeClosure Fa P) ((aeLe_iff_le_aeClosure P).1 hle))
  refine ⟨hJ, le_sup_left, fun C => le_antisymm (gap_anti le_sup_left P C) ?_⟩
  refine le_csInf (errSet_nonempty _ P C) ?_
  rintro _ ⟨B, hB, rfl⟩
  obtain ⟨B', hB', h0⟩ := hJ B hB
  have h1 : P.real (B' ∆ C) ≤ P.real (B' ∆ B) + P.real (B ∆ C) := measureReal_symmDiff_le _
  have h2 : P.real (B' ∆ B) = 0 := by rw [symmDiff_comm, measureReal_def, h0]; simp
  exact (gap_le hB').trans (by linarith)

/-- **B.1.21 (ii).** Non-nested views jointly reach past their union: for
`B_a ∈ F_a \ F_b` and `B_b ∈ F_b \ F_a`, `B_a ∆ B_b` lies in `F_a ∨ F_b` and in
neither `F_a` nor `F_b`; so `F_a ∪ F_b` is not a σ-algebra. -/
-- claim: lucidity:b1.complementary.join
theorem complementary_join {Ba Bb : Set Ω} (ha : MeasurableSet[Fa] Ba) (ha' : ¬ MeasurableSet[Fb] Ba)
    (hb : MeasurableSet[Fb] Bb) (hb' : ¬ MeasurableSet[Fa] Bb) :
    MeasurableSet[Fa ⊔ Fb] (Ba ∆ Bb) ∧ ¬ MeasurableSet[Fa] (Ba ∆ Bb) ∧
      ¬ MeasurableSet[Fb] (Ba ∆ Bb) := by
  refine ⟨(le_sup_left (b := Fb) _ ha).symmDiff (le_sup_right (a := Fa) _ hb), fun h => ?_,
    fun h => ?_⟩
  · apply hb'
    have := ha.symmDiff h
    rwa [symmDiff_symmDiff_cancel_left] at this
  · apply ha'
    have := h.symmDiff hb
    rwa [symmDiff_symmDiff_cancel_right] at this

end Complementary

section Jaccard

variable {K : Type*} [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K]

lemma measurableSet_of_countable (s : Set K) : MeasurableSet s := s.to_countable.measurableSet

/-- **B.1.21 (iii), arithmetic.** For a finite weight `μ_G` on a countable test
family, with `An = μ_G(G_a ∩ G_b)/μ_G(G_a ∪ G_b)` and `μ_G(G_a ∪ G_b) > 0`:
`μ_G(G_b \ G_a) ≤ (1 - An) μ_G(G_a ∪ G_b)`, with equality iff
`μ_G(G_a \ G_b) = 0`; and if every point has positive weight, `An = 1` forces
`G_a = G_b`. -/
-- claim: lucidity:b1.complementary.signature-bound
theorem complementary_signature (μG : Measure K) [IsFiniteMeasure μG] (Ga Gb : Set K)
    (hpos : 0 < μG.real (Ga ∪ Gb)) :
    let An := μG.real (Ga ∩ Gb) / μG.real (Ga ∪ Gb)
    μG.real (Gb \ Ga) ≤ (1 - An) * μG.real (Ga ∪ Gb) ∧
    (μG.real (Gb \ Ga) = (1 - An) * μG.real (Ga ∪ Gb) ↔ μG.real (Ga \ Gb) = 0) ∧
    ((∀ k, 0 < μG {k}) → An = 1 → Ga = Gb) := by
  intro An
  have hm := measurableSet_of_countable (K := K)
  have key : (1 - An) * μG.real (Ga ∪ Gb) = μG.real (Ga \ Gb) + μG.real (Gb \ Ga) := by
    have e1 : (1 - An) * μG.real (Ga ∪ Gb) = μG.real (Ga ∪ Gb) - μG.real (Ga ∩ Gb) := by
      simp only [An]; field_simp
    have u1 : μG.real (Ga ∪ Gb) = μG.real (Ga \ Gb) + μG.real Gb := by
      rw [← measureReal_union (disjoint_sdiff_left) (hm _), diff_union_self]
    have u2 : μG.real Gb = μG.real (Gb \ Ga) + μG.real (Ga ∩ Gb) := by
      rw [inter_comm, ← measureReal_union (disjoint_sdiff_inter) (hm _), diff_union_inter]
    rw [e1]; linarith
  have n1 : 0 ≤ μG.real (Ga \ Gb) := measureReal_nonneg
  refine ⟨by rw [key]; linarith, by rw [key]; constructor <;> intro h <;> linarith,
    fun hfull hAn => ?_⟩
  have h0 : μG.real (Ga \ Gb) + μG.real (Gb \ Ga) = 0 := by
    rw [← key, hAn, sub_self, zero_mul]
  have z1 : μG (Ga \ Gb) = 0 := by
    rw [← measureReal_eq_zero_iff]; linarith [measureReal_nonneg (μ := μG) (s := Gb \ Ga)]
  have z2 : μG (Gb \ Ga) = 0 := by
    rw [← measureReal_eq_zero_iff]; linarith [measureReal_nonneg (μ := μG) (s := Gb \ Ga)]
  have empty : ∀ s : Set K, μG s = 0 → s = ∅ := fun s hs => by
    by_contra hne
    obtain ⟨k, hk⟩ := nonempty_iff_ne_empty.2 hne
    exact (hfull k).ne' (measure_mono_null (singleton_subset_iff.2 hk) hs)
  exact Subset.antisymm (diff_eq_empty.1 (empty _ z1)) (diff_eq_empty.1 (empty _ z2))

end Jaccard

/-- Agreement modulo `P` is transitive. -/
lemma AEle.trans {Ω : Type*} {m₁ m₂ m₃ : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    (h₁ : AEle m₁ m₂ P) (h₂ : AEle m₂ m₃ P) : AEle m₁ m₃ P := by
  intro D hD
  obtain ⟨D', hD', e1⟩ := h₁ D hD
  obtain ⟨D'', hD'', e2⟩ := h₂ D' hD'
  exact ⟨D'', hD'', measure_mono_null (symmDiff_triangle D D' D'')
    (measure_union_null e1 e2)⟩

/-- **B.1.21 (iii), second half.** Under completeness of the signature for both
agents (`F_a` and `F_b` each agree modulo `P` with the σ-algebra generated by
their signature), equal signatures make `F_a = F_b` modulo `P`. Combined with
`complementary_signature` (full support, `An = 1` ⇒ equal signatures). -/
-- claim: lucidity:b1.complementary.complete
theorem complementary_complete {Ω K : Type*} {Fa Fb : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} (ev : K → Set Ω) (Ga Gb : Set K)
    (ca : AEle Fa (MeasurableSpace.generateFrom (ev '' Ga)) P ∧
      AEle (MeasurableSpace.generateFrom (ev '' Ga)) Fa P)
    (cb : AEle Fb (MeasurableSpace.generateFrom (ev '' Gb)) P ∧
      AEle (MeasurableSpace.generateFrom (ev '' Gb)) Fb P)
    (h : Ga = Gb) : AEle Fa Fb P ∧ AEle Fb Fa P := by
  subst h
  exact ⟨ca.1.trans cb.2, cb.1.trans ca.2⟩

/-! ## B.1.21 (iv) · Analogy does not bound the joint gain (counterexample) -/

section JointGain

/-- The σ-algebra of sets invariant under a map. -/
@[reducible] def invMS {Ω : Type*} (σ : Ω → Ω) : MeasurableSpace Ω where
  MeasurableSet' s := σ ⁻¹' s = s
  measurableSet_empty := rfl
  measurableSet_compl s h := by rw [preimage_compl, h]
  measurableSet_iUnion f h := by rw [preimage_iUnion]; exact iUnion_congr h

/-- If `σ` preserves `P`, fixes every event of `F` and sends `C` to `Cᶜ`, then
every event of `F` misses `C` with probability exactly `1/2`, so `d_F(C) = 1/2`. -/
lemma gap_eq_half_of_swap {Ω : Type*} {F : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hall : ∀ s : Set Ω, MeasurableSet s) (σ : Ω → Ω)
    (hP : ∀ s, P (σ ⁻¹' s) = P s) (hF : F ≤ invMS σ) {C : Set Ω} (hC : σ ⁻¹' C = Cᶜ) :
    gap F P C = 1 / 2 := by
  have half : ∀ B, MeasurableSet[F] B → P.real (B ∆ C) = 1 / 2 := by
    intro B hB
    have hBσ : σ ⁻¹' B = B := hF B hB
    have e : σ ⁻¹' (B ∆ C) = (B ∆ C)ᶜ := by
      rw [preimage_symmDiff, hBσ, hC]
      ext x; simp only [mem_symmDiff, mem_compl_iff]; tauto
    have h1 : P.real (B ∆ C) = P.real ((B ∆ C)ᶜ) := by
      rw [measureReal_def, measureReal_def, ← hP, e]
    have h2 : P.real ((B ∆ C)ᶜ) = 1 - P.real (B ∆ C) := by
      rw [measureReal_compl (hall _), probReal_univ]
    linarith
  have h0 := gap_le (P := P) (C := C) (@MeasurableSet.empty _ F)
  rw [half ∅ (@MeasurableSet.empty _ F)] at h0
  refine le_antisymm h0 (le_csInf (errSet_nonempty F P C) ?_)
  rintro _ ⟨B, hB, rfl⟩
  exact (half B hB).ge

end JointGain

lemma gap_self_zero {Ω : Type*} {F : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Set Ω} (hB : MeasurableSet[F] B) : gap F P B = 0 :=
  le_antisymm ((gap_le hB).trans (by simp)) (gap_nonneg _ _ _)

namespace JointGain

/-- `0 ↔ 1`, `2 ↔ 3` (the book's `1 ↔ 2`, `3 ↔ 4`). -/
def swapA : Fin 4 → Fin 4 := ![1, 0, 3, 2]
/-- `0 ↔ 2`, `1 ↔ 3`. -/
def swapB : Fin 4 → Fin 4 := ![2, 3, 0, 1]

variable (n : ℕ)

/-- `Ω = {0,1,2,3} × {0, …, n+1}` (the book's `N = n + 2 ≥ 2`). -/
abbrev Ω₀ := Fin 4 × Fin (n + 2)

/-- `B_a = {0,1} × [N]`, `B_b = {0,2} × [N]`, `C = {0,3} × [N]`. -/
def Ba : Set (Ω₀ n) := Prod.fst ⁻¹' {0, 1}
def Bb : Set (Ω₀ n) := Prod.fst ⁻¹' {0, 2}
def Cc : Set (Ω₀ n) := Prod.fst ⁻¹' {0, 3}

/-- `F_a = σ(S ∪ {B_a})`, `F_b = σ(S ∪ {B_b})`, `S` generated by the second coordinate. -/
@[reducible] def Fa : MeasurableSpace (Ω₀ n) :=
  MeasurableSpace.comap Prod.snd ⊤ ⊔ MeasurableSpace.generateFrom {Ba n}
@[reducible] def Fb : MeasurableSpace (Ω₀ n) :=
  MeasurableSpace.comap Prod.snd ⊤ ⊔ MeasurableSpace.generateFrom {Bb n}

/-- Uniform `P`. -/
noncomputable def P₀ : Measure (Ω₀ n) := (PMF.uniformOfFintype (Ω₀ n)).toMeasure

instance : IsProbabilityMeasure (P₀ n) := by unfold P₀; infer_instance

/-- Test family: the `N` cylinders `[4] × {j}`, then `B_a`, `B_b`. -/
def ev : Fin (n + 2) ⊕ Bool → Set (Ω₀ n)
  | Sum.inl j => Prod.snd ⁻¹' {j}
  | Sum.inr false => Ba n
  | Sum.inr true => Bb n

lemma hall (s : Set (Ω₀ n)) : MeasurableSet s := s.toFinite.measurableSet

lemma P₀_invariant (σ : Ω₀ n → Ω₀ n) (hσ : Function.Involutive σ) (s : Set (Ω₀ n)) :
    P₀ n (σ ⁻¹' s) = P₀ n s := by
  unfold P₀
  rw [PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype]
  have : ∀ x, (σ ⁻¹' s).indicator (PMF.uniformOfFintype (Ω₀ n)) x =
      s.indicator (PMF.uniformOfFintype (Ω₀ n)) (hσ.toPerm σ x) := fun x => by
    simp only [Function.Involutive.coe_toPerm, indicator, PMF.uniformOfFintype_apply]
    by_cases h : σ x ∈ s <;> simp [h]
  simp_rw [this]
  exact Equiv.sum_comp (hσ.toPerm σ) _

def σa : Ω₀ n → Ω₀ n := fun ω => (swapA ω.1, ω.2)
def σb : Ω₀ n → Ω₀ n := fun ω => (swapB ω.1, ω.2)

lemma σa_inv : Function.Involutive (σa n) := fun ⟨x, j⟩ => by
  fin_cases x <;> rfl
lemma σb_inv : Function.Involutive (σb n) := fun ⟨x, j⟩ => by
  fin_cases x <;> rfl

lemma comap_le_inv (σ : Ω₀ n → Ω₀ n) (hσ : ∀ ω, (σ ω).2 = ω.2) :
    MeasurableSpace.comap Prod.snd ⊤ ≤ invMS σ := by
  rintro _ ⟨t, -, rfl⟩
  ext ω; simp only [mem_preimage, hσ]

lemma Fa_le : Fa n ≤ invMS (σa n) := by
  refine sup_le (comap_le_inv n _ fun _ => rfl) (MeasurableSpace.generateFrom_le ?_)
  intro t ht
  rw [mem_singleton_iff.1 ht]
  ext ⟨x, j⟩; fin_cases x <;> simp [σa, Ba, swapA]

lemma Fb_le : Fb n ≤ invMS (σb n) := by
  refine sup_le (comap_le_inv n _ fun _ => rfl) (MeasurableSpace.generateFrom_le ?_)
  intro t ht
  rw [mem_singleton_iff.1 ht]
  ext ⟨x, j⟩; fin_cases x <;> simp [σb, Bb, swapB]


lemma gapA_C : gap (Fa n) (P₀ n) (Cc n) = 1 / 2 :=
  gap_eq_half_of_swap (hall n) (σa n) (P₀_invariant n _ (σa_inv n)) (Fa_le n)
    (by ext ⟨x, j⟩; fin_cases x <;> simp [σa, Cc, swapA])
lemma gapB_C : gap (Fb n) (P₀ n) (Cc n) = 1 / 2 :=
  gap_eq_half_of_swap (hall n) (σb n) (P₀_invariant n _ (σb_inv n)) (Fb_le n)
    (by ext ⟨x, j⟩; fin_cases x <;> simp [σb, Cc, swapB])
lemma gapA_Bb : gap (Fa n) (P₀ n) (Bb n) = 1 / 2 :=
  gap_eq_half_of_swap (hall n) (σa n) (P₀_invariant n _ (σa_inv n)) (Fa_le n)
    (by ext ⟨x, j⟩; fin_cases x <;> simp [σa, Bb, swapA])
lemma gapB_Ba : gap (Fb n) (P₀ n) (Ba n) = 1 / 2 :=
  gap_eq_half_of_swap (hall n) (σb n) (P₀_invariant n _ (σb_inv n)) (Fb_le n)
    (by ext ⟨x, j⟩; fin_cases x <;> simp [σb, Ba, swapB])

lemma cyl_mem_a (j : Fin (n + 2)) : MeasurableSet[Fa n] (Prod.snd ⁻¹' {j}) :=
  le_sup_left (b := MeasurableSpace.generateFrom {Ba n}) _ ⟨{j}, trivial, rfl⟩
lemma cyl_mem_b (j : Fin (n + 2)) : MeasurableSet[Fb n] (Prod.snd ⁻¹' {j}) :=
  le_sup_left (b := MeasurableSpace.generateFrom {Bb n}) _ ⟨{j}, trivial, rfl⟩
lemma Ba_mem : MeasurableSet[Fa n] (Ba n) :=
  le_sup_right (a := MeasurableSpace.comap Prod.snd ⊤) _
    (MeasurableSpace.measurableSet_generateFrom (mem_singleton _))
lemma Bb_mem : MeasurableSet[Fb n] (Bb n) :=
  le_sup_right (a := MeasurableSpace.comap Prod.snd ⊤) _
    (MeasurableSpace.measurableSet_generateFrom (mem_singleton _))

lemma sigA : {k | gap (Fa n) (P₀ n) (ev n k) = 0} = {k | k ≠ Sum.inr true} := by
  ext k
  rcases k with j | b
  · simp only [mem_setOf_eq, ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
    exact gap_self_zero (cyl_mem_a n j)
  · cases b
    · simp only [mem_setOf_eq, ne_eq, Sum.inr.injEq, Bool.false_eq_true, not_false_eq_true,
        iff_true]
      exact gap_self_zero (Ba_mem n)
    · simp only [mem_setOf_eq, ne_eq, not_true_eq_false, iff_false]
      show ¬ gap (Fa n) (P₀ n) (Bb n) = 0
      rw [gapA_Bb]; norm_num

lemma sigB : {k | gap (Fb n) (P₀ n) (ev n k) = 0} = {k | k ≠ Sum.inr false} := by
  ext k
  rcases k with j | b
  · simp only [mem_setOf_eq, ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
    exact gap_self_zero (cyl_mem_b n j)
  · cases b
    · simp only [mem_setOf_eq, ne_eq, not_true_eq_false, iff_false]
      show ¬ gap (Fb n) (P₀ n) (Ba n) = 0
      rw [gapB_Ba]; norm_num
    · simp only [mem_setOf_eq, ne_eq, Sum.inr.injEq, Bool.true_eq_false, not_false_eq_true,
        iff_true]
      exact gap_self_zero (Bb_mem n)

end JointGain

/-- **B.1.21 (iv).** What the two see together is not bounded by analogy: for
every `ε > 0` there are agents `a`, `b` (accessible algebras `F_a`, `F_b` on a
finite uniform space), a countable test family of events (none `∅` or `Ω`)
with equal weights, and an event `C`, such that `An(a, b) > 1 - ε` for the
accessible signatures `G = {K : d(K) = 0}`, while `d_a(C) = d_b(C) = 1/2` and
`d_{F_a ∨ F_b}(C) = 0`. (The construction of the book: `N = n + 2` cylinders
plus `B_a`, `B_b`; `An = N/(N+2)`.) -/
-- claim: lucidity:b1.complementary.joint-unbounded
theorem complementary_joint_unbounded (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, (∀ k, JointGain.ev n k ≠ ∅ ∧ JointGain.ev n k ≠ univ) ∧
      1 - ε < (({k | gap (JointGain.Fa n) (JointGain.P₀ n) (JointGain.ev n k) = 0} ∩
          {k | gap (JointGain.Fb n) (JointGain.P₀ n) (JointGain.ev n k) = 0}).ncard : ℝ) /
        (({k | gap (JointGain.Fa n) (JointGain.P₀ n) (JointGain.ev n k) = 0} ∪
          {k | gap (JointGain.Fb n) (JointGain.P₀ n) (JointGain.ev n k) = 0}).ncard : ℝ) ∧
      gap (JointGain.Fa n) (JointGain.P₀ n) (JointGain.Cc n) = 1 / 2 ∧
      gap (JointGain.Fb n) (JointGain.P₀ n) (JointGain.Cc n) = 1 / 2 ∧
      gap (JointGain.Fa n ⊔ JointGain.Fb n) (JointGain.P₀ n) (JointGain.Cc n) = 0 := by
  open JointGain in
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  refine ⟨n, fun k => ?_, ?_, gapA_C n, gapB_C n, ?_⟩
  · rcases k with j | b
    · refine ⟨nonempty_iff_ne_empty.1 ⟨(0, j), rfl⟩, fun h => ?_⟩
      have : ((0 : Fin 4), (if j = 0 then 1 else 0 : Fin (n + 2))) ∈ ev n (Sum.inl j) :=
        h ▸ mem_univ _
      simp only [ev, mem_preimage, mem_singleton_iff] at this
      split_ifs at this with hj
      · rw [hj] at this; exact absurd this (by simp)
      · exact hj this.symm
    · cases b
      · refine ⟨nonempty_iff_ne_empty.1 ⟨(0, 0), by simp [ev, Ba]⟩, fun h => ?_⟩
        have : ((2 : Fin 4), (0 : Fin (n + 2))) ∈ ev n (Sum.inr false) := h ▸ mem_univ _
        simp [ev, Ba] at this
      · refine ⟨nonempty_iff_ne_empty.1 ⟨(0, 0), by simp [ev, Bb]⟩, fun h => ?_⟩
        have : ((1 : Fin 4), (0 : Fin (n + 2))) ∈ ev n (Sum.inr true) := h ▸ mem_univ _
        simp [ev, Bb] at this
  · rw [sigA, sigB]
    have hi : {k : Fin (n + 2) ⊕ Bool | k ≠ Sum.inr true} ∩ {k | k ≠ Sum.inr false} =
        range Sum.inl := by
      ext k; rcases k with j | b
      · simp
      · cases b <;> simp
    have hu : {k : Fin (n + 2) ⊕ Bool | k ≠ Sum.inr true} ∪ {k | k ≠ Sum.inr false} = univ := by
      ext k; rcases k with j | b
      · simp
      · cases b <;> simp
    rw [hi, hu, ncard_range_of_injective Sum.inl_injective, ncard_univ, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    push_cast
    have hpos : (0 : ℝ) < n + 2 + 2 := by positivity
    rw [lt_div_iff₀ hpos]
    have : 2 < ε * n := by rwa [div_lt_iff₀ hε, mul_comm] at hn
    nlinarith
  · refine le_antisymm ?_ (gap_nonneg _ _ _)
    have hC : JointGain.Cc n = (JointGain.Ba n ∆ JointGain.Bb n)ᶜ := by
      ext ⟨x, j⟩
      simp only [mem_compl_iff, mem_symmDiff, JointGain.Cc, JointGain.Ba, JointGain.Bb,
        mem_preimage, mem_insert_iff, mem_singleton_iff]
      fin_cases x <;> simp
    have hm : MeasurableSet[JointGain.Fa n ⊔ JointGain.Fb n] (JointGain.Cc n) := by
      rw [hC]
      exact ((le_sup_left (b := JointGain.Fb n) _ (JointGain.Ba_mem n)).symmDiff
        (le_sup_right (a := JointGain.Fa n) _ (JointGain.Bb_mem n))).compl
    exact le_of_eq (gap_self_zero hm)

end LucidoMath.Foundations.AccessibleAlgebra
