import Arctan.Tail
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Algebra.Module.LinearMap.FiniteRange

set_option autoImplicit false

open Filter
open scoped Topology ENNReal BigOperators

noncomputable section

namespace Arctan

/-- A coordinate projection on the counting-measure Hilbert space. -/
def siteProjection {ι : Type*} [DecidableEq ι] (i : ι) : HSpace ι →L[ℂ] HSpace ι :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ ℂ) 2 i).comp
    (lp.evalCLM ℂ (fun _ : ι ↦ ℂ) 2 i)

theorem siteProjection_apply {ι : Type*} [DecidableEq ι] (i j : ι) (f : HSpace ι) :
    siteProjection i f j = if j = i then f i else 0 := by
  change (lp.single 2 i (f i) : HSpace ι) j = _
  rw [lp.single_apply, Pi.single_apply]

theorem siteProjection_finite {ι : Type*} [DecidableEq ι] (i : ι) :
    (siteProjection i).toLinearMap.HasFiniteRange :=
  LinearMap.HasFiniteRange.of_finite_dom.comp_right _

theorem siteProjection_compact {ι : Type*} [DecidableEq ι] (i : ι) :
    IsCompactOperator (siteProjection i) :=
  (isCompactOperator_of_locallyCompactSpace_dom (lp.evalCLM ℂ (fun _ : ι ↦ ℂ) 2 i)).clm_comp
    (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ ℂ) 2 i)

/-- The restriction of a diagonal multiplier to finitely many coordinates. -/
def cutMultiplier {ι : Type*} [DecidableEq ι] (a : ι → ℂ) (s : Finset ι) :
    HSpace ι →L[ℂ] HSpace ι :=
  ∑ i ∈ s, a i • siteProjection i

theorem cutMultiplier_apply {ι : Type*} [DecidableEq ι] (a : ι → ℂ) (s : Finset ι)
    (f : HSpace ι) (i : ι) :
    cutMultiplier a s f i = if i ∈ s then a i * f i else 0 := by
  simp only [cutMultiplier, sum_apply, lp.coeFn_sum, Finset.sum_apply, smul_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, siteProjection_apply, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]

theorem cutMultiplier_finite {ι : Type*} [DecidableEq ι] (a : ι → ℂ) (s : Finset ι) :
    (cutMultiplier a s).toLinearMap.HasFiniteRange := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cutMultiplier]
  | @insert i s hi ih =>
    rw [cutMultiplier, Finset.sum_insert hi]
    exact ((siteProjection_finite i).smul (a i)).add ih

theorem cutMultiplier_compact {ι : Type*} [DecidableEq ι] (a : ι → ℂ) (s : Finset ι) :
    IsCompactOperator (cutMultiplier a s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cutMultiplier, isCompactOperator_zero]
  | @insert i s hi ih =>
    rw [cutMultiplier, Finset.sum_insert hi]
    exact ((siteProjection_compact i).smul (a i)).add ih

theorem norm_sub_cutMultiplier_le {ι : Type*} [DecidableEq ι] (a : ι → ℂ) (C : ℝ)
    (ha : ∀ i, ‖a i‖ ≤ C) (s : Finset ι) (ε : ℝ) (hε : 0 ≤ ε)
    (hs : ∀ i ∉ s, ‖a i‖ ≤ ε) :
    ‖multiplier a C ha - cutMultiplier a s‖ ≤ ε := by
  let b (i : ι) := if i ∈ s then 0 else a i
  have hb (i : ι) : ‖b i‖ ≤ ε := by
    by_cases hi : i ∈ s
    · simpa [b, hi] using hε
    · simpa [b, hi] using hs i hi
  have he : multiplier a C ha - cutMultiplier a s = multiplier b ε hb := by
    ext f i
    change ((multiplier a C ha - cutMultiplier a s) f) i = multiplier b ε hb f i
    simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply, multiplier_apply, cutMultiplier_apply, b]
    split <;> simp_all
  rw [he]
  exact multiplier_norm_le b ε hε hb

theorem exists_cutMultiplier_close {ι : Type*} [DecidableEq ι]
    (a : ι → ℂ) (C : ℝ) (ha : ∀ i, ‖a i‖ ≤ C)
    (h : Tendsto a cofinite (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset ι, ‖multiplier a C ha - cutMultiplier a s‖ < ε := by
  classical
  have hp : ∀ᶠ i in cofinite, a i ∈ Metric.ball (0 : ℂ) (ε / 2) :=
    h.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  let s := (eventually_cofinite.mp hp).toFinset
  have hs (i : ι) (hi : i ∉ s) : ‖a i‖ ≤ ε / 2 := by
    have hi' : a i ∈ Metric.ball (0 : ℂ) (ε / 2) := by simpa [s] using hi
    exact (by simpa [Metric.mem_ball, dist_eq_norm] using hi' : ‖a i‖ < ε / 2).le
  exact ⟨s, (norm_sub_cutMultiplier_le a C ha s (ε / 2) (by positivity) hs).trans_lt (by linarith)⟩

/-- A diagonal tending to zero off finite sets is compact in operator norm. -/
theorem multiplier_compact {ι : Type*} (a : ι → ℂ) (C : ℝ) (ha : ∀ i, ‖a i‖ ≤ C)
    (h : Tendsto a cofinite (𝓝 0)) : IsCompactOperator (multiplier a C ha) := by
  classical
  have hm : multiplier a C ha ∈ closure
      {T : HSpace ι →L[ℂ] HSpace ι | IsCompactOperator T} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨s, hs⟩ := exists_cutMultiplier_close a C ha h ε hε
    exact ⟨cutMultiplier a s, cutMultiplier_compact a s, by simpa only [dist_eq_norm] using hs⟩
  rwa [isClosed_setOfPred_isCompactOperator.closure_eq] at hm

end Arctan
