import Arctan.FourierMoments
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Topology.ContinuousMap.Weierstrass

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology InnerProductSpace ContinuousFunctionalCalculus CStarAlgebra ENNReal Polynomial

noncomputable section

namespace Arctan

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

local instance {ι : Type*} :
    IsometricContinuousFunctionalCalculus ℝ (HSpace ι →L[ℂ] HSpace ι) IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus
local instance {ι : Type*} :
    ContinuousFunctionalCalculus ℝ (HSpace ι →L[ℂ] HSpace ι) IsSelfAdjoint :=
  IsometricContinuousFunctionalCalculus.toContinuousFunctionalCalculus

private theorem polynomial_diagonal_fourier_bridge (lam ξ : ℝ) (z : ℤ) (p : ℝ[X]) :
    (Polynomial.aeval (rotatedHamiltonian lam ξ) p
      (lp.single 2 (z, (0 : ℤ)) (1 : ℂ) : LatticeSpace)) (z, 0) =
      ∫ k : MomentumCircle,
        (Polynomial.aeval (circleHamiltonian lam ξ k) p (lp.single 2 z (1 : ℂ) : FiberSpace)) z
        ∂momentumMeasure := by
  classical
  simp_rw [Polynomial.aeval_eq_sum_range, sum_apply, smul_apply, lp.coeFn_sum,
    Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m _
    rw [diagonal_moments_fourier_bridge, integral_smul]
  · intro m _
    have hc := (circleHamiltonian_continuous lam ξ).pow m
    have he : Continuous (fun k : MomentumCircle ↦
        (((circleHamiltonian lam ξ k)^m) (lp.single 2 z (1 : ℂ) : FiberSpace)) z) := by
      exact (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 z).continuous.comp (hc.clm_apply continuous_const)
    exact (he.const_smul (p.coeff m)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem realSpectrum_subset_interval_of_norm {ι : Type*}
    (T : HSpace ι →L[ℂ] HSpace ι) (R : ℝ) (hR : ‖T‖ ≤ R) :
    spectrum ℝ T ⊆ Set.Icc (-R) R := by
  intro t ht
  have htc : (t : ℂ) ∈ spectrum ℂ T :=
    (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (A := HSpace ι →L[ℂ] HSpace ι)
      (a := T) (r := t)).mpr ht
  have hnorm₁ : ‖(1 : HSpace ι →L[ℂ] HSpace ι)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hb := (spectrum.norm_le_norm_mul_of_mem htc).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hnorm₁).trans hR)
  rw [Complex.norm_real, Real.norm_eq_abs] at hb
  exact abs_le.mp hb

private theorem coordinate_difference_le {ι : Type*} [DecidableEq ι]
    (B C : HSpace ι →L[ℂ] HSpace ι) (i : ι) :
    ‖B (lp.single 2 i (1 : ℂ)) i - C (lp.single 2 i (1 : ℂ)) i‖ ≤ ‖B - C‖ := by
  let x : HSpace ι := lp.single 2 i 1
  have hx : ‖x‖ = 1 := by
    change ‖(lp.single 2 i (1 : ℂ) : HSpace ι)‖ = 1
    rw [lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞)), norm_one]
  have hb := (B - C).le_opNorm x
  rw [hx, mul_one] at hb
  exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ((B - C) x) i).trans hb

private theorem cfc_polynomial_error_le {ι : Type*}
    (T : HSpace ι →L[ℂ] HSpace ι) (hT : IsSelfAdjoint T) (R ε : ℝ) (hε : 0 < ε)
    (hR : ‖T‖ ≤ R) (f : ℝ → ℝ) (hf : Continuous f) (p : ℝ[X])
    (hp : ∀ t ∈ Set.Icc (-R) R, |p.eval t - f t| < ε) :
    ‖Polynomial.aeval T p - cfc f T‖ ≤ ε := by
  rw [← cfc_polynomial p T hT, ← cfc_sub p.eval f T p.continuous.continuousOn hf.continuousOn]
  apply (norm_cfc_le_iff _ _ hε.le (p.continuous.sub hf).continuousOn hT).mpr
  intro t ht
  rw [Real.norm_eq_abs]
  exact (hp t (realSpectrum_subset_interval_of_norm T R hR ht)).le

theorem circle_cfc_continuous (lam ξ : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun k : MomentumCircle ↦ cfc f (circleHamiltonian lam ξ k)) := by
  obtain ⟨R, hR⟩ := (isCompact_univ.image (circleHamiltonian_continuous lam ξ).norm).bddAbove
  exact Continuous.cfc' isCompact_Icc f (circleHamiltonian_continuous lam ξ)
    (fun k ↦ realSpectrum_subset_interval_of_norm _ R (hR ⟨k, Set.mem_univ _, rfl⟩))
    hf.continuousOn (circleHamiltonian_selfAdjoint lam ξ)

/-- The physical diagonal matrix element of a continuous function of the
actual two-dimensional operator equals the integral of the corresponding
fiber diagonal matrix elements. -/
theorem diagonal_cfc_fourier_bridge (lam ξ : ℝ) (z : ℤ)
    (f : ℝ → ℝ) (hf : Continuous f) :
    cfc f (rotatedHamiltonian lam ξ) (lp.single 2 (z, (0 : ℤ)) (1 : ℂ) : LatticeSpace) (z, 0) =
      ∫ k : MomentumCircle, cfc f (circleHamiltonian lam ξ k) (lp.single 2 z (1 : ℂ) : FiberSpace) z
        ∂momentumMeasure := by
  classical
  let A := rotatedHamiltonian lam ξ
  let T := circleHamiltonian lam ξ
  let u : LatticeSpace := lp.single 2 (z, 0) 1
  let v : FiberSpace := lp.single 2 z 1
  obtain ⟨R₀, hR₀⟩ := (isCompact_univ.image (circleHamiltonian_continuous lam ξ).norm).bddAbove
  let R := max R₀ ‖A‖
  have hnormA : ‖A‖ ≤ R := le_max_right _ _
  have hnormT (k : MomentumCircle) : ‖T k‖ ≤ R :=
    (hR₀ ⟨k, Set.mem_univ _, rfl⟩).trans (le_max_left _ _)
  have hQ : Continuous (fun k : MomentumCircle ↦ cfc f (T k)) :=
    circle_cfc_continuous lam ξ f hf
  have hdiag : Continuous (fun k : MomentumCircle ↦ cfc f (T k) v z) :=
    (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 z).continuous.comp (hQ.clm_apply continuous_const)
  change cfc f A u (z, 0) = ∫ k : MomentumCircle, cfc f (T k) v z ∂momentumMeasure
  by_contra hn
  let ε := ‖cfc f A u (z, 0) - ∫ k : MomentumCircle, cfc f (T k) v z ∂momentumMeasure‖ / 3
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) (by norm_num)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R f hf.continuousOn ε hε
  let F (k : MomentumCircle) := Polynomial.aeval (T k) p v z
  let G (k : MomentumCircle) := cfc f (T k) v z
  have hF : Continuous F := by
    have hP : Continuous (fun k : MomentumCircle ↦ Polynomial.aeval (T k) p) :=
      p.continuous_aeval.comp (circleHamiltonian_continuous lam ξ)
    exact (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 z).continuous.comp (hP.clm_apply continuous_const)
  have huε : ‖Polynomial.aeval A p u (z, 0) - cfc f A u (z, 0)‖ ≤ ε :=
    (coordinate_difference_le (Polynomial.aeval A p) (cfc f A) (z, (0 : ℤ))).trans
      (cfc_polynomial_error_le A (rotatedHamiltonian_selfAdjoint lam ξ) R ε hε hnormA f hf p hp)
  have hvε (k : MomentumCircle) : ‖F k - G k‖ ≤ ε :=
    (coordinate_difference_le (Polynomial.aeval (T k) p) (cfc f (T k)) z).trans
      (cfc_polynomial_error_le (T k) (circleHamiltonian_selfAdjoint lam ξ k) R ε hε
        (hnormT k) f hf p hp)
  have hI : ‖(∫ k : MomentumCircle, F k ∂momentumMeasure) -
      ∫ k : MomentumCircle, G k ∂momentumMeasure‖ ≤ ε := by
    rw [← integral_sub
      (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hdiag.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hh := norm_integral_le_of_norm_le_const (μ := momentumMeasure)
      (f := fun k ↦ F k - G k) (ae_of_all _ hvε)
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one, G] using hh
  have heq : Polynomial.aeval A p u (z, 0) = ∫ k : MomentumCircle, F k ∂momentumMeasure :=
    polynomial_diagonal_fourier_bridge lam ξ z p
  have hfinal := dist_triangle (cfc f A u (z, 0))
    (Polynomial.aeval A p u (z, 0)) (∫ k : MomentumCircle, G k ∂momentumMeasure)
  simp only [dist_eq_norm] at hfinal
  rw [norm_sub_rev (cfc f A u (z, 0)) (Polynomial.aeval A p u (z, 0))] at hfinal
  have hsum := add_le_add huε (by rwa [heq] :
      ‖Polynomial.aeval A p u (z, 0) - ∫ k : MomentumCircle, G k ∂momentumMeasure‖ ≤ ε)
  have heps : ‖cfc f A u (z, 0) - ∫ k : MomentumCircle, G k ∂momentumMeasure‖ = 3 * ε := by
    dsimp [ε, G]
    ring
  linarith only [hε, heps, hfinal.trans hsum]

end Arctan
