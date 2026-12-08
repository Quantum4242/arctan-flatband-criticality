import Arctan.Compact
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

set_option autoImplicit false

open Filter
open scoped Topology

noncomputable section

namespace Arctan

abbrev FiberOp := FiberSpace →L[ℂ] FiberSpace

/-- The two limiting on-site values of the arctangent model. -/
def stepPotential (a : ℝ) (n : ℤ) : ℝ := if 0 ≤ n then a else -a

theorem potential_atBot (lam ξ : ℝ) (hξ : 0 < ξ) :
    Tendsto (potential lam ξ) atBot (𝓝 (-(lam * (Real.pi / 2)))) := by
  have h := ((potential_atTop lam ξ hξ).comp (tendsto_neg_atBot_atTop (G := ℤ))).neg
  simpa only [Function.comp_def, potential_neg, neg_neg] using h

theorem potential_difference_cofinite (lam ξ : ℝ) (hξ : 0 < ξ) :
    Tendsto (fun n : ℤ ↦ (↑(potential lam ξ n - stepPotential (lam * (Real.pi / 2)) n) : ℂ))
      cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨L, hL⟩ := eventually_atBot.mp
    (Metric.tendsto_nhds.mp (potential_atBot lam ξ hξ) ε hε)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (potential_atTop lam ξ hξ) ε hε)
  apply eventually_cofinite.mpr
  apply (Set.finite_Icc (min L (-1)) (max R 0)).subset
  intro n hn
  by_contra hn'
  simp only [Set.mem_Icc, not_and_or, not_le] at hn'
  rcases hn' with hlo | hhi
  · have hn₀ : ¬ 0 ≤ n := by omega
    have h := hL n (by omega)
    apply hn
    simpa only [stepPotential, ite_eq_right hn₀, dist_eq_norm, sub_zero,
      Complex.norm_real, Real.norm_eq_abs] using h
  · have hn₀ : 0 ≤ n := by omega
    have h := hR n (by omega)
    apply hn
    simpa only [stepPotential, ite_eq_left hn₀, dist_eq_norm, sub_zero,
      Complex.norm_real, Real.norm_eq_abs] using h

private theorem stepPotential_bound (a : ℝ) (n : ℤ) : |stepPotential a n| = |a| := by
  unfold stepPotential
  split <;> simp

def defectDiagonal (lam ξ : ℝ) : FiberOp :=
  multiplier (fun n ↦ (↑(potential lam ξ n - stepPotential (lam * (Real.pi / 2)) n) : ℂ))
    (2 * (|lam| * (Real.pi / 2))) (by
      intro n
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ |potential lam ξ n| + |stepPotential (lam * (Real.pi / 2)) n| := abs_sub _ _
        _ ≤ _ := by
          rw [stepPotential_bound, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)]
          linarith [abs_potential_le lam ξ n])

theorem defectDiagonal_compact (lam ξ : ℝ) (hξ : 0 < ξ) :
    IsCompactOperator (defectDiagonal lam ξ) :=
  multiplier_compact _ _ _ (potential_difference_cofinite lam ξ hξ)

theorem isFredholm_of_unit (A : FiberOp) (hA : IsUnit A) : A.IsFredholm := by
  obtain ⟨u, rfl⟩ := hA
  exact (ContinuousLinearEquiv.ofUnit u).isFredholm

private theorem invertible_add_small (A K : FiberOp) (u : FiberOpˣ) (hu : ↑u = A)
    (hK : ‖(↑u⁻¹ : FiberOp) * K‖ < 1) : IsUnit (A + K) := by
  have h := isUnit_one_sub_of_norm_lt_one
    (show ‖-((↑u⁻¹ : FiberOp) * K)‖ < 1 by simpa only [norm_neg] using hK)
  have hprod := u.isUnit.mul h
  rw [sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul, hu] at hprod
  exact hprod

private theorem fredholm_add_vanishing_diagonal (A : FiberOp) (hA : IsUnit A)
    (a : ℤ → ℂ) (C : ℝ) (ha : ∀ n, ‖a n‖ ≤ C) (h : Tendsto a cofinite (𝓝 0)) :
    (A + multiplier a C ha).IsFredholm := by
  obtain ⟨u, hu⟩ := hA
  let ε := (‖(↑u⁻¹ : FiberOp)‖ + 1)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨s, hs⟩ := exists_cutMultiplier_close a C ha h ε hε
  let D := cutMultiplier a s
  let K := multiplier a C ha - D
  have hs' : ‖K‖ < ε := hs
  have hsmall : ‖(↑u⁻¹ : FiberOp) * K‖ < 1 := by
    apply (norm_mul_le _ _).trans_lt
    calc
      _ ≤ ‖(↑u⁻¹ : FiberOp)‖ * ε :=
        mul_le_mul_of_nonneg_left hs'.le (norm_nonneg _)
      _ < 1 := by
        dsimp only [ε]
        rw [← div_eq_mul_inv, div_lt_one (by positivity)]
        linarith
  have hF := isFredholm_of_unit _ (invertible_add_small A K u hu hsmall)
  have hresult := hF.add_hasFiniteRange (cutMultiplier_finite a s)
  change (A + (multiplier a C ha - D) + D).IsFredholm at hresult
  rwa [add_assoc, sub_add_cancel] at hresult

private theorem separated_step_isUnit (a J E : ℝ)
    (hp : 2 * |J| < |a - E|) (hm : 2 * |J| < |-a - E|) :
    ∃ (C : ℝ) (hb : ∀ n : ℤ, ‖(↑(stepPotential a n - E) : ℂ)‖ ≤ C),
      IsUnit (multiplier (fun n ↦ (↑(stepPotential a n - E) : ℂ)) C hb -
        (J : ℂ) • (shift 1 + shift (-1))) := by
  let b (n : ℤ) : ℂ := (↑(stepPotential a n - E) : ℂ)
  let C := |a| + |E|
  have hb (n : ℤ) : ‖b n‖ ≤ C := by
    dsimp only [b]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_sub _ _).trans_eq (by rw [stepPotential_bound])
  let B := min |a - E| |-a - E|
  have hB : 2 * |J| < B := lt_min hp hm
  have hB0 : 0 < B := lt_of_le_of_lt (by positivity) hB
  have hbB (n : ℤ) : B ≤ ‖b n‖ := by
    dsimp only [b]
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold stepPotential
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hb0 (n : ℤ) : b n ≠ 0 := by
    intro hz
    have hh := hbB n
    rw [hz, norm_zero] at hh
    exact (not_le_of_gt hB0) hh
  have hi (n : ℤ) : ‖(b n)⁻¹‖ ≤ B⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hB0 (hbB n)
  let D := multiplier b C hb
  let R := multiplier (fun n ↦ (b n)⁻¹) B⁻¹ hi
  have hDR : D * R = 1 := by
    ext f n
    change b n * ((b n)⁻¹ * f n) = f n
    rw [← mul_assoc, mul_inv_cancel₀ (hb0 n), one_mul]
  have hRD : R * D = 1 := by
    ext f n
    change (b n)⁻¹ * (b n * f n) = f n
    rw [← mul_assoc, inv_mul_cancel₀ (hb0 n), one_mul]
  let K : FiberOp := (J : ℂ) • (shift 1 + shift (-1))
  have hK : ‖K‖ ≤ 2 * |J| := by
    dsimp only [K]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (by linarith [norm_shift_le 1, norm_shift_le (-1)]))
      (abs_nonneg J)
  have hRK : ‖R * K‖ < 1 := by
    apply (norm_mul_le _ _).trans_lt
    calc
      _ ≤ B⁻¹ * (2 * |J|) :=
        mul_le_mul (multiplier_norm_le _ _ (inv_nonneg.mpr hB0.le) hi) hK
          (norm_nonneg _) (inv_nonneg.mpr hB0.le)
      _ < 1 := by rw [← div_eq_inv_mul, div_lt_one hB0]; exact hB
  have hunit : IsUnit D := ⟨⟨D, R, hDR, hRD⟩, rfl⟩
  have hprod := hunit.mul (isUnit_one_sub_of_norm_lt_one hRK)
  rw [mul_sub, mul_one, ← mul_assoc, hDR, one_mul] at hprod
  exact ⟨C, hb, hprod⟩

/-- Every real energy strictly outside both limiting bands gives a Fredholm shift. -/
theorem hamiltonian_sub_energy_fredholm (lam ξ J E : ℝ) (hξ : 0 < ξ)
    (hp : 2 * |J| < |lam * (Real.pi / 2) - E|)
    (hm : 2 * |J| < |-(lam * (Real.pi / 2)) - E|) :
    (hamiltonian lam ξ J - (E : ℂ) • (1 : FiberOp)).IsFredholm := by
  let a := lam * (Real.pi / 2)
  obtain ⟨C, hb, hu⟩ := separated_step_isUnit a J E hp hm
  let A : FiberOp := multiplier (fun n ↦ (↑(stepPotential a n - E) : ℂ)) C hb -
    (J : ℂ) • (shift 1 + shift (-1))
  have hdecomp : hamiltonian lam ξ J - (E : ℂ) • (1 : FiberOp) = A + defectDiagonal lam ξ := by
    ext f n
    change ((hamiltonian lam ξ J - (E : ℂ) • (1 : FiberOp)) f) n =
      ((A + defectDiagonal lam ξ) f) n
    simp only [sub_apply, smul_apply, add_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, lp.coeFn_add, Pi.add_apply, one_apply_eq_self,
      hamiltonian_apply, jacobi, A, defectDiagonal, multiplier_apply, Complex.ofReal_sub,
      shift_apply, a]
    ring
  rw [hdecomp, defectDiagonal]
  exact fredholm_add_vanishing_diagonal _ hu _ _ _ (potential_difference_cofinite lam ξ hξ)

theorem supercritical_fredholm (lam ξ J : ℝ) (hξ : 0 < ξ) (hJ : 0 ≤ J)
    (hlam : 4 * J / Real.pi < lam) : (hamiltonian lam ξ J).IsFredholm := by
  have hb : 2 * J < lam * (Real.pi / 2) := by
    have h := (div_lt_iff₀ Real.pi_pos).mp hlam
    linarith
  have hpos : 0 ≤ lam * (Real.pi / 2) := by linarith
  have hh : 2 * |J| < |lam * (Real.pi / 2)| := by
    rwa [abs_of_nonneg hJ, abs_of_nonneg hpos]
  have h := hamiltonian_sub_energy_fredholm lam ξ J 0 hξ
    (by simpa using hh) (by simpa using hh)
  have hzero : (0 : ℂ) • (1 : FiberOp) = 0 := by
    apply ContinuousLinearMap.ext
    intro f
    rw [smul_apply, zero_smul, zero_apply]
  change (hamiltonian lam ξ J - (0 : ℂ) • (1 : FiberOp)).IsFredholm at h
  rwa [hzero, sub_zero] at h

end Arctan
