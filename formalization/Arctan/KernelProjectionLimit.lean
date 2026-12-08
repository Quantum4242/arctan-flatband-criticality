import Arctan.SpectralGapBound

set_option autoImplicit false

open Filter
open scoped Topology InnerProductSpace CStarAlgebra ContinuousFunctionalCalculus
noncomputable section
namespace Arctan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local instance : IsometricContinuousFunctionalCalculus ℝ (E →L[ℂ] E) IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus
local instance : ContinuousFunctionalCalculus ℝ (E →L[ℂ] E) IsSelfAdjoint :=
  IsometricContinuousFunctionalCalculus.toContinuousFunctionalCalculus

def kernelCutoff (a t : ℝ) : ℝ := (1 + a^2 * t^2)⁻¹

theorem kernelCutoff_continuous (a : ℝ) : Continuous (kernelCutoff a) := by
  unfold kernelCutoff
  exact (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).inv₀
    (fun t ↦ by positivity : ∀ t : ℝ, 1 + a ^ 2 * t ^ 2 ≠ 0)

theorem norm_cfc_kernelCutoff_le (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (a : ℝ) :
    ‖cfc (kernelCutoff a) A‖ ≤ 1 := by
  apply (norm_cfc_le_iff _ _ zero_le_one (kernelCutoff_continuous a).continuousOn hA).mpr
  intro t _
  rw [Real.norm_eq_abs, kernelCutoff, abs_of_nonneg (by positivity), inv_le_one₀ (by positivity)]
  linarith only [mul_nonneg (sq_nonneg a) (sq_nonneg t)]

theorem norm_cfc_kernelCutoff_mul_le (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (a : ℝ) (ha : 0 < a) : ‖cfc (kernelCutoff a) A * A‖ ≤ a⁻¹ := by
  have hmul := cfc_mul (kernelCutoff a) (fun t : ℝ ↦ t) A
    (kernelCutoff_continuous a).continuousOn continuousOn_id
  rw [cfc_id' ℝ A hA] at hmul
  rw [← hmul]
  apply (norm_cfc_le_iff _ _ (inv_nonneg.mpr ha.le)
    ((kernelCutoff_continuous a).mul continuous_id).continuousOn hA).mpr
  intro t _
  change ‖kernelCutoff a t * t‖ ≤ a⁻¹
  rw [Real.norm_eq_abs, abs_mul, kernelCutoff, abs_of_nonneg (by positivity),
    ← div_eq_inv_mul, div_le_iff₀ (by positivity), le_inv_mul_iff₀ ha]
  have h := sq_nonneg (a * |t| - 1 / 2)
  rw [show (a * |t| - 1 / 2)^2 = a^2 * t^2 - a * |t| + 1/4 by
    calc
      _ = a^2 * |t|^2 - a * |t| + 1/4 := by ring
      _ = _ := by rw [sq_abs]] at h
  linarith only [h]

theorem cfc_kernelCutoff_apply_of_kernel (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (a : ℝ) (v : E) (hv : A v = 0) : cfc (kernelCutoff a) A v = v := by
  let g (t : ℝ) := 1 + a ^ 2 * t ^ 2
  have hg : Continuous g := by dsimp [g]; fun_prop
  have h1 : cfc (fun t : ℝ ↦ kernelCutoff a t * g t) A = 1 := by
    have hh : (fun t : ℝ ↦ kernelCutoff a t * g t) = fun _ : ℝ ↦ 1 := by
      funext t
      exact inv_mul_cancel₀ (by dsimp [g]; positivity)
    rw [hh]
    exact (cfc_const (1 : ℝ) A hA).trans (map_one _)
  rw [cfc_mul _ _ A (kernelCutoff_continuous a).continuousOn hg.continuousOn] at h1
  have hgA : cfc g A = 1 + a^2 • A^2 := by
    change cfc (fun t : ℝ ↦ 1 + a^2 * t^2) A = _
    have ht : Continuous (fun t : ℝ ↦ t^2) := continuous_id.pow 2
    rw [cfc_const_add 1 (fun t : ℝ ↦ a^2 * t^2) A (continuous_const.mul ht).continuousOn hA,
      map_one, cfc_const_mul (a^2) (fun t : ℝ ↦ t^2) A ht.continuousOn, cfc_pow_id A 2 hA]
  have hgv : cfc g A v = v := by
    have ha2 : (A^2) v = 0 := by
      rw [pow_two]
      change A (A v) = 0
      rw [hv, map_zero]
    rw [hgA, add_apply, one_apply_eq_self, smul_apply, ha2, smul_zero, add_zero]
  have h := congrArg (fun B : E →L[ℂ] E ↦ B v) h1
  change cfc (kernelCutoff a) A (cfc g A v) = v at h
  rwa [hgv] at h

/-- The rational continuous functional-calculus cutoffs converge strongly to
the orthogonal projection onto the kernel, even when zero is embedded. -/
theorem cfc_kernelCutoff_tendsto_projection (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (x : E) :
    Tendsto (fun n : ℕ ↦ cfc (kernelCutoff ((n : ℝ) + 1)) A x)
      atTop (𝓝 (A.ker.starProjection x)) := by
  let P := A.ker.starProjection
  let y := x - P x
  have hPy : A (P x) = 0 := LinearMap.mem_ker.mp (A.ker.starProjection_apply_mem x)
  have horth : A.rangeᗮ = A.ker := by
    rw [A.orthogonal_range, ContinuousLinearMap.isSelfAdjoint_iff'.mp hA]
  have hy : y ∈ closure (A.range : Set E) := by
    have ho := A.ker.sub_starProjection_mem_orthogonal x
    change y ∈ A.kerᗮ at ho
    rwa [← horth, Submodule.orthogonal_orthogonal_eq_closure] at ho
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨w, hw, hclose⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (by positivity)
  obtain ⟨v, rfl⟩ := hw
  have hd : ‖y - A v‖ < ε / 2 := by
    change dist y (A v) < ε / 2 at hclose
    rwa [dist_eq_norm] at hclose
  have hlim : Tendsto (fun n : ℕ ↦ ‖v‖ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (‖v‖ : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hsmall := hlim.eventually_lt_const (show 0 < ε / 2 by positivity)
  filter_upwards [hsmall] with n hn
  let a := (n : ℝ) + 1
  let B := cfc (kernelCutoff a) A
  have ha : 0 < a := by dsimp [a]; positivity
  have hB : ‖B‖ ≤ 1 := norm_cfc_kernelCutoff_le A hA a
  have hBV : ‖B (A v)‖ ≤ a⁻¹ * ‖v‖ :=
    ((B * A).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_cfc_kernelCutoff_mul_le A hA a ha) (norm_nonneg v))
  have hav : a⁻¹ * ‖v‖ < ε / 2 := by
    rwa [← div_eq_inv_mul]
  have hbyp : B (P x) = P x := cfc_kernelCutoff_apply_of_kernel A hA a (P x) hPy
  have hBdiff : ‖B (y - A v)‖ ≤ ‖y - A v‖ := by
    simpa only [one_mul] using
      (B.le_opNorm (y - A v)).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have hsplit : B y = B (y - A v) + B (A v) := by rw [← map_add, sub_add_cancel]
  have hfinal : ‖B y‖ < ε := by
    rw [hsplit]
    have ht := norm_add_le (B (y - A v)) (B (A v))
    linarith only [ht, hBdiff, hd, hBV, hav]
  change dist (B x) (P x) < ε
  rw [dist_eq_norm, ← hbyp, ← map_sub]
  exact hfinal


/-- An isolated spectral zero of a self-adjoint operator is an eigenvalue. -/
theorem exists_zero_eigenvector_of_isolated_zero (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (hzero : (0 : ℂ) ∈ spectrum ℂ A) (r : ℝ) (hr : 0 < r)
    (hiso : ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → z ∉ spectrum ℂ A) :
    ∃ x : E, x ≠ 0 ∧ A x = 0 := by
  let f (t : ℝ) := max 0 (1 - |t| / r)
  have hf : Continuous f :=
    continuous_const.max (continuous_const.sub (continuous_abs.div_const r))
  let B : E →L[ℂ] E := cfc f A
  have hB : B ≠ 0 := by
    have hs : (0 : ℝ) ∈ spectrum ℝ A := (spectrum.algebraMap_mem_iff ℂ).mp
      (by simpa only [map_zero] using hzero)
    have hm := norm_apply_le_norm_cfc f A hs hf.continuousOn hA
    intro h
    change ‖f 0‖ ≤ ‖B‖ at hm
    rw [h, norm_zero] at hm
    norm_num [f] at hm
  have hAB : A * B = 0 := by
    have hmul := cfc_mul (fun t : ℝ ↦ t) f A continuousOn_id hf.continuousOn
    rw [cfc_id' ℝ A hA] at hmul
    change A * cfc f A = 0
    rw [← hmul, ← cfc_zero (R := ℝ) A]
    apply cfc_congr
    intro t ht
    change t * f t = 0
    by_cases ht0 : t = 0
    · rw [ht0, zero_mul]
    · have htC : (t : ℂ) ∈ spectrum ℂ A := (spectrum.algebraMap_mem_iff ℂ).mpr ht
      have ha : r ≤ |t| := by
        by_contra! hh
        exact hiso (t : ℂ) (Complex.ofReal_ne_zero.mpr ht0)
          (by rwa [Complex.norm_real, Real.norm_eq_abs]) htC
      have hf0 : f t = 0 := max_eq_left (by
        have hd := (le_div_iff₀ hr).mpr (by simpa using ha : 1 * r ≤ |t|)
        linarith only [hd])
      rw [hf0, mul_zero]
  have hn : ∃ v : E, B v ≠ 0 := by
    by_contra! h
    apply hB
    exact ContinuousLinearMap.ext (fun v ↦ h v)
  obtain ⟨v, hv⟩ := hn
  refine ⟨B v, hv, ?_⟩
  exact congrArg (fun C : E →L[ℂ] E ↦ C v) hAB

end Arctan
