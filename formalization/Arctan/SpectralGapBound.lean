import Arctan.WeylBands
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

set_option autoImplicit false

open scoped InnerProductSpace CStarAlgebra ContinuousFunctionalCalculus

noncomputable section

namespace Arctan

local instance : IsometricContinuousFunctionalCalculus ℝ FiberOp IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A := FiberOp)

local instance : ContinuousFunctionalCalculus ℝ FiberOp IsSelfAdjoint :=
  IsometricContinuousFunctionalCalculus.toContinuousFunctionalCalculus

/-- The absolute spectral gap bounds the operator from below on the orthogonal
complement of its zero eigenspace, with no closed-range assumption. -/
theorem mul_norm_le_of_gap_on_kernel_orthogonal (T : FiberOp)
    (hT : IsSelfAdjoint T) (g : ℝ) (hg : 0 < g)
    (hgap : ∀ t : ℝ, (t : ℂ) ∈ spectrum ℂ T → t ≠ 0 → g ≤ |t|)
    (u : FiberSpace) (hu : ∀ v : FiberSpace, T v = 0 → ⟪u, v⟫_ℂ = 0) :
    g * ‖u‖ ≤ ‖T u‖ := by
  let f (t : ℝ) := t / max (g ^ 2) (t ^ 2)
  have hf : Continuous f := continuous_id.div
    (continuous_const.max (continuous_id.pow 2)) fun t ↦
      (lt_of_lt_of_le (sq_pos_of_pos hg) (le_max_left _ (t ^ 2))).ne'
  have hspec (t : ℝ) (ht : t ∈ spectrum ℝ T) (ht0 : t ≠ 0) :
      g ≤ |t| := by
    have hc := (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (A := FiberOp)
      (a := T) (r := t)).mpr ht
    exact hgap t hc ht0
  have hinv (t : ℝ) (ht : t ∈ spectrum ℝ T) (ht0 : t ≠ 0) : f t = t⁻¹ := by
    have hh := pow_le_pow_left₀ hg.le (hspec t ht ht0) 2
    rw [sq_abs] at hh
    change t / max (g ^ 2) (t ^ 2) = t⁻¹
    rw [max_eq_right hh, pow_two]
    field_simp
  let B : FiberOp := cfc f T
  have hB : ‖B‖ ≤ g⁻¹ := by
    apply (norm_cfc_le_iff f T (inv_nonneg.mpr hg.le) hf.continuousOn hT).mpr
    intro t ht
    by_cases ht0 : t = 0
    · simp [ht0, f, inv_nonneg.mpr hg.le]
    · rw [hinv t ht ht0, norm_inv, Real.norm_eq_abs]
      exact inv_anti₀ hg (hspec t ht ht0)
  have htriple : T * B * T = T := by
    have hcfc : cfc (fun t : ℝ ↦ t * f t * t) T = T * B * T := by
      calc
        _ = cfc (fun t : ℝ ↦ t * f t) T * cfc (id : ℝ → ℝ) T :=
          cfc_mul (fun t : ℝ ↦ t * f t) id T
            (continuousOn_id.mul hf.continuousOn) continuousOn_id
        _ = _ := by
          have hm : cfc (fun t : ℝ ↦ t * f t) T = T * B := by
            simpa only [cfc_id' ℝ T hT, B] using
              cfc_mul (fun t : ℝ ↦ t) f T continuousOn_id hf.continuousOn
          rw [hm, cfc_id ℝ T hT]
    rw [← hcfc]
    calc
      _ = cfc (id : ℝ → ℝ) T := by
        apply cfc_congr
        intro t ht
        change t * f t * t = t
        by_cases ht0 : t = 0
        · simp [ht0]
        · rw [hinv t ht ht0, mul_inv_cancel₀ ht0, one_mul]
      _ = T := cfc_id ℝ T hT
  let v := u - B (T u)
  have hv : T v = 0 := by
    change T (u - B (T u)) = 0
    rw [map_sub]
    have hh := congrArg (fun A : FiberOp ↦ A u) htriple
    change T (B (T u)) = T u at hh
    rw [hh, sub_self]
  have hvorth := hu v hv
  have hvnorm := norm_sub_sq (𝕜 := ℂ) u v
  rw [hvorth, map_zero, mul_zero, sub_zero] at hvnorm
  have hback : u - v = B (T u) := by dsimp [v]; abel
  have hle : ‖u‖ ≤ ‖B (T u)‖ := by
    rw [hback] at hvnorm
    nlinarith [norm_nonneg u, norm_nonneg (B (T u)), sq_nonneg ‖v‖]
  apply (le_inv_mul_iff₀ hg).mp
  exact hle.trans ((B.le_opNorm (T u)).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))


/-- A bounded self-adjoint map that is bounded from below is invertible. -/
theorem isUnit_of_selfAdjoint_boundedBelow
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) (r : ℝ) (hr : 0 < r)
    (hbound : ∀ u : E, r * ‖u‖ ≤ ‖T u‖) : IsUnit T := by
  have ha : AntilipschitzWith ⟨r⁻¹, inv_nonneg.mpr hr.le⟩ T := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    simp only [dist_eq_norm, ← map_sub]
    exact (le_inv_mul_iff₀ hr).mpr (hbound (x - y))
  have hclosed : IsClosed (T.range : Set E) := ha.isClosed_range T.uniformContinuous
  have hker : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr ha.injective
  have horth : T.rangeᗮ = T.ker := by
    rw [T.orthogonal_range, ContinuousLinearMap.isSelfAdjoint_iff'.mp hT]
  have htop : T.range = ⊤ := by
    rw [← hclosed.submodule_topologicalClosure_eq,
      ← Submodule.orthogonal_orthogonal_eq_closure, horth, hker, Submodule.bot_orthogonal_eq_top]
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨ha.injective, LinearMap.range_eq_top.mp htop⟩

/-- Spectral membership at zero for a self-adjoint operator is equivalent to
arbitrarily small relative residuals. -/
theorem zero_mem_spectrum_iff_relative_residual
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) :
    (0 : ℂ) ∈ spectrum ℂ T ↔ ∀ r : ℝ, 0 < r → ∃ u : E, ‖T u‖ < r * ‖u‖ := by
  rw [spectrum.zero_mem_iff]
  constructor
  · intro h r hr
    by_contra! hnone
    exact h (isUnit_of_selfAdjoint_boundedBelow T hT r hr hnone)
  · intro h hU
    obtain ⟨a, rfl⟩ := hU
    let M := ‖(↑a⁻¹ : E →L[ℂ] E)‖ + 1
    have hm : 0 < M := by dsimp [M]; positivity
    obtain ⟨u, hu⟩ := h M⁻¹ (inv_pos.mpr hm)
    have ha := (↑a⁻¹ : E →L[ℂ] E).le_opNorm ((a : E →L[ℂ] E) u)
    have happ : (↑a⁻¹ : E →L[ℂ] E) ((a : E →L[ℂ] E) u) = u := by
      change ((↑a⁻¹ : E →L[ℂ] E) * ↑a) u = u
      rw [Units.inv_mul, one_apply_eq_self]
    rw [happ] at ha
    have hbound : ‖u‖ ≤ M * ‖(a : E →L[ℂ] E) u‖ := ha.trans
      (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _))
    exact (not_lt_of_ge ((inv_mul_le_iff₀ hm).mpr hbound)) hu

/-- Real spectral energies of a self-adjoint operator admit arbitrarily small
relative residuals after the corresponding energy shift. -/
theorem real_mem_spectrum_iff_relative_residual
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) (s : ℝ) :
    (s : ℂ) ∈ spectrum ℂ T ↔ ∀ r : ℝ, 0 < r →
      ∃ u : E, ‖T u - (s : ℂ) • u‖ < r * ‖u‖ := by
  let A : E →L[ℂ] E := T - (s : ℂ) • (1 : E →L[ℂ] E)
  have hA : IsSelfAdjoint A := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ
    simp only [A, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right,
      show starRingEnd ℂ (s : ℂ) = (s : ℂ) from RCLike.conj_ofReal s]
    have h := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT x y
    change ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ at h
    rw [h]
  have hs : (s : ℂ) ∈ spectrum ℂ T ↔ (0 : ℂ) ∈ spectrum ℂ A := by
    rw [spectrum.zero_mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    rw [show (s : ℂ) • (1 : E →L[ℂ] E) - T = -A from (neg_sub _ _).symm]
    exact ⟨fun h ha ↦ h ha.neg, fun h ha ↦ h (by simpa only [neg_neg] using ha.neg)⟩
  rw [hs, zero_mem_spectrum_iff_relative_residual A hA]
  simp only [A, sub_apply, smul_apply, one_apply_eq_self]

end Arctan
