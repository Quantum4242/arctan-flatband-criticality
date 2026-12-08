import Arctan.Fredholm
import Arctan.Threshold
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Module

set_option autoImplicit false

open Submodule
open scoped InnerProductSpace Topology

noncomputable section

namespace Arctan

theorem range_eq_orthogonal_ker (T : FiberOp) (hT : IsSelfAdjoint T)
    (hc : IsClosed (T.range : Set FiberSpace)) : T.kerᗮ = T.range := by
  have h : T.rangeᗮ = T.ker := by
    rw [T.orthogonal_range, ContinuousLinearMap.isSelfAdjoint_iff'.mp hT]
  rw [← h, Submodule.orthogonal_orthogonal_eq_closure, hc.submodule_topologicalClosure_eq]

private theorem isUnit_add_kernelProjection (T : FiberOp) (hT : IsSelfAdjoint T)
    (hc : IsClosed (T.range : Set FiberSpace)) :
    IsUnit (T + T.ker.starProjection) := by
  let P : FiberOp := T.ker.starProjection
  have hr := range_eq_orthogonal_ker T hT hc
  have hker (x : FiberSpace) : T (P x) = 0 :=
    LinearMap.mem_ker.mp (T.ker.starProjection_apply_mem x)
  have hRange (x : FiberSpace) : P (T x) = 0 := by
    apply (Submodule.starProjection_apply_eq_zero_iff (K := T.ker)).2
    rw [hr]
    exact ⟨x, rfl⟩
  have hP (x : FiberSpace) : P (P x) = P x :=
    starProjection_eq_self_iff.mpr (T.ker.starProjection_apply_mem x)
  change IsUnit (T + P)
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    change T x + P x = 0 at hx
    have hp := congrArg P hx
    rw [P.map_add, hRange, hP, zero_add, P.map_zero] at hp
    have ht : T x = 0 := by simpa only [hp, add_zero] using hx
    have hself : P x = x := starProjection_eq_self_iff.mpr (LinearMap.mem_ker.mpr ht)
    simpa only [Submodule.mem_bot] using hself.symm.trans hp
  · intro y
    have hy : y - P y ∈ T.range := by
      rw [← hr]
      exact T.ker.sub_starProjection_mem_orthogonal y
    obtain ⟨x, hx⟩ := hy
    refine ⟨x - P x + P y, ?_⟩
    change T (x - P x + P y) + P (x - P x + P y) = y
    rw [T.map_add, T.map_sub, hker, hker, P.map_add, P.map_sub, hP, hP,
      add_zero, sub_zero, sub_self, zero_add]
    change T x + P y = y
    rw [show T x = y - P y from hx, sub_add_cancel]

/-- A bounded self-adjoint operator with closed range has a punctured resolvent
neighbourhood at zero. The conclusion concerns the full spectrum. -/
theorem punctured_resolvent_of_closedRange (T : FiberOp) (hT : IsSelfAdjoint T)
    (hc : IsClosed (T.range : Set FiberSpace)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < ε → z ∉ spectrum ℂ T := by
  let P : FiberOp := T.ker.starProjection
  have hU : IsUnit (T + P) := isUnit_add_kernelProjection T hT hc
  have hz : 0 ∈ resolventSet ℂ (T + P) := by
    rw [spectrum.mem_resolventSet_iff, map_zero, zero_sub]
    exact hU.neg
  obtain ⟨r, hr, hrball⟩ :=
    Metric.isOpen_iff.mp (spectrum.isOpen_resolventSet (T + P)) 0 hz
  refine ⟨min r (1 / 2), lt_min hr (by norm_num), ?_⟩
  intro z hz0 hn
  have hzr : ‖z‖ < r := hn.trans_le (min_le_left _ _)
  have h1 : z - 1 ≠ 0 := by
    intro he
    have he' : z = 1 := sub_eq_zero.mp he
    have hbad := hn.trans_le (min_le_right _ _)
    rw [he', norm_one] at hbad
    norm_num at hbad
  have hPS (x : FiberSpace) : P (P x) = P x :=
    starProjection_eq_self_iff.mpr (T.ker.starProjection_apply_mem x)
  have hTP (x : FiberSpace) : T (P x) = 0 :=
    LinearMap.mem_ker.mp (T.ker.starProjection_apply_mem x)
  have ha := spectrum.mem_resolventSet_iff.mp (hrball
    (show z ∈ Metric.ball (0 : ℂ) r by simpa [Metric.mem_ball, dist_eq_norm] using hzr))
  rw [Algebra.algebraMap_eq_smul_one] at ha
  let a : ℂ := (z - 1)⁻¹
  let b : ℂ := -z⁻¹
  have hab : b + a + a * b = 0 := by
    dsimp [a, b]
    field_simp
    ring
  have hba : a + b + b * a = 0 := by simpa [add_comm, mul_comm] using hab
  have cancel (c d : ℂ) (h : d + c + c * d = 0) :
      (1 + c • P) * (1 + d • P) = (1 : FiberOp) := by
    apply ContinuousLinearMap.ext
    intro x
    change (1 + c • P) ((1 + d • P) x) = x
    simp only [add_apply, smul_apply, one_apply_eq_self, map_add, map_smul, hPS]
    calc
      _ = x + (d + c + c * d) • P x := by module
      _ = x := by rw [h, zero_smul, add_zero]
  have huv := cancel a b hab
  have hvu := cancel b a hba
  have hb : IsUnit ((1 : FiberOp) + a • P) := ⟨⟨_, _, huv, hvu⟩, rfl⟩
  let R : FiberOp := z • (1 : FiberOp) - (T + P)
  have hpre (x : FiberSpace) : R (P x) = (z - 1) • P x := by
    simp only [R, sub_apply, smul_apply, one_apply_eq_self, add_apply, hTP, hPS, zero_add]
    module
  have hfactor : (z • (1 : FiberOp) - (T + P)) * (1 + a • P) = z • (1 : FiberOp) - T := by
    apply ContinuousLinearMap.ext
    intro x
    change R ((1 + a • P) x) = (z • (1 : FiberOp) - T) x
    simp only [add_apply, smul_apply, one_apply_eq_self, map_add, map_smul, hpre,
      smul_smul, show a * (z - 1) = 1 from inv_mul_cancel₀ h1, one_smul]
    simp only [R, sub_apply, smul_apply, one_apply_eq_self, add_apply]
    abel
  have he := ha.mul hb
  rw [hfactor] at he
  exact fun hs ↦ spectrum.mem_iff.mp hs (by rwa [Algebra.algebraMap_eq_smul_one])

/-- In the localized regime zero is an isolated spectral point, with a nonzero
square-summable eigenvector. -/
theorem supercritical_zero_isolated (lam ξ J : ℝ) (hξ : 0 < ξ) (hJ : 0 < J)
    (hlam : 4 * J / Real.pi < lam) :
    (0 : ℂ) ∈ spectrum ℂ (hamiltonian lam ξ J) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < ε →
        z ∉ spectrum ℂ (hamiltonian lam ξ J) := by
  have hF := supercritical_fredholm lam ξ J hξ hJ.le hlam
  refine ⟨?_, punctured_resolvent_of_closedRange _ (hamiltonian_selfAdjoint ..) hF.isClosed_range⟩
  rw [spectrum.zero_mem_iff]
  intro hu
  obtain ⟨f, hf, he⟩ := supercritical_zero_mode lam ξ J hξ hJ hlam
  exact hf ((ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
    (he.trans (map_zero _).symm))

theorem energyShift_selfAdjoint (lam ξ J E : ℝ) :
    IsSelfAdjoint (hamiltonian lam ξ J - (E : ℂ) • (1 : FiberOp)) := by
  have h := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hamiltonian_selfAdjoint lam ξ J)
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change ⟪(hamiltonian lam ξ J - (E : ℂ) • (1 : FiberOp)) f, g⟫_ℂ =
    ⟪f, (hamiltonian lam ξ J - (E : ℂ) • (1 : FiberOp)) g⟫_ℂ
  simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right,
    show starRingEnd ℂ (E : ℂ) = (E : ℂ) from RCLike.conj_ofReal E]
  rw [show ⟪hamiltonian lam ξ J f, g⟫_ℂ = ⟪f, hamiltonian lam ξ J g⟫_ℂ from h f g]

theorem energyShift_spectrum (T : FiberOp) (E s : ℝ) :
    (↑(E + s) : ℂ) ∈ spectrum ℂ T ↔
      (s : ℂ) ∈ spectrum ℂ (T - (E : ℂ) • (1 : FiberOp)) := by
  rw [Complex.ofReal_add, add_comm (E : ℂ), spectrum.add_mem_iff,
    Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, add_comm]

theorem zero_mem_spectrum_iff_kernel_of_closedRange (T : FiberOp) (hT : IsSelfAdjoint T)
    (hc : IsClosed (T.range : Set FiberSpace)) :
    (0 : ℂ) ∈ spectrum ℂ T ↔ ∃ f : FiberSpace, f ≠ 0 ∧ T f = 0 := by
  rw [spectrum.zero_mem_iff]
  constructor
  · intro hn
    by_contra he
    have hP : T.ker.starProjection = 0 := by
      apply ContinuousLinearMap.ext
      intro f
      change T.ker.starProjection f = 0
      by_contra hv
      exact he ⟨_, hv, LinearMap.mem_ker.mp (T.ker.starProjection_apply_mem f)⟩
    have hU := isUnit_add_kernelProjection T hT hc
    rw [hP, add_zero] at hU
    exact hn hU
  · rintro ⟨f, hf, hz⟩ hu
    exact hf ((ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
      (hz.trans (map_zero _).symm))

/-- Every spectral point outside the two bands is an eigenvalue, isolated
in the full complex spectrum. -/
theorem outside_bands_discrete (lam ξ J E : ℝ) (hξ : 0 < ξ)
    (hp : 2 * |J| < |lam * (Real.pi / 2) - E|)
    (hm : 2 * |J| < |-(lam * (Real.pi / 2)) - E|)
    (hE : (E : ℂ) ∈ spectrum ℂ (hamiltonian lam ξ J)) :
    (∃ f : FiberSpace, f ≠ 0 ∧ hamiltonian lam ξ J f = (E : ℂ) • f) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, z ≠ (E : ℂ) → ‖z - (E : ℂ)‖ < ε →
        z ∉ spectrum ℂ (hamiltonian lam ξ J) := by
  let T := hamiltonian lam ξ J
  let A := T - (E : ℂ) • (1 : FiberOp)
  have hF : A.IsFredholm := hamiltonian_sub_energy_fredholm lam ξ J E hξ hp hm
  have hA : IsSelfAdjoint A := energyShift_selfAdjoint lam ξ J E
  have hz : (0 : ℂ) ∈ spectrum ℂ A := by
    have he := (energyShift_spectrum T E 0).mp (by simpa only [add_zero] using hE)
    simpa only [Complex.ofReal_zero] using he
  obtain ⟨f, hf, hker⟩ := (zero_mem_spectrum_iff_kernel_of_closedRange A hA hF.isClosed_range).mp hz
  refine ⟨⟨f, hf, ?_⟩, ?_⟩
  · change (T - (E : ℂ) • (1 : FiberOp)) f = 0 at hker
    rw [sub_apply, smul_apply, one_apply_eq_self] at hker
    exact sub_eq_zero.mp hker
  · obtain ⟨ε, hε, hgap⟩ := punctured_resolvent_of_closedRange A hA hF.isClosed_range
    refine ⟨ε, hε, fun z hneq hnorm hspec ↦ ?_⟩
    have ht : z - (E : ℂ) + (E : ℂ) ∈ spectrum ℂ T := by simpa only [sub_add_cancel] using hspec
    have ha := (spectrum.add_mem_iff).mp ht
    rw [Algebra.algebraMap_eq_smul_one, add_comm, ← sub_eq_add_neg] at ha
    exact hgap (z - (E : ℂ)) (sub_ne_zero.mpr hneq) hnorm ha

end Arctan
