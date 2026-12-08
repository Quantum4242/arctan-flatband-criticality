import Arctan.DiagonalCFC
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology InnerProductSpace ContinuousFunctionalCalculus CStarAlgebra ENNReal

noncomputable section

namespace Arctan

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

local instance {ι : Type*} :
    IsometricContinuousFunctionalCalculus ℝ (HSpace ι →L[ℂ] HSpace ι) IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus
local instance {ι : Type*} :
    ContinuousFunctionalCalculus ℝ (HSpace ι →L[ℂ] HSpace ι) IsSelfAdjoint :=
  IsometricContinuousFunctionalCalculus.toContinuousFunctionalCalculus

/-- Diagonal mass of the orthogonal projection onto the actual kernel. -/
def kernelMass {ι : Type*} [DecidableEq ι] (A : HSpace ι →L[ℂ] HSpace ι) (i : ι) : ℝ :=
  ‖A.ker.starProjection (lp.single 2 i (1 : ℂ))‖ ^ 2

private theorem kernelMass_eq_diag_re {ι : Type*} [DecidableEq ι]
    (A : HSpace ι →L[ℂ] HSpace ι) (i : ι) :
    kernelMass A i = (A.ker.starProjection (lp.single 2 i (1 : ℂ)) i).re := by
  let v : HSpace ι := lp.single 2 i 1
  let p := A.ker.starProjection v
  have h := A.ker.starProjection_inner_eq_zero v p (A.ker.starProjection_apply_mem v)
  change ⟪v - p, p⟫_ℂ = 0 at h
  rw [inner_sub_left, sub_eq_zero, inner_self_eq_norm_sq_to_K] at h
  have hsingle := lp.inner_single_left (𝕜 := ℂ) i (1 : ℂ) p
  change ⟪v, p⟫_ℂ = ⟪(1 : ℂ), p i⟫_ℂ at hsingle
  rw [hsingle, RCLike.inner_apply, map_one, mul_one] at h
  have hr := congrArg Complex.re h
  change ‖p‖ ^ 2 = (p i).re
  calc
    _ = ((‖p‖ ^ (2 : ℕ) : ℝ) : ℂ).re := (Complex.ofReal_re _).symm
    _ = _ := by rw [Complex.ofReal_pow]; exact hr.symm

private theorem cutoff_diag_tendsto_kernelMass {ι : Type*} [DecidableEq ι]
    (A : HSpace ι →L[ℂ] HSpace ι) (hA : IsSelfAdjoint A) (i : ι) :
    Tendsto (fun n : ℕ ↦ (cfc (kernelCutoff ((n : ℝ) + 1)) A
      (lp.single 2 i (1 : ℂ)) i).re) atTop (𝓝 (kernelMass A i)) := by
  rw [kernelMass_eq_diag_re]
  have h := cfc_kernelCutoff_tendsto_projection A hA (lp.single 2 i (1 : ℂ))
  exact Complex.reCLM.continuous.continuousAt.tendsto.comp
    ((lp.evalCLM ℂ (fun _ : ι ↦ ℂ) 2 i).continuous.continuousAt.tendsto.comp h)

private theorem norm_cutoff_diag_le {ι : Type*} [DecidableEq ι]
    (A : HSpace ι →L[ℂ] HSpace ι) (hA : IsSelfAdjoint A) (i : ι) (a : ℝ) :
    ‖(cfc (kernelCutoff a) A (lp.single 2 i (1 : ℂ)) i).re‖ ≤ 1 := by
  let v : HSpace ι := lp.single 2 i 1
  let B := cfc (kernelCutoff a) A
  have hv : ‖v‖ = 1 := by
    change ‖(lp.single 2 i (1 : ℂ) : HSpace ι)‖ = 1
    rw [lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞)), norm_one]
  calc
    _ ≤ ‖B v i‖ := Complex.abs_re_le_norm _
    _ ≤ ‖B v‖ := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ _
    _ ≤ ‖B‖ * ‖v‖ := B.le_opNorm v
    _ ≤ 1 := by rw [hv, mul_one]; exact norm_cfc_kernelCutoff_le A hA a

theorem fiber_kernelMass_integrable (lam ξ : ℝ) (z : ℤ) :
    Integrable (fun k : MomentumCircle ↦ kernelMass (circleHamiltonian lam ξ k) z)
      momentumMeasure := by
  let F (n : ℕ) (k : MomentumCircle) :=
    (cfc (kernelCutoff ((n : ℝ) + 1)) (circleHamiltonian lam ξ k) (lp.single 2 z (1 : ℂ)) z).re
  have hm (n : ℕ) : AEStronglyMeasurable (F n) momentumMeasure := by
    have hc := circle_cfc_continuous lam ξ (kernelCutoff ((n : ℝ) + 1))
      (kernelCutoff_continuous _)
    exact (Complex.reCLM.continuous.comp ((lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 z).continuous.comp
      (hc.clm_apply continuous_const))).aestronglyMeasurable
  have hlim := ae_of_all momentumMeasure
    (fun k ↦ cutoff_diag_tendsto_kernelMass _ (circleHamiltonian_selfAdjoint lam ξ k) z)
  have hmeas := aestronglyMeasurable_of_tendsto_ae atTop hm hlim
  apply (integrable_const (μ := momentumMeasure) (1 : ℝ)).mono hmeas
  apply ae_of_all
  intro k
  let T := circleHamiltonian lam ξ k
  let v : FiberSpace := lp.single 2 z 1
  have hv : ‖v‖ = 1 := by
    change ‖(lp.single 2 z (1 : ℂ) : FiberSpace)‖ = 1
    rw [lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞)), norm_one]
  have h := T.ker.norm_starProjection_apply_le v
  rw [hv] at h
  change ‖‖T.ker.starProjection v‖ ^ 2‖ ≤ ‖(1 : ℝ)‖
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_one]
  simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Zero-energy projection mass per lattice site is the normalized integral of
the actual fiber kernel masses, including when zero is embedded. -/
theorem lattice_kernelMass_fourier_bridge (lam ξ : ℝ) (z : ℤ) :
    kernelMass (rotatedHamiltonian lam ξ) (z, (0 : ℤ)) =
      ∫ k : MomentumCircle, kernelMass (circleHamiltonian lam ξ k) z ∂momentumMeasure := by
  let F (n : ℕ) (k : MomentumCircle) :=
    (cfc (kernelCutoff ((n : ℝ) + 1)) (circleHamiltonian lam ξ k) (lp.single 2 z (1 : ℂ)) z).re
  let L (n : ℕ) := (cfc (kernelCutoff ((n : ℝ) + 1)) (rotatedHamiltonian lam ξ)
    (lp.single 2 (z, (0 : ℤ)) (1 : ℂ)) (z, 0)).re
  have hcont (n : ℕ) : Continuous (fun k : MomentumCircle ↦
      cfc (kernelCutoff ((n : ℝ) + 1)) (circleHamiltonian lam ξ k) (lp.single 2 z (1 : ℂ)) z) := by
    have hc := circle_cfc_continuous lam ξ (kernelCutoff ((n : ℝ) + 1))
      (kernelCutoff_continuous _)
    exact (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 z).continuous.comp (hc.clm_apply continuous_const)
  have hF (n : ℕ) : AEStronglyMeasurable (F n) momentumMeasure :=
    (Complex.reCLM.continuous.comp (hcont n)).aestronglyMeasurable
  have hbridge : L = fun n ↦ ∫ k : MomentumCircle, F n k ∂momentumMeasure := by
    funext n
    have h := diagonal_cfc_fourier_bridge lam ξ z (kernelCutoff ((n : ℝ) + 1))
      (kernelCutoff_continuous _)
    have hi := (hcont n).integrable_of_hasCompactSupport (μ := momentumMeasure)
      (HasCompactSupport.of_compactSpace _)
    change _ = ∫ k : MomentumCircle, (cfc (kernelCutoff ((n : ℝ) + 1))
      (circleHamiltonian lam ξ k) (lp.single 2 z (1 : ℂ)) z).re ∂momentumMeasure
    exact (congrArg Complex.re h).trans (integral_re hi).symm
  have hLt : Tendsto L atTop (𝓝 (kernelMass (rotatedHamiltonian lam ξ) (z, (0 : ℤ)))) :=
    cutoff_diag_tendsto_kernelMass _ (rotatedHamiltonian_selfAdjoint lam ξ) _
  have hRt := tendsto_integral_of_dominated_convergence (μ := momentumMeasure) (F := F)
    (f := fun k ↦ kernelMass (circleHamiltonian lam ξ k) z)
    (fun _ ↦ 1) hF (integrable_const 1)
    (fun n ↦ ae_of_all _ (fun k ↦ norm_cutoff_diag_le _ (circleHamiltonian_selfAdjoint lam ξ k) _ _))
    (ae_of_all _ (fun k ↦ cutoff_diag_tendsto_kernelMass _ (circleHamiltonian_selfAdjoint lam ξ k) _))
  rw [hbridge] at hLt
  exact tendsto_nhds_unique hLt hRt

private theorem kernelMass_pos_of_nonzero_eval (A : FiberOp) (f : FiberSpace)
    (hf : A f = 0) (z : ℤ) (hn : f z ≠ 0) : 0 < kernelMass A z := by
  let u : FiberSpace := lp.single 2 z 1
  let v := A.ker.starProjection u
  change 0 < ‖v‖ ^ 2
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro he
  apply hn
  have h := A.ker.starProjection_inner_eq_zero u f (LinearMap.mem_ker.mpr hf)
  change ⟪u - v, f⟫_ℂ = 0 at h
  rw [he, sub_zero] at h
  change ⟪(lp.single 2 z (1 : ℂ) : FiberSpace), f⟫_ℂ = 0 at h
  simpa only [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one] using h

private theorem physical_fiber_two_sites_mass_pos (lam ξ k : ℝ) (hlam : 0 < lam)
    (hξ : 0 < ξ) (hk : k ∈ Set.Icc (-Real.pi) Real.pi)
    (hgap : hopping k < lam * Real.pi / 4) :
    0 < kernelMass (complexHamiltonian lam ξ k) 0 +
      kernelMass (complexHamiltonian lam ξ k) 1 := by
  let J := hopping k
  let A := complexHamiltonian lam ξ k
  have hJ : 0 ≤ J := by dsimp [J, hopping]; positivity
  have hg : 4 * J / Real.pi < lam := (div_lt_iff₀ Real.pi_pos).mpr (by linarith)
  have hex : ∃ g : FiberSpace, hamiltonian lam ξ J g = 0 ∧ (g 0 ≠ 0 ∨ g 1 ≠ 0) := by
    rcases eq_or_lt_of_le hJ with hz | hpos
    · let g : FiberSpace := lp.single 2 0 1
      refine ⟨g, ?_, Or.inl (by simp [g])⟩
      rw [← hz]
      exact (zero_hopping_kernel lam ξ hlam.ne' hξ.ne' g).mpr (fun n hn ↦ by simp [g, hn])
    · obtain ⟨g, hg0, hAg⟩ := supercritical_zero_mode lam ξ J hξ hpos hg
      refine ⟨g, hAg, ?_⟩
      by_contra! h
      apply hg0
      apply lp.ext
      apply recurs_unique (coefficient lam ξ J 0) (g : State) 0
        ((eigen_eq_iff_recurs lam ξ J hpos.ne' 0 g).mp (by simpa using hAg))
        (fun n ↦ by simp) h.1 h.2
  obtain ⟨g, hg0, hsites⟩ := hex
  let f := unitaryGauge k g
  have hf : A f = 0 := by
    rw [show A f = unitaryGauge k (hamiltonian lam ξ J g) from unitaryGauge_intertwines lam ξ k hk g,
      hg0, map_zero]
  have hnonzero (z : ℤ) (hz : g z ≠ 0) : f z ≠ 0 := by
    change phase (-k / 2) z * g z ≠ 0
    exact mul_ne_zero (Complex.exp_ne_zero _) hz
  rcases hsites with h | h
  · exact add_pos_of_pos_of_nonneg (kernelMass_pos_of_nonzero_eval A f hf 0 (hnonzero 0 h))
      (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (kernelMass_pos_of_nonzero_eval A f hf 1 (hnonzero 1 h))

theorem circle_hopping_coe (k : ℝ) :
    ‖1 + fourier 1 (k : MomentumCircle)‖ = hopping k := by
  have hp : fourier 1 (k : MomentumCircle) = phase k 1 := by
    rw [fourier_coe_apply, phase]
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [hp, norm_paper_hopping]

/-- Momenta whose corresponding fiber has a zero eigenvector. -/
def localizedMomentumSet (lam : ℝ) : Set MomentumCircle :=
  {k | ‖1 + fourier 1 k‖ < lam * Real.pi / 4}

theorem localizedMomentumSet_open (lam : ℝ) : IsOpen (localizedMomentumSet lam) :=
  isOpen_lt (continuous_const.add (fourier 1).continuous).norm continuous_const

/-- A nonzero square-summable zero mode exists for every positive strength
and width of the actual two-dimensional arctangent lattice Hamiltonian. -/
theorem cartesian_zero_eigenvector (lam ξ : ℝ) (hlam : 0 < lam) (hξ : 0 < ξ) :
    ∃ u : LatticeSpace, u ≠ 0 ∧ cartesianHamiltonian lam ξ u = 0 := by
  let U := localizedMomentumSet lam
  let F (k : MomentumCircle) := kernelMass (circleHamiltonian lam ξ k) 0 +
    kernelMass (circleHamiltonian lam ξ k) 1
  have hUo : IsOpen U := localizedMomentumSet_open lam
  have hUne : U.Nonempty := by
    refine ⟨(Real.pi : MomentumCircle), ?_⟩
    change ‖1 + fourier 1 (Real.pi : MomentumCircle)‖ < lam * Real.pi / 4
    rw [circle_hopping_coe, hopping_pi]
    positivity
  have hU (k : MomentumCircle) (hk : k ∈ U) : 0 < F k := by
    let x := AddCircle.equivIoc (2 * Real.pi) (-Real.pi) k
    have hx : (x : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := by
      have hr : -Real.pi + 2 * Real.pi = Real.pi := by ring
      exact ⟨x.2.1.le, by simpa only [hr] using x.2.2⟩
    have heq : ((x : ℝ) : MomentumCircle) = k := AddCircle.coe_equivIoc
    have hc : hopping (x : ℝ) < lam * Real.pi / 4 := by
      rw [← circle_hopping_coe, heq]
      exact hk
    change 0 < kernelMass (circleHamiltonian lam ξ k) 0 + kernelMass (circleHamiltonian lam ξ k) 1
    rw [← heq, circleHamiltonian_coe]
    exact physical_fiber_two_sites_mass_pos lam ξ x hlam hξ hx hc
  have hi : Integrable F momentumMeasure :=
    (fiber_kernelMass_integrable lam ξ 0).add (fiber_kernelMass_integrable lam ξ 1)
  have hF0 : 0 ≤ F := fun k ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hp : 0 < ∫ k, F k ∂momentumMeasure := (integral_pos_iff_support_of_nonneg hF0 hi).mpr
    ((hUo.measure_pos momentumMeasure hUne).trans_le (measure_mono fun k hk ↦ (hU k hk).ne'))
  rw [show (fun k ↦ F k) = fun k ↦ kernelMass (circleHamiltonian lam ξ k) 0 +
    kernelMass (circleHamiltonian lam ξ k) 1 from rfl,
    integral_add (fiber_kernelMass_integrable lam ξ 0) (fiber_kernelMass_integrable lam ξ 1),
    ← lattice_kernelMass_fourier_bridge, ← lattice_kernelMass_fourier_bridge] at hp
  let A := rotatedHamiltonian lam ξ
  have hex : ∃ z : ℤ, 0 < kernelMass A (z, (0 : ℤ)) := by
    by_contra! h
    linarith only [hp, h 0, h 1]
  obtain ⟨z, hz⟩ := hex
  let f : LatticeSpace := A.ker.starProjection (lp.single 2 (z, 0) 1)
  have hf : f ≠ 0 := by
    intro h
    change 0 < ‖f‖ ^ 2 at hz
    simp [h] at hz
  have hzero : A f = 0 := LinearMap.mem_ker.mp (A.ker.starProjection_apply_mem _)
  refine ⟨sitePerm rotatedCoordinates f, ?_, ?_⟩
  · intro he
    exact hf ((sitePerm rotatedCoordinates).injective (he.trans (map_zero _).symm))
  · rw [cartesianHamiltonian_intertwines, show rotatedHamiltonian lam ξ f = 0 from hzero, map_zero]

end Arctan
