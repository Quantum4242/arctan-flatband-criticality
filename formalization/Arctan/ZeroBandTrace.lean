import Arctan.ZeroBand

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace ENNReal

noncomputable section

namespace Arctan

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem fiber_kernel_simple (lam ξ k : ℝ) (hlam : 0 < lam) (hξ : 0 < ξ)
    (hk : k ∈ Set.Icc (-Real.pi) Real.pi) (f g : FiberSpace) (hf : f ≠ 0)
    (hAf : complexHamiltonian lam ξ k f = 0) (hAg : complexHamiltonian lam ξ k g = 0) :
    ∃ c : ℂ, g = c • f := by
  let U := unitaryGauge k
  obtain ⟨u, rfl⟩ := U.surjective f
  obtain ⟨v, rfl⟩ := U.surjective g
  have hu : u ≠ 0 := fun h ↦ hf (by rw [h, map_zero])
  have hU : hamiltonian lam ξ (hopping k) u = 0 :=
    U.injective ((unitaryGauge_intertwines lam ξ k hk u).symm.trans
      (hAf.trans (map_zero U).symm))
  have hV : hamiltonian lam ξ (hopping k) v = 0 :=
    U.injective ((unitaryGauge_intertwines lam ξ k hk v).symm.trans
      (hAg.trans (map_zero U).symm))
  have hprop : ∃ c : ℂ, v = c • u := by
    by_cases hj : hopping k = 0
    · rw [hj] at hU hV
      have hsupU := (zero_hopping_kernel lam ξ hlam.ne' hξ.ne' u).mp hU
      have hsupV := (zero_hopping_kernel lam ξ hlam.ne' hξ.ne' v).mp hV
      have hu0 : u 0 ≠ 0 := by
        intro h
        apply hu
        apply lp.ext
        funext n
        by_cases hn : n = 0
        · simpa only [hn]
        · exact hsupU n hn
      refine ⟨v 0 / u 0, ?_⟩
      apply lp.ext
      funext n
      change v n = (v 0 / u 0) * u n
      by_cases hn : n = 0
      · rw [hn, div_mul_cancel₀ _ hu0]
      · rw [hsupU n hn, hsupV n hn, mul_zero]
    · exact eigenspace_simple lam ξ (hopping k) hj 0 u v hu
        (by simpa using hU) (by simpa using hV)
  obtain ⟨c, rfl⟩ := hprop
  exact ⟨c, map_smul U c u⟩

private theorem fiber_kernelMass_rankOne (A : FiberOp) (u : FiberSpace) (hu : ‖u‖ = 1)
    (hAu : A u = 0) (hspan : ∀ f : FiberSpace, A f = 0 → ∃ c : ℂ, f = c • u) (z : ℤ) :
    kernelMass A z = ‖u z‖ ^ 2 := by
  let δ : FiberSpace := lp.single 2 z 1
  let w : FiberSpace := A.ker.starProjection δ
  obtain ⟨c, hc⟩ := hspan w (LinearMap.mem_ker.mp (A.ker.starProjection_apply_mem δ))
  have hup : A.ker.starProjection u = u :=
    Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_ker.mpr hAu)
  have he := A.ker.inner_starProjection_left_eq_right u δ
  change ⟪A.ker.starProjection u, δ⟫_ℂ = ⟪u, w⟫_ℂ at he
  rw [hup, hc, inner_smul_right, inner_self_eq_one_of_norm_eq_one hu, mul_one] at he
  have hδ : ⟪u, δ⟫_ℂ = star (u z) := by
    change ⟪u, (lp.single 2 z (1 : ℂ) : FiberSpace)⟫_ℂ = _
    rw [lp.inner_single_right, RCLike.inner_apply, one_mul]
    rfl
  rw [hδ] at he
  change ‖w‖^2 = _
  rw [hc, norm_smul, hu, mul_one, ← he, norm_star]

/-- The sum of diagonal masses of a localized fiber is exactly one, including
the diagonal fiber at the edge of the Brillouin zone. -/
theorem fiber_zero_mass_total (lam ξ : ℝ) (hlam : 0 < lam) (hξ : 0 < ξ) (k : MomentumCircle) :
    ∑' z : ℤ, ENNReal.ofReal (kernelMass (circleHamiltonian lam ξ k) z) =
      (localizedMomentumSet lam).indicator (fun _ ↦ (1 : ℝ≥0∞)) k := by
  classical
  let x := AddCircle.equivIoc (2 * Real.pi) (-Real.pi) k
  have hx : (x : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := by
    have hr : -Real.pi + 2 * Real.pi = Real.pi := by ring
    exact ⟨x.2.1.le, by simpa only [hr] using x.2.2⟩
  have heq : ((x : ℝ) : MomentumCircle) = k := AddCircle.coe_equivIoc
  have hloc : k ∈ localizedMomentumSet lam ↔ 4 * hopping (x : ℝ) / Real.pi < lam := by
    change ‖1 + fourier 1 k‖ < lam * Real.pi / 4 ↔ _
    rw [← heq, circle_hopping_coe, div_lt_iff₀ Real.pi_pos]
    constructor <;> intro h <;> linarith only [h]
  let A := complexHamiltonian lam ξ x
  have hA : circleHamiltonian lam ξ k = A := by rw [← heq, circleHamiltonian_coe]
  have hker : (∃ f : FiberSpace, f ≠ 0 ∧ A f = 0) ↔ k ∈ localizedMomentumSet lam :=
    (paper_zero_mode_iff lam ξ x hlam hξ hx).trans hloc.symm
  rw [hA]
  by_cases hk : k ∈ localizedMomentumSet lam
  · rw [Set.indicator_of_mem hk]
    obtain ⟨f, hf, hAf⟩ := hker.mpr hk
    let u := ((‖f‖⁻¹ : ℝ) : ℂ) • f
    have hn := norm_pos_iff.mpr hf
    have hu : ‖u‖ = 1 := by
      change ‖((‖f‖⁻¹ : ℝ) : ℂ) • f‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
        inv_mul_cancel₀ hn.ne']
    have hu0 : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu; exact zero_ne_one hu
    have hAu : A u = 0 := by
      change A (((‖f‖⁻¹ : ℝ) : ℂ) • f) = 0
      rw [map_smul, hAf, smul_zero]
    have hspan (v : FiberSpace) (hv : A v = 0) : ∃ c : ℂ, v = c • u :=
      fiber_kernel_simple lam ξ x hlam hξ hx u v hu0 hAu hv
    simp_rw [fiber_kernelMass_rankOne A u hu hAu hspan]
    have hsum := (mem_squareSummable (u : State)).mp (lp.memℓp u)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z ↦ sq_nonneg _) hsum]
    have he := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u
    simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, hu, one_pow] at he
    rw [← he, ENNReal.ofReal_one]
  · rw [Set.indicator_of_notMem hk]
    have hap (z : ℤ) : kernelMass A z = 0 := by
      let f := A.ker.starProjection (lp.single 2 z (1 : ℂ))
      have hf : f = 0 := by
        by_contra h
        exact hk (hker.mp ⟨f, h, LinearMap.mem_ker.mp (A.ker.starProjection_apply_mem _)⟩)
      change ‖f‖ ^ 2 = 0
      simp [hf]
    simp [hap]

/-- Total zero-energy spectral weight per transverse cell equals the Haar
measure of the localized-fiber subset of the Brillouin zone. -/
theorem zero_mass_per_cell_eq_momentumMeasure (lam ξ : ℝ) (hlam : 0 < lam) (hξ : 0 < ξ) :
    (∑' z : ℤ, ENNReal.ofReal (kernelMass (rotatedHamiltonian lam ξ) (z, (0 : ℤ)))) =
      momentumMeasure (localizedMomentumSet lam) := by
  have hterm (z : ℤ) := ofReal_integral_eq_lintegral_ofReal (fiber_kernelMass_integrable lam ξ z)
    (ae_of_all momentumMeasure fun _ ↦ sq_nonneg _)
  simp_rw [lattice_kernelMass_fourier_bridge, hterm]
  rw [← lintegral_tsum]
  · simp_rw [fiber_zero_mass_total lam ξ hlam hξ]
    rw [lintegral_indicator (localizedMomentumSet_open lam).measurableSet]
    simp
  · intro z
    exact ((fiber_kernelMass_integrable lam ξ z).aemeasurable.ennreal_ofReal)

private theorem momentumMeasure_eq_volume_div (S : Set MomentumCircle) :
    (momentumMeasure S).toReal = ((volume : Measure MomentumCircle) S).toReal /
      (2 * Real.pi) := by
  have hT : 0 < 2 * Real.pi := by positivity
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hT.le]
  exact (mul_div_cancel_left₀ _ hT.ne').symm

/-- Exact localized momentum fraction from the physical Brillouin zone. The
equality case is included in the arcsine branch, which is one there. -/
theorem localizedMomentumMeasure_formula (lam : ℝ) (hlam : 0 < lam) :
    (momentumMeasure (localizedMomentumSet lam)).toReal =
      if lam ≤ 8 / Real.pi then (2 / Real.pi) * Real.arcsin (lam * Real.pi / 8) else 1 := by
  let S := localizedMomentumSet lam
  by_cases hl : lam ≤ 8 / Real.pi
  · rw [ite_eq_left hl, momentumMeasure_eq_volume_div]
    let s := lam * Real.pi / 8
    let a := 2 * Real.arccos s
    have hs0 : 0 < s := by dsimp [s]; positivity
    have hs1 : s ≤ 1 := by dsimp [s]; linarith only [(le_div_iff₀ Real.pi_pos).mp hl]
    have ha0 : 0 ≤ a := mul_nonneg (by norm_num) (Real.arccos_nonneg _)
    have hapi : a < Real.pi := by
      have h := Real.arcsin_pos.mpr hs0
      dsimp only [a]
      rw [Real.arccos_eq_pi_div_two_sub_arcsin]
      linarith only [h]
    have hpre : ((↑) : ℝ → MomentumCircle) ⁻¹' S ∩ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) =
        Set.Ioc (-Real.pi) Real.pi \ Set.Icc (-a) a := by
      ext x
      have hnum : -Real.pi + 2 * Real.pi = Real.pi := by ring
      have habs : |x| / 2 = |x / 2| := by rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
      rw [hnum, Set.mem_inter_iff, Set.mem_sdiff]
      constructor
      · rintro ⟨hx, hz⟩
        refine ⟨hz, ?_⟩
        have hc : hopping x < lam * Real.pi / 4 := by
          rw [← circle_hopping_coe]
          exact hx
        have hz' : x ∈ Set.Icc (-Real.pi) Real.pi := ⟨hz.1.le, hz.2⟩
        rw [hopping_eq x hz'] at hc
        have hcos : Real.cos (|x| / 2) < Real.cos (Real.arccos s) := by
          rw [habs, Real.cos_abs, Real.cos_arccos (by linarith) hs1]
          dsimp [s]
          linarith only [hc]
        have hab : |x| ≤ Real.pi := abs_le.mpr ⟨hz.1.le, hz.2⟩
        have hlt := (Real.strictAntiOn_cos.lt_iff_gt
          (show |x| / 2 ∈ Set.Icc 0 Real.pi from ⟨by positivity, by linarith [Real.pi_pos]⟩)
          (show Real.arccos s ∈ Set.Icc 0 Real.pi from ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)).mp hcos
        intro h
        have hax : |x| ≤ a := abs_le.mpr ⟨h.1, h.2⟩
        dsimp [a] at hax
        linarith only [hax, hlt]
      · rintro ⟨hz, ha⟩
        refine ⟨?_, hz⟩
        change ‖1 + fourier 1 (x : MomentumCircle)‖ < lam * Real.pi / 4
        rw [circle_hopping_coe, hopping_eq x ⟨hz.1.le, hz.2⟩]
        have hax : a < |x| := lt_of_not_ge (fun h ↦ ha ⟨(abs_le.mp h).1, (abs_le.mp h).2⟩)
        have hab : |x| ≤ Real.pi := abs_le.mpr ⟨hz.1.le, hz.2⟩
        have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg s)
          (show |x| / 2 ≤ Real.pi by linarith [Real.pi_pos])
          (show Real.arccos s < |x| / 2 by dsimp [a] at hax; linarith)
        rw [habs, Real.cos_abs, Real.cos_arccos (by linarith) hs1] at hcos
        dsimp [s] at hcos
        linarith only [hcos]
    have hvol := AddCircle.add_projection_respects_measure (2 * Real.pi) (-Real.pi)
      (localizedMomentumSet_open lam).measurableSet
    change (volume : Measure MomentumCircle) S = volume
      (((↑) : ℝ → MomentumCircle) ⁻¹' S ∩ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)) at hvol
    rw [hpre, measure_sdiff
      (show Set.Icc (-a) a ⊆ Set.Ioc (-Real.pi) Real.pi from fun _ h ↦
        ⟨by linarith [h.1], by linarith [h.2]⟩)
      measurableSet_Icc.nullMeasurableSet
      (by simp [Real.volume_Icc]), Real.volume_Ioc, Real.volume_Icc,
      ← ENNReal.ofReal_sub (Real.pi - -Real.pi) (by linarith : 0 ≤ a - -a)] at hvol
    change ((volume : Measure MomentumCircle) S).toReal / (2 * Real.pi) =
      (2 / Real.pi) * Real.arcsin s
    rw [hvol, ENNReal.toReal_ofReal (by linarith : 0 ≤ Real.pi - -Real.pi - (a - -a))]
    dsimp [a]
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    field_simp [Real.pi_ne_zero]
    ring
  · rw [ite_eq_right hl]
    have h : S = Set.univ := by
      ext k
      have hT : 0 < 2 * Real.pi := by positivity
      let x := AddCircle.equivIoc (2 * Real.pi) (-Real.pi) k
      have he : ((x : ℝ) : MomentumCircle) = k := AddCircle.coe_equivIoc
      change (‖1 + fourier 1 k‖ < lam * Real.pi / 4) ↔ k ∈ Set.univ
      rw [← he, circle_hopping_coe]
      have hs : 2 < lam * Real.pi / 4 := by
        linarith only [(div_lt_iff₀ Real.pi_pos).mp (lt_of_not_ge hl)]
      have hbound : hopping (x : ℝ) ≤ 2 := by
        unfold hopping
        have hh := abs_le.mpr ⟨Real.neg_one_le_cos ((x : ℝ) / 2), Real.cos_le_one ((x : ℝ) / 2)⟩
        linarith only [hh]
      exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ hbound.trans_lt hs⟩
    change (momentumMeasure S).toReal = 1
    rw [h, measure_univ, ENNReal.toReal_one]

/-- Exact summed zero-band weight per transverse cell, in the original
coupling convention. -/
theorem zero_mass_per_cell_formula (lam ξ : ℝ) (hlam : 0 < lam) (hξ : 0 < ξ) :
    (∑' z : ℤ, kernelMass (rotatedHamiltonian lam ξ) (z, (0 : ℤ))) =
      if lam ≤ 8 / Real.pi then (2 / Real.pi) * Real.arcsin (lam * Real.pi / 8) else 1 := by
  have h := congrArg ENNReal.toReal (zero_mass_per_cell_eq_momentumMeasure lam ξ hlam hξ)
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)] at h
  let f (z : ℤ) := kernelMass (rotatedHamiltonian lam ξ) (z, (0 : ℤ))
  have he : (fun z ↦ (ENNReal.ofReal (f z)).toReal) = f :=
    funext fun z ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  change (∑' z, (ENNReal.ofReal (f z)).toReal) = _ at h
  rw [he] at h
  exact h.trans (localizedMomentumMeasure_formula lam hlam)

end Arctan
