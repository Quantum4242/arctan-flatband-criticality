import Arctan.Lattice
import Mathlib.Analysis.Normed.Ring.InfiniteSum

set_option autoImplicit false
open scoped ENNReal InnerProductSpace
noncomputable section
namespace Arctan

private theorem tensorSq_summable (u v : FiberSpace) :
    Summable (fun p : ℤ × ℤ ↦ ‖u p.1‖ ^ 2 * ‖v p.2‖ ^ 2) :=
  by
    have hu := (mem_squareSummable (u : State)).mp (lp.memℓp u)
    have hv := (mem_squareSummable (v : State)).mp (lp.memℓp v)
    exact @Summable.mul_of_nonneg ℤ ℤ (fun n ↦ ‖u n‖ ^ (2 : ℕ))
      (fun n ↦ ‖v n‖ ^ (2 : ℕ)) hu hv (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)

/-- Pointwise tensor product of two square-summable sequences. -/
def latticeTensor (u v : FiberSpace) : LatticeSpace :=
  ⟨fun p ↦ u p.1 * v p.2, (mem_squareSummable _).mpr (by
    simpa only [norm_mul, mul_pow] using tensorSq_summable u v)⟩

@[simp] theorem latticeTensor_apply (u v : FiberSpace) (p : ℤ × ℤ) :
    latticeTensor u v p = u p.1 * v p.2 := rfl

theorem norm_latticeTensor (u v : FiberSpace) :
    ‖latticeTensor u v‖ = ‖u‖ * ‖v‖ := by
  have eq_sq (ι : Type) (x : HSpace ι) : ‖x‖ ^ 2 = ∑' i : ι, ‖x i‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
    simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using h
  have hs : ‖latticeTensor u v‖ ^ 2 = (‖u‖ * ‖v‖)^2 := by
    rw [mul_pow, eq_sq (ℤ × ℤ), eq_sq ℤ, eq_sq ℤ]
    simp only [latticeTensor_apply, norm_mul, mul_pow]
    exact (((mem_squareSummable (u : State)).mp (lp.memℓp u)).tsum_mul_tsum
      ((mem_squareSummable (v : State)).mp (lp.memℓp v)) (tensorSq_summable u v)).symm
  nlinarith [norm_nonneg (latticeTensor u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

private theorem norm_shift_apply (d : ℤ) (u : FiberSpace) : ‖shift d u‖ = ‖u‖ :=
  (sitePerm (Equiv.addRight d)).norm_map u

private theorem latticeTensor_residual_le (lam ξ k s : ℝ) (u v : FiberSpace) :
    ‖rotatedHamiltonian lam ξ (latticeTensor u v) - (s : ℂ) • latticeTensor u v‖ ≤
      ‖complexHamiltonian lam ξ k u - (s : ℂ) • u‖ * ‖v‖ +
        ‖u‖ * (‖shift 1 v - phase k 1 • v‖ + ‖shift (-1) v - phase k (-1) • v‖) := by
  let a := shift 1 v - phase k 1 • v
  let b := shift (-1) v - phase k (-1) • v
  let p := latticeTensor (complexHamiltonian lam ξ k u - (s : ℂ) • u) v
  let q := latticeTensor (shift 1 u) a + latticeTensor (shift (-1) u) b
  have hid : rotatedHamiltonian lam ξ (latticeTensor u v) - (s : ℂ) • latticeTensor u v =
      p - q := by
    apply lp.ext
    funext n
    simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, rotatedHamiltonian_apply, rotated, latticeTensor_apply, p, q, a, b,
      complexHamiltonian_apply, paperFiber, shift_apply]
    simp only [sub_eq_add_neg]
    ring
  rw [hid]
  apply (norm_sub_le _ _).trans
  have hq := norm_add_le (latticeTensor (shift 1 u) a) (latticeTensor (shift (-1) u) b)
  rw [norm_latticeTensor, norm_latticeTensor, norm_shift_apply, norm_shift_apply, ← mul_add] at hq
  change ‖p‖ + ‖q‖ ≤ _
  rw [show ‖p‖ = _ from norm_latticeTensor _ _]
  exact add_le_add le_rfl hq

/-- Every physical fiber spectral point belongs to the actual infinite
two-dimensional lattice spectrum. -/
theorem fiber_spectrum_subset_rotatedSpectrum (lam ξ k : ℝ)
    (hk : k ∈ Set.Icc (-Real.pi) Real.pi) :
    spectrum ℂ (hamiltonian lam ξ (hopping k)) ⊆ spectrum ℂ (rotatedHamiltonian lam ξ) := by
  intro z hz
  have hs := IsSelfAdjoint.mem_spectrum_eq_re (hamiltonian_selfAdjoint lam ξ (hopping k)) hz
  let s := z.re
  have hreal : (s : ℂ) ∈ spectrum ℂ (hamiltonian lam ξ (hopping k)) := hs ▸ hz
  rw [hs]
  apply (real_mem_spectrum_iff_relative_residual (rotatedHamiltonian lam ξ)
    (rotatedHamiltonian_selfAdjoint lam ξ) s).mpr
  intro r hr
  obtain ⟨f, hf⟩ := (real_mem_spectrum_iff_relative_residual _
    (hamiltonian_selfAdjoint lam ξ (hopping k)) s).mp hreal (r / 2) (by positivity)
  let u := unitaryGauge k f
  have huf : ‖complexHamiltonian lam ξ k u - (s : ℂ) • u‖ < r / 2 * ‖u‖ := by
    change ‖complexHamiltonian lam ξ k (unitaryGauge k f) - (s : ℂ) • unitaryGauge k f‖ <
      r / 2 * ‖unitaryGauge k f‖
    rw [unitaryGauge_intertwines lam ξ k hk f, ← map_smul, ← map_sub,
      (unitaryGauge k).norm_map, (unitaryGauge k).norm_map]
    exact hf
  obtain ⟨L, hL⟩ := exists_nat_gt ((8 / r)^2)
  have hLp : 0 < L := by exact_mod_cast (sq_nonneg (8 / r) |>.trans_lt hL)
  let v := waveBlock k 0 L
  have hv : 8 / r < ‖v‖ := by
    have hnorm := norm_waveBlock_sq k 0 L
    change ‖v‖ ^ 2 = (L : ℝ) at hnorm
    rw [← hnorm] at hL
    by_contra! hn
    exact hL.not_ge (pow_le_pow_left₀ (norm_nonneg v) hn 2)
  have hvp : 0 < ‖v‖ := (by positivity : 0 < 8 / r).trans hv
  have hcost : 4 ≤ r / 2 * ‖v‖ := by
    have h := (div_lt_iff₀ hr).mp hv
    linarith only [h]
  have hshift₁ := waveBlock_translation_error k 0 L hLp 1 (Or.inl rfl)
  have hshift₂ := waveBlock_translation_error k 0 L hLp (-1) (Or.inr rfl)
  have hbnd : ‖u‖ * (‖shift 1 v - phase k 1 • v‖ + ‖shift (-1) v - phase k (-1) • v‖) ≤
      r / 2 * ‖u‖ * ‖v‖ := by
    calc
      _ ≤ ‖u‖ * (2 + 2) := mul_le_mul_of_nonneg_left (add_le_add hshift₁ hshift₂) (norm_nonneg _)
      _ ≤ ‖u‖ * (r / 2 * ‖v‖) :=
        mul_le_mul_of_nonneg_left (by linarith only [hcost]) (norm_nonneg _)
      _ = _ := by ring
  use latticeTensor u v
  rw [norm_latticeTensor]
  have hres := latticeTensor_residual_le lam ξ k s u v
  have hstrict := mul_lt_mul_of_pos_right huf hvp
  linarith only [hres, hstrict, hbnd]


/-- Cartesian and rotated descriptions have exactly the same complex spectrum. -/
theorem cartesian_spectrum_eq_rotated (lam ξ : ℝ) :
    spectrum ℂ (cartesianHamiltonian lam ξ) = spectrum ℂ (rotatedHamiltonian lam ξ) := by
  let U : LatticeOp := (sitePerm rotatedCoordinates).toContinuousLinearMap
  let V : LatticeOp := (sitePerm rotatedCoordinates.symm).toContinuousLinearMap
  have hUV : U * V = 1 := by
    apply ContinuousLinearMap.ext
    intro u
    apply lp.ext
    funext p
    change u (rotatedCoordinates.symm (rotatedCoordinates p)) = u p
    exact congrArg (fun q : ℤ × ℤ ↦ u q) (Equiv.symm_apply_apply rotatedCoordinates p)
  have hVU : V * U = 1 := by
    apply ContinuousLinearMap.ext
    intro u
    apply lp.ext
    funext p
    change u (rotatedCoordinates (rotatedCoordinates.symm p)) = u p
    exact congrArg (fun q : ℤ × ℤ ↦ u q) (Equiv.apply_symm_apply rotatedCoordinates p)
  let a : LatticeOpˣ := ⟨U, V, hUV, hVU⟩
  change spectrum ℂ ((a : LatticeOp) * rotatedHamiltonian lam ξ * (↑a⁻¹ : LatticeOp)) = _
  exact spectrum.units_conjugate

theorem fiber_spectrum_subset_cartesianSpectrum (lam ξ k : ℝ)
    (hk : k ∈ Set.Icc (-Real.pi) Real.pi) :
    spectrum ℂ (hamiltonian lam ξ (hopping k)) ⊆ spectrum ℂ (cartesianHamiltonian lam ξ) := by
  rw [cartesian_spectrum_eq_rotated]
  exact fiber_spectrum_subset_rotatedSpectrum lam ξ k hk

/-- The actual two-dimensional spectrum has positive energies arbitrarily
close to zero at and below the physical threshold. -/
theorem cartesian_positive_spectrum_accumulates_at_zero (lam ξ : ℝ)
    (hlam : 0 < lam) (hξ : 0 < ξ) (hcrit : lam ≤ 8 / Real.pi) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ s < ε ∧ (s : ℂ) ∈ spectrum ℂ (cartesianHamiltonian lam ξ) := by
  let s := min (ε / 2) 1
  have hs : 0 < s := lt_min (by positivity) zero_lt_one
  refine ⟨s, hs, (min_le_left _ _).trans_lt (by linarith), ?_⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  apply fiber_spectrum_subset_cartesianSpectrum lam ξ 0 h0
  rw [show hopping 0 = 2 by simp [hopping]]
  apply band_mem_spectrum lam ξ 2 (lam * (Real.pi / 2)) s (by norm_num)
    (Or.inl (potential_atTop lam ξ hξ))
  have ha : lam * (Real.pi / 2) ≤ 4 := by
    linarith only [(le_div_iff₀ Real.pi_pos).mp hcrit]
  have hs1 : s ≤ 1 := min_le_right _ _
  have hapos : 0 < lam * (Real.pi / 2) := by positivity
  exact abs_le.mpr ⟨by linarith only [hs1, hapos], by linarith only [ha, hs]⟩

end Arctan
