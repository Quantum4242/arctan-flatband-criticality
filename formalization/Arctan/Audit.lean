import Arctan
import Lean.Util.CollectAxioms

open Lean Elab Command

/-- Check the transitive dependencies of every available declaration from the library modules. -/
elab "#audit_arctan" : command => do
  let env ← getEnv
  let modules := [`Arctan.Model, `Arctan.Hilbert, `Arctan.Recurrence, `Arctan.Tail, `Arctan.Threshold,
    `Arctan.Compact, `Arctan.Fredholm, `Arctan.Isolation, `Arctan.WeylBands, `Arctan.Symmetry,
    `Arctan.SpectralGapBound, `Arctan.Variational, `Arctan.Lattice, `Arctan.Quasimodes,
    `Arctan.FourierParseval, `Arctan.KernelProjectionLimit, `Arctan.LatticeSpectrum,
    `Arctan.FourierMoments, `Arctan.DiagonalCFC, `Arctan.ZeroBand]
  let moduleIds := modules.filterMap env.getModuleIdx?
  unless moduleIds.length == modules.length do
    throwError "Arctan audit did not find all library modules"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let decls ← env.constants.foldM (init := #[]) fun acc name _ => do
    if env.getModuleIdxFor? name |>.any (fun i ↦ moduleIds.contains i) then
      return acc.push name
    return acc
  if decls.isEmpty then
    throwError "Arctan audit did not find any declarations"
  for name in decls do
    for ax in (← collectAxioms name) do
      unless allowed.contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
  logInfo m!"Audited {decls.size} Arctan declarations; only standard Lean axioms allowed."

#audit_arctan

#print axioms Arctan.cartesian_rotated
#print axioms Arctan.rotated_separated
#print axioms Arctan.unitaryGauge_intertwines
#print axioms Arctan.hamiltonian_selfAdjoint
#print axioms Arctan.eigenspace_simple
#print axioms Arctan.zero_hopping_kernel
#print axioms Arctan.supercritical_right_tail
#print axioms Arctan.supercritical_zero_mode
#print axioms Arctan.zero_mode_iff_supercritical
#print axioms Arctan.paper_zero_mode_iff
#print axioms Arctan.multiplier_compact
#print axioms Arctan.defectDiagonal_compact
#print axioms Arctan.hamiltonian_sub_energy_fredholm
#print axioms Arctan.supercritical_zero_isolated
#print axioms Arctan.outside_bands_discrete
#print axioms Arctan.essentialSpectrum_eq_bands
#print axioms Arctan.supercritical_gap_isLeast
#print axioms Arctan.supercritical_gap_eigen_of_lt_band
#print axioms Arctan.supercritical_gap_lt_band
#print axioms Arctan.supercritical_gap_isolated_simple
#print axioms Arctan.hamiltonian_spectrum_neg
#print axioms Arctan.supercritical_gap_scale
#print axioms Arctan.zero_hopping_gap
#print axioms Arctan.mul_norm_le_of_gap_on_kernel_orthogonal
#print axioms Arctan.supercritical_gap_isLeast_negativeChiral
#print axioms Arctan.supercritical_gap_lipschitz
#print axioms Arctan.supercritical_gap_sq_sub_concave
#print axioms Arctan.physical_fiber_gap_uniform
#print axioms Arctan.cartesianHamiltonian_intertwines
#print axioms Arctan.cartesianHamiltonian_selfAdjoint
#print axioms Arctan.transverseFourier_rotatedHamiltonian
#print axioms Arctan.real_mem_spectrum_iff_relative_residual
#print axioms Arctan.cartesian_spectrum_eq_rotated
#print axioms Arctan.fiber_spectrum_subset_cartesianSpectrum
#print axioms Arctan.cartesian_positive_spectrum_accumulates_at_zero
#print axioms Arctan.latticeFourierPoly_parseval
#print axioms Arctan.cartesian_spectrum_eq_fiber_union
#print axioms Arctan.cartesian_zero_mem_and_isolated_iff
#print axioms Arctan.cartesian_positive_gap_attained
#print axioms Arctan.cartesian_supercritical_zero_eigenvector
#print axioms Arctan.cfc_kernelCutoff_tendsto_projection
#print axioms Arctan.diagonal_moments_fourier_bridge
#print axioms Arctan.diagonal_cfc_fourier_bridge
#print axioms Arctan.lattice_kernelMass_fourier_bridge
#print axioms Arctan.cartesian_zero_eigenvector
