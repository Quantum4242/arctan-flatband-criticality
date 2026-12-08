import Arctan.LatticeSpectrum

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section

namespace Arctan

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Periodic complex-gauge fibers on the momentum circle. -/
def circleHamiltonian (lam ξ : ℝ) (k : MomentumCircle) : FiberOp :=
  diagonal lam ξ - ((1 + fourier 1 k) • shift 1 + (1 + fourier (-1) k) • shift (-1))

theorem circleHamiltonian_coe (lam ξ k : ℝ) :
    circleHamiltonian lam ξ (k : MomentumCircle) = complexHamiltonian lam ξ k := by
  have hp (n : ℤ) : (fourier n) (k : MomentumCircle) = phase k n := by
    rw [fourier_coe_apply, phase]
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  simp only [circleHamiltonian, complexHamiltonian, hp]

theorem circleHamiltonian_continuous (lam ξ : ℝ) :
    Continuous (circleHamiltonian lam ξ) :=
  continuous_const.sub (((continuous_const.add (fourier 1).continuous).smul continuous_const).add
    ((continuous_const.add (fourier (-1)).continuous).smul continuous_const))

theorem circleHamiltonian_selfAdjoint (lam ξ : ℝ) (k : MomentumCircle) :
    IsSelfAdjoint (circleHamiltonian lam ξ k) := by
  let x := AddCircle.equivIoc (2 * Real.pi) (-Real.pi) k
  have hx : (x : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := by
    have hr : -Real.pi + 2 * Real.pi = Real.pi := by ring
    exact ⟨x.2.1.le, by simpa only [hr] using x.2.2⟩
  have hs : ((x : ℝ) : MomentumCircle) = k := AddCircle.coe_equivIoc
  rw [← hs, circleHamiltonian_coe, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  let U := unitaryGauge (x : ℝ)
  let w := U.symm u
  let z := U.symm v
  have hw : U w = u := U.apply_symm_apply u
  have hz : U z = v := U.apply_symm_apply v
  change ⟪complexHamiltonian lam ξ (x : ℝ) u, v⟫_ℂ =
    ⟪u, complexHamiltonian lam ξ (x : ℝ) v⟫_ℂ
  rw [← hw, ← hz]
  change ⟪complexHamiltonian lam ξ (x : ℝ) (unitaryGauge (x : ℝ) w), unitaryGauge (x : ℝ) z⟫_ℂ =
    ⟪unitaryGauge (x : ℝ) w, complexHamiltonian lam ξ (x : ℝ) (unitaryGauge (x : ℝ) z)⟫_ℂ
  simp only [unitaryGauge_intertwines lam ξ (x : ℝ) hx, LinearIsometryEquiv.inner_map_map]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (hamiltonian_selfAdjoint lam ξ (hopping (x : ℝ)))) w z

private theorem latticePower_finite_support (lam ξ : ℝ) (u : LatticeSpace)
    (hu : (Function.support (u : LatticeState)).Finite) (m : ℕ) :
    (Function.support (((rotatedHamiltonian lam ξ)^m) u : LatticeState)).Finite := by
  induction m with
  | zero => simpa only [pow_zero, one_apply_eq_self] using hu
  | succ m ih =>
    rw [pow_succ']
    change (Function.support (rotatedHamiltonian lam ξ (((rotatedHamiltonian lam ξ)^m) u) :
      LatticeState)).Finite
    exact rotatedHamiltonian_finite_support lam ξ _ ih

private theorem latticeSingle_support (z : ℤ) :
    (Function.support ((lp.single 2 (z, 0) (1 : ℂ) : LatticeSpace) : LatticeState)).Finite := by
  apply (Set.finite_singleton (z, (0 : ℤ))).subset
  intro p hp
  by_contra hn
  exact hp (by simp [show p ≠ (z, 0) from hn])

private theorem transverseFourier_single (k : ℝ) (z : ℤ) :
    transverseFourier k (lp.single 2 (z, (0 : ℤ)) (1 : ℂ) : LatticeSpace) =
      (lp.single 2 z (1 : ℂ) : FiberSpace) := by
  funext i
  rw [transverseFourier, tsum_eq_single 0]
  · by_cases h : i = z
    · subst i
      simp [phase]
    · have hn : (i, (0 : ℤ)) ≠ (z, 0) := fun hp ↦ h (congrArg Prod.fst hp)
      simp [hn, h]
  · intro η hη
    have hn : (i, η) ≠ (z, 0) := fun hp ↦ hη (congrArg Prod.snd hp)
    simp [hn]

private theorem transverseFourier_latticePower (lam ξ k : ℝ) (z : ℤ) (m : ℕ) :
    transverseFourier k (((rotatedHamiltonian lam ξ)^m)
      (lp.single 2 (z, (0 : ℤ)) (1 : ℂ) : LatticeSpace)) =
    (((complexHamiltonian lam ξ k)^m) (lp.single 2 z (1 : ℂ) : FiberSpace) : State) := by
  let u : LatticeSpace := lp.single 2 (z, 0) 1
  induction m with
  | zero =>
    simpa only [pow_zero, one_apply_eq_self] using transverseFourier_single k z
  | succ m ih =>
    funext i
    rw [pow_succ', pow_succ']
    change transverseFourier k (rotatedHamiltonian lam ξ (((rotatedHamiltonian lam ξ)^m) u)) i =
      complexHamiltonian lam ξ k (((complexHamiltonian lam ξ k)^m) (lp.single 2 z 1)) i
    rw [transverseFourier_rotatedHamiltonian lam ξ k _ (latticePower_finite_support lam ξ u
      (latticeSingle_support z) m), ih, complexHamiltonian_apply]

private theorem integral_latticeFourierPoly_zero (S : Finset ℤ) (u : LatticeSpace)
    (hu : ∀ z η : ℤ, η ∉ S → u (z, η) = 0) (i : ℤ) :
    (∫ k : MomentumCircle, latticeFourierPoly S u k i ∂momentumMeasure) = u (i, 0) := by
  classical
  have hfourier (n : ℤ) :
      (∫ k : MomentumCircle, fourier n k ∂momentumMeasure) = if 0 = n then 1 else 0 := by
    simpa only [fourier_zero, star_one, one_mul] using integral_star_fourier_mul_fourier 0 n
  simp only [latticeFourierPoly, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, latticeColumn_apply]
  rw [integral_finsetSum]
  · calc
      _ = ∫ k : MomentumCircle, fourier (-(0 : ℤ)) k * u (i, 0) ∂momentumMeasure := by
        apply Finset.sum_eq_single 0
        · intro η _ hη
          rw [integral_mul_const, hfourier, ite_eq_right (by omega : ¬ (0 : ℤ) = -η), zero_mul]
        · intro h
          rw [hu i 0 h, integral_mul_const, mul_zero]
      _ = _ := by rw [integral_mul_const, hfourier, neg_zero, ite_eq_left rfl, one_mul]
  · intro η _
    exact ((fourier (-η)).continuous.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Exact identity for all diagonal moments at a physical lattice site in one
transverse cell, with normalized Haar measure in the fiber integral. -/
theorem diagonal_moments_fourier_bridge (lam ξ : ℝ) (z : ℤ) (m : ℕ) :
    (((rotatedHamiltonian lam ξ)^m) (lp.single 2 (z, (0 : ℤ)) (1 : ℂ) : LatticeSpace)) (z, 0) =
      ∫ k : MomentumCircle,
        (((circleHamiltonian lam ξ k)^m) (lp.single 2 z (1 : ℂ) : FiberSpace)) z
        ∂momentumMeasure := by
  classical
  let u : LatticeSpace := ((rotatedHamiltonian lam ξ)^m) (lp.single 2 (z, 0) 1)
  have hu := latticePower_finite_support lam ξ (lp.single 2 (z, 0) 1) (latticeSingle_support z) m
  let S := (hu.image Prod.snd).toFinset
  have hS (i η : ℤ) (hη : η ∉ S) : u (i, η) = 0 := by
    by_contra h
    exact hη (Set.Finite.mem_toFinset _ |>.mpr ⟨(i, η), h, rfl⟩)
  rw [← integral_latticeFourierPoly_zero S u hS z]
  apply integral_congr_ae
  apply ae_of_all
  intro k
  let x := AddCircle.equivIoc (2 * Real.pi) (-Real.pi) k
  have hs : ((x : ℝ) : MomentumCircle) = k := AddCircle.coe_equivIoc
  change latticeFourierPoly S u k z = ((circleHamiltonian lam ξ k ^ m)
    (lp.single 2 z (1 : ℂ) : FiberSpace)) z
  rw [← hs, circleHamiltonian_coe, latticeFourierPoly_apply S u hS]
  exact congrFun (transverseFourier_latticePower lam ξ (x : ℝ) z m) z

end Arctan
