import Arctan.Variational

set_option autoImplicit false

open scoped InnerProductSpace

noncomputable section

namespace Arctan

abbrev LatticeSpace := HSpace (ℤ × ℤ)
abbrev LatticeOp := LatticeSpace →L[ℂ] LatticeSpace

def latticeShift (d : ℤ × ℤ) : LatticeOp :=
  (sitePerm (Equiv.addRight d)).toContinuousLinearMap

@[simp] theorem latticeShift_apply (d : ℤ × ℤ) (u : LatticeSpace) (p : ℤ × ℤ) :
    latticeShift d u p = u (p + d) := rfl

private theorem latticeShift_inner (d : ℤ × ℤ) (u v : LatticeSpace) :
    ⟪latticeShift d u, v⟫_ℂ = ⟪u, latticeShift (-d) v⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [latticeShift_apply]
  have h := (Equiv.addRight (-d)).tsum_eq (fun p : ℤ × ℤ ↦ ⟪u (p + d), v p⟫_ℂ)
  simpa [add_assoc] using h.symm

def latticeDiagonal (lam ξ : ℝ) : LatticeOp :=
  multiplier (fun p : ℤ × ℤ ↦ (potential lam ξ p.1 : ℂ)) (|lam| * (Real.pi / 2))
    (fun p ↦ by simpa [Real.norm_eq_abs] using abs_potential_le lam ξ p.1)

private theorem latticeDiagonal_inner (lam ξ : ℝ) (u v : LatticeSpace) :
    ⟪latticeDiagonal lam ξ u, v⟫_ℂ = ⟪u, latticeDiagonal lam ξ v⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro p
  change ⟪(potential lam ξ p.1 : ℂ) • u p, v p⟫_ℂ =
    ⟪u p, (potential lam ξ p.1 : ℂ) • v p⟫_ℂ
  rw [inner_smul_left, inner_smul_right,
    show starRingEnd ℂ (potential lam ξ p.1 : ℂ) = (potential lam ξ p.1 : ℂ) from
      RCLike.conj_ofReal (potential lam ξ p.1)]

/-- The two-dimensional nearest-neighbour Hamiltonian in the physical
rotated coordinates of Eq. (11). -/
def rotatedHamiltonian (lam ξ : ℝ) : LatticeOp :=
  latticeDiagonal lam ξ -
    (latticeShift (1, 0) + latticeShift (-(1, 0) : ℤ × ℤ) +
      (latticeShift (1, 1) + latticeShift (-(1, 1) : ℤ × ℤ)))

theorem rotatedHamiltonian_apply (lam ξ : ℝ) (u : LatticeSpace) (p : ℤ × ℤ) :
    rotatedHamiltonian lam ξ u p = rotated lam ξ u p := by
  simp only [rotatedHamiltonian, rotated, sub_apply, add_apply,
    lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply,
    latticeShift_apply, latticeDiagonal, multiplier_apply]
  have h10 : p + (1, 0) = (p.1 + 1, p.2) := Prod.ext rfl (by simp)
  have hm10 : p + (-(1, 0) : ℤ × ℤ) = (p.1 - 1, p.2) :=
    Prod.ext (by simp [sub_eq_add_neg]) (by simp)
  have hm11 : p + (-(1, 1) : ℤ × ℤ) = (p.1 - 1, p.2 - 1) :=
    Prod.ext (by simp [sub_eq_add_neg]) (by simp [sub_eq_add_neg])
  rw [h10, hm10, hm11]
  change _ = (potential lam ξ p.1 : ℂ) * u p -
    (u (p.1 + 1, p.2) + u (p.1 - 1, p.2) + u (p + (1, 1)) + u (p.1 - 1, p.2 - 1))
  ring

theorem rotatedHamiltonian_selfAdjoint (lam ξ : ℝ) :
    IsSelfAdjoint (rotatedHamiltonian lam ξ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪rotatedHamiltonian lam ξ u, v⟫_ℂ = ⟪u, rotatedHamiltonian lam ξ v⟫_ℂ
  simp only [rotatedHamiltonian, sub_apply, add_apply, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, latticeDiagonal_inner, latticeShift_inner, neg_neg]
  ring

/-- The same two-dimensional Hamiltonian in the original Cartesian coordinates. -/
def cartesianHamiltonian (lam ξ : ℝ) : LatticeOp :=
  (sitePerm rotatedCoordinates).toContinuousLinearMap.comp
    ((rotatedHamiltonian lam ξ).comp (sitePerm rotatedCoordinates.symm).toContinuousLinearMap)

theorem cartesianHamiltonian_apply (lam ξ : ℝ) (u : LatticeSpace) (p : ℤ × ℤ) :
    cartesianHamiltonian lam ξ u p = cartesian lam ξ u p := by
  change rotatedHamiltonian lam ξ (sitePerm rotatedCoordinates.symm u) (rotatedCoordinates p) = _
  rw [rotatedHamiltonian_apply, ← cartesian_rotated]
  have h : ((sitePerm rotatedCoordinates.symm u : LatticeSpace) : LatticeState) ∘
      rotatedCoordinates = (u : LatticeState) := by
    funext q
    rw [Function.comp_apply, sitePerm_apply, Equiv.symm_apply_apply]
  rw [h]

/-- Pulling back by the rotated coordinates intertwines the bounded operators
on the full two-dimensional Hilbert space. -/
theorem cartesianHamiltonian_intertwines (lam ξ : ℝ) (u : LatticeSpace) :
    cartesianHamiltonian lam ξ (sitePerm rotatedCoordinates u) =
      sitePerm rotatedCoordinates (rotatedHamiltonian lam ξ u) := by
  apply lp.ext
  funext p
  change cartesianHamiltonian lam ξ (sitePerm rotatedCoordinates u) p =
    rotatedHamiltonian lam ξ u (rotatedCoordinates p)
  rw [cartesianHamiltonian_apply, rotatedHamiltonian_apply]
  exact cartesian_rotated lam ξ u p

theorem cartesianHamiltonian_selfAdjoint (lam ξ : ℝ) :
    IsSelfAdjoint (cartesianHamiltonian lam ξ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  let U := sitePerm rotatedCoordinates
  let V := sitePerm rotatedCoordinates.symm
  have hUV (w : LatticeSpace) : U (V w) = w := by
    apply lp.ext
    funext p
    change w (rotatedCoordinates.symm (rotatedCoordinates p)) = w p
    rw [Equiv.symm_apply_apply]
  have hself := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (rotatedHamiltonian_selfAdjoint lam ξ)
  have h := hself (V u) (V v)
  change ⟪rotatedHamiltonian lam ξ (V u), V v⟫_ℂ =
    ⟪V u, rotatedHamiltonian lam ξ (V v)⟫_ℂ at h
  have hleft := U.inner_map_map (rotatedHamiltonian lam ξ (V u)) (V v)
  have hright := U.inner_map_map (V u) (rotatedHamiltonian lam ξ (V v))
  rw [← hleft, ← hright, hUV, hUV, ← cartesianHamiltonian_intertwines,
    ← cartesianHamiltonian_intertwines, hUV, hUV] at h
  exact h


/-- Transverse Fourier coefficients on finitely supported lattice vectors. -/
def transverseFourier (k : ℝ) (u : LatticeState) : State :=
  fun z ↦ ∑' η : ℤ, phase (-k) η * u (z, η)

private theorem summable_transverse (u : LatticeState) (hu : (Function.support u).Finite)
    (k : ℝ) (z d : ℤ) : Summable (fun η : ℤ ↦ phase (-k) η * u (z, η + d)) := by
  classical
  have hf : (Function.support u).Finite := hu
  have hinj : Function.Injective (fun η : ℤ ↦ (z, η + d)) := by
    intro a b hab
    exact add_right_cancel (congrArg Prod.snd hab)
  let S := hf.preimage hinj.injOn
  apply summable_of_ne_finset_zero (s := S.toFinset)
  intro η hη
  have hz : u (z, η + d) = 0 := by
    by_contra h
    apply hη
    exact S.mem_toFinset.mpr h
  rw [hz, mul_zero]

private theorem transverse_shift_formula (k : ℝ) (u : LatticeState)
    (hu : (Function.support u).Finite) (z d : ℤ) :
    (∑' η : ℤ, phase (-k) η * u (z, η + d)) = phase k d * transverseFourier k u z := by
  have hphase : phase (-k) (-d) = phase k d := by
    unfold phase
    push_cast
    congr 1
    ring
  calc
    _ = ∑' η : ℤ, phase (-k) (η + -d) * u (z, η) := by
      have hsum := (Equiv.addRight (-d)).tsum_eq
        (fun η : ℤ ↦ phase (-k) η * u (z, η + d))
      simpa [add_assoc] using hsum.symm
    _ = ∑' η : ℤ, phase k d * (phase (-k) η * u (z, η)) := by
      apply tsum_congr
      intro η
      rw [phase_add, hphase]
      ring
    _ = _ := by
      unfold transverseFourier
      have hf := summable_transverse u hu k z 0
      have hf' : Summable (fun η : ℤ ↦ phase (-k) η * u (z, η)) := by simpa only [add_zero] using hf
      exact hf'.tsum_mul_left _

/-- Taking the transverse Fourier polynomial of the full two-dimensional
difference equation gives exactly the complex physical fiber of Eq. (12). -/
theorem transverseFourier_rotatedHamiltonian (lam ξ k : ℝ) (u : LatticeSpace)
    (hu : (Function.support (u : LatticeState)).Finite) (z : ℤ) :
    transverseFourier k (rotatedHamiltonian lam ξ u) z =
      paperFiber lam ξ k (transverseFourier k u) z := by
  let P : ℤ → ℤ → ℂ := fun i η ↦ phase (-k) η * u (i, η)
  let A : ℤ → ℂ := fun η ↦ (potential lam ξ z : ℂ) * P z η
  let B : ℤ → ℂ := P (z + 1)
  let C : ℤ → ℂ := P (z - 1)
  let D (η : ℤ) := phase (-k) η * u (z + 1, η + 1)
  let E (η : ℤ) := phase (-k) η * u (z - 1, η + (-1))
  have hP (i : ℤ) : Summable (P i) := by
    simpa only [P, add_zero] using summable_transverse u hu k i 0
  have hA : Summable A := (hP z).mul_left _
  have hB : Summable B := hP _
  have hC : Summable C := hP _
  have hD : Summable D := summable_transverse u hu k (z + 1) 1
  have hE : Summable E := summable_transverse u hu k (z - 1) (-1)
  have hid : (fun η : ℤ ↦ phase (-k) η * rotatedHamiltonian lam ξ u (z, η)) =
      fun η ↦ A η - (B η + C η + D η + E η) := by
    funext η
    rw [rotatedHamiltonian_apply]
    simp only [rotated, A, B, C, D, E, P, sub_eq_add_neg]
    ring
  rw [transverseFourier, hid, hA.tsum_sub (((hB.add hC).add hD).add hE),
    ((hB.add hC).add hD).tsum_add hE, (hB.add hC).tsum_add hD, hB.tsum_add hC]
  have ha : (∑' η : ℤ, A η) = (potential lam ξ z : ℂ) * transverseFourier k u z :=
    (hP z).tsum_mul_left _
  have hd : (∑' η : ℤ, D η) = phase k 1 * transverseFourier k u (z + 1) :=
    transverse_shift_formula k u hu (z + 1) 1
  have he : (∑' η : ℤ, E η) = phase k (-1) * transverseFourier k u (z - 1) :=
    transverse_shift_formula k u hu (z - 1) (-1)
  have hb : (∑' η : ℤ, B η) = transverseFourier k u (z + 1) := rfl
  have hc : (∑' η : ℤ, C η) = transverseFourier k u (z - 1) := rfl
  rw [ha, hb, hc, hd, he, paperFiber]
  ring

end Arctan
