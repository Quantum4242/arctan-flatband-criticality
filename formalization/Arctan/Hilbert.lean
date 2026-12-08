import Arctan.Model
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

set_option autoImplicit false

open scoped ENNReal InnerProductSpace

noncomputable section

namespace Arctan

abbrev HSpace (ι : Type*) := lp (fun _ : ι ↦ ℂ) 2
abbrev FiberSpace := HSpace ℤ

private theorem two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

theorem mem_squareSummable {ι : Type*} (f : ι → ℂ) :
    Memℓp f 2 ↔ Summable (fun n ↦ ‖f n‖ ^ (2 : ℕ)) := by
  rw [memℓp_gen_iff two_toReal_pos]
  norm_num [Real.rpow_natCast]

/-- A permutation of sites acts by pullback, with counting measure. -/
def sitePerm {ι : Type*} (e : ι ≃ ι) : HSpace ι →ₗᵢ[ℂ] HSpace ι where
  toFun f := ⟨fun i ↦ f (e i), (mem_squareSummable _).mpr <|
    e.summable_iff.mpr ((mem_squareSummable _).mp (lp.memℓp f))⟩
  map_add' _ _ := by apply lp.ext; rfl
  map_smul' _ _ := by apply lp.ext; rfl
  norm_map' f := by
    let g : HSpace ι := ⟨fun i ↦ f (e i), (mem_squareSummable _).mpr <|
      e.summable_iff.mpr ((mem_squareSummable _).mp (lp.memℓp f))⟩
    change ‖g‖ = ‖f‖
    apply (Real.rpow_left_injOn two_toReal_pos.ne' (norm_nonneg _) (norm_nonneg _))
    change ‖g‖ ^ (2 : ℝ≥0∞).toReal = ‖f‖ ^ (2 : ℝ≥0∞).toReal
    rw [lp.norm_rpow_eq_tsum two_toReal_pos, lp.norm_rpow_eq_tsum two_toReal_pos]
    exact e.tsum_eq (fun i ↦ ‖f i‖ ^ (2 : ℝ≥0∞).toReal)

@[simp] theorem sitePerm_apply {ι : Type*} (e : ι ≃ ι) (f : HSpace ι) (i : ι) :
    sitePerm e f i = f (e i) := rfl

/-- Multiplication by an explicitly bounded coefficient sequence. -/
def multiplier {ι : Type*} (a : ι → ℂ) (C : ℝ) (ha : ∀ i, ‖a i‖ ≤ C) :
    HSpace ι →L[ℂ] HSpace ι :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun i ↦ a i * f i, (lp.memℓp ((C : ℂ) • f)).mono' fun i ↦ by
        rw [norm_mul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
        gcongr
        exact (ha i).trans (by simpa using le_abs_self C)⟩
      map_add' := by intro f g; apply lp.ext; funext i; exact mul_add (a i) (f i) (g i)
      map_smul' := by intro c f; apply lp.ext; funext i; exact mul_left_comm (a i) c (f i) }
    ‖(C : ℂ)‖
    fun f ↦ by
      rw [← norm_smul (C : ℂ) f]
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro i
      change ‖a i * f i‖ ≤ ‖(C : ℂ) * f i‖
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right ((ha i).trans (by simpa using le_abs_self C))
        (norm_nonneg _)

@[simp] theorem multiplier_apply {ι : Type*} (a : ι → ℂ) (C : ℝ) (ha : ∀ i, ‖a i‖ ≤ C)
    (f : HSpace ι) (i : ι) : multiplier a C ha f i = a i * f i := rfl

def diagonal (lam ξ : ℝ) : FiberSpace →L[ℂ] FiberSpace :=
  multiplier (fun i ↦ (potential lam ξ i : ℂ)) (|lam| * (Real.pi / 2)) (by
    intro i
    simpa [Real.norm_eq_abs] using abs_potential_le lam ξ i)

def shift (n : ℤ) : FiberSpace →L[ℂ] FiberSpace :=
  (sitePerm (Equiv.addRight n)).toContinuousLinearMap

@[simp] theorem shift_apply (n : ℤ) (f : FiberSpace) (i : ℤ) :
    shift n f i = f (i + n) := rfl

def hamiltonian (lam ξ J : ℝ) : FiberSpace →L[ℂ] FiberSpace :=
  diagonal lam ξ - (J : ℂ) • (shift 1 + shift (-1))

theorem hamiltonian_apply (lam ξ J : ℝ) (f : FiberSpace) (n : ℤ) :
    hamiltonian lam ξ J f n = jacobi lam ξ J f n := by
  simp only [hamiltonian, sub_apply, smul_apply,
    add_apply, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, shift_apply, diagonal, multiplier_apply, smul_eq_mul, jacobi]
  rfl

private theorem shift_inner (n : ℤ) (f g : FiberSpace) :
    ⟪shift n f, g⟫_ℂ = ⟪f, shift (-n) g⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [shift_apply]
  have h := (Equiv.addRight (-n)).tsum_eq (fun i : ℤ ↦ ⟪f (i + n), g i⟫_ℂ)
  simpa [add_assoc] using h.symm

private theorem star_real (x : ℝ) : starRingEnd ℂ (x : ℂ) = (x : ℂ) :=
  RCLike.conj_ofReal x

private theorem diagonal_inner (lam ξ : ℝ) (f g : FiberSpace) :
    ⟪diagonal lam ξ f, g⟫_ℂ = ⟪f, diagonal lam ξ g⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  change ⟪(potential lam ξ i : ℂ) • f i, g i⟫_ℂ =
    ⟪f i, (potential lam ξ i : ℂ) • g i⟫_ℂ
  rw [inner_smul_left, inner_smul_right, star_real]

theorem hamiltonian_selfAdjoint (lam ξ J : ℝ) : IsSelfAdjoint (hamiltonian lam ξ J) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change ⟪hamiltonian lam ξ J f, g⟫_ℂ = ⟪f, hamiltonian lam ξ J g⟫_ℂ
  simp only [hamiltonian, sub_apply, smul_apply, add_apply, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, star_real, inner_add_left, inner_add_right,
    diagonal_inner, shift_inner, neg_neg]
  rw [add_comm ⟪f, shift (-1) g⟫_ℂ ⟪f, shift 1 g⟫_ℂ]

def phaseGauge (k : ℝ) : FiberSpace →L[ℂ] FiberSpace :=
  multiplier (phase (-k / 2)) 1 (fun i ↦ (norm_phase _ i).le)

private theorem phaseGauge_inv (k : ℝ) (f : FiberSpace) :
    phaseGauge (-k) (phaseGauge k f) = f := by
  apply lp.ext
  funext n
  change phase (-(-k) / 2) n * (phase (-k / 2) n * f n) = f n
  rw [← mul_assoc]
  have hm : phase (-(-k) / 2) n * phase (-k / 2) n = 1 := by
    rw [phase, phase, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  rw [hm, one_mul]

/-- The gauge in Eq. (12) is unitary on the full square-summable fiber. -/
def unitaryGauge (k : ℝ) : FiberSpace ≃ₗᵢ[ℂ] FiberSpace where
  toFun := phaseGauge k
  invFun := phaseGauge (-k)
  left_inv := phaseGauge_inv k
  right_inv f := by simpa only [neg_neg] using phaseGauge_inv (-k) f
  map_add' := (phaseGauge k).map_add
  map_smul' := (phaseGauge k).map_smul
  norm_map' f := by
    have h (n : ℤ) : ‖phaseGauge k f n‖ = ‖f n‖ := by
      change ‖phase (-k / 2) n * f n‖ = ‖f n‖
      rw [norm_mul, norm_phase, one_mul]
    exact le_antisymm (lp.norm_mono (by norm_num) (fun n ↦ (h n).le))
      (lp.norm_mono (by norm_num) (fun n ↦ (h n).ge))

def complexHamiltonian (lam ξ k : ℝ) : FiberSpace →L[ℂ] FiberSpace :=
  diagonal lam ξ - ((1 + phase k 1) • shift 1 + (1 + phase k (-1)) • shift (-1))

theorem complexHamiltonian_apply (lam ξ k : ℝ) (f : FiberSpace) (n : ℤ) :
    complexHamiltonian lam ξ k f n = paperFiber lam ξ k f n := by
  simp only [complexHamiltonian, sub_apply, smul_apply,
    add_apply, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, shift_apply, diagonal, multiplier_apply, smul_eq_mul, paperFiber]
  rfl

theorem physical_intertwining (lam ξ k : ℝ) (hk : k ∈ Set.Icc (-Real.pi) Real.pi) :
    (complexHamiltonian lam ξ k).comp (phaseGauge k) =
      (phaseGauge k).comp (hamiltonian lam ξ (hopping k)) := by
  ext f n
  change complexHamiltonian lam ξ k (phaseGauge k f) n =
    phaseGauge k (hamiltonian lam ξ (hopping k) f) n
  rw [complexHamiltonian_apply]
  exact congrFun (paperFiber_physical_gauge lam ξ k hk (f : State)) n |>.trans (by
    change gauge k (jacobi lam ξ (hopping k) f) n =
      phase (-k / 2) n * hamiltonian lam ξ (hopping k) f n
    rw [hamiltonian_apply]
    rfl)

theorem unitaryGauge_intertwines (lam ξ k : ℝ) (hk : k ∈ Set.Icc (-Real.pi) Real.pi)
    (f : FiberSpace) :
    complexHamiltonian lam ξ k (unitaryGauge k f) =
      unitaryGauge k (hamiltonian lam ξ (hopping k) f) :=
  congrArg (fun A : FiberSpace →L[ℂ] FiberSpace ↦ A f) (physical_intertwining lam ξ k hk)

end Arctan
