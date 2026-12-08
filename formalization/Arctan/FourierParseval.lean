import Arctan.Lattice
import Mathlib.Analysis.Fourier.AddCircle

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace ENNReal

noncomputable section

namespace Arctan

abbrev MomentumCircle := AddCircle (2 * Real.pi)

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

abbrev momentumMeasure : Measure MomentumCircle := AddCircle.haarAddCircle

theorem fourierPhase (k : ℝ) (n : ℤ) :
    (fourier (-n)) (k : MomentumCircle) = phase (-k) n := by
  rw [fourier_coe_apply, phase]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

theorem integral_star_fourier_mul_fourier (i j : ℤ) :
    (∫ k : MomentumCircle, (star (fourier i k)) * fourier j k
      ∂momentumMeasure) = if i = j then 1 else 0 := by
  have hon : Orthonormal ℂ (fourierLp (T := 2 * Real.pi) 2) :=
    orthonormal_fourier
  have hi := orthonormal_iff_ite.mp hon i j
  rw [ContinuousMap.inner_toLp] at hi
  simpa only [mul_comm, starRingEnd_apply] using hi

/-- A finite Fourier polynomial with Hilbert-space-valued coefficients
satisfies Parseval's identity for normalized Haar measure. -/
theorem finite_fourier_parseval {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Finset ℤ) (c : ℤ → E) :
    (∫ k : MomentumCircle, ‖∑ n ∈ S, fourier (-n) k • c n‖ ^ 2
      ∂momentumMeasure) = ∑ n ∈ S, ‖c n‖ ^ 2 := by
  let P (k : MomentumCircle) : E := ∑ n ∈ S, fourier (-n) k • c n
  have hP : Continuous P := by
    apply continuous_finsetSum
    intro i _
    exact (fourier (-i)).continuous.smul continuous_const
  have hf : Integrable (fun k ↦ ⟪P k, P k⟫_ℂ) momentumMeasure :=
    (hP.inner hP).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hterm (i j : ℤ) :
      Integrable (fun k : MomentumCircle ↦
        star (fourier (-i) k) * fourier (-j) k * ⟪c i, c j⟫_ℂ)
      momentumMeasure := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (((fourier (-i)).continuous.star).mul
      (fourier (-j)).continuous).mul continuous_const
  have hexpand :
      (fun k ↦ ⟪P k, P k⟫_ℂ) = fun k ↦ ∑ i ∈ S, ∑ j ∈ S,
        star (fourier (-i) k) * fourier (-j) k * ⟪c i, c j⟫_ℂ := by
    funext k
    dsimp only [P]
    rw [sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, mul_assoc]
  have hinner :
      (∫ k : MomentumCircle, ⟪P k, P k⟫_ℂ ∂momentumMeasure) = ∑ i ∈ S, ⟪c i, c i⟫_ℂ := by
    rw [hexpand, integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [integral_finsetSum _ (fun j _ ↦ hterm i j)]
      calc
        _ = ∫ k : MomentumCircle,
            star (fourier (-i) k) * fourier (-i) k * ⟪c i, c i⟫_ℂ ∂momentumMeasure := by
          apply Finset.sum_eq_single i
          · intro j _ hj
            rw [integral_mul_const, integral_star_fourier_mul_fourier, ite_eq_right (by omega), zero_mul]
          · exact fun hn ↦ False.elim (hn hi)
        _ = _ := by rw [integral_mul_const, integral_star_fourier_mul_fourier, ite_eq_left rfl, one_mul]
    · exact fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hterm i j)
  change (∫ k : MomentumCircle, ‖P k‖ ^ 2 ∂momentumMeasure) = _
  simp_rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [integral_re hf, hinner]
  exact map_sum Complex.reCLM (fun i ↦ ⟪c i, c i⟫_ℂ) S

/-- Longitudinal slice of a square-summable lattice state at transverse site `η`. -/
def latticeColumn (u : LatticeSpace) (η : ℤ) : FiberSpace :=
  ⟨fun z ↦ u (z, η), (mem_squareSummable _).mpr
    (((mem_squareSummable (u : LatticeState)).mp (lp.memℓp u)).comp_injective
      (show Function.Injective (fun z : ℤ ↦ (z, η)) from fun _ _ h ↦ congrArg Prod.fst h))⟩

@[simp] theorem latticeColumn_apply (u : LatticeSpace) (η z : ℤ) :
    latticeColumn u η z = u (z, η) := rfl

/-- Transverse Fourier polynomial of a lattice state supported in the specified
finite set of transverse sites. -/
def latticeFourierPoly (S : Finset ℤ) (u : LatticeSpace) (k : MomentumCircle) : FiberSpace :=
  ∑ η ∈ S, fourier (-η) k • latticeColumn u η

theorem latticeFourierPoly_continuous (S : Finset ℤ) (u : LatticeSpace) :
    Continuous (latticeFourierPoly S u) :=
  continuous_finsetSum _ fun η _ ↦ (fourier (-η)).continuous.smul continuous_const

theorem latticeFourierPoly_apply (S : Finset ℤ) (u : LatticeSpace)
    (hu : ∀ z η : ℤ, η ∉ S → u (z, η) = 0) (k : ℝ) (z : ℤ) :
    latticeFourierPoly S u (k : MomentumCircle) z = transverseFourier k u z := by
  simp only [latticeFourierPoly, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, latticeColumn_apply, fourierPhase]
  rw [transverseFourier, tsum_eq_sum (s := S)]
  intro η hη
  rw [hu z η hη, mul_zero]

private theorem norm_sq_tsum_coord {ι : Type} (u : HSpace ι) :
    ‖u‖ ^ 2 = ∑' i : ι, ‖u i‖ ^ 2 := by
  simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u

private theorem norm_sq_eq_sum_column (S : Finset ℤ) (u : LatticeSpace)
    (hu : ∀ z η : ℤ, η ∉ S → u (z, η) = 0) :
    ‖u‖ ^ 2 = ∑ η ∈ S, ‖latticeColumn u η‖ ^ 2 := by
  rw [norm_sq_tsum_coord]
  let f : ℤ × ℤ → ℝ := fun p ↦ ‖u (p.2, p.1)‖ ^ 2
  have hsu := (mem_squareSummable (u : LatticeState)).mp (lp.memℓp u)
  have hsf : Summable f := by
    change Summable ((fun p : ℤ × ℤ ↦ ‖u p‖ ^ (2 : ℕ)) ∘ Equiv.prodComm ℤ ℤ)
    exact (Equiv.prodComm ℤ ℤ).summable_iff.mpr hsu
  calc
    _ = ∑' p : ℤ × ℤ, f p := ((Equiv.prodComm ℤ ℤ).tsum_eq (fun p ↦ ‖u p‖ ^ (2 : ℕ))).symm
    _ = ∑' η : ℤ, ‖latticeColumn u η‖ ^ 2 := by
      rw [hsf.tsum_prod' (fun η ↦ (mem_squareSummable (latticeColumn u η : State)).mp
        (lp.memℓp (latticeColumn u η)))]
      apply tsum_congr
      intro η
      exact (norm_sq_tsum_coord (latticeColumn u η)).symm
    _ = _ := by
      apply tsum_eq_sum
      intro η hη
      rw [show latticeColumn u η = 0 from lp.ext (funext (fun z ↦ hu z η hη)), norm_zero]
      norm_num

/-- For a state supported in finitely many transverse columns, normalized
Haar integration of its fiber mass recovers its full lattice norm. -/
theorem latticeFourierPoly_parseval (S : Finset ℤ) (u : LatticeSpace)
    (hu : ∀ z η : ℤ, η ∉ S → u (z, η) = 0) :
    (∫ k : MomentumCircle, ‖latticeFourierPoly S u k‖ ^ 2 ∂momentumMeasure) = ‖u‖ ^ 2 :=
  (finite_fourier_parseval S (latticeColumn u)).trans (norm_sq_eq_sum_column S u hu).symm

end Arctan
