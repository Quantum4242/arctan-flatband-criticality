import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace Arctan

abbrev State := ℤ → ℂ
abbrev LatticeState := ℤ × ℤ → ℂ

/-- On-site term, with hopping set to one in the two-dimensional lattice. -/
def potential (lam ξ : ℝ) (z : ℤ) : ℝ := lam * Real.arctan ((z : ℝ) / ξ)

theorem potential_neg (lam ξ : ℝ) (z : ℤ) :
    potential lam ξ (-z) = -potential lam ξ z := by
  simp [potential, neg_div, Real.arctan_neg]

@[simp] theorem potential_zero (lam ξ : ℝ) : potential lam ξ 0 = 0 := by
  simp [potential]

theorem abs_potential_le (lam ξ : ℝ) (z : ℤ) :
    |potential lam ξ z| ≤ |lam| * (Real.pi / 2) := by
  rw [potential, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg lam)
  exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩

/-- Coordinates used in Eq. (11): longitudinal position and a transverse lattice index. -/
def rotatedCoordinates : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv p := by
    apply Prod.ext
    · dsimp; omega
    · rfl
  right_inv p := by
    apply Prod.ext
    · dsimp; omega
    · rfl

/-- Cartesian square-lattice nearest-neighbour difference expression. -/
def cartesian (lam ξ : ℝ) (ψ : LatticeState) (p : ℤ × ℤ) : ℂ :=
  (potential lam ξ (p.1 + p.2) : ℂ) * ψ p -
    (ψ (p.1 + 1, p.2) + ψ (p.1 - 1, p.2) + ψ (p.1, p.2 + 1) + ψ (p.1, p.2 - 1))

/-- Eq. (11), on the integer pair `(z, η)`. -/
def rotated (lam ξ : ℝ) (ψ : LatticeState) (p : ℤ × ℤ) : ℂ :=
  (potential lam ξ p.1 : ℂ) * ψ p -
    (ψ (p.1 + 1, p.2) + ψ (p.1 - 1, p.2) +
      ψ (p.1 + 1, p.2 + 1) + ψ (p.1 - 1, p.2 - 1))

theorem cartesian_rotated (lam ξ : ℝ) (ψ : LatticeState) (p : ℤ × ℤ) :
    cartesian lam ξ (ψ ∘ rotatedCoordinates) p = rotated lam ξ ψ (rotatedCoordinates p) := by
  simp only [cartesian, rotated, Function.comp_apply, rotatedCoordinates, Equiv.coe_fn_mk]
  rw [show p.1 + 1 + p.2 = p.1 + p.2 + 1 by omega,
    show p.1 - 1 + p.2 = p.1 + p.2 - 1 by omega,
    show p.1 + (p.2 + 1) = p.1 + p.2 + 1 by omega,
    show p.1 + (p.2 - 1) = p.1 + p.2 - 1 by omega]

def phase (k : ℝ) (n : ℤ) : ℂ := Complex.exp ((k : ℂ) * (n : ℂ) * Complex.I)

theorem phase_add (k : ℝ) (m n : ℤ) : phase k (m + n) = phase k m * phase k n := by
  simp only [phase, Int.cast_add]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem norm_phase (k : ℝ) (n : ℤ) : ‖phase k n‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp

/-- Eq. (12) in the Fourier convention `exp(i k η)`. -/
def paperFiber (lam ξ k : ℝ) (f : State) (z : ℤ) : ℂ :=
  (potential lam ξ z : ℂ) * f z -
    ((1 + phase k 1) * f (z + 1) + (1 + phase k (-1)) * f (z - 1))

def separated (k : ℝ) (f : State) (p : ℤ × ℤ) : ℂ := phase k p.2 * f p.1

theorem rotated_separated (lam ξ k : ℝ) (f : State) (p : ℤ × ℤ) :
    rotated lam ξ (separated k f) p = separated k (paperFiber lam ξ k f) p := by
  simp only [rotated, paperFiber, separated, sub_eq_add_neg, phase_add]
  ring

/-- Real-gauge Jacobi difference expression, with a physical energy unit. -/
def jacobi (lam ξ J : ℝ) (f : State) (z : ℤ) : ℂ :=
  (potential lam ξ z : ℂ) * f z - (J : ℂ) * (f (z + 1) + f (z - 1))

def gauge (k : ℝ) (f : State) (z : ℤ) : ℂ := phase (-k / 2) z * f z

theorem hop_gauge (k : ℝ) (n : ℤ) (hn : n = 1 ∨ n = -1) :
    (1 + phase k n) * phase (-k / 2) n = (2 * Real.cos (k / 2) : ℝ) := by
  have hc : (↑(2 * Real.cos (k / 2)) : ℂ) =
      Complex.exp ((k : ℂ) / 2 * Complex.I) +
        Complex.exp (-((k : ℂ) / 2) * Complex.I) := by
    simpa [Complex.ofReal_cos] using Complex.two_cos ((k : ℂ) / 2)
  have hm : phase k n * phase (-k / 2) n = phase (k / 2) n := by
    simp only [phase, ← Complex.exp_add, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    congr 1
    ring
  rw [hc, add_mul, one_mul, hm]
  rcases hn with rfl | rfl
  · simp [phase, neg_div, add_comm]
  · simp [phase, neg_div]

theorem paperFiber_gauge (lam ξ k : ℝ) (f : State) :
    paperFiber lam ξ k (gauge k f) = gauge k (jacobi lam ξ (2 * Real.cos (k / 2)) f) := by
  funext z
  simp only [paperFiber, gauge, jacobi, sub_eq_add_neg, phase_add]
  have h (a b c d : ℂ) : a * (b * c * d) = b * (a * c) * d := by ring
  rw [h, h (1 + phase k (-1)), hop_gauge k 1 (Or.inl rfl), hop_gauge k (-1) (Or.inr rfl)]
  ring

def hopping (k : ℝ) : ℝ := 2 * |Real.cos (k / 2)|

theorem norm_paper_hopping (k : ℝ) : ‖1 + phase k 1‖ = hopping k := by
  have h := congrArg norm (hop_gauge k 1 (Or.inl rfl))
  rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  exact h

theorem hopping_eq (k : ℝ) (hk : k ∈ Set.Icc (-Real.pi) Real.pi) :
    hopping k = 2 * Real.cos (k / 2) := by
  rw [hopping, abs_of_nonneg]
  apply Real.cos_nonneg_of_mem_Icc
  exact ⟨by linarith [hk.1], by linarith [hk.2]⟩

theorem paperFiber_physical_gauge (lam ξ k : ℝ) (hk : k ∈ Set.Icc (-Real.pi) Real.pi)
    (f : State) :
    paperFiber lam ξ k (gauge k f) = gauge k (jacobi lam ξ (hopping k) f) := by
  rw [hopping_eq k hk, paperFiber_gauge]

def parity (z : ℤ) : ℂ := if Even z then 1 else -1

@[simp] theorem parity_zero : parity 0 = 1 := by simp [parity]

theorem parity_neg (z : ℤ) : parity (-z) = parity z := by simp [parity]

theorem parity_add_one (z : ℤ) : parity (z + 1) = -parity z := by
  have h : Even (z + 1) ↔ ¬ Even z := even_add_one.trans Int.not_even_iff_odd.symm
  simp only [parity, h]
  by_cases hz : Even z <;> simp [hz]

theorem parity_sub_one (z : ℤ) : parity (z - 1) = -parity z := by
  have h := parity_add_one (z - 1)
  rw [show z - 1 + 1 = z by omega] at h
  simpa using congrArg Neg.neg h.symm

def chiral (f : State) (z : ℤ) : ℂ := parity z * f (-z)

theorem chiral_involutive (f : State) : chiral (chiral f) = f := by
  funext z
  unfold chiral
  rw [parity_neg, neg_neg]
  unfold parity
  split <;> ring

theorem jacobi_chiral (lam ξ J : ℝ) (f : State) :
    jacobi lam ξ J (chiral f) = fun z ↦ -chiral (jacobi lam ξ J f) z := by
  funext z
  simp only [jacobi, chiral, parity_add_one, parity_sub_one, potential_neg, Complex.ofReal_neg]
  rw [show -(z + 1) = -z - 1 by omega, show -(z - 1) = -z + 1 by omega]
  ring

end Arctan
