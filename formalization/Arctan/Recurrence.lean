import Arctan.Hilbert
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

open Filter
open scoped Topology

noncomputable section

namespace Arctan

def Recurs (b : State) (f : State) : Prop :=
  ∀ n : ℤ, f (n + 1) + f (n - 1) = b n * f n

def casoratian (f g : State) (n : ℤ) : ℂ := f n * g (n + 1) - f (n + 1) * g n

theorem casoratian_step (b c f g : State) (hf : Recurs b f) (hg : Recurs c g) (n : ℤ) :
    casoratian f g n - casoratian f g (n - 1) = (c n - b n) * f n * g n := by
  unfold casoratian
  rw [show n - 1 + 1 = n by omega]
  linear_combination f n * hg n - g n * hf n

theorem recurs_unique (b f g : State) (hf : Recurs b f) (hg : Recurs b g)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g := by
  have pair (n : ℤ) : f n = g n ∧ f (n + 1) = g (n + 1) := by
    refine Int.induction_on n ⟨h0, h1⟩ ?_ ?_
    · intro m h
      refine ⟨h.2, ?_⟩
      have a := hf ((m : ℤ) + 1)
      have c := hg ((m : ℤ) + 1)
      rw [show (m : ℤ) + 1 - 1 = m by omega, h.1, h.2] at a
      rw [show (m : ℤ) + 1 - 1 = m by omega] at c
      linear_combination a - c
    · intro m h
      rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by omega]
      refine ⟨?_, h.1⟩
      have a := hf (-(m : ℤ))
      have c := hg (-(m : ℤ))
      rw [h.1, h.2] at a
      linear_combination a - c
  exact funext fun n ↦ (pair n).1

def coefficient (lam ξ J : ℝ) (E : ℂ) (n : ℤ) : ℂ :=
  ((potential lam ξ n : ℂ) - E) / (J : ℂ)

theorem eigen_eq_iff_recurs (lam ξ J : ℝ) (hJ : J ≠ 0) (E : ℂ) (f : FiberSpace) :
    hamiltonian lam ξ J f = E • f ↔ Recurs (coefficient lam ξ J E) f := by
  have hJC : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ
  constructor
  · intro h n
    have hn := congrArg (fun g : FiberSpace ↦ g n) h
    rw [hamiltonian_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hn
    rw [coefficient, div_mul_eq_mul_div]
    apply (eq_div_iff hJC).2
    unfold jacobi at hn
    linear_combination -hn
  · intro h
    apply lp.ext
    funext n
    rw [hamiltonian_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    have hn := h n
    rw [coefficient, div_mul_eq_mul_div, eq_div_iff hJC] at hn
    unfold jacobi
    linear_combination -hn

private theorem tendsToZero_along (f : FiberSpace) (e : ℕ → ℤ) (he : Function.Injective e) :
    Tendsto (fun n ↦ f (e n)) atTop (𝓝 0) := by
  have hs : Summable (fun n ↦ ‖f (e n)‖ ^ (2 : ℕ)) :=
    ((mem_squareSummable (f : State)).mp (lp.memℓp f)).comp_injective he
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hs.tendsto_atTop_zero
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using ht

theorem casoratian_zero (b : State) (f g : FiberSpace) (hf : Recurs b f) (hg : Recurs b g) :
    casoratian f g 0 = 0 := by
  have hstep (n : ℕ) :
      casoratian f g ((n : ℤ) + 1) = casoratian f g n := by
    have h := casoratian_step b b f g hf hg ((n : ℤ) + 1)
    simpa only [add_sub_cancel_right, sub_self, zero_mul, sub_eq_zero] using h
  have hconst (n : ℕ) : casoratian f g n = casoratian f g 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Int.natCast_succ, hstep, ih]
  have hinj : Function.Injective (fun n : ℕ ↦ (n : ℤ)) := by
    intro m n h
    exact_mod_cast h
  have hinj' : Function.Injective (fun n : ℕ ↦ (n : ℤ) + 1) := by
    intro m n h
    exact hinj (add_right_cancel h)
  have ht := ((tendsToZero_along f _ hinj).mul (tendsToZero_along g _ hinj')).sub
    ((tendsToZero_along f _ hinj').mul (tendsToZero_along g _ hinj))
  simp only [mul_zero, sub_self] at ht
  have hzero : Tendsto (fun _ : ℕ ↦ casoratian f g 0) atTop (𝓝 0) := by
    have hfun : (fun n : ℕ ↦ casoratian f g n) = fun _ ↦ casoratian f g 0 := funext hconst
    change Tendsto (fun n : ℕ ↦ casoratian f g n) atTop (𝓝 0) at ht
    rwa [hfun] at ht
  exact tendsto_nhds_unique tendsto_const_nhds hzero

/-- Every square-summable eigenvector is proportional to any nonzero eigenvector
at the same energy, including zero energy. -/
theorem eigenspace_simple (lam ξ J : ℝ) (hJ : J ≠ 0) (E : ℂ) (f g : FiberSpace)
    (hf0 : f ≠ 0) (hf : hamiltonian lam ξ J f = E • f)
    (hg : hamiltonian lam ξ J g = E • g) : ∃ a : ℂ, g = a • f := by
  let b := coefficient lam ξ J E
  have hu : Recurs b f := (eigen_eq_iff_recurs lam ξ J hJ E f).mp hf
  have hv : Recurs b g := (eigen_eq_iff_recurs lam ξ J hJ E g).mp hg
  have hW := casoratian_zero b f g hu hv
  change f 0 * g 1 - f 1 * g 0 = 0 at hW
  have hscalar (a : ℂ) : Recurs b (fun n ↦ a * f n) := by
    intro n
    simpa only [mul_add, mul_left_comm a] using congrArg (a * ·) (hu n)
  have finish (a : ℂ) (h0 : g 0 = a * f 0) (h1 : g 1 = a * f 1) : g = a • f := by
    apply lp.ext
    exact recurs_unique b g (fun n ↦ a * f n) hv (hscalar a) h0 h1
  by_cases hn : f 0 = 0
  · have hn1 : f 1 ≠ 0 := by
      intro he
      apply hf0
      apply lp.ext
      exact recurs_unique b f 0 hu (by intro n; simp) hn he
    have hg0 : g 0 = 0 := by
      have hm : f 1 * g 0 = 0 := by simpa [hn] using hW
      exact (mul_eq_zero.mp hm).resolve_left hn1
    refine ⟨g 1 / f 1, finish _ ?_ ?_⟩
    · rw [hn, hg0, mul_zero]
    · rw [div_mul_cancel₀ _ hn1]
  · refine ⟨g 0 / f 0, finish _ ?_ ?_⟩
    · rw [div_mul_cancel₀ _ hn]
    · rw [div_mul_eq_mul_div]
      apply (eq_div_iff hn).2
      linear_combination hW

theorem hopping_pi : hopping Real.pi = 0 := by
  simp [hopping, Real.cos_pi_div_two]

theorem zero_hopping_kernel (lam ξ : ℝ) (hlam : lam ≠ 0) (hξ : ξ ≠ 0)
    (f : FiberSpace) :
    hamiltonian lam ξ 0 f = 0 ↔ ∀ n : ℤ, n ≠ 0 → f n = 0 := by
  constructor
  · intro hf n hn
    have h := congrArg (fun g : FiberSpace ↦ g n) hf
    rw [hamiltonian_apply] at h
    simp [jacobi] at h
    have hp : potential lam ξ n ≠ 0 := by
      simp [potential, hlam, hξ, hn, Real.arctan_eq_zero_iff]
    exact h.resolve_left hp
  · intro hf
    apply lp.ext
    funext n
    rw [hamiltonian_apply]
    by_cases hn : n = 0
    · simp [jacobi, hn]
    · simp [jacobi, hf n hn]

end Arctan
