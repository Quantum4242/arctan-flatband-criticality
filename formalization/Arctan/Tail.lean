import Arctan.Recurrence
import Mathlib.Analysis.Normed.Algebra.Spectrum

set_option autoImplicit false

open Filter
open scoped Topology ENNReal

noncomputable section

namespace Arctan

theorem potential_atTop (lam ξ : ℝ) (hξ : 0 < ξ) :
    Tendsto (potential lam ξ) atTop (𝓝 (lam * (Real.pi / 2))) := by
  have h := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (Tendsto.atTop_div_const hξ (tendsto_intCast_atTop_atTop (R := ℝ)))
  change Tendsto (fun n : ℤ ↦ lam * Real.arctan ((n : ℝ) / ξ)) atTop _
  exact h.const_mul lam

theorem norm_shift_le (n : ℤ) : ‖shift n‖ ≤ 1 :=
  (sitePerm (Equiv.addRight n)).norm_toContinuousLinearMap_le

theorem multiplier_norm_le {ι : Type*} (a : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) : ‖multiplier a C ha‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro f
  calc
    ‖multiplier a C ha f‖ ≤ ‖(C : ℂ) • f‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro i
      rw [multiplier_apply, lp.coeFn_smul, Pi.smul_apply, norm_smul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
    _ = C * ‖f‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]

private theorem tailSolution (b : ℤ → ℝ) (N : ℤ) (B : ℝ) (hB : 2 < B)
    (hb : ∀ n : ℤ, N < n → B ≤ b n) :
    ∃ f : FiberSpace, f N = 1 ∧
      ∀ n : ℤ, N < n → f (n + 1) + f (n - 1) = (b n : ℂ) * f n := by
  have hB0 : 0 < B := by linarith
  let a (n : ℤ) : ℂ := if N < n then (↑(b n) : ℂ)⁻¹ else 0
  have ha (n : ℤ) : ‖a n‖ ≤ B⁻¹ := by
    by_cases hn : N < n
    · have hp : 0 < b n := hB0.trans_le (hb n hn)
      simp only [a, ite_eq_left hn, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hp]
      exact inv_anti₀ hB0 (hb n hn)
    · simpa [a, hn] using (inv_nonneg.mpr hB0.le)
  let A := (multiplier a B⁻¹ ha).comp (shift 1 + shift (-1))
  have hA : ‖A‖ < 1 := by
    calc
      ‖A‖ ≤ ‖multiplier a B⁻¹ ha‖ * ‖shift 1 + shift (-1)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ B⁻¹ * 2 := by
        apply mul_le_mul (multiplier_norm_le a _ (inv_nonneg.mpr hB0.le) ha) _ (norm_nonneg _)
          (inv_nonneg.mpr hB0.le)
        exact (norm_add_le _ _).trans (by linarith [norm_shift_le 1, norm_shift_le (-1)])
      _ < 1 := by rw [← div_eq_inv_mul]; exact (div_lt_one hB0).2 hB
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hA
  let e : FiberSpace := lp.single 2 N 1
  let f : FiberSpace := (↑u⁻¹ : FiberSpace →L[ℂ] FiberSpace) e
  have hsolve : (1 - A) f = e := by
    change (((1 - A) * (↑u⁻¹ : FiberSpace →L[ℂ] FiberSpace)) e) = e
    rw [← hu, Units.mul_inv, one_apply_eq_self]
  have hpoint (n : ℤ) : f n - a n * (f (n + 1) + f (n - 1)) = e n := by
    have h := congrArg (fun y : FiberSpace ↦ y n) hsolve
    change ((ContinuousLinearMap.id ℂ FiberSpace - A) f) n = e n at h
    simp only [sub_apply, ContinuousLinearMap.id_apply, A, ContinuousLinearMap.comp_apply,
      lp.coeFn_sub, Pi.sub_apply, multiplier_apply, add_apply, lp.coeFn_add, Pi.add_apply,
      shift_apply] at h
    simpa only [sub_eq_add_neg] using h
  refine ⟨f, ?_, ?_⟩
  · simpa [a, e, lp.single_apply_self] using hpoint N
  · intro n hn
    have hp := hpoint n
    have hn' : n ≠ N := ne_of_gt hn
    have hb0 : (b n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hB0.trans_le (hb n hn)).ne'
    simp only [a, ite_eq_left hn, show e n = 0 from lp.single_apply_ne _ _ _ hn'] at hp
    have hd : f n = (f (n + 1) + f (n - 1)) / (b n : ℂ) := by
      simpa [div_eq_inv_mul] using sub_eq_zero.mp hp
    rw [mul_comm (↑(b n) : ℂ)]
    exact ((eq_div_iff hb0).mp hd).symm

/-- For the physical supercritical parameter, a square-summable solution on the
eventual right tail exists with a nonzero value at its first site. -/
theorem supercritical_right_tail (lam ξ J : ℝ) (hξ : 0 < ξ) (hJ : 0 < J)
    (hgap : 4 * J / Real.pi < lam) :
    ∃ (N : ℤ) (f : FiberSpace), 0 < N ∧ f N = 1 ∧
      ∀ n : ℤ, N < n → f (n + 1) + f (n - 1) = coefficient lam ξ J 0 n * f n := by
  have hlim : Tendsto (fun n ↦ potential lam ξ n / J) atTop
      (𝓝 ((lam * (Real.pi / 2)) / J)) := (potential_atTop lam ξ hξ).div_const J
  have hlt : 2 < (lam * (Real.pi / 2)) / J := by
    apply (lt_div_iff₀ hJ).mpr
    have h := (div_lt_iff₀ Real.pi_pos).mp hgap
    linarith
  obtain ⟨B, hB, hB'⟩ := exists_between hlt
  have he := hlim.eventually (lt_mem_nhds hB')
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  let M := max 1 N
  obtain ⟨f, hf, ht⟩ := tailSolution (fun n ↦ potential lam ξ n / J) M B hB
    (fun n hn ↦ (hN n ((le_max_right 1 N).trans hn.le)).le)
  refine ⟨M, f, lt_of_lt_of_le (by norm_num) (le_max_left 1 N), hf, ?_⟩
  intro n hn
  simpa [coefficient] using ht n hn

private theorem extend_right_tail (b : State) (N : ℤ) (hN : 0 ≤ N)
    (f : FiberSpace) (hf : f N = 1)
    (ht : ∀ n : ℤ, N < n → f (n + 1) + f (n - 1) = b n * f n) :
    ∃ g : FiberSpace, g N = 1 ∧ ∀ n : ℤ, 0 < n →
      g (n + 1) + g (n - 1) = b n * g n := by
  have step (j : ℕ) : ∃ g : FiberSpace, g N = 1 ∧ ∀ n : ℤ, N - (j : ℤ) < n →
      g (n + 1) + g (n - 1) = b n * g n := by
    induction j with
    | zero => exact ⟨f, hf, by simpa using ht⟩
    | succ j ih =>
      obtain ⟨g, hg, hrec⟩ := ih
      let m : ℤ := N - (j : ℤ)
      let a := b m * g m - g (m + 1) - g (m - 1)
      let v : FiberSpace := g + lp.single 2 (m - 1) a
      have heq (k : ℤ) (hk : m ≤ k) : v k = g k := by
        have hne : k ≠ m - 1 := by omega
        change ((g + lp.single 2 (m - 1) a : FiberSpace) : State) k = g k
        simp [hne]
      refine ⟨v, (heq N (by dsimp [m]; omega)).trans hg, ?_⟩
      intro n hn
      have hn' : m ≤ n := by
        rw [Int.natCast_succ] at hn
        dsimp [m]
        omega
      rw [heq n hn', heq (n + 1) (by omega)]
      rcases (eq_or_lt_of_le hn') with he | he
      · subst n
        have hv : v (m - 1) = b m * g m - g (m + 1) := by
          change ((g + lp.single 2 (m - 1) a : FiberSpace) : State) (m - 1) = _
          simp only [lp.coeFn_add, Pi.add_apply, lp.single_apply_self, a]
          ring
        rw [hv]
        ring
      · rw [heq (n - 1) (by omega)]
        exact hrec n he
  simpa [Int.toNat_of_nonneg hN] using step N.toNat

/-- The supercritical implication of the infinite-chain zero-mode theorem. -/
theorem supercritical_chiral_zero_mode (lam ξ J : ℝ) (hξ : 0 < ξ) (hJ : 0 < J)
    (hgap : 4 * J / Real.pi < lam) :
    ∃ f : FiberSpace, f ≠ 0 ∧ hamiltonian lam ξ J f = 0 ∧ chiral (f : State) = (f : State) := by
  obtain ⟨N, f, hN, hf, ht⟩ := supercritical_right_tail lam ξ J hξ hJ hgap
  obtain ⟨g, hg, hrec⟩ := extend_right_tail _ N hN.le f hf ht
  let y : State := fun n ↦ if 0 ≤ n then g n else parity n * g (-n)
  let gr := sitePerm (Equiv.neg ℤ) g
  have hsum : Memℓp (fun n : ℤ ↦ ‖g n‖ + ‖gr n‖) 2 :=
    (lp.memℓp g).norm.add (lp.memℓp gr).norm
  have hpar (n : ℤ) : ‖parity n‖ = 1 := by
    unfold parity
    split <;> simp
  have hy : Memℓp y 2 := by
    apply hsum.mono
    intro n
    by_cases hn : 0 ≤ n
    · simpa only [y, ite_eq_left hn] using le_add_of_nonneg_right (norm_nonneg (gr n))
    · simp only [y, ite_eq_right hn, norm_mul, hpar, one_mul]
      exact le_add_of_nonneg_left (norm_nonneg (g n))
  have hreflect : chiral y = y := by
    funext n
    by_cases hn : 0 ≤ n
    · rcases eq_or_lt_of_le hn with hzero | hpos
      · subst n
        simp [chiral]
      · simp only [chiral, y, ite_eq_left hn, ite_eq_right (by omega : ¬ 0 ≤ -n), neg_neg]
        rw [parity_neg]
        unfold parity
        split <;> ring
    · simp only [chiral, y, ite_eq_right hn, ite_eq_left (by omega : 0 ≤ -n)]
  have hpos (n : ℤ) (hn : 0 < n) : jacobi lam ξ J y n = 0 := by
    have hc := hrec n hn
    have hj : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ.ne'
    rw [coefficient, sub_zero, div_mul_eq_mul_div, eq_div_iff hj] at hc
    simp only [jacobi, y, ite_eq_left hn.le, ite_eq_left (by omega : 0 ≤ n + 1),
      ite_eq_left (by omega : 0 ≤ n - 1)]
    linear_combination -hc
  have hroot : jacobi lam ξ J y 0 = 0 := by
    have hp := parity_add_one (-1)
    norm_num at hp
    have hp' : parity (-1) = -1 := by simpa using congrArg Neg.neg hp.symm
    have he : -(-1 : ℤ) = 1 := by decide
    have hp1 : y 1 = g 1 := by norm_num [y]
    have hm1 : y (-1) = -g 1 := by
      unfold y
      rw [ite_eq_right (by decide : ¬ 0 ≤ (-1 : ℤ)), hp', he, neg_one_mul]
    change (potential lam ξ 0 : ℂ) * y 0 - (J : ℂ) * (y 1 + y (-1)) = 0
    rw [hp1, hm1, potential_zero]
    simp
  refine ⟨⟨y, hy⟩, ?_, ?_, hreflect⟩
  · intro hz
    have hzN := congrArg (fun v : FiberSpace ↦ v N) hz
    change y N = 0 at hzN
    simp [y, hN.le, hg] at hzN
  · apply lp.ext
    funext n
    change hamiltonian lam ξ J ⟨y, hy⟩ n = 0
    rw [hamiltonian_apply]
    change jacobi lam ξ J y n = 0
    rcases lt_trichotomy n 0 with hn | hn | hn
    · have he := congrFun (jacobi_chiral lam ξ J y) n
      rw [hreflect] at he
      rw [he, chiral, hpos (-n) (by omega), mul_zero, neg_zero]
    · simpa only [hn] using hroot
    · exact hpos n hn

theorem supercritical_zero_mode (lam ξ J : ℝ) (hξ : 0 < ξ) (hJ : 0 < J)
    (hgap : 4 * J / Real.pi < lam) :
    ∃ f : FiberSpace, f ≠ 0 ∧ hamiltonian lam ξ J f = 0 := by
  obtain ⟨f, hf, hzero, _⟩ := supercritical_chiral_zero_mode lam ξ J hξ hJ hgap
  exact ⟨f, hf, hzero⟩

end Arctan
