import Arctan.Tail
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

noncomputable section

namespace Arctan

private def energyForm (b u v : ℝ) : ℝ := (u - v)^2 / (2 - b) + u * v

private theorem energyForm_inv (b u v : ℝ) (hb : b < 2) :
    energyForm b v (b * v - u) = energyForm b u v := by
  unfold energyForm
  field_simp [show 2 - b ≠ 0 by linarith]
  ring

private theorem energyForm_bounds (b u v : ℝ) (hb0 : 0 ≤ b) (hb : b < 2) :
    (u^2 + v^2) / 2 ≤ energyForm b u v ∧
      energyForm b u v ≤ 2 * (u^2 + v^2) / (2 - b) := by
  have h : 0 < 2 - b := by linarith
  constructor
  · have h₁ : 0 ≤ (u - v)^2 * (b / (2 * (2 - b))) := by positivity
    have heq : energyForm b u v - (u^2 + v^2) / 2 =
        (u - v)^2 * (b / (2 * (2 - b))) := by
      unfold energyForm
      field_simp
      ring
    linarith
  · have h₁ : (2 - b) * energyForm b u v = u^2 + v^2 - b * u * v := by
      unfold energyForm
      field_simp
      ring
    apply (le_div_iff₀ h).2
    nlinarith [mul_nonneg hb0 (sq_nonneg (u + v)),
      mul_nonneg (sub_nonneg.mpr hb.le) (add_nonneg (sq_nonneg u) (sq_nonneg v))]

private theorem no_real_squareSummable (b x : ℕ → ℝ)
    (hb0 : ∀ n, 0 ≤ b n) (hb₂ : ∀ n, b n < 2) (hmono : Monotone b)
    (A : ℝ) (hA : 0 < A)
    (hlow : ∀ n : ℕ, A / ((n : ℝ) + 1) ≤ 2 - b (n + 1))
    (hrec : ∀ n, x (n + 2) + x n = b (n + 1) * x (n + 1))
    (hs : Summable (fun n ↦ x n ^ (2 : ℕ))) : x 0 = 0 ∧ x 1 = 0 := by
  let F (n : ℕ) := energyForm (b n) (x n) (x (n + 1))
  have hF : Monotone F := by
    apply monotone_nat_of_le_succ
    intro n
    have he := energyForm_inv (b (n+1)) (x n) (x (n+1)) (hb₂ _)
    have hnext : x (n + 2) = b (n + 1) * x (n + 1) - x n := by linarith [hrec n]
    change energyForm (b n) (x n) (x (n + 1)) ≤
      energyForm (b (n + 1)) (x (n + 1)) (x (n + 2))
    rw [hnext, he]
    unfold energyForm
    exact add_le_add
      (div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr (hb₂ (n + 1)))
        (sub_le_sub_left (hmono (Nat.le_succ n)) 2)) le_rfl
  have h0 : (x 0 ^ 2 + x 1 ^ 2) / 2 ≤ F 0 := (energyForm_bounds _ _ _ (hb0 0) (hb₂ 0)).1
  by_contra! hn
  have hp : 0 < F 0 := by
    have h : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_cases he : x 0 = 0
      · have hx : x 1 ≠ 0 := hn he
        have hh : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx
        positivity
      · have hh : 0 < x 0 ^ 2 := sq_pos_of_ne_zero he
        positivity
    linarith
  let C := F 0 * A / 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hmajor (n : ℕ) : C * (1 / ((n : ℝ) + 1)) ≤ x (n + 1)^2 + x (n + 2)^2 := by
    have hden : 0 < 2 - b (n + 1) := by linarith [hb₂ (n + 1)]
    have hu : F 0 ≤ 2 * (x (n + 1)^2 + x (n + 2)^2) / (2 - b (n + 1)) :=
      (hF (Nat.zero_le _)).trans (energyForm_bounds _ _ _ (hb0 _) (hb₂ _)).2
    have hm := (le_div_iff₀ hden).mp hu
    have hd := mul_le_mul_of_nonneg_left (hlow n) hp.le
    have hx : C * (1 / ((n : ℝ) + 1)) = F 0 * (A / ((n : ℝ) + 1)) / 2 := by
      simp only [C, div_eq_mul_inv]
      ring
    rw [hx]
    linarith
  have hs₁ : Summable (fun n : ℕ ↦ x (n + 1)^2) := (summable_nat_add_iff 1).mpr hs
  have hs₂ : Summable (fun n : ℕ ↦ x (n + 2)^2) := (summable_nat_add_iff 2).mpr hs
  have hsum := (hs₁.add hs₂).of_nonneg_of_le
    (fun n ↦ mul_nonneg hC.le (by positivity)) hmajor
  have hh := hsum.mul_left C⁻¹
  change Summable (fun n : ℕ ↦ C⁻¹ * (C * (1 / ((n : ℝ) + 1)))) at hh
  simp only [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at hh
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by
    simpa using hh))

theorem half_le_arctan (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) :
    t / 2 ≤ Real.arctan t := by
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope (f := Real.arctan) ht
    Real.continuous_arctan.continuousOn Real.differentiable_arctan.differentiableOn
  rw [(Real.hasDerivAt_arctan c).deriv, Real.arctan_zero, sub_zero, sub_zero] at he
  have hden : 1 + c^2 ≤ 2 := by nlinarith [hc.1, hc.2, mul_nonneg hc.1.le (show 0 ≤ 1-c by linarith [hc.2])]
  have hd : (1 / 2 : ℝ) ≤ 1 / (1 + c^2) :=
    one_div_le_one_div_of_le (by positivity) hden
  rw [he] at hd
  have hh := (le_div_iff₀ ht).mp hd
  linarith

private theorem arctan_gap_lower (lam ξ J : ℝ) (hξ : 0 < ξ)
    (hJ : 0 < J) (hcrit : lam ≤ 4 * J / Real.pi) (n : ℕ) :
    (4 / Real.pi * (ξ / (2 * (1 + ξ)))) / ((n : ℝ) + 1) ≤
      2 - (lam / J) * Real.arctan (((n : ℝ) + 1) / ξ) := by
  let m : ℝ := (n : ℝ) + 1
  have hm : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm0 : 0 < m := by linarith
  have hbound : lam / J ≤ 4 / Real.pi := by
    apply (div_le_iff₀ hJ).2
    calc
      lam ≤ 4 * J / Real.pi := hcrit
      _ = 4 / Real.pi * J := by ring
  have hsplit : Real.arctan (ξ / m) = Real.pi / 2 - Real.arctan (m / ξ) := by
    simpa only [inv_div] using Real.arctan_inv_of_pos (div_pos hm0 hξ)
  have ht : 0 < ξ / (m + ξ) := by positivity
  have ht₁ : ξ / (m + ξ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hcompare : ξ / ((1 + ξ) * m) ≤ ξ / (m + ξ) :=
    div_le_div_of_nonneg_left hξ.le (by positivity) (by nlinarith [mul_nonneg hξ.le (sub_nonneg.mpr hm)])
  calc
    _ = (4 / Real.pi) * ((ξ / ((1 + ξ) * m)) / 2) := by
      change (4 / Real.pi * (ξ / (2 * (1 + ξ)))) / m =
        (4 / Real.pi) * ((ξ / ((1 + ξ) * m)) / 2)
      field_simp
    _ ≤ (4 / Real.pi) * ((ξ / (m + ξ)) / 2) := by gcongr
    _ ≤ (4 / Real.pi) * Real.arctan (ξ / (m + ξ)) :=
      mul_le_mul_of_nonneg_left (half_le_arctan _ ht ht₁) (by positivity)
    _ ≤ (4 / Real.pi) * Real.arctan (ξ / m) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.arctan_le_arctan_iff.mpr (div_le_div_of_nonneg_left hξ.le hm0 (by linarith))
    _ = 2 - (4 / Real.pi) * Real.arctan (m / ξ) := by
      rw [hsplit]
      field_simp [Real.pi_ne_zero]
      ring
    _ ≤ _ := by
      have hpos : 0 ≤ Real.arctan (m / ξ) := Real.arctan_nonneg.mpr (by positivity)
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hbound hpos) 2

theorem zero_mode_iff_supercritical (lam ξ J : ℝ) (hlam : 0 < lam) (hξ : 0 < ξ)
    (hJ : 0 < J) :
    (∃ f : FiberSpace, f ≠ 0 ∧ hamiltonian lam ξ J f = 0) ↔ 4 * J / Real.pi < lam := by
  refine ⟨?_, supercritical_zero_mode lam ξ J hξ hJ⟩
  rintro ⟨f, hf, he⟩
  by_contra! hcrit
  let b (n : ℕ) : ℝ := (lam / J) * Real.arctan ((n : ℝ) / ξ)
  have hmono : Monotone b := by
    intro m n h
    dsimp [b]
    exact mul_le_mul_of_nonneg_left (Real.arctan_le_arctan_iff.mpr (by gcongr))
      (by positivity)
  have hb0 (n : ℕ) : 0 ≤ b n := by
    exact mul_nonneg (by positivity) (Real.arctan_nonneg.mpr (by positivity))
  have hb₂ (n : ℕ) : b n < 2 := by
    calc
      b n < (lam / J) * (Real.pi / 2) :=
        mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two _) (by positivity)
      _ ≤ 2 := by
        have h := (le_div_iff₀ Real.pi_pos).mp hcrit
        rw [div_mul_eq_mul_div, div_le_iff₀ hJ]
        linarith
  let A : ℝ := 4 / Real.pi * (ξ / (2 * (1 + ξ)))
  have hA : 0 < A := by dsimp [A]; positivity
  have hlow (n : ℕ) : A / ((n : ℝ) + 1) ≤ 2 - b (n + 1) := by
    simpa [A, b] using arctan_gap_lower lam ξ J hξ hJ hcrit n
  have hr := (eigen_eq_iff_recurs lam ξ J hJ.ne' 0 f).mp (by simpa using he)
  have hcn (n : ℕ) : coefficient lam ξ J 0 (n : ℤ) = (b n : ℂ) := by
    simp only [coefficient, potential, sub_zero, Complex.ofReal_mul, Complex.ofReal_div,
      Int.cast_natCast, b]
    ring
  have hstep (n : ℕ) :
      f ((n + 2 : ℕ) : ℤ) + f n = (b (n + 1) : ℂ) * f ((n + 1 : ℕ) : ℤ) := by
    have hh := hr ((n + 1 : ℕ) : ℤ)
    rw [hcn] at hh
    push_cast at hh ⊢
    rwa [show (n : ℤ) + 1 - 1 = n by omega, show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by omega] at hh
  have hfs : Summable (fun n : ℕ ↦ ‖f n‖ ^ (2 : ℕ)) :=
    ((mem_squareSummable (f : State)).mp (lp.memℓp f)).comp_injective
      (Nat.cast_injective (R := ℤ))
  have hre := no_real_squareSummable b (fun n ↦ (f n).re) hb0 hb₂ hmono A hA hlow
    (fun n ↦ by simpa using congrArg Complex.re (hstep n))
    (hfs.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (f n)) 2)
  have him := no_real_squareSummable b (fun n ↦ (f n).im) hb0 hb₂ hmono A hA hlow
    (fun n ↦ by simpa using congrArg Complex.im (hstep n))
    (hfs.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (f n)) 2)
  apply hf
  apply lp.ext
  exact recurs_unique _ f 0 hr (by intro n; simp)
    (Complex.ext (by simpa using hre.1) (by simpa using him.1))
    (Complex.ext (by simpa using hre.2) (by simpa using him.2))

/-- The threshold for the ungauged fiber of Eq. (12), including the diagonal
fiber at the endpoints of the Brillouin zone. -/
theorem paper_zero_mode_iff (lam ξ k : ℝ) (hlam : 0 < lam) (hξ : 0 < ξ)
    (hk : k ∈ Set.Icc (-Real.pi) Real.pi) :
    (∃ f : FiberSpace, f ≠ 0 ∧ complexHamiltonian lam ξ k f = 0) ↔
      4 * hopping k / Real.pi < lam := by
  let U := unitaryGauge k
  have equiv :
      (∃ f : FiberSpace, f ≠ 0 ∧ complexHamiltonian lam ξ k f = 0) ↔
        ∃ f : FiberSpace, f ≠ 0 ∧ hamiltonian lam ξ (hopping k) f = 0 := by
    constructor
    · rintro ⟨f, hf, hzero⟩
      obtain ⟨g, rfl⟩ := U.surjective f
      rw [unitaryGauge_intertwines lam ξ k hk, ← U.map_zero] at hzero
      exact ⟨g, fun h ↦ hf (h ▸ U.map_zero), U.injective hzero⟩
    · rintro ⟨f, hf, hzero⟩
      refine ⟨U f, fun h ↦ hf (U.injective (h.trans U.map_zero.symm)), ?_⟩
      rw [unitaryGauge_intertwines lam ξ k hk, hzero, U.map_zero]
  rw [equiv]
  have hJ : 0 ≤ hopping k := by unfold hopping; positivity
  rcases eq_or_lt_of_le hJ with h | h
  · rw [← h]
    simp only [mul_zero, zero_div, hlam, iff_true]
    let f : FiberSpace := lp.single 2 0 1
    refine ⟨f, ?_, (zero_hopping_kernel lam ξ hlam.ne' hξ.ne' f).2 ?_⟩
    · intro hzero
      have hh := congrArg (fun g : FiberSpace ↦ g 0) hzero
      have hone : f 0 = (1 : ℂ) := lp.single_apply_self _ _ _
      rw [hone] at hh
      exact one_ne_zero hh
    · intro n hn
      exact lp.single_apply_ne _ _ _ hn
  · exact zero_mode_iff_supercritical lam ξ (hopping k) hlam hξ h

end Arctan
