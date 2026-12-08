import Arctan.Threshold

set_option autoImplicit false

noncomputable section

namespace Arctan

private theorem arctan_deficit_ge_zero (t : ℝ) (ht : 0 ≤ t) : 0 ≤ t - Real.arctan t := by
  let f (x : ℝ) := x - Real.arctan x
  have hd (x : ℝ) : HasDerivAt f (1 - 1 / (1 + x^2)) x :=
    (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
  have hm : Monotone f := by
    apply monotone_of_hasDerivAt_nonneg hd
    intro x
    have h := (div_le_one (by positivity : 0 < 1 + x^2)).mpr
      (show (1 : ℝ) ≤ 1 + x^2 by linarith [sq_nonneg x])
    exact sub_nonneg.mpr h
  have h := hm ht
  simpa [f] using h

private theorem arctan_deficit_le_cubic (t : ℝ) (ht : 0 ≤ t) :
    t - Real.arctan t ≤ t^3 / 3 := by
  let f (x : ℝ) := Real.arctan x - x + x^3 / 3
  have hd (x : ℝ) : HasDerivAt f (1 / (1 + x^2) - 1 + x^2) x := by
    convert ((Real.hasDerivAt_arctan x).sub (hasDerivAt_id x)).add
      (((hasDerivAt_id x).pow 3).div_const 3) using 1
    · funext r
      simp only [f, Pi.add_apply, Pi.sub_apply, id_eq, Pi.pow_apply]
    · simp only [Nat.cast_ofNat, id_eq]
      norm_num
  have hm : Monotone f := by
    apply monotone_of_hasDerivAt_nonneg hd
    intro x
    have hx : 1 / (1 + x^2) - 1 + x^2 = x^4 / (1 + x^2) := by
      field_simp
      ring
    change 0 ≤ 1 / (1 + x^2) - 1 + x^2
    rw [hx]
    positivity
  have h := hm ht
  simp only [f, Real.arctan_zero, sub_self, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_div, add_zero] at h
  linarith only [h]

/-- Coulomb reference potential on the positive half-line in the original
physical energy units. Only positive sites enter the comparison. -/
def coulombTailPotential (lam ξ : ℝ) (n : ℤ) : ℝ :=
  lam * (Real.pi / 2) - lam * ξ / (n : ℝ)

/-- Pointwise cubic error of the Coulomb comparison, with its sign. -/
theorem potential_sub_coulombTail_bounds (lam ξ : ℝ) (hlam : 0 ≤ lam) (hξ : 0 < ξ)
    (n : ℤ) (hn : 0 < n) :
    0 ≤ potential lam ξ n - coulombTailPotential lam ξ n ∧
      potential lam ξ n - coulombTailPotential lam ξ n ≤ lam * ξ^3 / (3 * (n : ℝ)^3) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsplit : Real.arctan (ξ / (n : ℝ)) = Real.pi / 2 - Real.arctan ((n : ℝ) / ξ) := by
    simpa only [inv_div] using Real.arctan_inv_of_pos (div_pos hnR hξ)
  have he : potential lam ξ n - coulombTailPotential lam ξ n =
      lam * (ξ / (n : ℝ) - Real.arctan (ξ / (n : ℝ))) := by
    rw [hsplit]
    unfold potential coulombTailPotential
    rw [mul_div_assoc]
    ring
  rw [he]
  refine ⟨mul_nonneg hlam (arctan_deficit_ge_zero _ (by positivity)), ?_⟩
  calc
    _ ≤ lam * ((ξ / (n : ℝ)) ^ 3 / 3) :=
      mul_le_mul_of_nonneg_left (arctan_deficit_le_cubic _ (by positivity)) hlam
    _ = _ := by field_simp

/-- Quadratic form of an oscillatory real Jacobi transfer step. -/
def transferEnergy (b u v : ℝ) : ℝ := u^2 + v^2 - b * u * v

theorem transferEnergy_step (b u v : ℝ) :
    transferEnergy b v (b * v - u) = transferEnergy b u v := by
  unfold transferEnergy
  ring

/-- The normalization by \(2+b\) makes the transfer energy antitone in the
onsite coefficient, on the oscillatory side. -/
theorem transferEnergy_normalized_le (a b u v : ℝ) (ha : -2 < a) (hab : a ≤ b) :
    transferEnergy b u v / (2 + b) ≤ transferEnergy a u v / (2 + a) := by
  apply (div_le_div_iff₀ (show 0 < 2 + b by linarith) (show 0 < 2 + a by linarith)).mpr
  have h : transferEnergy a u v * (2 + b) - transferEnergy b u v * (2 + a) =
      (b - a) * (u + v)^2 := by unfold transferEnergy; ring
  exact sub_nonneg.mp (h.symm ▸ mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg _))

theorem transferEnergy_bounds (b u v : ℝ) (hb : 1 ≤ b) (hb' : b < 2) :
    (u^2 + v^2) ≤ 2 * transferEnergy b u v / (2 - b) ∧
      (u - v)^2 ≤ 2 * transferEnergy b u v := by
  have he : 2 * transferEnergy b u v = (2 - b) * (u^2 + v^2) + b * (u - v)^2 := by
    unfold transferEnergy
    ring
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr hb')).mpr
    rw [he]
    nlinarith only [mul_nonneg (show 0 ≤ b by linarith) (sq_nonneg (u-v))]
  · rw [he]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb'.le) (add_nonneg (sq_nonneg u) (sq_nonneg v)),
      mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (u-v))]

/-- Along a real Jacobi recurrence, the normalized oscillatory quadratic
energy decreases on any interval of increasing coefficients above \(-2\). -/
theorem transferEnergy_antitone_on (b y : ℕ → ℝ) (L R : ℕ)
    (hb : ∀ n ∈ Set.Icc L R, -2 < b n)
    (hbmono : MonotoneOn b (Set.Icc L R))
    (hrec : ∀ n : ℕ, L ≤ n → n < R → y (n + 2) = b (n + 1) * y (n + 1) - y n) :
    AntitoneOn (fun n ↦ transferEnergy (b n) (y n) (y (n + 1)) / (2 + b n))
      (Set.Icc L R) := by
  apply antitoneOn_of_succ_le Set.ordConnected_Icc
  intro n _ hn hsucc
  have hs : n + 1 ∈ Set.Icc L R := hsucc
  have hsR := hs.2
  change transferEnergy (b (n + 1)) (y (n + 1)) (y (n + 2)) / (2 + b (n + 1)) ≤ _
  rw [hrec n hn.1 (by omega : n < R), transferEnergy_step]
  exact transferEnergy_normalized_le _ _ _ _ (hb n hn) (hbmono hn hs (by omega))

/-- The recurrence coefficient defect has the same bound divided by the
physical longitudinal hopping. -/
theorem coulomb_coefficient_defect_bounds (lam ξ J E : ℝ)
    (hlam : 0 ≤ lam) (hξ : 0 < ξ) (hJ : 0 < J) (n : ℤ) (hn : 0 < n) :
    0 ≤ (potential lam ξ n - E) / J - (coulombTailPotential lam ξ n - E) / J ∧
      (potential lam ξ n - E) / J - (coulombTailPotential lam ξ n - E) / J ≤
        lam * ξ^3 / (3 * (n : ℝ)^3) / J := by
  rw [← sub_div, sub_sub_sub_cancel_right]
  have h := potential_sub_coulombTail_bounds lam ξ hlam hξ n hn
  exact ⟨div_nonneg h.1 hJ.le, div_le_div_of_nonneg_right h.2 hJ.le⟩

end Arctan
