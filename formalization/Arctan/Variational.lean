import Arctan.Symmetry
import Arctan.SpectralGapBound

set_option autoImplicit false

open scoped Pointwise InnerProductSpace

noncomputable section

namespace Arctan

/-- Norms of the images of unit vectors in the negative chiral sector. -/
def negativeChiralTrialValues (T : FiberOp) : Set ℝ :=
  {r | ∃ u : FiberSpace, chiralOp u = -u ∧ ‖u‖ = 1 ∧ r = ‖T u‖}

private theorem norm_lower_on_negative_chiral (lam ξ J : ℝ)
    (hleast : IsLeast (positiveSpectrum (hamiltonian lam ξ J))
      (excitationGap (hamiltonian lam ξ J)))
    (hfixed : ∀ v : FiberSpace, hamiltonian lam ξ J v = 0 → chiralOp v = v)
    (u : FiberSpace) (hu : chiralOp u = -u) :
    excitationGap (hamiltonian lam ξ J) * ‖u‖ ≤ ‖hamiltonian lam ξ J u‖ := by
  let H : FiberOp := hamiltonian lam ξ J
  let g := excitationGap H
  apply mul_norm_le_of_gap_on_kernel_orthogonal H (hamiltonian_selfAdjoint lam ξ J) g hleast.1.1
  · intro t ht htn
    rcases lt_or_gt_of_ne htn with hneg | hpos
    · rw [abs_of_neg hneg]
      apply hleast.2
      refine ⟨neg_pos.mpr hneg, ?_⟩
      rw [Complex.ofReal_neg, ← hamiltonian_spectrum_neg lam ξ J]
      exact Set.neg_mem_neg.mpr ht
    · rw [abs_of_pos hpos]
      exact hleast.2 ⟨hpos, ht⟩
  · intro v hv
    have hQv := hfixed v hv
    have h := chiralIsometry.inner_map_map u v
    change ⟪chiralOp u, chiralOp v⟫_ℂ = ⟪u, v⟫_ℂ at h
    rw [hu, hQv, inner_neg_left, neg_eq_self] at h
    exact h

private theorem gap_isLeast_negativeChiral_of_eigen (lam ξ J : ℝ)
    (hleast : IsLeast (positiveSpectrum (hamiltonian lam ξ J))
      (excitationGap (hamiltonian lam ξ J)))
    (heigen : ∃ w : FiberSpace, w ≠ 0 ∧ hamiltonian lam ξ J w =
      (excitationGap (hamiltonian lam ξ J) : ℂ) • w)
    (hfixed : ∀ v : FiberSpace, hamiltonian lam ξ J v = 0 → chiralOp v = v) :
    IsLeast (negativeChiralTrialValues (hamiltonian lam ξ J))
      (excitationGap (hamiltonian lam ξ J)) := by
  let H : FiberOp := hamiltonian lam ξ J
  let g := excitationGap H
  have hg : 0 < g := hleast.1.1
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw, hHw⟩ := heigen
    change H w = (g : ℂ) • w at hHw
    have hwQ : H (chiralOp w) = -((g : ℂ) • chiralOp w) := by
      have h := congrArg (fun A : FiberOp ↦ A w) (hamiltonian_chiralOp lam ξ J)
      change H (chiralOp w) = -(chiralOp (H w)) at h
      rwa [hHw, map_smul] at h
    have horth : ⟪w, chiralOp w⟫_ℂ = 0 := by
      have h := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (hamiltonian_selfAdjoint lam ξ J)) w (chiralOp w)
      change ⟪H w, chiralOp w⟫_ℂ = ⟪w, H (chiralOp w)⟫_ℂ at h
      rw [hHw, hwQ, inner_smul_left, inner_neg_right, inner_smul_right,
        show starRingEnd ℂ (g : ℂ) = (g : ℂ) from RCLike.conj_ofReal g] at h
      have hz : (g : ℂ) * ⟪w, chiralOp w⟫_ℂ = 0 := neg_eq_self.mp h.symm
      exact (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hg.ne')
    let v := w - chiralOp w
    have hvQ : chiralOp v = -v := by
      have h : chiralOp (chiralOp w) = w := by
        change (chiralOp * chiralOp) w = _
        rw [chiralOp_sq, one_apply_eq_self]
      change chiralOp (w - chiralOp w) = -(w - chiralOp w)
      rw [map_sub, h, neg_sub]
    have hsq := norm_sub_sq (𝕜 := ℂ) w (chiralOp w)
    rw [horth, map_zero, mul_zero, sub_zero] at hsq
    change ‖v‖ ^ 2 = ‖w‖ ^ 2 + ‖chiralOp w‖ ^ 2 at hsq
    have hv0 : 0 < ‖v‖ := by
      by_contra! hn
      have hvz := le_antisymm hn (norm_nonneg v)
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      rw [hvz] at hsq
      nlinarith [sq_pos_of_pos hwpos, sq_nonneg ‖chiralOp w‖]
    have hplus : ‖w + chiralOp w‖ = ‖v‖ := by
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
      simp only [← pow_two] at h
      rw [← hsq] at h
      nlinarith [norm_nonneg (w + chiralOp w)]
    have hHv : H v = (g : ℂ) • (w + chiralOp w) := by
      change H (w - chiralOp w) = _
      rw [map_sub, hHw, hwQ, sub_neg_eq_add, smul_add]
    let u := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    refine ⟨u, ?_, ?_, ?_⟩
    · change chiralOp (((‖v‖⁻¹ : ℝ) : ℂ) • v) = _
      rw [map_smul, hvQ, smul_neg]
    · change ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0),
        inv_mul_cancel₀ hv0.ne']
    · change g = ‖H (((‖v‖⁻¹ : ℝ) : ℂ) • v)‖
      rw [map_smul, hHv, norm_smul, norm_smul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hv0), abs_of_pos hg, hplus]
      rw [mul_left_comm, inv_mul_cancel₀ hv0.ne', mul_one]
  · intro r hr
    obtain ⟨u, huQ, hunorm, rfl⟩ := hr
    simpa only [hunorm, mul_one] using norm_lower_on_negative_chiral lam ξ J hleast hfixed u huQ

/-- The physical gap is attained on the fixed negative chiral unit sphere,
including the zero-hopping endpoint. -/
theorem supercritical_gap_isLeast_negativeChiral (lam ξ J : ℝ) (hξ : 0 < ξ)
    (hJ : 0 ≤ J) (hlam : 4 * J / Real.pi < lam) :
    IsLeast (negativeChiralTrialValues (hamiltonian lam ξ J))
      (excitationGap (hamiltonian lam ξ J)) := by
  rcases eq_or_lt_of_le hJ with hzero | hJpos
  · subst J
    have hlam0 : 0 < lam := by simpa using hlam
    have hbase := zero_hopping_positiveSpectrum_isLeast lam ξ hlam0 hξ
    have ha : potential lam ξ 1 < lam * (Real.pi / 2) :=
      mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two _) hlam0
    have hpos : 0 < potential lam ξ 1 := hbase.1.1
    have he := zero_hopping_gap lam ξ hlam0 hξ
    apply gap_isLeast_negativeChiral_of_eigen
    · rwa [he]
    · rw [he]
      exact (outside_bands_discrete lam ξ 0 (potential lam ξ 1) hξ
        (by simpa only [abs_zero, mul_zero, abs_of_pos (sub_pos.mpr ha)] using sub_pos.mpr ha)
        (by
          have hn : -(lam * (Real.pi / 2)) - potential lam ξ 1 < 0 := by linarith
          simpa only [abs_of_neg hn, abs_zero, mul_zero, neg_pos] using hn)
        hbase.1.2).1
    · intro v hv
      have hz := (zero_hopping_kernel lam ξ hlam0.ne' hξ.ne' v).mp hv
      apply lp.ext
      funext n
      change chiralOp v n = v n
      rw [chiralOp_apply, chiral]
      by_cases hn : n = 0
      · subst n
        simp
      · rw [hz n hn, hz (-n) (neg_ne_zero.mpr hn), mul_zero]
  · exact gap_isLeast_negativeChiral_of_eigen lam ξ J
      (supercritical_gap_isLeast lam ξ J hξ hJpos hlam).1
      (supercritical_gap_eigen lam ξ J hξ hJpos hlam)
      (zero_mode_chiral_fixed lam ξ J hξ hJpos hlam)


private theorem hamiltonian_apply_sub_hopping (lam ξ J K : ℝ) (u : FiberSpace) :
    hamiltonian lam ξ J u - hamiltonian lam ξ K u =
      ((K - J : ℝ) : ℂ) • (shift 1 u + shift (-1) u) := by
  simp only [hamiltonian, sub_apply, smul_apply, add_apply, Complex.ofReal_sub]
  module

private theorem hopping_difference_le (lam ξ J K : ℝ) (u : FiberSpace) :
    ‖hamiltonian lam ξ J u - hamiltonian lam ξ K u‖ ≤ 2 * |J - K| * ‖u‖ := by
  have hshift (n : ℤ) : ‖shift n u‖ = ‖u‖ := (sitePerm (Equiv.addRight n)).norm_map u
  rw [hamiltonian_apply_sub_hopping, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm K J]
  have ht := (norm_add_le (shift 1 u) (shift (-1) u)).trans_eq
    (by rw [hshift, hshift] : ‖shift 1 u‖ + ‖shift (-1) u‖ = ‖u‖ + ‖u‖)
  calc
    _ ≤ |J - K| * (‖u‖ + ‖u‖) := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
    _ = _ := by ring

/-- The smallest positive spectral energy is uniformly 2-Lipschitz in hopping
throughout the physical localized interval. -/
theorem supercritical_gap_lipschitz (lam ξ : ℝ) (hξ : 0 < ξ) :
    LipschitzOnWith 2 (fun J : ℝ ↦ excitationGap (hamiltonian lam ξ J))
      (Set.Ico 0 (lam * Real.pi / 4)) := by
  have hcrit (J : ℝ) (hJ : J ∈ Set.Ico 0 (lam * Real.pi / 4)) :
      4 * J / Real.pi < lam := by
    apply (div_lt_iff₀ Real.pi_pos).mpr
    linarith [hJ.2]
  have hone (J K : ℝ) (hJ : J ∈ Set.Ico 0 (lam * Real.pi / 4))
      (hK : K ∈ Set.Ico 0 (lam * Real.pi / 4)) :
      excitationGap (hamiltonian lam ξ J) - excitationGap (hamiltonian lam ξ K) ≤
        2 * |J - K| := by
    obtain ⟨u, huQ, hu, heu⟩ := (supercritical_gap_isLeast_negativeChiral lam ξ K
      hξ hK.1 (hcrit K hK)).1
    have hj := (supercritical_gap_isLeast_negativeChiral lam ξ J hξ hJ.1 (hcrit J hJ)).2
      (show ‖hamiltonian lam ξ J u‖ ∈ negativeChiralTrialValues (hamiltonian lam ξ J) from
        ⟨u, huQ, hu, rfl⟩)
    have ht := norm_sub_norm_le (hamiltonian lam ξ J u) (hamiltonian lam ξ K u)
    have hd := hopping_difference_le lam ξ J K u
    rw [hu, mul_one] at hd
    linarith only [hj, ht, hd, heu]
  apply LipschitzOnWith.of_dist_le_mul
  intro J hJ K hK
  simp only [Real.dist_eq, NNReal.coe_ofNat]
  rw [abs_le]
  have h₁ := hone J K hJ hK
  have h₂ := hone K J hK hJ
  rw [abs_sub_comm K J] at h₂
  exact ⟨by linarith only [h₂], h₁⟩


private theorem norm_sq_chord (u v : FiberSpace) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖(a : ℂ) • u + (b : ℂ) • v‖ ^ 2 =
      a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), norm_smul, norm_smul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg hb, inner_smul_left, inner_smul_right,
    show starRingEnd ℂ (a : ℂ) = (a : ℂ) from RCLike.conj_ofReal a]
  change (a * ‖u‖)^2 + 2 * ((a : ℂ) * ((b : ℂ) * ⟪u, v⟫_ℂ)).re + (b * ‖v‖)^2 =
    a * ‖u‖^2 + b * ‖v‖^2 - a * b * (‖u‖^2 - 2 * (⟪u, v⟫_ℂ : ℂ).re + ‖v‖^2)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [show b = 1 - a by linarith only [hab]]
  ring

/-- The square of the physical fiber gap minus the free hopping square is
concave throughout the localized interval. -/
theorem supercritical_gap_sq_sub_concave (lam ξ : ℝ) (hξ : 0 < ξ) :
    ConcaveOn ℝ (Set.Ico 0 (lam * Real.pi / 4))
      (fun J : ℝ ↦ excitationGap (hamiltonian lam ξ J) ^ 2 - 4 * J ^ 2) := by
  have hconv : Convex ℝ (Set.Ico 0 (lam * Real.pi / 4)) := convex_Ico _ _
  refine ⟨hconv, ?_⟩
  intro J hJ K hK a b ha hb hab
  let L := a * J + b * K
  have hL : L ∈ Set.Ico 0 (lam * Real.pi / 4) := hconv hJ hK ha hb hab
  have hleast (j : ℝ) (hj : j ∈ Set.Ico 0 (lam * Real.pi / 4)) :
      IsLeast (negativeChiralTrialValues (hamiltonian lam ξ j))
        (excitationGap (hamiltonian lam ξ j)) :=
    supercritical_gap_isLeast_negativeChiral lam ξ j hξ hj.1
      ((div_lt_iff₀ Real.pi_pos).mpr (by linarith [hj.2]))
  obtain ⟨u, huQ, hu, hLu⟩ := (hleast L hL).1
  have hj := (hleast J hJ).2
    (show ‖hamiltonian lam ξ J u‖ ∈ negativeChiralTrialValues (hamiltonian lam ξ J) from
      ⟨u, huQ, hu, rfl⟩)
  have hk := (hleast K hK).2
    (show ‖hamiltonian lam ξ K u‖ ∈ negativeChiralTrialValues (hamiltonian lam ξ K) from
      ⟨u, huQ, hu, rfl⟩)
  have hpositive (j : ℝ) (hj : j ∈ Set.Ico 0 (lam * Real.pi / 4)) :
      0 < excitationGap (hamiltonian lam ξ j) := by
    have hl : 4 * j / Real.pi < lam := (div_lt_iff₀ Real.pi_pos).mpr (by linarith [hj.2])
    rcases eq_or_lt_of_le hj.1 with hz | hpos
    · subst j
      have hlam : 0 < lam := by simpa using hl
      rw [zero_hopping_gap lam ξ hlam hξ]
      exact (zero_hopping_positiveSpectrum_isLeast lam ξ hlam hξ).1.1
    · exact (supercritical_gap_isLeast lam ξ j hξ hpos hl).1.1.1
  have hj2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpositive J hJ).le hj 2) ha
  have hk2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpositive K hK).le hk 2) hb
  have hdiff := hopping_difference_le lam ξ J K u
  rw [hu, mul_one] at hdiff
  have hd2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff 2)
    (mul_nonneg ha hb)
  rw [mul_pow, sq_abs] at hd2
  have haffine : hamiltonian lam ξ L u =
      (a : ℂ) • hamiltonian lam ξ J u + (b : ℂ) • hamiltonian lam ξ K u := by
    simp only [hamiltonian, sub_apply, smul_apply]
    change diagonal lam ξ u - ((a * J + b * K : ℝ) : ℂ) • (shift 1 + shift (-1)) u = _
    push_cast
    rw [show (b : ℂ) = 1 - (a : ℂ) by exact_mod_cast (show b = 1 - a by linarith only [hab])]
    module
  have hid := norm_sq_chord (hamiltonian lam ξ J u) (hamiltonian lam ξ K u) a b ha hb hab
  rw [← haffine, ← hLu] at hid
  have hchord : L ^ 2 = a * J ^ 2 + b * K ^ 2 - a * b * (J - K) ^ 2 := by
    dsimp only [L]
    rw [show b = 1 - a by linarith only [hab]]
    ring
  change a * (excitationGap (hamiltonian lam ξ J) ^ 2 - 4 * J ^ 2) +
    b * (excitationGap (hamiltonian lam ξ K) ^ 2 - 4 * K ^ 2) ≤
      excitationGap (hamiltonian lam ξ L) ^ 2 - 4 * L ^ 2
  linarith only [hj2, hk2, hd2, hid, hchord]


theorem supercritical_gap_pos (lam ξ J : ℝ) (hξ : 0 < ξ)
    (hJ : 0 ≤ J) (hlam : 4 * J / Real.pi < lam) :
    0 < excitationGap (hamiltonian lam ξ J) := by
  rcases eq_or_lt_of_le hJ with hz | hpos
  · subst J
    have hlam0 : 0 < lam := by simpa using hlam
    rw [zero_hopping_gap lam ξ hlam0 hξ]
    exact (zero_hopping_positiveSpectrum_isLeast lam ξ hlam0 hξ).1.1
  · exact (supercritical_gap_isLeast lam ξ J hξ hpos hlam).1.1.1

/-- Every compact nonnegative interval strictly below the critical hopping has
a uniformly positive fiber gap. -/
theorem supercritical_gap_uniform (lam ξ K : ℝ) (hξ : 0 < ξ) (hK : 0 ≤ K)
    (hlam : 4 * K / Real.pi < lam) :
    ∃ g : ℝ, 0 < g ∧ ∀ J ∈ Set.Icc 0 K, g ≤ excitationGap (hamiltonian lam ξ J) := by
  have hcrit : K < lam * Real.pi / 4 := by
    linarith only [(div_lt_iff₀ Real.pi_pos).mp hlam]
  have hsub : Set.Icc 0 K ⊆ Set.Ico 0 (lam * Real.pi / 4) :=
    fun _ h ↦ ⟨h.1, h.2.trans_lt hcrit⟩
  obtain ⟨J, hj, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc (0 : ℝ) K).Nonempty from ⟨0, le_rfl, hK⟩)
    ((supercritical_gap_lipschitz lam ξ hξ).continuousOn.mono hsub)
  refine ⟨excitationGap (hamiltonian lam ξ J), supercritical_gap_pos lam ξ J hξ hj.1 ?_, ?_⟩
  · apply (div_lt_iff₀ Real.pi_pos).mpr
    linarith only [hj.2, (div_lt_iff₀ Real.pi_pos).mp hlam]
  · exact fun k hk ↦ hmin hk

/-- Uniform positive spectral separation of all physical fibers above
the two-dimensional critical coupling, including the zone endpoints. -/
theorem physical_fiber_gap_uniform (lam ξ : ℝ) (hξ : 0 < ξ) (hlam : 8 / Real.pi < lam) :
    ∃ g : ℝ, 0 < g ∧ ∀ k : ℝ, g ≤ excitationGap (hamiltonian lam ξ (hopping k)) := by
  obtain ⟨g, hg, hu⟩ := supercritical_gap_uniform lam ξ 2 hξ (by norm_num) (by norm_num; exact hlam)
  refine ⟨g, hg, fun k ↦ hu (hopping k) ⟨by unfold hopping; positivity, ?_⟩⟩
  unfold hopping
  have h := abs_le.mpr ⟨Real.neg_one_le_cos (k / 2), Real.cos_le_one (k / 2)⟩
  linarith only [h]

end Arctan
