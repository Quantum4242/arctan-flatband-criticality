import Arctan.WeylBands

set_option autoImplicit false

open scoped Pointwise InnerProductSpace ENNReal

noncomputable section

namespace Arctan

/-- Alternating reflection on the two-sided square-summable fiber. -/
def chiralOp : FiberOp :=
  (multiplier parity 1 (fun n ↦ by unfold parity; split <;> simp)).comp
    (sitePerm (Equiv.neg ℤ)).toContinuousLinearMap

theorem chiralOp_apply (f : FiberSpace) (n : ℤ) : chiralOp f n = chiral f n := rfl

theorem chiralOp_sq : chiralOp * chiralOp = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  change chiral (chiral f) = f
  exact chiral_involutive f

theorem hamiltonian_chiralOp (lam ξ J : ℝ) :
    hamiltonian lam ξ J * chiralOp = -(chiralOp * hamiltonian lam ξ J) := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext n
  change hamiltonian lam ξ J (chiralOp f) n = -(chiralOp (hamiltonian lam ξ J f) n)
  have h (g : FiberSpace) : ((hamiltonian lam ξ J g : FiberSpace) : State) =
      jacobi lam ξ J (g : State) := funext (hamiltonian_apply lam ξ J g)
  have hQ : ((chiralOp f : FiberSpace) : State) = chiral (f : State) :=
    funext (chiralOp_apply f)
  rw [hamiltonian_apply]
  rw [chiralOp_apply, hQ, h f]
  exact congrFun (jacobi_chiral lam ξ J f) n

/-- The full complex spectrum is symmetric under reflection of energy. -/
theorem hamiltonian_spectrum_neg (lam ξ J : ℝ) :
    -spectrum ℂ (hamiltonian lam ξ J) = spectrum ℂ (hamiltonian lam ξ J) := by
  let v : FiberOpˣ := ⟨chiralOp, chiralOp, chiralOp_sq, chiralOp_sq⟩
  let H : FiberOp := hamiltonian lam ξ J
  have hconj : (v : FiberOp) * H * (↑v⁻¹ : FiberOp) = -H := by
    change chiralOp * H * chiralOp = -H
    rw [mul_assoc, show H * chiralOp = -(chiralOp * H) from hamiltonian_chiralOp lam ξ J]
    apply ContinuousLinearMap.ext
    intro f
    change chiralOp (-chiralOp (H f)) = -(H f)
    rw [map_neg]
    change -((chiralOp * chiralOp) (H f)) = -(H f)
    rw [chiralOp_sq, one_apply_eq_self]
  rw [spectrum.neg_eq, ← hconj, spectrum.units_conjugate]

/-- Exact energy rescaling of the physical Jacobi operator. -/
theorem hamiltonian_scale (s lam ξ J : ℝ) :
    hamiltonian (s * lam) ξ (s * J) = (s : ℂ) • hamiltonian lam ξ J := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext n
  simp only [smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    hamiltonian_apply, jacobi, potential, Complex.ofReal_mul]
  ring

theorem positiveSpectrum_scale_mem (T : FiberOp) (s : ℝ) (hs : 0 < s) (E : ℝ) :
    s * E ∈ positiveSpectrum ((s : ℂ) • T) ↔ E ∈ positiveSpectrum T := by
  let u : ℂˣ := Units.mk0 (s : ℂ) (Complex.ofReal_ne_zero.mpr hs.ne')
  have hspec := spectrum.smul_mem_smul_iff (r := u) (s := (E : ℂ)) (a := T)
  simp only [Units.smul_def] at hspec
  change (s : ℂ) * (E : ℂ) ∈ spectrum ℂ ((s : ℂ) • T) ↔
    (E : ℂ) ∈ spectrum ℂ T at hspec
  rw [← Complex.ofReal_mul] at hspec
  change (0 < s * E ∧ _ ) ↔ (0 < E ∧ _)
  exact and_congr (mul_pos_iff_of_pos_left hs) hspec

/-- The infimum defining the positive gap scales in physical energy units. -/
theorem supercritical_gap_scale (s lam ξ J : ℝ) (hs : 0 < s)
    (hξ : 0 < ξ) (hJ : 0 < J) (hlam : 4 * J / Real.pi < lam) :
    excitationGap (hamiltonian (s * lam) ξ (s * J)) =
      s * excitationGap (hamiltonian lam ξ J) := by
  have hcrit : 4 * (s * J) / Real.pi < s * lam := by
    calc
      _ = s * (4 * J / Real.pi) := by ring
      _ < _ := mul_lt_mul_of_pos_left hlam hs
  have hscaled := (supercritical_gap_isLeast (s * lam) ξ (s * J)
    hξ (mul_pos hs hJ) hcrit).1
  rw [hamiltonian_scale] at hscaled ⊢
  apply hscaled.unique
  have hbase := (supercritical_gap_isLeast lam ξ J hξ hJ hlam).1
  refine ⟨(positiveSpectrum_scale_mem _ s hs _).mpr hbase.1, ?_⟩
  intro E hE
  have he : s * (E / s) = E := by field_simp
  rw [← he] at hE ⊢
  exact mul_le_mul_of_nonneg_left (hbase.2 ((positiveSpectrum_scale_mem _ s hs _).mp hE)) hs.le


/-- Alternating reflection preserves the complex Hilbert inner product. -/
def chiralIsometry : FiberSpace →ₗᵢ[ℂ] FiberSpace where
  toLinearMap := chiralOp.toLinearMap
  norm_map' f := by
    have hnorm (u : FiberSpace) :
        ‖chiralOp u‖ ≤ ‖sitePerm (Equiv.neg ℤ) u‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      rw [chiralOp_apply, chiral, sitePerm_apply, norm_mul]
      have hp : ‖parity n‖ = 1 := by unfold parity; split <;> simp
      rw [hp, one_mul]
      exact le_rfl
    have hle (u : FiberSpace) : ‖chiralOp u‖ ≤ ‖u‖ :=
      (hnorm u).trans_eq ((sitePerm (Equiv.neg ℤ)).norm_map u)
    apply le_antisymm (hle f)
    have htwo := hle (chiralOp f)
    change ‖(chiralOp * chiralOp) f‖ ≤ _ at htwo
    rwa [chiralOp_sq, one_apply_eq_self] at htwo

theorem zero_mode_chiral_fixed (lam ξ J : ℝ) (hξ : 0 < ξ) (hJ : 0 < J)
    (hlam : 4 * J / Real.pi < lam) (u : FiberSpace)
    (hu : hamiltonian lam ξ J u = 0) : chiralOp u = u := by
  obtain ⟨f, hf, hTf, hQf⟩ := supercritical_chiral_zero_mode lam ξ J hξ hJ hlam
  have hfQ : chiralOp f = f := lp.ext hQf
  obtain ⟨c, rfl⟩ := eigenspace_simple lam ξ J hJ.ne' 0 f u hf
    (by simpa using hTf) (by simpa using hu)
  rw [map_smul, hfQ]


/-- At the Brillouin-zone endpoint the first positive energy is the on-site
value at lattice site one. -/
theorem zero_hopping_positiveSpectrum_isLeast (lam ξ : ℝ) (hlam : 0 < lam)
    (hξ : 0 < ξ) :
    IsLeast (positiveSpectrum (hamiltonian lam ξ 0)) (potential lam ξ 1) := by
  let e := potential lam ξ 1
  have he : 0 < e := by
    change 0 < lam * Real.arctan ((1 : ℤ) / ξ)
    apply mul_pos hlam
    apply Real.arctan_pos.mpr
    push_cast
    positivity
  have ha : e < lam * (Real.pi / 2) :=
    mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two _) hlam
  have hv (x y : ℤ) (h : x ≤ y) : potential lam ξ x ≤ potential lam ξ y := by
    unfold potential
    exact mul_le_mul_of_nonneg_left
      (Real.arctan_le_arctan_iff.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h) hξ.le))
      hlam.le
  refine ⟨⟨he, ?_⟩, ?_⟩
  · let u : FiberSpace := lp.single 2 1 1
    have hu : u ≠ 0 := by
      intro h
      have hc := congrArg (fun x : FiberSpace ↦ x 1) h
      norm_num [u] at hc
    have hHu : hamiltonian lam ξ 0 u = (e : ℂ) • u := by
      apply lp.ext
      funext n
      simp only [hamiltonian_apply, jacobi, Complex.ofReal_zero, zero_mul, sub_zero,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hn : n = 1
      · subst n
        rfl
      · have h : u n = 0 := by simp [u, hn]
        rw [h, mul_zero, mul_zero]
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro h
    have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp h).1
    apply hu
    apply hinj
    simp only [sub_apply, smul_apply, one_apply_eq_self, hHu, map_zero]
    change (e : ℂ) • u - (e : ℂ) • u = 0
    exact sub_self _
  · intro E hE
    by_contra! hlt
    have hEpos : 0 < E := hE.1
    have hb : E < lam * (Real.pi / 2) := hlt.trans ha
    obtain ⟨⟨u, hu, hTu⟩, _⟩ := outside_bands_discrete lam ξ 0 E hξ
      (by rw [abs_of_pos (sub_pos.mpr hb)]; simp [hb])
      (by
        have hn : -(lam * (Real.pi / 2)) - E < 0 := by linarith [he.trans ha]
        simpa only [abs_of_neg hn, abs_zero, mul_zero, neg_pos] using hn)
      hE.2
    apply hu
    apply lp.ext
    funext n
    have hx := congrArg (fun x : FiberSpace ↦ x n) hTu
    simp only [hamiltonian_apply, jacobi, Complex.ofReal_zero, zero_mul, sub_zero,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hx
    have hn : potential lam ξ n ≠ E := by
      rcases le_or_gt n 0 with h | h
      · have hV := hv n 0 h
        rw [potential_zero] at hV
        exact (hV.trans_lt hEpos).ne
      · have hV := hv 1 n (by omega)
        exact (hlt.trans_le hV).ne'
    change u n = 0
    have hc : (potential lam ξ n : ℂ) - (E : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hn (Complex.ofReal_injective h))
    apply (mul_eq_zero.mp _).resolve_left hc
    rw [sub_mul, hx, sub_self]

theorem zero_hopping_gap (lam ξ : ℝ) (hlam : 0 < lam) (hξ : 0 < ξ) :
    excitationGap (hamiltonian lam ξ 0) = potential lam ξ 1 :=
  (zero_hopping_positiveSpectrum_isLeast lam ξ hlam hξ).csInf_eq

end Arctan
