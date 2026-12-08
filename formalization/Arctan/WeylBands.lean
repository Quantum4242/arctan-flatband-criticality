import Arctan.Isolation
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Data.Int.Interval

set_option autoImplicit false

open Filter
open scoped Topology ENNReal

noncomputable section

namespace Arctan

/-- A plane wave cut off to an interval of `L` lattice sites starting at `m`. -/
def waveBlock (θ : ℝ) (m : ℤ) (L : ℕ) : FiberSpace :=
  ⟨fun n ↦ if m ≤ n ∧ n < m + L then phase θ n else 0, by
    apply Memℓp.of_exponent_ge _ (zero_le : (0 : ℝ≥0∞) ≤ 2)
    apply memℓp_zero
    refine (Set.finite_Ico m (m + L)).subset ?_
    intro n hn
    by_contra h
    exact hn (ite_eq_right h)⟩

private theorem waveBlock_apply (θ : ℝ) (m : ℤ) (L : ℕ) (n : ℤ) :
    waveBlock θ m L n = if m ≤ n ∧ n < m + L then phase θ n else 0 := rfl

theorem norm_waveBlock_sq (θ : ℝ) (m : ℤ) (L : ℕ) :
    ‖waveBlock θ m L‖ ^ (2 : ℕ) = L := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hp (waveBlock θ m L)
  simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] at h
  rw [h, tsum_eq_sum (s := Finset.Ico m (m + L))]
  · have h1 (n : ℤ) (hn : n ∈ Finset.Ico m (m + L)) :
        ‖waveBlock θ m L n‖ ^ (2 : ℕ) = 1 := by
      rw [waveBlock_apply, ite_eq_left (Finset.mem_Ico.mp hn), norm_phase, one_pow]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Ico]
    simp
  · intro n hn
    rw [waveBlock_apply, ite_eq_right (fun h ↦ hn (Finset.mem_Ico.mpr h)), norm_zero]
    norm_num

private theorem plus_edge (θ : ℝ) (m : ℤ) (L : ℕ) (hL : 0 < L) :
    shift 1 (waveBlock θ m L) - phase θ 1 • waveBlock θ m L =
      lp.single 2 (m - 1) (phase θ m) -
        lp.single 2 (m + (L : ℤ) - 1) (phase θ (m + L)) := by
  apply lp.ext
  funext n
  simp only [lp.coeFn_sub, Pi.sub_apply, shift_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, waveBlock_apply, lp.single_apply, Pi.single_apply, mul_ite, mul_zero]
  rw [mul_comm (phase θ 1), ← phase_add]
  by_cases h₁ : n = m - 1
  · have hp : n + 1 = m := by omega
    have hin : m ≤ n + 1 ∧ n + 1 < m + (L : ℤ) := by omega
    have hout : ¬(m ≤ n ∧ n < m + (L : ℤ)) := by omega
    have h₂ : n ≠ m + (L : ℤ) - 1 := by omega
    rw [ite_eq_left hin, ite_eq_right hout, ite_eq_left h₁, ite_eq_right h₂, hp, sub_zero]
  · by_cases h₂ : n = m + (L : ℤ) - 1
    · have hp : n + 1 = m + (L : ℤ) := by omega
      have hin : m ≤ n ∧ n < m + (L : ℤ) := by omega
      have hout : ¬(m ≤ n + 1 ∧ n + 1 < m + (L : ℤ)) := by omega
      rw [ite_eq_right hout, ite_eq_left hin, ite_eq_right h₁, ite_eq_left h₂, hp]
    · have he : (m ≤ n + 1 ∧ n + 1 < m + (L : ℤ)) ↔
          (m ≤ n ∧ n < m + (L : ℤ)) := by omega
      simp only [he, ite_eq_right h₁, ite_eq_right h₂, sub_self]

private theorem minus_edge (θ : ℝ) (m : ℤ) (L : ℕ) (hL : 0 < L) :
    shift (-1) (waveBlock θ m L) - phase θ (-1) • waveBlock θ m L =
      lp.single 2 (m + (L : ℤ)) (phase θ (m + L - 1)) -
        lp.single 2 m (phase θ (m - 1)) := by
  apply lp.ext
  funext n
  simp only [lp.coeFn_sub, Pi.sub_apply, shift_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, waveBlock_apply, lp.single_apply, Pi.single_apply, mul_ite, mul_zero]
  rw [mul_comm (phase θ (-1)), ← phase_add]
  by_cases h₁ : n = m + L
  · have hin : m ≤ n + -1 ∧ n + -1 < m + (L : ℤ) := by omega
    have hout : ¬(m ≤ n ∧ n < m + (L : ℤ)) := by omega
    have h₂ : n ≠ m := by omega
    rw [ite_eq_left hin, ite_eq_right hout, ite_eq_left h₁, ite_eq_right h₂, h₁]
    simp only [sub_eq_add_neg]
  · by_cases h₂ : n = m
    · have hin : m ≤ n ∧ n < m + (L : ℤ) := by omega
      have hout : ¬(m ≤ n + -1 ∧ n + -1 < m + (L : ℤ)) := by omega
      rw [ite_eq_right hout, ite_eq_left hin, ite_eq_right h₁, ite_eq_left h₂, h₂]
      rfl
    · have he : (m ≤ n + -1 ∧ n + -1 < m + (L : ℤ)) ↔
          (m ≤ n ∧ n < m + (L : ℤ)) := by omega
      simp only [he, ite_eq_right h₁, ite_eq_right h₂, sub_self]

/-- Translating a truncated plane wave produces only two endpoint defects. -/
theorem waveBlock_translation_error (θ : ℝ) (m : ℤ) (L : ℕ) (hL : 0 < L)
    (d : ℤ) (hd : d = 1 ∨ d = -1) :
    ‖shift d (waveBlock θ m L) - phase θ d • waveBlock θ m L‖ ≤ 2 := by
  rcases hd with rfl | rfl
  · rw [plus_edge θ m L hL]
    exact (norm_sub_le _ _).trans (by
      simp [lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞)), norm_phase]
      norm_num)
  · rw [minus_edge θ m L hL]
    exact (norm_sub_le _ _).trans (by
      simp [lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞)), norm_phase]
      norm_num)

private theorem waveResidual_le (lam ξ J a θ : ℝ) (m : ℤ) (L : ℕ) (hL : 0 < L)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hv : ∀ n : ℤ, m ≤ n → n < m + L → |potential lam ξ n - a| ≤ δ) :
    ‖(hamiltonian lam ξ J - (↑(a - 2 * J * Real.cos θ) : ℂ) • (1 : FiberOp))
      (waveBlock θ m L)‖ ≤ δ * ‖waveBlock θ m L‖ + 4 * |J| := by
  let u := waveBlock θ m L
  let up := shift 1 u - phase θ 1 • u
  let dn := shift (-1) u - phase θ (-1) • u
  have hu : ‖up‖ ≤ 2 := waveBlock_translation_error θ m L hL 1 (Or.inl rfl)
  have hd : ‖dn‖ ≤ 2 := waveBlock_translation_error θ m L hL (-1) (Or.inr rfl)
  let w := diagonal lam ξ u - (a : ℂ) • u
  have hw : ‖w‖ ≤ δ * ‖u‖ := by
    have hl : ‖w‖ ≤ ‖(δ : ℂ) • u‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      change ‖(diagonal lam ξ u - (a : ℂ) • u : FiberSpace) n‖ ≤
        ‖((δ : ℂ) • u : FiberSpace) n‖
      simp only [lp.coeFn_sub, Pi.sub_apply, diagonal, multiplier_apply, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, ← sub_mul, norm_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
      by_cases hn : m ≤ n ∧ n < m + (L : ℤ)
      · exact mul_le_mul_of_nonneg_right (hv n hn.1 hn.2) (norm_nonneg _)
      · simp [u, waveBlock_apply, hn]
    rwa [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ] at hl
  have hphase : phase θ 1 + phase θ (-1) = (↑(2 * Real.cos θ) : ℂ) := by
    simpa [phase, Complex.ofReal_cos] using (Complex.two_cos (θ : ℂ)).symm
  have hphase' : (↑(2 * J * Real.cos θ) : ℂ) =
      (J : ℂ) * (phase θ 1 + phase θ (-1)) := by
    rw [hphase]
    push_cast
    ring
  have heq :
      (hamiltonian lam ξ J - (↑(a - 2 * J * Real.cos θ) : ℂ) • (1 : FiberOp)) u =
        w - (J : ℂ) • (up + dn) := by
    apply lp.ext
    funext n
    change ((hamiltonian lam ξ J - (↑(a - 2 * J * Real.cos θ) : ℂ) • (1 : FiberOp)) u) n =
      (w - (J : ℂ) • (up + dn) : FiberSpace) n
    simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply,
      hamiltonian_apply, jacobi, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, w, diagonal,
      multiplier_apply, up, dn, lp.coeFn_add, Pi.add_apply, shift_apply]
    rw [Complex.ofReal_sub, hphase']
    simp only [sub_eq_add_neg]
    ring
  change ‖(hamiltonian lam ξ J - (↑(a - 2 * J * Real.cos θ) : ℂ) • (1 : FiberOp)) u‖ ≤ _
  rw [heq]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ δ * ‖u‖ + |J| * (2 + 2) :=
      add_le_add hw (mul_le_mul_of_nonneg_left
        ((norm_add_le up dn).trans (add_le_add hu hd)) (abs_nonneg J))
    _ = _ := by ring

private theorem tailBand_mem_spectrum (lam ξ J a θ : ℝ)
    (htail : Tendsto (potential lam ξ) atTop (𝓝 a) ∨ Tendsto (potential lam ξ) atBot (𝓝 a)) :
    (↑(a - 2 * J * Real.cos θ) : ℂ) ∈ spectrum ℂ (hamiltonian lam ξ J) := by
  let E := a - 2 * J * Real.cos θ
  let A : FiberOp := hamiltonian lam ξ J - (E : ℂ) • (1 : FiberOp)
  change (E : ℂ) ∈ spectrum ℂ (hamiltonian lam ξ J)
  rw [spectrum.mem_iff]
  intro h
  rw [Algebra.algebraMap_eq_smul_one] at h
  have hA : IsUnit A := by
    have hn := h.neg
    rw [neg_sub] at hn
    exact hn
  obtain ⟨v, hv⟩ := hA
  let C := ‖(↑v⁻¹ : FiberOp)‖
  have hC : 0 ≤ C := norm_nonneg _
  let δ : ℝ := 1 / (2 * (C + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hhalf : C * δ ≤ 1 / 2 := by
    dsimp only [δ]
    have hb : 0 < 2 * (C + 1) := by positivity
    rw [mul_one_div, div_le_iff₀ hb]
    linarith
  obtain ⟨L, hL⟩ := exists_nat_gt ((8 * C * |J|) ^ (2 : ℕ))
  have hLp : 0 < L := by
    have h : (0 : ℝ) < L := lt_of_le_of_lt (sq_nonneg _) hL
    exact_mod_cast h
  have hex : ∃ m : ℤ, ∀ n : ℤ, m ≤ n → n < m + L → |potential lam ξ n - a| ≤ δ := by
    rcases htail with ht | ht
    · obtain ⟨m, hm⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht δ hδ)
      exact ⟨m, fun n hn _ ↦ by
        simpa only [Real.dist_eq] using (hm n hn).le⟩
    · obtain ⟨m, hm⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp ht δ hδ)
      refine ⟨m - (L : ℤ), fun n _ hn ↦ ?_⟩
      simpa only [Real.dist_eq] using (hm n (by omega)).le
  obtain ⟨m, hm⟩ := hex
  let u := waveBlock θ m L
  have hsolve : (↑v⁻¹ : FiberOp) (A u) = u := by
    rw [← hv]
    change ((↑v⁻¹ : FiberOp) * ↑v) u = u
    rw [Units.inv_mul, one_apply_eq_self]
  have hnorm : ‖u‖ ≤ C * ‖A u‖ := by
    have ht := (↑v⁻¹ : FiberOp).le_opNorm (A u)
    rwa [hsolve] at ht
  have hres : ‖A u‖ ≤ δ * ‖u‖ + 4 * |J| := waveResidual_le lam ξ J a θ m L hLp δ hδ.le hm
  have hfirst : ‖u‖ ≤ C * (δ * ‖u‖ + 4 * |J|) :=
    hnorm.trans (mul_le_mul_of_nonneg_left hres hC)
  have hbound : ‖u‖ ≤ 8 * C * |J| := by
    have ht := mul_le_mul_of_nonneg_right hhalf (norm_nonneg u)
    nlinarith only [ht, hfirst]
  have hs := pow_le_pow_left₀ (norm_nonneg u) hbound (2 : ℕ)
  change ‖waveBlock θ m L‖ ^ (2 : ℕ) ≤ _ at hs
  rw [norm_waveBlock_sq] at hs
  exact (not_le_of_gt hL) hs

/-- Any energy in an interval determined by a limiting on-site value belongs to
the spectrum of the original arctangent fiber. -/
theorem band_mem_spectrum (lam ξ J a E : ℝ) (hJ : 0 < J)
    (htail : Tendsto (potential lam ξ) atTop (𝓝 a) ∨ Tendsto (potential lam ξ) atBot (𝓝 a))
    (hE : |a - E| ≤ 2 * J) : (E : ℂ) ∈ spectrum ℂ (hamiltonian lam ξ J) := by
  let s := (a - E) / (2 * J)
  have h2J : 0 < 2 * J := by positivity
  have hs : |s| ≤ 1 := by
    dsimp only [s]
    rwa [abs_div, abs_of_pos h2J, div_le_one h2J]
  have hc : Real.cos (Real.arccos s) = s := Real.cos_arccos (abs_le.mp hs).1 (abs_le.mp hs).2
  have he : a - 2 * J * Real.cos (Real.arccos s) = E := by
    rw [hc]
    dsimp only [s]
    field_simp [hJ.ne']
    ring
  simpa only [he] using tailBand_mem_spectrum lam ξ J a (Real.arccos s) htail

private theorem nonFredholm_on_band (lam ξ J a E : ℝ) (hJ : 0 < J)
    (htail : Tendsto (potential lam ξ) atTop (𝓝 a) ∨ Tendsto (potential lam ξ) atBot (𝓝 a))
    (hE : |a - E| ≤ 2 * J) :
    ¬ (hamiltonian lam ξ J - (E : ℂ) • (1 : FiberOp)).IsFredholm := by
  intro hF
  obtain ⟨ε, hε, hgap⟩ := punctured_resolvent_of_closedRange _
    (energyShift_selfAdjoint lam ξ J E) hF.isClosed_range
  have hh := abs_le.mp hE
  have he : ∃ s : ℝ, s ≠ 0 ∧ |s| < ε ∧ |a - (E + s)| ≤ 2 * J := by
    obtain hlt | hEq := lt_or_eq_of_le (show E ≤ a + 2 * J by linarith [hh.1])
    · let s := min (ε / 2) ((a + 2 * J - E) / 2)
      have hs : 0 < s := lt_min (by positivity) (by linarith)
      refine ⟨s, hs.ne', ?_, abs_le.mpr ⟨?_, ?_⟩⟩
      · rw [abs_of_pos hs]
        exact (min_le_left _ _).trans_lt (by linarith)
      · have h := min_le_right (ε / 2) ((a + 2 * J - E) / 2)
        change s ≤ _ at h
        linarith
      · linarith [hh.2]
    · let t := min (ε / 2) J
      have ht : 0 < t := lt_min (by positivity) hJ
      refine ⟨-t, neg_ne_zero.mpr ht.ne', ?_, abs_le.mpr ⟨?_, ?_⟩⟩
      · rw [abs_neg, abs_of_pos ht]
        exact (min_le_left _ _).trans_lt (by linarith)
      · linarith
      · have h : t ≤ J := min_le_right _ _
        linarith
  obtain ⟨s, hs, hsz, hband⟩ := he
  have hmem := (energyShift_spectrum (hamiltonian lam ξ J) E s).mp
    (band_mem_spectrum lam ξ J a (E + s) hJ htail hband)
  exact hgap (s : ℂ) (Complex.ofReal_ne_zero.mpr hs)
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using hsz) hmem

/-- The real Fredholm essential spectrum is exactly the union of the limiting
left and right nearest-neighbour bands, with endpoints included. -/
theorem essential_bands (lam ξ J E : ℝ) (hξ : 0 < ξ) (hJ : 0 < J) :
    (¬ (hamiltonian lam ξ J - (E : ℂ) • (1 : FiberOp)).IsFredholm) ↔
      |lam * (Real.pi / 2) - E| ≤ 2 * J ∨ |-(lam * (Real.pi / 2)) - E| ≤ 2 * J := by
  constructor
  · intro hn
    by_contra! hf
    exact hn (hamiltonian_sub_energy_fredholm lam ξ J E hξ
      (by simpa only [abs_of_pos hJ] using hf.1)
      (by simpa only [abs_of_pos hJ] using hf.2))
  · rintro (hp | hm)
    · exact nonFredholm_on_band lam ξ J _ E hJ (Or.inl (potential_atTop lam ξ hξ)) hp
    · exact nonFredholm_on_band lam ξ J _ E hJ (Or.inr (potential_atBot lam ξ hξ)) hm

/-- Fredholm essential spectrum of a bounded fiber on the full complex plane. -/
def essentialSpectrum (T : FiberOp) : Set ℂ :=
  {z | ¬ (T - z • (1 : FiberOp)).IsFredholm}

/-- The original arctangent fiber has the two closed limiting bands as its
entire Fredholm essential spectrum. -/
theorem essentialSpectrum_eq_bands (lam ξ J : ℝ) (hξ : 0 < ξ) (hJ : 0 < J) :
    essentialSpectrum (hamiltonian lam ξ J) =
      Complex.ofReal '' (
        Set.Icc (lam * (Real.pi / 2) - 2 * J) (lam * (Real.pi / 2) + 2 * J) ∪
        Set.Icc (-(lam * (Real.pi / 2)) - 2 * J) (-(lam * (Real.pi / 2)) + 2 * J)) := by
  let a := lam * (Real.pi / 2)
  have interval (c E : ℝ) : |c - E| ≤ 2 * J ↔ E ∈ Set.Icc (c - 2 * J) (c + 2 * J) := by
    rw [abs_le, Set.mem_Icc]
    constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hspec (z : ℂ) (hz : z ∈ essentialSpectrum (hamiltonian lam ξ J)) :
      z ∈ spectrum ℂ (hamiltonian lam ξ J) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hu
    have hn := hu.neg
    rw [neg_sub] at hn
    exact hz (isFredholm_of_unit _ hn)
  ext z
  constructor
  · intro hz
    have hzre := IsSelfAdjoint.mem_spectrum_eq_re (hamiltonian_selfAdjoint lam ξ J) (hspec z hz)
    refine ⟨z.re, ?_, hzre.symm⟩
    have hm : (z.re : ℂ) ∈ essentialSpectrum (hamiltonian lam ξ J) := hzre ▸ hz
    have hm' := (essential_bands lam ξ J z.re hξ hJ).mp hm
    change z.re ∈ Set.Icc (a - 2 * J) (a + 2 * J) ∪ Set.Icc (-a - 2 * J) (-a + 2 * J)
    rw [Set.mem_union, ← interval, ← interval]
    exact hm'
  · rintro ⟨E, hE, rfl⟩
    apply (essential_bands lam ξ J E hξ hJ).mpr
    rw [interval, interval]
    exact hE

def positiveSpectrum (T : FiberOp) : Set ℝ :=
  {E | 0 < E ∧ (E : ℂ) ∈ spectrum ℂ T}

/-- Smallest positive spectral energy, with the entire positive spectrum
included in the defining infimum. -/
def excitationGap (T : FiberOp) : ℝ := sInf (positiveSpectrum T)

theorem supercritical_gap_isLeast (lam ξ J : ℝ) (hξ : 0 < ξ) (hJ : 0 < J)
    (hlam : 4 * J / Real.pi < lam) :
    IsLeast (positiveSpectrum (hamiltonian lam ξ J)) (excitationGap (hamiltonian lam ξ J)) ∧
      excitationGap (hamiltonian lam ξ J) ≤ lam * (Real.pi / 2) - 2 * J := by
  let T := hamiltonian lam ξ J
  let a := lam * (Real.pi / 2)
  have ha : 2 * J < a := by
    dsimp only [a]
    have h := (div_lt_iff₀ Real.pi_pos).mp hlam
    linarith
  have hband : (↑(a - 2 * J) : ℂ) ∈ spectrum ℂ T := by
    apply band_mem_spectrum lam ξ J a (a - 2 * J) hJ (Or.inl (potential_atTop lam ξ hξ))
    rw [show a - (a - 2 * J) = 2 * J by ring, abs_of_nonneg (by positivity)]
  have he : a - 2 * J ∈ positiveSpectrum T := ⟨sub_pos.mpr ha, hband⟩
  obtain ⟨_, ε, hε, hgap⟩ := supercritical_zero_isolated lam ξ J hξ hJ hlam
  have hl (E : ℝ) (h : E ∈ positiveSpectrum T) : ε ≤ E := by
    by_contra! hn
    exact hgap (E : ℂ) (Complex.ofReal_ne_zero.mpr h.1.ne')
      (by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.1]) h.2
  have heq : positiveSpectrum T =
      Set.Ici ε ∩ Complex.ofReal ⁻¹' spectrum ℂ T := by
    ext E
    exact ⟨fun h ↦ ⟨hl E h, h.2⟩, fun h ↦ ⟨lt_of_lt_of_le hε h.1, h.2⟩⟩
  have hclosed : IsClosed (positiveSpectrum T) := by
    rw [heq]
    exact isClosed_Ici.inter ((spectrum.isClosed T).preimage Complex.continuous_ofReal)
  have hleast := hclosed.isLeast_csInf ⟨_, he⟩ ⟨ε, fun E h ↦ hl E h⟩
  exact ⟨hleast, hleast.2 he⟩

private theorem supercritical_gap_discrete_of_lt_band (lam ξ J : ℝ) (hξ : 0 < ξ) (hJ : 0 < J)
    (hlam : 4 * J / Real.pi < lam)
    (hbelow : excitationGap (hamiltonian lam ξ J) < lam * (Real.pi / 2) - 2 * J) :
    let T := hamiltonian lam ξ J
    let E := (excitationGap T : ℂ)
    (∃ f : FiberSpace, f ≠ 0 ∧ T f = E • f) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, z ≠ E → ‖z - E‖ < ε → z ∉ spectrum ℂ T := by
  let E := excitationGap (hamiltonian lam ξ J)
  have hmem : E ∈ positiveSpectrum (hamiltonian lam ξ J) :=
    (supercritical_gap_isLeast lam ξ J hξ hJ hlam).1.1
  have hE : 0 < E := hmem.1
  have ha : 2 * J < lam * (Real.pi / 2) := by linarith
  exact outside_bands_discrete lam ξ J E hξ
    (by rw [abs_of_pos hJ, abs_of_pos (by linarith : 0 < lam * (Real.pi / 2) - E)]; linarith)
    (by rw [abs_of_pos hJ, abs_of_neg (by linarith : -(lam * (Real.pi / 2)) - E < 0)]; linarith)
    hmem.2

theorem supercritical_gap_eigen_of_lt_band (lam ξ J : ℝ) (hξ : 0 < ξ) (hJ : 0 < J)
    (hlam : 4 * J / Real.pi < lam)
    (hbelow : excitationGap (hamiltonian lam ξ J) < lam * (Real.pi / 2) - 2 * J) :
    ∃ f : FiberSpace, f ≠ 0 ∧
      hamiltonian lam ξ J f = (↑(excitationGap (hamiltonian lam ξ J)) : ℂ) • f :=
  (supercritical_gap_discrete_of_lt_band lam ξ J hξ hJ hlam hbelow).1







/-- A strict residual bound for a self-adjoint operator locates spectrum in the open ball. -/
theorem spectrum_hits_open_ball_of_residual
    (T : FiberOp) (hT : IsSelfAdjoint T) (r : ℝ) (hr : 0 < r)
    (u : FiberSpace) (hu : ‖T u‖ < r * ‖u‖) :
    ∃ z : ℂ, z ∈ spectrum ℂ T ∧ ‖z‖ < r := by
  by_contra! h
  have hunit : IsUnit T := by
    by_contra hn
    have hzero := h 0 ((spectrum.zero_mem_iff ℂ).mpr hn)
    simpa using (not_le_of_gt hr) (by simpa using hzero)
  obtain ⟨v, rfl⟩ := hunit
  have hvstar : star v = v := Units.ext hT.star_eq
  have hs : IsSelfAdjoint (↑v⁻¹ : FiberOp) := by
    change star (↑v⁻¹ : FiberOp) = (↑v⁻¹ : FiberOp)
    rw [← Units.coe_star_inv, hvstar]
  have hpoint (z : ℂ) (hz : z ∈ spectrum ℂ (↑v⁻¹ : FiberOp)) : ‖z‖ ≤ r⁻¹ := by
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact (spectrum.zero_mem_iff ℂ).mp hz (Units.isUnit _)
    let w : ℂˣ := Units.mk0 z hz0
    have hinv : z⁻¹ ∈ spectrum ℂ (v : FiberOp) := by
      have hw := (spectrum.inv_mem_iff (r := w) (a := v⁻¹)).mp hz
      simpa [w] using hw
    have hh := h z⁻¹ hinv
    rw [norm_inv, le_inv_comm₀ hr (norm_pos_iff.mpr hz0)] at hh
    exact hh
  have hnorm : ‖(↑v⁻¹ : FiberOp)‖ ≤ r⁻¹ := by
    have hrad : spectralRadius ℂ (↑v⁻¹ : FiberOp) ≤ ENNReal.ofReal r⁻¹ := by
      rw [spectralRadius_eq_of_unital]
      exact iSup₂_le fun z hz ↦ by
        rw [← ENNReal.ofReal_coe_nnreal]
        change ENNReal.ofReal ‖z‖ ≤ _
        exact ENNReal.ofReal_le_ofReal (hpoint z hz)
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrad
    rwa [hs.spectralRadius_eq_nnNorm, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le)] at hh
  have hop := (↑v⁻¹ : FiberOp).le_opNorm ((v : FiberOp) u)
  have happ : (↑v⁻¹ : FiberOp) ((v : FiberOp) u) = u := by
    change ((↑v⁻¹ : FiberOp) * ↑v) u = u
    rw [Units.inv_mul, one_apply_eq_self]
  rw [happ] at hop
  have hbound := hop.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  exact (not_lt_of_ge ((le_inv_mul_iff₀ hr).mp hbound)) hu

private theorem tailDeficit_lower (lam ξ : ℝ) (hlam : 0 < lam) (hξ : 0 < ξ)
    (n : ℤ) (hn : ξ ≤ (n : ℝ)) :
    (lam * ξ / 2) / (n : ℝ) ≤ lam * (Real.pi / 2) - potential lam ξ n := by
  have hn0 : 0 < (n : ℝ) := hξ.trans_le hn
  have hsplit : Real.arctan (ξ / (n : ℝ)) =
      Real.pi / 2 - Real.arctan ((n : ℝ) / ξ) := by
    simpa only [inv_div] using Real.arctan_inv_of_pos (div_pos hn0 hξ)
  have haux := mul_le_mul_of_nonneg_left
    (half_le_arctan (ξ / (n : ℝ)) (div_pos hξ hn0) ((div_le_one hn0).mpr hn)) hlam.le
  rw [hsplit] at haux
  unfold potential
  calc
    _ = lam * (ξ / (n : ℝ) / 2) := by ring
    _ ≤ _ := by rwa [show lam * (Real.pi / 2) - lam * Real.arctan ((n : ℝ) / ξ) =
        lam * (Real.pi / 2 - Real.arctan ((n : ℝ) / ξ)) by ring]

/-- The squared energy of a flat trial block. The two ends and their two
exterior neighbours have a length-independent cost. -/
private theorem midpointBlock_bound (lam ξ J b : ℝ) (m : ℤ) (L : ℕ)
    (hlam : 0 < lam) (hJ : 0 < J) (hb : 0 < b) (hL : 2 ≤ L)
    (hedge : lam * (Real.pi / 2) - 2 * J = 2 * b)
    (htail : ∀ n : ℤ, m ≤ n → 0 ≤ lam * (Real.pi / 2) - potential lam ξ n ∧
      lam * (Real.pi / 2) - potential lam ξ n ≤ b) :
    ‖(hamiltonian lam ξ J - (b : ℂ) • (1 : FiberOp)) (waveBlock 0 m L)‖ ^ 2 ≤
      (L : ℝ) * b^2 +
        4 * (lam * (Real.pi / 2) + 2 * J + b)^2 -
        b * ∑ n ∈ Finset.Ico (m + 1) (m + (L : ℤ) - 1),
          (lam * (Real.pi / 2) - potential lam ξ n) := by
  let u := waveBlock 0 m L
  let r := (hamiltonian lam ξ J - (b : ℂ) • (1 : FiberOp)) u
  let a := lam * (Real.pi / 2)
  let I : Finset ℤ := Finset.Ico (m + 1) (m + (L : ℤ) - 1)
  let O : Finset ℤ := Finset.Ico (m - 1) (m + (L : ℤ) + 1)
  have hsub : I ⊆ O := by
    intro n hn
    have hi := Finset.mem_Ico.mp hn
    apply Finset.mem_Ico.mpr
    omega
  have hcard : I.card = L - 2 := by
    dsimp only [I]
    rw [Int.card_Ico]
    omega
  have houtcard : O.card = L + 2 := by
    dsimp only [O]
    rw [Int.card_Ico]
    omega
  have hendcard : (O \ I).card = 4 := by
    rw [Finset.card_sdiff_of_subset hsub, hcard, houtcard]
    omega
  have hu (n : ℤ) : u n = (if m ≤ n ∧ n < m + (L : ℤ) then 1 else 0) := by
    simp [u, waveBlock_apply, phase]
  have huv (n : ℤ) : ‖u n‖ ≤ 1 := by rw [hu]; split <;> simp
  have hr (n : ℤ) : r n =
      ((potential lam ξ n : ℂ) - (b : ℂ)) * u n -
        (J : ℂ) * (u (n + 1) + u (n - 1)) := by
    change (((hamiltonian lam ξ J - (b : ℂ) • (1 : FiberOp)) u) : FiberSpace) n = _
    simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply,
      hamiltonian_apply, jacobi, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hI (n : ℤ) (hn : n ∈ I) : ‖r n‖ ^ 2 ≤ b^2 - b * (a - potential lam ξ n) := by
    have hi := Finset.mem_Ico.mp hn
    have he : r n = ((b - (a - potential lam ξ n) : ℝ) : ℂ) := by
      rw [hr, hu n, hu (n + 1), hu (n - 1),
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      have hh : potential lam ξ n - b - J * (1 + 1) =
          b - (a - potential lam ξ n) := by dsimp only [a]; linarith only [hedge]
      simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_one, mul_one] using congrArg Complex.ofReal hh
    rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have ht : 0 ≤ a - potential lam ξ n ∧ a - potential lam ξ n ≤ b := htail n (by omega)
    have hprod := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    nlinarith only [hprod]
  have hO (n : ℤ) : ‖r n‖ ^ 2 ≤ (a + 2 * J + b)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [hr]
    apply (norm_sub_le _ _).trans
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hJ]
    have hV : ‖(potential lam ξ n : ℂ) - (b : ℂ)‖ ≤ a + b := by
      apply (norm_sub_le _ _).trans
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
      exact add_le_add (by simpa only [a, abs_of_pos hlam] using abs_potential_le lam ξ n) le_rfl
    have hsum : ‖u (n + 1) + u (n - 1)‖ ≤ 1 + 1 :=
      (norm_add_le _ _).trans (add_le_add (huv _) (huv _))
    calc
      _ ≤ (a + b) * 1 + J * (1 + 1) :=
        add_le_add
          (mul_le_mul hV (huv _) (norm_nonneg _) (by dsimp [a]; positivity))
          (mul_le_mul_of_nonneg_left hsum hJ.le)
      _ = _ := by ring
  have hnorm : ‖r‖ ^ 2 = ∑ n ∈ O, ‖r n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) r
    simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] at h
    rw [h, tsum_eq_sum (s := O)]
    intro n hn
    have ho : ¬ (m - 1 ≤ n ∧ n < m + (L : ℤ) + 1) :=
      fun hh ↦ hn (Finset.mem_Ico.mpr hh)
    rw [hr, hu n, hu (n + 1), hu (n - 1),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  have hi := Finset.sum_le_sum (s := I) hI
  have ho : (∑ n ∈ O \ I, ‖r n‖ ^ 2) ≤ 4 * (a + 2 * J + b)^2 := by
    calc
      _ ≤ ∑ _n ∈ O \ I, (a + 2 * J + b)^2 := Finset.sum_le_sum fun n _ ↦ hO n
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hendcard]; norm_num
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard] at hi
  have hLcast : ((L - 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 2
  have hscale := mul_le_mul_of_nonneg_right hLcast (sq_nonneg b)
  change ‖r‖ ^ 2 ≤ (L : ℝ) * b^2 + 4 * (a + 2 * J + b)^2 -
    b * ∑ n ∈ I, (a - potential lam ξ n)
  rw [hnorm, ← Finset.sum_sdiff hsub]
  linarith only [hi, ho, hscale]

/-- The spectral gap lies strictly below the bottom of the positive essential band
throughout the localized regime. -/
theorem supercritical_gap_lt_band (lam ξ J : ℝ) (hξ : 0 < ξ) (hJ : 0 < J)
    (hlam : 4 * J / Real.pi < lam) :
    excitationGap (hamiltonian lam ξ J) < lam * (Real.pi / 2) - 2 * J := by
  let a := lam * (Real.pi / 2)
  let b := (a - 2 * J) / 2
  let t (n : ℤ) := a - potential lam ξ n
  have hlam0 : 0 < lam := lt_trans (by positivity) hlam
  have hb : 0 < b := by
    dsimp only [b, a]
    linarith only [(div_lt_iff₀ Real.pi_pos).mp hlam]
  have hnonneg (n : ℤ) : 0 ≤ t n := by
    change 0 ≤ lam * (Real.pi / 2) - lam * Real.arctan ((n : ℝ) / ξ)
    linarith only [mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two ((n : ℝ) / ξ)).le hlam0.le]
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (potential_atTop lam ξ hξ) b hb)
  obtain ⟨m₁, hm₁⟩ := exists_int_gt ξ
  let m := max m₀ m₁
  have hm : ξ ≤ (m : ℝ) := hm₁.le.trans (by exact_mod_cast le_max_right m₀ m₁)
  have ht (n : ℤ) (hn : m ≤ n) : 0 ≤ t n ∧ t n ≤ b := by
    refine ⟨hnonneg n, ?_⟩
    have hd := hm₀ n ((le_max_left m₀ m₁).trans hn)
    rw [Real.dist_eq, abs_sub_comm] at hd
    exact ((le_abs_self (t n)).trans hd.le)
  let f (i : ℕ) := t (m + 1 + (i : ℤ))
  let C := lam * ξ / 2
  have hC : 0 < C := by dsimp [C]; positivity
  let M := (m + 1).toNat
  have hM : (M : ℤ) = m + 1 := by
    apply Int.toNat_of_nonneg
    have hm0 : 0 ≤ (m : ℝ) := hξ.le.trans hm
    have hmz : (0 : ℤ) ≤ m := by exact_mod_cast hm0
    omega
  have hdiv : ¬ Summable f := by
    intro hs
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff M).mp
    have hg : Summable (fun i : ℕ ↦ C⁻¹ * f i) := hs.mul_left _
    refine Summable.of_nonneg_of_le (fun i ↦ by positivity) ?_ hg
    intro i
    have hi : ξ ≤ ((m + 1 + (i : ℤ) : ℤ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
    have hh := tailDeficit_lower lam ξ hlam0 hξ (m + 1 + i) hi
    have heq : (m + 1 + (i : ℤ)) = ((i + M : ℕ) : ℤ) := by
      rw [Nat.cast_add, hM]; ring
    change 1 / ((i + M : ℕ) : ℝ) ≤ C⁻¹ * t (m + 1 + i)
    rw [le_inv_mul_iff₀ hC, mul_one_div]
    simpa only [C, heq, Int.cast_natCast] using hh
  let cost := 4 * (a + 2 * J + b)^2
  have hex : ∃ N : ℕ, cost / b < ∑ i ∈ Finset.range N, f i := by
    by_contra! h
    exact hdiv (summable_of_sum_range_le (fun _ ↦ hnonneg _) h)
  obtain ⟨N, hN⟩ := hex
  let L := N + 2
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hsum : (∑ i ∈ Finset.range N, f i) =
      ∑ n ∈ Finset.Ico (m + 1) (m + (L : ℤ) - 1), t n := by
    refine Finset.sum_bij (fun i _ ↦ m + 1 + (i : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      apply Finset.mem_Ico.mpr
      dsimp only [L]
      omega
    · intro i _ j _ h
      omega
    · intro n hn
      have hi := Finset.mem_Ico.mp hn
      dsimp only [L] at hi
      refine ⟨(n - (m + 1)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      omega
  rw [hsum, div_lt_iff₀ hb, mul_comm _ b] at hN
  have hbound := midpointBlock_bound lam ξ J b m L hlam0 hJ hb hL
    (by dsimp [b, a]; ring) ht
  let u := waveBlock 0 m L
  let T := hamiltonian lam ξ J - (b : ℂ) • (1 : FiberOp)
  have hsq : ‖T u‖ ^ 2 < (b * ‖u‖)^2 := by
    rw [mul_pow, show ‖u‖ ^ 2 = (L : ℝ) from norm_waveBlock_sq 0 m L]
    change ‖T u‖^2 ≤ (L : ℝ) * b^2 + cost -
      b * ∑ n ∈ Finset.Ico (m + 1) (m + (L : ℤ) - 1), t n at hbound
    linarith only [hbound, hN]
  have hres : ‖T u‖ < b * ‖u‖ := by
    by_contra! hn
    exact hsq.not_ge (pow_le_pow_left₀ (mul_nonneg hb.le (norm_nonneg u)) hn 2)
  have hself : IsSelfAdjoint T := energyShift_selfAdjoint lam ξ J b
  obtain ⟨z, hz, hzn⟩ := spectrum_hits_open_ball_of_residual T hself b hb u hres
  have hzre := IsSelfAdjoint.mem_spectrum_eq_re hself hz
  have hr : |z.re| < b := by
    nth_rw 1 [hzre] at hzn
    rwa [Complex.norm_real, Real.norm_eq_abs] at hzn
  have hem : b + z.re ∈ positiveSpectrum (hamiltonian lam ξ J) :=
    ⟨by linarith only [(abs_lt.mp hr).1],
      (energyShift_spectrum (hamiltonian lam ξ J) b z.re).mpr (hzre ▸ hz)⟩
  have hleast := (supercritical_gap_isLeast lam ξ J hξ hJ hlam).1.2 hem
  change excitationGap (hamiltonian lam ξ J) < a - 2 * J
  have hscale : a - 2 * J = 2 * b := by dsimp only [b]; ring
  linarith only [hleast, hscale, (abs_lt.mp hr).2]

/-- The first positive point of the full spectrum is an eigenvalue. -/
theorem supercritical_gap_eigen (lam ξ J : ℝ) (hξ : 0 < ξ) (hJ : 0 < J)
    (hlam : 4 * J / Real.pi < lam) :
    ∃ f : FiberSpace, f ≠ 0 ∧
      hamiltonian lam ξ J f = (↑(excitationGap (hamiltonian lam ξ J)) : ℂ) • f :=
  supercritical_gap_eigen_of_lt_band lam ξ J hξ hJ hlam
    (supercritical_gap_lt_band lam ξ J hξ hJ hlam)

/-- The first positive level is isolated in the full spectrum, and its nonzero
eigenvector spans the entire eigenspace. -/
theorem supercritical_gap_isolated_simple (lam ξ J : ℝ) (hξ : 0 < ξ) (hJ : 0 < J)
    (hlam : 4 * J / Real.pi < lam) :
    let T := hamiltonian lam ξ J
    let E := (excitationGap T : ℂ)
    (∃ f : FiberSpace, f ≠ 0 ∧ T f = E • f ∧
      ∀ u : FiberSpace, T u = E • u → ∃ c : ℂ, u = c • f) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, z ≠ E → ‖z - E‖ < ε → z ∉ spectrum ℂ T := by
  obtain ⟨⟨f, hf, hTf⟩, hisolated⟩ := supercritical_gap_discrete_of_lt_band lam ξ J hξ hJ hlam
    (supercritical_gap_lt_band lam ξ J hξ hJ hlam)
  exact ⟨⟨f, hf, hTf, fun u hu ↦ eigenspace_simple lam ξ J hJ.ne' _ f u hf hTf hu⟩, hisolated⟩

end Arctan
