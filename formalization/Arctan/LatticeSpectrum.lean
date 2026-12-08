import Arctan.Quasimodes
import Arctan.FourierParseval
import Arctan.KernelProjectionLimit

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Pointwise

noncomputable section

namespace Arctan

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- A compact continuous family of pointwise bounded-below operators has
a common positive lower bound. -/
theorem compact_uniform_bound_below {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : Set X) (hK : IsCompact K) (hne : K.Nonempty) (T : X → E →L[ℂ] E)
    (hT : Continuous T)
    (hpoint : ∀ k ∈ K, ∃ c : ℝ, 0 < c ∧ ∀ u : E, c * ‖u‖ ≤ ‖T k u‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ k ∈ K, ∀ u : E, c * ‖u‖ ≤ ‖T k u‖ := by
  classical
  choose c hc0 hbound using fun k : K ↦ hpoint k k.2
  let U (k : K) := {l : X | ‖T l - T k‖ < c k / 2}
  have hU (k : K) : IsOpen (U k) := isOpen_lt (hT.sub continuous_const).norm continuous_const
  have hcover : K ⊆ ⋃ k : K, U k := by
    intro k hk
    apply Set.mem_iUnion.mpr
    refine ⟨⟨k, hk⟩, ?_⟩
    change ‖T k - T k‖ < c ⟨k, hk⟩ / 2
    rw [sub_self, norm_zero]
    exact half_pos (hc0 _)
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U hU hcover
  have hSne : S.Nonempty := by
    obtain ⟨k, hk⟩ := hne
    have hh := Set.mem_iUnion.mp (hS hk)
    obtain ⟨i, hi⟩ := hh
    exact ⟨i, (Set.mem_iUnion.mp hi).choose⟩
  let r := S.inf' hSne (fun k ↦ c k / 2)
  have hr : 0 < r := (Finset.lt_inf'_iff _).mpr (fun k _ ↦ half_pos (hc0 k))
  refine ⟨r, hr, ?_⟩
  intro k hk u
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hS hk)
  obtain ⟨his, hik⟩ := Set.mem_iUnion.mp hi
  have hrle : r ≤ c i / 2 := Finset.inf'_le (fun k ↦ c k / 2) his
  have hdiff := (T k - T i).le_opNorm u
  rw [sub_apply] at hdiff
  have hi' : ‖T k - T i‖ ≤ c i / 2 := (show k ∈ U i from hik).le
  have hdiff' := hdiff.trans (mul_le_mul_of_nonneg_right hi' (norm_nonneg u))
  have hnorm := norm_sub_norm_le (T i u) (T k u)
  rw [norm_sub_rev] at hnorm
  have hlast := mul_le_mul_of_nonneg_right hrle (norm_nonneg u)
  linarith only [hbound i u, hdiff', hnorm, hlast]

theorem complexHamiltonian_continuous (lam ξ : ℝ) :
    Continuous (complexHamiltonian lam ξ) := by
  have hp (n : ℤ) : Continuous (fun k : ℝ ↦ phase k n) := by
    unfold phase
    fun_prop
  unfold complexHamiltonian
  exact continuous_const.sub
    (((continuous_const.add (hp 1)).smul continuous_const).add
      ((continuous_const.add (hp (-1))).smul continuous_const))

theorem complexFiber_uniform_residual_of_notMem (lam ξ e : ℝ)
    (hf : ∀ k ∈ Set.Icc (-Real.pi) Real.pi,
      (e : ℂ) ∉ spectrum ℂ (hamiltonian lam ξ (hopping k))) :
    ∃ c : ℝ, 0 < c ∧ ∀ k ∈ Set.Icc (-Real.pi) Real.pi, ∀ u : FiberSpace,
      c * ‖u‖ ≤ ‖complexHamiltonian lam ξ k u - (e : ℂ) • u‖ := by
  let T (k : ℝ) : FiberOp := complexHamiltonian lam ξ k - (e : ℂ) • (1 : FiberOp)
  have hT : Continuous T := (complexHamiltonian_continuous lam ξ).sub continuous_const
  have hne : (Set.Icc (-Real.pi) Real.pi).Nonempty :=
    ⟨0, by linarith [Real.pi_pos], Real.pi_pos.le⟩
  obtain ⟨c, hc, hbound⟩ := compact_uniform_bound_below _ isCompact_Icc hne T hT (by
    intro k hk
    have hno := hf k hk
    rw [real_mem_spectrum_iff_relative_residual _ (hamiltonian_selfAdjoint lam ξ (hopping k))] at hno
    push Not at hno
    obtain ⟨r, hr, h⟩ := hno
    refine ⟨r, hr, fun u ↦ ?_⟩
    let v := (unitaryGauge k).symm u
    have hu : unitaryGauge k v = u := (unitaryGauge k).apply_symm_apply u
    rw [← hu]
    simp only [T, sub_apply, smul_apply, one_apply_eq_self, unitaryGauge_intertwines lam ξ k hk,
      ← map_smul, ← map_sub, LinearIsometryEquiv.norm_map]
    exact h v)
  exact ⟨c, hc, by
    simpa only [T, sub_apply, smul_apply, one_apply_eq_self] using hbound⟩

theorem rotatedHamiltonian_finite_support (lam ξ : ℝ) (u : LatticeSpace)
    (hu : (Function.support (u : LatticeState)).Finite) :
    (Function.support (rotatedHamiltonian lam ξ u : LatticeState)).Finite := by
  let F := Function.support (u : LatticeState)
  let X (d : ℤ × ℤ) := {p : ℤ × ℤ | p + d ∈ F}
  have hX (d : ℤ × ℤ) : (X d).Finite :=
    hu.preimage (Equiv.addRight d).injective.injOn
  apply ((((hu.union (hX (1, 0))).union (hX (-(1, 0)))).union
    (hX (1, 1))).union (hX (-(1, 1)))).subset
  intro p hp
  by_contra hn
  have hz : u p = 0 := by
    by_contra h
    exact hn (Or.inl (Or.inl (Or.inl (Or.inl h))))
  have h1 : u (p + (1, 0)) = 0 := by
    by_contra h
    exact hn (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have h2 : u (p + (-(1, 0) : ℤ × ℤ)) = 0 := by
    by_contra h
    exact hn (Or.inl (Or.inl (Or.inr h)))
  have h3 : u (p + (1, 1)) = 0 := by
    by_contra h
    exact hn (Or.inl (Or.inr h))
  have h4 : u (p + (-(1, 1) : ℤ × ℤ)) = 0 := by
    by_contra h
    exact hn (Or.inr h)
  apply hp
  change rotatedHamiltonian lam ξ u p = 0
  simp only [rotatedHamiltonian, sub_apply, add_apply, lp.coeFn_sub, lp.coeFn_add,
    Pi.sub_apply, Pi.add_apply, latticeShift_apply, latticeDiagonal, multiplier_apply,
    hz, h1, h2, h3, h4, mul_zero, add_zero, sub_zero]

private theorem finite_support_residual_le_of_fibers (lam ξ e c : ℝ)
    (hc : 0 < c)
    (hbound : ∀ k ∈ Set.Icc (-Real.pi) Real.pi, ∀ u : FiberSpace,
      c * ‖u‖ ≤ ‖complexHamiltonian lam ξ k u - (e : ℂ) • u‖)
    (u : LatticeSpace) (hu : (Function.support (u : LatticeState)).Finite) :
    c * ‖u‖ ≤ ‖rotatedHamiltonian lam ξ u - (e : ℂ) • u‖ := by
  classical
  let v := rotatedHamiltonian lam ξ u
  let w := v - (e : ℂ) • u
  let F := Function.support (u : LatticeState) ∪ Function.support (v : LatticeState)
  let S : Finset ℤ := ((hu.union (rotatedHamiltonian_finite_support lam ξ u hu)).image
    Prod.snd).toFinset
  have hus (z η : ℤ) (h : η ∉ S) : u (z, η) = 0 := by
    by_contra hn
    apply h
    have hp : η ∈ Prod.snd '' F := ⟨(z, η), Or.inl hn, rfl⟩
    simpa only [S, Set.Finite.mem_toFinset] using hp
  have hvs (z η : ℤ) (h : η ∉ S) : v (z, η) = 0 := by
    by_contra hn
    apply h
    have hp : η ∈ Prod.snd '' F := ⟨(z, η), Or.inr hn, rfl⟩
    simpa only [S, Set.Finite.mem_toFinset] using hp
  have hws (z η : ℤ) (h : η ∉ S) : w (z, η) = 0 := by
    simp only [w, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hus z η h, hvs z η h, mul_zero, sub_zero]
  have hab (k : ℝ) :
      latticeFourierPoly S w (k : MomentumCircle) =
        complexHamiltonian lam ξ k (latticeFourierPoly S u (k : MomentumCircle)) -
          (e : ℂ) • latticeFourierPoly S u (k : MomentumCircle) := by
    have hlin : latticeFourierPoly S w (k : MomentumCircle) =
        latticeFourierPoly S v (k : MomentumCircle) -
          (e : ℂ) • latticeFourierPoly S u (k : MomentumCircle) := by
      apply lp.ext
      funext z
      simp only [latticeFourierPoly, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_sub, Pi.sub_apply,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, latticeColumn_apply, w, mul_sub,
        Finset.sum_sub_distrib]
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun j _ ↦ by ring)
    rw [hlin]
    congr 1
    apply lp.ext
    funext z
    have hp (i : ℤ) := latticeFourierPoly_apply S u hus k i
    change latticeFourierPoly S v (k : MomentumCircle) z =
      complexHamiltonian lam ξ k (latticeFourierPoly S u (k : MomentumCircle)) z
    rw [latticeFourierPoly_apply S v hvs k z, transverseFourier_rotatedHamiltonian lam ξ k u hu,
      complexHamiltonian_apply]
    unfold paperFiber
    rw [hp z, hp (z + 1), hp (z - 1)]
  let U (k : MomentumCircle) : ℝ := ‖latticeFourierPoly S u k‖ ^ 2
  let W (k : MomentumCircle) : ℝ := ‖latticeFourierPoly S w k‖ ^ 2
  have hcontU : Continuous U := (latticeFourierPoly_continuous S u).norm.pow 2
  have hcontW : Continuous W := (latticeFourierPoly_continuous S w).norm.pow 2
  have hpoint (k : MomentumCircle) : c^2 * U k ≤ W k := by
    let x := AddCircle.equivIoc (2 * Real.pi) (-Real.pi) k
    have hx : (x : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := by
      have hr : -Real.pi + 2 * Real.pi = Real.pi := by ring
      exact ⟨x.2.1.le, by simpa only [hr] using x.2.2⟩
    have heq : ((x : ℝ) : MomentumCircle) = k := AddCircle.coe_equivIoc
    have h := hbound x hx (latticeFourierPoly S u (x : MomentumCircle))
    rw [← hab] at h
    have hsq := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg _)) h 2
    rw [mul_pow, heq] at hsq
    exact hsq
  have hiU : Integrable (fun k ↦ c ^ 2 * U k) momentumMeasure :=
    (continuous_const.mul hcontU).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiW : Integrable W momentumMeasure :=
    hcontW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI := integral_mono hiU hiW hpoint
  rw [integral_const_mul] at hI
  change c ^ 2 * (∫ k : MomentumCircle, ‖latticeFourierPoly S u k‖ ^ 2 ∂momentumMeasure) ≤
    ∫ k : MomentumCircle, ‖latticeFourierPoly S w k‖ ^ 2 ∂momentumMeasure at hI
  rw [latticeFourierPoly_parseval S u hus, latticeFourierPoly_parseval S w hws, ← mul_pow] at hI
  by_contra! hn
  exact hI.not_gt (pow_lt_pow_left₀ hn (norm_nonneg w) (by decide : 2 ≠ 0))

private theorem lattice_residual_le_of_fibers (lam ξ e c : ℝ)
    (hc : 0 < c)
    (hbound : ∀ k ∈ Set.Icc (-Real.pi) Real.pi, ∀ u : FiberSpace,
      c * ‖u‖ ≤ ‖complexHamiltonian lam ξ k u - (e : ℂ) • u‖) (u : LatticeSpace) :
    c * ‖u‖ ≤ ‖rotatedHamiltonian lam ξ u - (e : ℂ) • u‖ := by
  classical
  let V := {v : LatticeSpace | c * ‖v‖ ≤ ‖rotatedHamiltonian lam ξ v - (e : ℂ) • v‖}
  have hl : Continuous (fun v : LatticeSpace ↦ c * ‖v‖) :=
    continuous_const.mul continuous_norm
  have hs : Continuous (fun v : LatticeSpace ↦ (e : ℂ) • v) :=
    (continuous_id : Continuous (id : LatticeSpace → LatticeSpace)).const_smul (e : ℂ)
  have hz : Continuous (fun v : LatticeSpace ↦ rotatedHamiltonian lam ξ v - (e : ℂ) • v) :=
    (rotatedHamiltonian lam ξ).continuous.sub hs
  have hV : IsClosed V := isClosed_le hl hz.norm
  have hsum : HasSum (fun p : ℤ × ℤ ↦ (lp.single 2 p (u p) : LatticeSpace)) u :=
    lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) u
  apply hV.mem_of_tendsto hsum
  apply Eventually.of_forall
  intro S
  apply finite_support_residual_le_of_fibers lam ξ e c hc hbound
  apply S.finite_toSet.subset
  intro p hp
  by_contra hn
  apply hp
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Pi.single_apply]
  apply Finset.sum_eq_zero
  intro q hq
  rw [ite_eq_right (show p ≠ q from fun h ↦ hn (h ▸ hq))]

/-- The full spectrum of the actual two-dimensional Hamiltonian is exactly
the union of the real-gauge fiber spectra on the Brillouin zone. -/
theorem cartesian_spectrum_eq_fiber_union (lam ξ : ℝ) :
    spectrum ℂ (cartesianHamiltonian lam ξ) =
      ⋃ k ∈ Set.Icc (-Real.pi) Real.pi, spectrum ℂ (hamiltonian lam ξ (hopping k)) := by
  apply Set.Subset.antisymm
  · intro z hz
    by_contra hf
    rw [cartesian_spectrum_eq_rotated] at hz
    have he := IsSelfAdjoint.mem_spectrum_eq_re (rotatedHamiltonian_selfAdjoint lam ξ) hz
    let e := z.re
    have hz' : (e : ℂ) ∈ spectrum ℂ (rotatedHamiltonian lam ξ) := he ▸ hz
    have hfn (k : ℝ) (hk : k ∈ Set.Icc (-Real.pi) Real.pi) :
        (e : ℂ) ∉ spectrum ℂ (hamiltonian lam ξ (hopping k)) := by
      intro hk'
      apply hf
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, he.symm ▸ hk'⟩⟩
    obtain ⟨c, hc, hb⟩ := complexFiber_uniform_residual_of_notMem lam ξ e hfn
    obtain ⟨u, hu⟩ := (real_mem_spectrum_iff_relative_residual _
      (rotatedHamiltonian_selfAdjoint lam ξ) e).mp hz' c hc
    exact hu.not_ge (lattice_residual_le_of_fibers lam ξ e c hc hb u)
  · intro z hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hzone, hs⟩ := Set.mem_iUnion.mp hk
    exact fiber_spectrum_subset_cartesianSpectrum lam ξ k hzone hs


/-- The actual two-dimensional spectrum contains zero for positive potential
strength and width, and zero is isolated precisely above the physical threshold. -/
theorem cartesian_zero_mem_and_isolated_iff (lam ξ : ℝ) (hlam : 0 < lam) (hξ : 0 < ξ) :
    (0 : ℂ) ∈ spectrum ℂ (cartesianHamiltonian lam ξ) ∧
      ((∃ g : ℝ, 0 < g ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < g →
        z ∉ spectrum ℂ (cartesianHamiltonian lam ξ)) ↔ 8 / Real.pi < lam) := by
  have hpi : Real.pi ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hz : (0 : ℂ) ∈ spectrum ℂ (cartesianHamiltonian lam ξ) := by
    apply fiber_spectrum_subset_cartesianSpectrum lam ξ Real.pi hpi
    rw [hopping_pi, spectrum.zero_mem_iff]
    intro h
    let u : FiberSpace := lp.single 2 0 1
    have hu : u ≠ 0 := by
      intro h0
      have he := congrArg (fun v : FiberSpace ↦ v 0) h0
      norm_num [u] at he
    have hzero := (zero_hopping_kernel lam ξ hlam.ne' hξ.ne' u).mpr
      (fun n hn ↦ by simp [u, hn])
    exact hu ((ContinuousLinearMap.isUnit_iff_bijective.mp h).1 (hzero.trans (map_zero _).symm))
  refine ⟨hz, ?_⟩
  constructor
  · rintro ⟨g, hg, hpunct⟩
    by_contra! hsub
    obtain ⟨s, hs, hsg, hm⟩ := cartesian_positive_spectrum_accumulates_at_zero lam ξ hlam hξ hsub g hg
    exact hpunct s (Complex.ofReal_ne_zero.mpr hs.ne')
      (by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]) hm
  · intro hcrit
    obtain ⟨g, hg, hgap⟩ := physical_fiber_gap_uniform lam ξ hξ hcrit
    refine ⟨g, hg, ?_⟩
    intro z hz0 hzg hzspec
    have hreal := IsSelfAdjoint.mem_spectrum_eq_re (cartesianHamiltonian_selfAdjoint lam ξ) hzspec
    have hr : |z.re| < g := by
      nth_rw 1 [hreal] at hzg
      rwa [Complex.norm_real, Real.norm_eq_abs] at hzg
    have hr0 : z.re ≠ 0 := by
      intro h
      exact hz0 (hreal.trans (by rw [h, Complex.ofReal_zero]))
    rw [cartesian_spectrum_eq_fiber_union] at hzspec
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hzspec
    obtain ⟨_, hkz⟩ := Set.mem_iUnion.mp hk
    let J := hopping k
    have hJ : 0 ≤ J := by dsimp [J, hopping]; positivity
    have hJ2 : J ≤ 2 := by
      have ha := abs_le.mpr ⟨Real.neg_one_le_cos (k / 2), Real.cos_le_one (k / 2)⟩
      dsimp only [J, hopping]
      linarith only [ha]
    have hJcrit : 4 * J / Real.pi < lam := by
      apply (div_lt_iff₀ Real.pi_pos).mpr
      linarith only [hJ2, (div_lt_iff₀ Real.pi_pos).mp hcrit]
    have hpos : |z.re| ∈ positiveSpectrum (hamiltonian lam ξ J) := by
      refine ⟨abs_pos.mpr hr0, ?_⟩
      have hm : (z.re : ℂ) ∈ spectrum ℂ (hamiltonian lam ξ J) := hreal ▸ hkz
      rcases lt_or_gt_of_ne hr0 with h | h
      · rw [abs_of_neg h, Complex.ofReal_neg, ← hamiltonian_spectrum_neg lam ξ J]
        exact Set.neg_mem_neg.mpr hm
      · rwa [abs_of_pos h]
    have hleast : IsLeast (positiveSpectrum (hamiltonian lam ξ J))
        (excitationGap (hamiltonian lam ξ J)) := by
      rcases eq_or_lt_of_le hJ with h | hj
      · rw [← h, zero_hopping_gap lam ξ hlam hξ]
        exact zero_hopping_positiveSpectrum_isLeast lam ξ hlam hξ
      · exact (supercritical_gap_isLeast lam ξ J hξ hj hJcrit).1
    exact hr.not_ge ((hgap k).trans (hleast.2 hpos))


private theorem hopping_mem_localized_interval (lam k : ℝ) (hlam : 8 / Real.pi < lam) :
    hopping k ∈ Set.Ico 0 (lam * Real.pi / 4) := by
  constructor
  · unfold hopping
    positivity
  · have habs : |Real.cos (k / 2)| ≤ 1 :=
      abs_le.mpr ⟨Real.neg_one_le_cos (k / 2), Real.cos_le_one (k / 2)⟩
    have hcrit := (div_lt_iff₀ Real.pi_pos).mp hlam
    unfold hopping
    linarith only [habs, hcrit]

private theorem localized_physical_gap_isLeast (lam ξ k : ℝ) (hξ : 0 < ξ)
    (hlam : 8 / Real.pi < lam) :
    IsLeast (positiveSpectrum (hamiltonian lam ξ (hopping k)))
      (excitationGap (hamiltonian lam ξ (hopping k))) := by
  have hJ := hopping_mem_localized_interval lam k hlam
  rcases eq_or_lt_of_le hJ.1 with hzero | hpos
  · have hlam0 : 0 < lam := lt_trans (by positivity) hlam
    rw [← hzero, zero_hopping_gap lam ξ hlam0 hξ]
    exact zero_hopping_positiveSpectrum_isLeast lam ξ hlam0 hξ
  · have hcrit : 4 * hopping k / Real.pi < lam :=
      (div_lt_iff₀ Real.pi_pos).mpr (by linarith [hJ.2])
    exact (supercritical_gap_isLeast lam ξ (hopping k) hξ hpos hcrit).1

/-- In the isolated regime the first positive point of the physical two-dimensional
spectrum is attained as the minimum of the physical fiber gaps. -/
theorem cartesian_positive_gap_attained (lam ξ : ℝ) (hξ : 0 < ξ) (hlam : 8 / Real.pi < lam) :
    ∃ k ∈ Set.Icc (-Real.pi) Real.pi,
      IsLeast {s : ℝ | 0 < s ∧ (s : ℂ) ∈ spectrum ℂ (cartesianHamiltonian lam ξ)}
        (excitationGap (hamiltonian lam ξ (hopping k))) ∧
      ∀ q ∈ Set.Icc (-Real.pi) Real.pi,
        excitationGap (hamiltonian lam ξ (hopping k)) ≤
          excitationGap (hamiltonian lam ξ (hopping q)) := by
  have hhop : Continuous hopping := by unfold hopping; fun_prop
  have hcont : ContinuousOn (fun k : ℝ ↦ excitationGap (hamiltonian lam ξ (hopping k)))
      (Set.Icc (-Real.pi) Real.pi) :=
    (supercritical_gap_lipschitz lam ξ hξ).continuousOn.comp hhop.continuousOn
      (fun k _ ↦ hopping_mem_localized_interval lam k hlam)
  have hne : (Set.Icc (-Real.pi) Real.pi).Nonempty :=
    ⟨0, by linarith [Real.pi_pos], Real.pi_pos.le⟩
  obtain ⟨k, hk, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have hleast := localized_physical_gap_isLeast lam ξ k hξ hlam
  refine ⟨k, hk, ⟨⟨hleast.1.1, fiber_spectrum_subset_cartesianSpectrum lam ξ k hk hleast.1.2⟩,
    ?_⟩, fun q hq ↦ hmin hq⟩
  intro s hs
  have hm := hs.2
  rw [cartesian_spectrum_eq_fiber_union] at hm
  obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hm
  obtain ⟨hqzone, hqs⟩ := Set.mem_iUnion.mp hq
  exact (hmin hqzone).trans ((localized_physical_gap_isLeast lam ξ q hξ hlam).2 ⟨hs.1, hqs⟩)

/-- For supercritical coupling the actual two-dimensional operator has a
nonzero square-summable zero mode. -/
theorem cartesian_supercritical_zero_eigenvector (lam ξ : ℝ) (hξ : 0 < ξ)
    (hlam : 8 / Real.pi < lam) :
    ∃ u : LatticeSpace, u ≠ 0 ∧ cartesianHamiltonian lam ξ u = 0 := by
  have hlam0 : 0 < lam := lt_trans (by positivity) hlam
  have h := cartesian_zero_mem_and_isolated_iff lam ξ hlam0 hξ
  obtain ⟨r, hr, hiso⟩ := h.2.mpr hlam
  exact exists_zero_eigenvector_of_isolated_zero _ (cartesianHamiltonian_selfAdjoint lam ξ)
    h.1 r hr hiso

end Arctan
