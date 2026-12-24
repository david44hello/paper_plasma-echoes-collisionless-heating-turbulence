-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Balance

@[expose] public section

/-!
# The field response and the advection

With quasineutrality `τ_eff g_0` is a multiple of `φ`, and `∑_k φ*_k N_k[φ, g_0] = 0` by the antisymmetry of `C_{p,q}`. Here the sum
converges absolutely, so no cut-off is needed. Also the removal of the cut-off, as a statement about sums.
-/

namespace PlasmaEchoes

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Plasma

variable (P : Plasma)

/-- If `X + Y + Z = 0` in each mode, `∑ X` converges, `Y ≥ 0`, and the cut-off sums of `Z` tend to zero, then `∑ Y` converges and
equals `-∑ X`. -/
lemma cutoff_removal {X Y Z : Mode → ℝ} (hX : Summable X) (hY0 : ∀ k, 0 ≤ Y k)
    (hZs : ∀ ε, 0 < ε → Summable fun k => P.cutoff ε k * Z k)
    (hZ : Tendsto (fun ε => ∑' k, P.cutoff ε k * Z k) (𝓝[>] 0) (𝓝 0)) (hbal : ∀ k, X k + Y k + Z k = 0) :
    Summable Y ∧ ∑' k, Y k = -∑' k, X k := by
  have hcut : ∀ {F : Mode → ℝ}, Summable F → ∀ ε, 0 < ε → Summable fun k => P.cutoff ε k * F k := by
    intro F hFs ε hε
    refine Summable.of_norm_bounded hFs.norm fun k => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (P.cutoff_nonneg ε k)]
    exact mul_le_of_le_one_left (norm_nonneg _) (P.cutoff_le_one hε.le k)
  have hcutlim : ∀ {F : Mode → ℝ}, Summable F → Tendsto (fun ε => ∑' k, P.cutoff ε k * F k) (𝓝[>] 0) (𝓝 (∑' k, F k)) := by
    intro F hFs
    refine tendsto_tsum_of_dominated_convergence hFs.norm (fun k => ?_) ?_
    · simpa using (P.tendsto_cutoff k).mul_const (F k)
    · filter_upwards [self_mem_nhdsWithin] with ε hε k
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (P.cutoff_nonneg ε k)]
      exact mul_le_of_le_one_left (norm_nonneg _) (P.cutoff_le_one (le_of_lt hε) k)
  have hYeq : ∀ ε, 0 < ε → HasSum (fun k => P.cutoff ε k * Y k) (-(∑' k, P.cutoff ε k * X k) - ∑' k, P.cutoff ε k * Z k) := by
    intro ε hε
    have h1 := ((hcut hX ε hε).hasSum.neg).sub (hZs ε hε).hasSum
    have h2 : (fun k => P.cutoff ε k * Y k) = fun k => -(P.cutoff ε k * X k) - P.cutoff ε k * Z k := by
      ext k
      have h3 : Y k = -X k - Z k := by linarith [hbal k]
      rw [h3]; ring
    rw [h2]; exact h1
  have hYlim : Tendsto (fun ε => ∑' k, P.cutoff ε k * Y k) (𝓝[>] 0) (𝓝 (-∑' k, X k)) := by
    have h1 := (hcutlim hX).neg.sub hZ
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using (hYeq ε hε).tsum_eq.symm
  have hYs : Summable Y := by
    refine summable_of_sum_le (c := -∑' k, X k) hY0 fun F => ?_
    have h1 : Tendsto (fun ε => ∑ k ∈ F, P.cutoff ε k * Y k) (𝓝[>] 0) (𝓝 (∑ k ∈ F, 1 * Y k)) :=
      tendsto_finsetSum _ fun k _ => (P.tendsto_cutoff k).mul_const _
    simp only [one_mul] at h1
    refine le_of_tendsto_of_tendsto h1 hYlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hYeq ε hε).summable.sum_le_tsum F fun k _ => mul_nonneg (P.cutoff_nonneg ε k) (hY0 k)
  exact ⟨hYs, tendsto_nhds_unique (hcutlim hYs) hYlim⟩

/-- the cut-off sums of an absolutely convergent sum -/
lemma cutoff_summable {F : Mode → ℝ} (hF : Summable F) :
    (∀ ε, 0 < ε → Summable fun k => P.cutoff ε k * F k) ∧ Tendsto (fun ε => ∑' k, P.cutoff ε k * F k) (𝓝[>] 0) (𝓝 (∑' k, F k)) := by
  refine ⟨fun ε hε => Summable.of_norm_bounded hF.norm fun k => ?_, tendsto_tsum_of_dominated_convergence hF.norm (fun k => ?_) ?_⟩
  · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (P.cutoff_nonneg ε k)]
    exact mul_le_of_le_one_left (norm_nonneg _) (P.cutoff_le_one hε.le k)
  · simpa using (P.tendsto_cutoff k).mul_const (F k)
  · filter_upwards [self_mem_nhdsWithin] with ε hε k
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (P.cutoff_nonneg ε k)]
    exact mul_le_of_le_one_left (norm_nonneg _) (P.cutoff_le_one (le_of_lt hε) k)

/-! ### The sum `∑_k φ*_k N_k[φ, g]` -/

/-- one term of the double sum, `x = (p, k)` -/
noncomputable def responseTerm (φ g : Mode → ℂ) (x : Mode × Mode) : ℂ :=
  conj (φ x.2) * ((P.coupling x.1 (x.2 - x.1) : ℂ) * φ x.1 * g (x.2 - x.1))

lemma enorm_responseTerm_le (φ g : Mode → ℂ) (p k : Mode) : ‖P.responseTerm φ g (p, k)‖ₑ ≤
    ENNReal.ofReal ((P.Lperp / (2 * Real.pi)) ^ 2) * (1 + massOf g) *
      ((ENNReal.ofReal (P.kperpSq k) * ‖φ k‖ₑ) * (ENNReal.ofReal (P.kperpSq p) * ‖φ p‖ₑ)) := by
  have hL := P.Lperp_pos
  have h1 : ‖(P.coupling p (k - p) : ℂ)‖ₑ ≤
      ENNReal.ofReal ((P.Lperp / (2 * Real.pi)) ^ 2) * (ENNReal.ofReal (P.kperpSq k) * ENNReal.ofReal (P.kperpSq p)) := by
    rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_mul (P.kperpSq_nonneg k),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [coupling_sub]
    have h2 := P.kperpSq_nonneg p
    calc _ ≤ ‖P.perp p‖ * ‖P.perp k‖ := P.abs_coupling_le _ _
      _ ≤ (P.Lperp / (2 * Real.pi) * P.kperpSq p) * (P.Lperp / (2 * Real.pi) * P.kperpSq k) := by
          gcongr <;> exact P.norm_perp_le _
      _ = _ := by ring
  have h2 : ‖g (k - p)‖ₑ ≤ 1 + massOf g := by
    have h3 := enorm_mul_le (g (k - p)) 1
    have h4 : ‖g (k - p)‖ₑ ^ 2 ≤ massOf g := ENNReal.le_tsum (f := fun k => ‖g k‖ₑ ^ 2) (k - p)
    simp only [enorm_one, mul_one, one_pow] at h3
    calc _ ≤ ‖g (k - p)‖ₑ ^ 2 + 1 := h3
      _ ≤ massOf g + 1 := by gcongr
      _ = _ := add_comm _ _
  have h5 : ‖conj (φ k)‖ₑ = ‖φ k‖ₑ := by rw [← ofReal_norm_eq_enorm, Complex.norm_conj, ofReal_norm_eq_enorm]
  simp only [responseTerm, enorm_mul, h5]
  calc _ ≤ ‖φ k‖ₑ * (ENNReal.ofReal ((P.Lperp / (2 * Real.pi)) ^ 2) * (ENNReal.ofReal (P.kperpSq k) * ENNReal.ofReal (P.kperpSq p)) *
        ‖φ p‖ₑ * (1 + massOf g)) := by gcongr
    _ = _ := by ring

lemma tsum_enorm_responseTerm_le (φ g : Mode → ℂ) : ∑' k, ∑' p, ‖P.responseTerm φ g (p, k)‖ₑ ≤
    ENNReal.ofReal ((P.Lperp / (2 * Real.pi)) ^ 2) * (P.roughness φ ^ 2 * (1 + massOf g)) := by
  refine (ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun p => P.enorm_responseTerm_le φ g p k).trans (le_of_eq ?_)
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  unfold roughness
  ring

lemma tsum_response (φ g : Mode → ℂ) (k : Mode) : conj (φ k) * P.advection φ g k = ∑' p, P.responseTerm φ g (p, k) := by
  simp only [responseTerm, advection, tsum_mul_left]

lemma tsum_enorm_response_le (φ g : Mode → ℂ) : ∑' k, ‖conj (φ k) * P.advection φ g k‖ₑ ≤
    ENNReal.ofReal ((P.Lperp / (2 * Real.pi)) ^ 2) * (P.roughness φ ^ 2 * (1 + massOf g)) := by
  refine (ENNReal.tsum_le_tsum fun k => ?_).trans (P.tsum_enorm_responseTerm_le φ g)
  rw [P.tsum_response]
  exact enorm_tsum_le_tsum_enorm

/-- The advection does no work against the potential that drives it. -/
lemma tsum_response_eq_zero {φ g : Mode → ℂ} (hr : ∀ p, φ (-p) = conj (φ p)) (h : P.roughness φ ^ 2 * (1 + massOf g) < ∞) :
    ∑' k, conj (φ k) * P.advection φ g k = 0 := by
  have h1 : Summable (P.responseTerm φ g) := by
    refine Summable.of_enorm (ne_of_lt ?_)
    have h2 : ∑' x : Mode × Mode, ‖P.responseTerm φ g x‖ₑ = ∑' p, ∑' k, ‖P.responseTerm φ g (p, k)‖ₑ :=
      ENNReal.tsum_prod (f := fun p k => ‖P.responseTerm φ g (p, k)‖ₑ)
    rw [h2, ENNReal.tsum_comm]
    exact lt_of_le_of_lt (P.tsum_enorm_responseTerm_le φ g) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)
  have h2 : ∑' k, conj (φ k) * P.advection φ g k = ∑' x, P.responseTerm φ g x := by
    rw [← (Equiv.prodComm Mode Mode).tsum_eq (P.responseTerm φ g)]
    refine Eq.trans (tsum_congr fun k => ?_) (Summable.tsum_prod
      (f := fun c => P.responseTerm φ g ((Equiv.prodComm Mode Mode) c)) ((Equiv.prodComm Mode Mode).summable_iff.2 h1)).symm
    exact P.tsum_response φ g k
  have h3 : ∑' x, P.responseTerm φ g x = -∑' x, P.responseTerm φ g x := by
    conv_lhs => rw [← ((Equiv.prodComm Mode Mode).trans (Equiv.neg (Mode × Mode))).tsum_eq (P.responseTerm φ g)]
    rw [← tsum_neg]
    refine tsum_congr fun x => ?_
    obtain ⟨p, k⟩ := x
    have e1 : ((Equiv.prodComm Mode Mode).trans (Equiv.neg (Mode × Mode))) (p, k) = (-k, -p) := rfl
    have e2 : -p - -k = k - p := by abel
    have e3 : P.coupling (-k) (k - p) = -P.coupling p (k - p) := by
      simp only [coupling, kx, ky, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Int.cast_neg, Int.cast_sub]; ring
    rw [e1]
    simp only [responseTerm, e2, e3, hr, Complex.conj_conj]
    push_cast; ring
  rw [h2]
  exact self_eq_neg.1 h3

namespace Stationary

variable {P} {ν : ℝ} (S : P.Stationary ν)

/-- With a field response the `τ_eff`-weighted work of the advection on shell `0` adds up to zero. -/
lemma hasSum_tau_work (hτ : P.tau ≠ 0 → ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ ω, P.roughness (S.φ t ω) ^ 2 * (1 + massOf (S.g t ω 0)) ∂S.μ < ∞) :
    HasSum (fun k => P.tauAt k * (∫ z, S.work 0 k z ∂S.rho).re) 0 := by
  by_cases h0 : P.tau = 0
  · have : (fun k => P.tauAt k * (∫ z, S.work 0 k z ∂S.rho).re) = fun _ => 0 := by ext k; simp [tauAt, h0]
    rw [this]; exact hasSum_zero
  have hc : (P.charge : ℂ) ≠ 0 := by exact_mod_cast P.charge_ne
  have hm : Measurable fun z : ℝ × S.Ω => P.roughness (S.φ z.1 z.2) ^ 2 * (1 + massOf (S.g z.1 z.2 0)) :=
    (S.measurable_roughness.pow_const 2).mul (measurable_const.add (S.measurable_mass 0))
  have hint : ∫⁻ z, P.roughness (S.φ z.1 z.2) ^ 2 * (1 + massOf (S.g z.1 z.2 0)) ∂S.rho < ∞ := by
    rw [S.lintegral_rho hm]; exact hτ h0
  set h : Mode → ℝ × S.Ω → ℂ := fun k z => conj (S.φ z.1 z.2 k) * P.advection (S.φ z.1 z.2) (S.g z.1 z.2 0) k with hh
  have hrel : ∀ k z, h k z = (P.charge : ℂ)⁻¹ * ((P.tauAt k : ℂ) * S.work 0 k z) := by
    intro k z
    have h1 := congrArg conj (S.quasineutral h0 z.1 z.2 k)
    simp only [map_mul, Complex.conj_ofReal] at h1
    simp only [hh, work]
    rw [← mul_assoc (P.tauAt k : ℂ), ← h1]
    field_simp
  have hi : ∀ k, Integrable (h k) S.rho := fun k => by
    have : h k = fun z => (P.charge : ℂ)⁻¹ * ((P.tauAt k : ℂ) * S.work 0 k z) := funext (hrel k)
    rw [this]; exact ((S.integrable_work 0 k).const_mul _).const_mul _
  have hsum : ∑' k, ∫⁻ z, ‖h k z‖ₑ ∂S.rho ≠ ∞ := by
    rw [← lintegral_tsum fun k => (hi k).1.enorm]
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun z => P.tsum_enorm_response_le (S.φ z.1 z.2) (S.g z.1 z.2 0)) ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint
  have h3 : Summable fun k => ∫ z, ‖h k z‖ ∂S.rho :=
    (ENNReal.summable_toReal hsum).congr fun k => by rw [integral_norm_eq_lintegral_enorm (hi k).1]
  have h4 := hasSum_integral_of_summable_integral_norm hi h3
  have h5 : ∫ z, ∑' k, h k z ∂S.rho = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℂ))]
    · simp
    · filter_upwards [ae_lt_top hm hint.ne] with z hz using P.tsum_response_eq_zero (S.real_φ z.1 z.2) hz
  rw [h5] at h4
  have h6 := Complex.hasSum_re (h4.mul_left (P.charge : ℂ))
  simp only [mul_zero, Complex.zero_re] at h6
  have h7 : ∀ k, (P.charge : ℂ) * ∫ z, h k z ∂S.rho = P.tauAt k * ∫ z, S.work 0 k z ∂S.rho := by
    intro k
    rw [show h k = fun z => (P.charge : ℂ)⁻¹ * ((P.tauAt k : ℂ) * S.work 0 k z) from funext (hrel k), integral_const_mul,
      integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have h8 : (fun k => P.tauAt k * (∫ z, S.work 0 k z ∂S.rho).re) = fun k => ((P.charge : ℂ) * ∫ z, h k z ∂S.rho).re := by
    ext k; rw [h7 k, Complex.re_ofReal_mul]
  rw [h8]
  exact h6

end Stationary

end Plasma

end PlasmaEchoes
