-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Cutoff
public import PlasmaEchoes.Primitive
public import PlasmaEchoes.Polarization

@[expose] public section

/-!
# The free-energy balance on a shell without forcing

First the balance in one mode, by the product rule in time. Then the sum over all modes with a perpendicular cut-off, and the
removal of the cut-off by dominated convergence.
-/

namespace PlasmaEchoes

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

lemma aestronglyMeasurable_tsum {ι α : Type*} [Countable ι] [MeasurableSpace α] {μ : Measure α} {F : ι → α → ℂ}
    (hF : ∀ i, AEStronglyMeasurable (F i) μ) (hs : ∀ᵐ z ∂μ, Summable fun i => F i z) :
    AEStronglyMeasurable (fun z => ∑' i, F i z) μ := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι)) (f := fun s z => ∑ i ∈ s, F i z) (fun s => ?_) ?_
  · exact Finset.aestronglyMeasurable_fun_sum s fun i _ => hF i
  · filter_upwards [hs] with z hz using hz.hasSum

lemma integrable_conj {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ} (hf : Integrable f μ) :
    Integrable (fun x => conj (f x)) μ := Complex.conjCLE.toContinuousLinearMap.integrable_comp hf

lemma summable_of_tsum_ofReal {ι : Type*} {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (h : ∑' i, ENNReal.ofReal (f i) ≠ ∞) :
    Summable f ∧ ∑' i, f i = (∑' i, ENNReal.ofReal (f i)).toReal := by
  have h1 := ENNReal.summable_toReal h
  simp only [ENNReal.toReal_ofReal (h0 _)] at h1
  refine ⟨h1, ?_⟩
  rw [ENNReal.tsum_toReal_eq (fun i => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (h0 _)]

lemma summable_sq_of_enorm {ι : Type*} {g : ι → ℂ} (h : ∑' i, ‖g i‖ₑ ^ 2 ≠ ∞) :
    Summable (fun i => ‖g i‖ ^ 2) ∧ ∑' i, ‖g i‖ ^ 2 = (∑' i, ‖g i‖ₑ ^ 2).toReal := by
  simp only [enorm_sq_eq] at h ⊢
  exact summable_of_tsum_ofReal (fun i => by positivity) h

namespace Plasma

variable (P : Plasma)

lemma roughness_real {φ : Mode → ℂ} (h : P.roughness φ ≠ ∞) :
    Summable (fun p => P.kperpSq p * ‖φ p‖) ∧ ∑' p, P.kperpSq p * ‖φ p‖ = (P.roughness φ).toReal := by
  have h1 : ∀ p, ENNReal.ofReal (P.kperpSq p) * ‖φ p‖ₑ = ENNReal.ofReal (P.kperpSq p * ‖φ p‖) := fun p => by
    rw [ENNReal.ofReal_mul (P.kperpSq_nonneg p), ofReal_norm_eq_enorm]
  unfold roughness at h ⊢
  simp only [h1] at h ⊢
  exact summable_of_tsum_ofReal (fun p => mul_nonneg (P.kperpSq_nonneg p) (norm_nonneg _)) h

lemma advection_zero (φ : Mode → ℂ) {g : Mode → ℂ} (hg : ∀ k, g k = 0) (k : Mode) : P.advection φ g k = 0 := by
  simp [advection, hg]

/-- the class in which the advection sums converge -/
def Good (φ g : Mode → ℂ) : Prop :=
  Summable (fun k => ‖g k‖ ^ 2) ∧ ((∀ k, g k = 0) ∨ Summable fun p => P.kperpSq p * ‖φ p‖)

lemma good_of_lt {φ g : Mode → ℂ} (h1 : massOf g < ∞) (h2 : P.roughness φ * massOf g < ∞) : P.Good φ g := by
  refine ⟨(summable_sq_of_enorm h1.ne).1, ?_⟩
  by_cases h0 : massOf g = 0
  · left
    intro k
    have := ENNReal.tsum_eq_zero.1 h0 k
    simpa using this
  · right
    refine (P.roughness_real ?_).1
    intro h
    rw [h, ENNReal.top_mul h0] at h2
    exact lt_irrefl _ h2

lemma summable_advection {φ g : Mode → ℂ} (h : P.Good φ g) (k : Mode) :
    Summable fun p => (P.coupling p (k - p) : ℂ) * φ p * g (k - p) := by
  obtain ⟨hg, h0 | hφ⟩ := h
  · simp [h0, summable_zero]
  · have hb : ∀ j, ‖g j‖ ≤ 1 + ∑' i, ‖g i‖ ^ 2 := by
      intro j
      have h1 := hg.le_tsum j (fun i _ => sq_nonneg _)
      nlinarith [sq_nonneg (‖g j‖ - 1), norm_nonneg (g j)]
    refine Summable.of_norm_bounded (hφ.mul_left (P.Lperp / (2 * Real.pi) * ‖P.perp k‖ * (1 + ∑' i, ‖g i‖ ^ 2))) fun p => ?_
    have h1 : |P.coupling p (k - p)| ≤ P.Lperp / (2 * Real.pi) * P.kperpSq p * ‖P.perp k‖ := by
      rw [coupling_sub]
      exact (P.abs_coupling_le _ _).trans (by gcongr; exact P.norm_perp_le p)
    have h2 := P.Lperp_pos
    have h3 := P.kperpSq_nonneg p
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ (P.Lperp / (2 * Real.pi) * P.kperpSq p * ‖P.perp k‖) * ‖φ p‖ * (1 + ∑' i, ‖g i‖ ^ 2) := by
          gcongr; exact hb _
      _ = _ := by ring

lemma enorm_mul_le (x y : ℂ) : ‖x‖ₑ * ‖y‖ₑ ≤ ‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2 := by
  rcases le_total ‖x‖ₑ ‖y‖ₑ with h | h
  · calc _ ≤ ‖y‖ₑ * ‖y‖ₑ := by gcongr
      _ = ‖y‖ₑ ^ 2 := (sq _).symm
      _ ≤ _ := le_add_self
  · calc _ ≤ ‖x‖ₑ * ‖x‖ₑ := by gcongr
      _ = ‖x‖ₑ ^ 2 := (sq _).symm
      _ ≤ _ := le_self_add

/-- With a cut-off the energy sum of the advection converges absolutely. -/
lemma tsum_enorm_cutoff_le (φ g : Mode → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∑' k, ‖(P.cutoff ε k : ℂ) * (conj (g k) * P.advection φ g k)‖ₑ ≤
      ENNReal.ofReal (1 / ε * (P.Lperp / (2 * Real.pi))) * (2 * (P.roughness φ * massOf g)) := by
  have hc : 0 ≤ 1 / ε * (P.Lperp / (2 * Real.pi)) := by have := P.Lperp_pos; positivity
  have h1 : ∀ k, ‖(P.cutoff ε k : ℂ) * (conj (g k) * P.advection φ g k)‖ₑ ≤
      ∑' p, ENNReal.ofReal (1 / ε * (P.Lperp / (2 * Real.pi))) * (ENNReal.ofReal (P.kperpSq p) * ‖φ p‖ₑ * (‖g (k - p)‖ₑ * ‖g k‖ₑ)) := by
    intro k
    have h2 : (P.cutoff ε k : ℂ) * (conj (g k) * P.advection φ g k) = ∑' p, P.triadTerm ε φ g g (p, k) := by
      simp only [triadTerm, advection, tsum_mul_left]
    rw [h2]
    refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun p => ?_)
    have h3 := P.norm_triadTerm_le (φ := φ) (g := g) (h := g) hε (p, k)
    simp only [abs_norm] at h3
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm,
      ← ENNReal.ofReal_mul (P.kperpSq_nonneg p), ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (P.kperpSq_nonneg p) (norm_nonneg _)), ← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal (h3.trans (le_of_eq ?_))
    ring
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left]
  gcongr
  unfold roughness
  rw [mul_comm 2, mul_assoc, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun p => ?_
  gcongr
  calc ∑' k, ‖g (k - p)‖ₑ * ‖g k‖ₑ ≤ ∑' k, (‖g (k - p)‖ₑ ^ 2 + ‖g k‖ₑ ^ 2) := ENNReal.tsum_le_tsum fun k => enorm_mul_le _ _
    _ = massOf g + massOf g := by
      rw [ENNReal.tsum_add]; congr 1
      exact (Equiv.subRight p).tsum_eq (fun k => ‖g k‖ₑ ^ 2)
    _ = massOf g * 2 := (mul_two _).symm

/-- the cut-off energy sum with its conjugate -/
noncomputable def cutEnergy (ε : ℝ) (φ g : Mode → ℂ) : ℂ :=
  (∑' k, (P.cutoff ε k : ℂ) * (conj (g k) * P.advection φ g k)) +
    conj (∑' k, (P.cutoff ε k : ℂ) * (conj (g k) * P.advection φ g k))

lemma cutEnergy_zero (ε : ℝ) (φ : Mode → ℂ) {g : Mode → ℂ} (hg : ∀ k, g k = 0) : P.cutEnergy ε φ g = 0 := by
  simp [cutEnergy, hg]

lemma norm_cutEnergy_le {φ g : Mode → ℂ} (hr : ∀ p, φ (-p) = conj (φ p)) (h1 : massOf g < ∞)
    (h2 : P.roughness φ * massOf g < ∞) {ε : ℝ} (hε : 0 < ε) :
    ‖P.cutEnergy ε φ g‖ ≤ (P.roughness φ * massOf g).toReal := by
  by_cases h0 : massOf g = 0
  · have : ∀ k, g k = 0 := fun k => by simpa using ENNReal.tsum_eq_zero.1 h0 k
    rw [P.cutEnergy_zero ε φ this, norm_zero]; positivity
  · have h3 : P.roughness φ ≠ ∞ := by
      intro h
      rw [h, ENNReal.top_mul h0] at h2
      exact lt_irrefl _ h2
    have hg := summable_sq_of_enorm h1.ne
    have hφ := P.roughness_real h3
    refine (P.norm_cutoff_energy_le hφ.1 hg.1 hg.1 hr hε).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, hφ.2, hg.2]; unfold massOf; ring

lemma tendsto_cutEnergy {φ g : Mode → ℂ} (hr : ∀ p, φ (-p) = conj (φ p)) (h : P.Good φ g) :
    Tendsto (fun ε => P.cutEnergy ε φ g) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hg, h0 | hφ⟩ := h
  · simp only [P.cutEnergy_zero _ φ h0]; exact tendsto_const_nhds
  · exact P.tendsto_cutoff_energy hφ hg hg hr

namespace Stationary

variable {P} {ν : ℝ} (S : P.Stationary ν)

/-- time in `[0, 1]` and probability together -/
noncomputable def rho : Measure (ℝ × S.Ω) := (volume.restrict (Icc (0 : ℝ) 1)).prod S.μ

instance : IsFiniteMeasure S.rho := by unfold rho; infer_instance

lemma lintegral_rho {F : ℝ × S.Ω → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂S.rho = ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ ω, F (t, ω) ∂S.μ := lintegral_prod _ hF.aemeasurable

lemma measurable_section (m : ℕ) (k : Mode) (t : ℝ) : Measurable fun ω => S.g t ω m k :=
  (S.measurable_g m k).comp measurable_prodMk_left

lemma variance_lt_top (m : ℕ) (k : Mode) : ∫⁻ ω, ‖S.g 0 ω m k‖ₑ ^ 2 ∂S.μ < ∞ :=
  lt_of_le_of_lt (lintegral_mono fun ω => ENNReal.le_tsum (f := fun k => ‖S.g 0 ω m k‖ₑ ^ 2) k) (S.finite_energy m)

lemma memLp_time (m : ℕ) (k : Mode) {t : ℝ} (ht : 0 ≤ t) : MemLp (fun ω => S.g t ω m k) 2 S.μ :=
  memLp_two_of_lintegral (S.measurable_section m k t).aestronglyMeasurable
    (by rw [S.stationary_energy m k t ht]; exact S.variance_lt_top m k)

lemma lintegral_rho_sq (m : ℕ) (k : Mode) :
    ∫⁻ z, ‖S.g z.1 z.2 m k‖ₑ ^ 2 ∂S.rho = ∫⁻ ω, ‖S.g 0 ω m k‖ₑ ^ 2 ∂S.μ := by
  rw [S.lintegral_rho ((S.measurable_g m k).enorm.pow_const 2),
    setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∫⁻ ω, ‖S.g 0 ω m k‖ₑ ^ 2 ∂S.μ)
      (fun t ht => S.stationary_energy m k t ht.1)]
  simp

lemma memLp_rho (m : ℕ) (k : Mode) : MemLp (fun z : ℝ × S.Ω => S.g z.1 z.2 m k) 2 S.rho :=
  memLp_two_of_lintegral (S.measurable_g m k).aestronglyMeasurable (by rw [S.lintegral_rho_sq]; exact S.variance_lt_top m k)

lemma measurable_mass (m : ℕ) : Measurable fun z : ℝ × S.Ω => massOf (S.g z.1 z.2 m) :=
  Measurable.ennreal_tsum fun k => (S.measurable_g m k).enorm.pow_const 2

lemma measurable_roughness : Measurable fun z : ℝ × S.Ω => P.roughness (S.φ z.1 z.2) :=
  Measurable.ennreal_tsum fun k => (S.measurable_φ k).enorm.const_mul _

lemma lintegral_mass_lt_top (m : ℕ) : ∫⁻ z, massOf (S.g z.1 z.2 m) ∂S.rho < ∞ := by
  have h := S.finite_energy m
  unfold massOf
  rw [lintegral_tsum fun k => ((S.measurable_g m k).enorm.pow_const 2).aemeasurable]
  rw [lintegral_tsum fun k => ((S.measurable_section m k 0).enorm.pow_const 2).aemeasurable] at h
  simpa only [S.lintegral_rho_sq] using h

lemma lintegral_regular (m : ℕ) : ∫⁻ z, P.roughness (S.φ z.1 z.2) * massOf (S.g z.1 z.2 m) ∂S.rho < ∞ := by
  have h : Measurable fun z : ℝ × S.Ω => P.roughness (S.φ z.1 z.2) * massOf (S.g z.1 z.2 m) :=
    S.measurable_roughness.mul (S.measurable_mass m)
  rw [S.lintegral_rho h]
  exact S.regular m 1

lemma ae_good (m : ℕ) : ∀ᵐ z ∂S.rho, massOf (S.g z.1 z.2 m) < ∞ ∧ P.roughness (S.φ z.1 z.2) * massOf (S.g z.1 z.2 m) < ∞ := by
  filter_upwards [ae_lt_top (S.measurable_mass m) (S.lintegral_mass_lt_top m).ne,
    ae_lt_top (S.measurable_roughness.mul (S.measurable_mass m)) (S.lintegral_regular m).ne] with z h1 h2 using ⟨h1, h2⟩

/-- `g*_{m,k} N_k[φ, g_m]` as a function of time and realization -/
noncomputable def work (m : ℕ) (k : Mode) (z : ℝ × S.Ω) : ℂ :=
  conj (S.g z.1 z.2 m k) * P.advection (S.φ z.1 z.2) (S.g z.1 z.2 m) k

lemma aestronglyMeasurable_work (m : ℕ) (k : Mode) : AEStronglyMeasurable (S.work m k) S.rho := by
  refine (Complex.continuous_conj.measurable.comp (S.measurable_g m k)).aestronglyMeasurable.mul ?_
  refine aestronglyMeasurable_tsum (fun p => ?_) ?_
  · exact ((measurable_const.mul (S.measurable_φ p)).mul (S.measurable_g m (k - p))).aestronglyMeasurable
  · filter_upwards [S.ae_good m] with z hz using P.summable_advection (P.good_of_lt hz.1 hz.2) k

lemma tsum_lintegral_cut {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∑' k, ∫⁻ z, ‖(P.cutoff ε k : ℂ) * S.work m k z‖ₑ ∂S.rho < ∞ := by
  rw [← lintegral_tsum fun k => ((S.aestronglyMeasurable_work m k).const_mul _).enorm]
  refine lt_of_le_of_lt (lintegral_mono fun z => P.tsum_enorm_cutoff_le (S.φ z.1 z.2) (S.g z.1 z.2 m) hε) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by norm_num)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by norm_num) (S.lintegral_regular m))

lemma integrable_work (m : ℕ) (k : Mode) : Integrable (S.work m k) S.rho := by
  obtain ⟨ε, hε, hc⟩ : ∃ ε : ℝ, 0 < ε ∧ P.cutoff ε k ≠ 0 := by
    have h1 := (P.tendsto_cutoff k).eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h2.ne'⟩
  have h1 : Integrable (fun z => (P.cutoff ε k : ℂ) * S.work m k z) S.rho :=
    ⟨(S.aestronglyMeasurable_work m k).const_mul _, lt_of_le_of_lt
      (ENNReal.le_tsum (f := fun k => ∫⁻ z, ‖(P.cutoff ε k : ℂ) * S.work m k z‖ₑ ∂S.rho) k) (S.tsum_lintegral_cut hε m)⟩
  have h2 := h1.const_mul ((P.cutoff ε k : ℂ)⁻¹)
  refine h2.congr (Eventually.of_forall fun z => ?_)
  simp only
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hc), one_mul]

/-- the averaged work of the advection vanishes when the cut-off is removed -/
lemma tendsto_work (m : ℕ) :
    (∀ ε, 0 < ε → Summable fun k => P.cutoff ε k * (∫ z, S.work m k z ∂S.rho).re) ∧
    Tendsto (fun ε => ∑' k, P.cutoff ε k * (∫ z, S.work m k z ∂S.rho).re) (𝓝[>] 0) (𝓝 0) := by
  have hm : ∀ ε k, AEStronglyMeasurable (fun z => (P.cutoff ε k : ℂ) * S.work m k z) S.rho :=
    fun ε k => (S.aestronglyMeasurable_work m k).const_mul _
  have hae : ∀ ε, 0 < ε → ∀ᵐ z ∂S.rho, Summable fun k => (P.cutoff ε k : ℂ) * S.work m k z := by
    intro ε hε
    have h1 : ∀ᵐ z ∂S.rho, ∑' k, ‖(P.cutoff ε k : ℂ) * S.work m k z‖ₑ < ∞ := by
      refine ae_lt_top' (AEMeasurable.ennreal_tsum fun k => (hm ε k).enorm) ?_
      rw [lintegral_tsum fun k => (hm ε k).enorm]
      exact (S.tsum_lintegral_cut hε m).ne
    filter_upwards [h1] with z hz
    exact Summable.of_enorm hz.ne
  have hsum : ∀ ε, 0 < ε → HasSum (fun k => (P.cutoff ε k : ℂ) * ∫ z, S.work m k z ∂S.rho)
      (∫ z, ∑' k, (P.cutoff ε k : ℂ) * S.work m k z ∂S.rho) := by
    intro ε hε
    have h1 := (S.tsum_lintegral_cut hε m).ne
    have h2 : ∀ k, Integrable (fun z => (P.cutoff ε k : ℂ) * S.work m k z) S.rho := fun k => (S.integrable_work m k).const_mul _
    have h3 : Summable fun k => ∫ z, ‖(P.cutoff ε k : ℂ) * S.work m k z‖ ∂S.rho := by
      have h4 := ENNReal.summable_toReal h1
      refine h4.congr fun k => ?_
      rw [integral_norm_eq_lintegral_enorm (hm ε k)]
    have h5 := hasSum_integral_of_summable_integral_norm h2 h3
    simpa only [integral_const_mul] using h5
  have hre : ∀ ε, 0 < ε → HasSum (fun k => P.cutoff ε k * (∫ z, S.work m k z ∂S.rho).re)
      (∫ z, ∑' k, (P.cutoff ε k : ℂ) * S.work m k z ∂S.rho).re := by
    intro ε hε
    have h1 := Complex.hasSum_re (hsum ε hε)
    simpa only [Complex.re_ofReal_mul] using h1
  refine ⟨fun ε hε => (hre ε hε).summable, ?_⟩
  -- dominated convergence for the sum with its conjugate
  have hlim : Tendsto (fun ε => ∫ z, P.cutEnergy ε (S.φ z.1 z.2) (S.g z.1 z.2 m) ∂S.rho) (𝓝[>] 0) (𝓝 (∫ _, (0 : ℂ) ∂S.rho)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => (P.roughness (S.φ z.1 z.2) * massOf (S.g z.1 z.2 m)).toReal) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have h1 := aestronglyMeasurable_tsum (hm ε) (hae ε hε)
      exact h1.add (Complex.continuous_conj.comp_aestronglyMeasurable h1)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [S.ae_good m] with z hz using P.norm_cutEnergy_le (S.real_φ z.1 z.2) hz.1 hz.2 hε
    · exact integrable_toReal_of_lintegral_ne_top (S.measurable_roughness.mul (S.measurable_mass m)).aemeasurable
        (S.lintegral_regular m).ne
    · filter_upwards [S.ae_good m] with z hz using P.tendsto_cutEnergy (S.real_φ z.1 z.2) (P.good_of_lt hz.1 hz.2)
  have hlim2 := ((Complex.continuous_re.tendsto _).comp hlim).div_const 2
  simp only [integral_zero, Complex.zero_re, zero_div] at hlim2
  refine hlim2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [(hre ε hε).tsum_eq]
  have h1 : Integrable (fun z => ∑' k, (P.cutoff ε k : ℂ) * S.work m k z) S.rho := by
    refine ⟨aestronglyMeasurable_tsum (hm ε) (hae ε hε), ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun z => enorm_tsum_le_tsum_enorm) ?_
    rw [lintegral_tsum fun k => (hm ε k).enorm]
    exact S.tsum_lintegral_cut hε m
  have h2 : ∫ z, P.cutEnergy ε (S.φ z.1 z.2) (S.g z.1 z.2 m) ∂S.rho =
      (∫ z, ∑' k, (P.cutoff ε k : ℂ) * S.work m k z ∂S.rho) + conj (∫ z, ∑' k, (P.cutoff ε k : ℂ) * S.work m k z ∂S.rho) := by
    rw [← integral_conj, ← integral_add h1 (integrable_conj h1)]
    rfl
  simp only [Function.comp_apply, h2, Complex.add_re, Complex.conj_re]
  ring

lemma integral_rho_conj_mul (m n : ℕ) (k : Mode) :
    ∫ z, conj (S.g z.1 z.2 m k) * S.g z.1 z.2 n k ∂S.rho = ∫ ω, conj (S.g 0 ω m k) * S.g 0 ω n k ∂S.μ := by
  have hi := integrable_conj_mul (S.memLp_rho m k) (S.memLp_rho n k)
  have h1 : ∫ z, conj (S.g z.1 z.2 m k) * S.g z.1 z.2 n k ∂S.rho =
      ∫ t in Icc (0 : ℝ) 1, ∫ ω, conj (S.g t ω m k) * S.g t ω n k ∂S.μ := integral_prod _ hi
  rw [h1, setIntegral_congr_fun measurableSet_Icc (g := fun _ => ∫ ω, conj (S.g 0 ω m k) * S.g 0 ω n k ∂S.μ)
    (fun t ht => S.stationary m n k t ht.1)]
  simp

/-- the free-energy balance in one mode of a shell without forcing -/
lemma mode_balance {n : ℕ} (hn : 1 ≤ n) (hF : ∀ t ω k, S.f t ω n k = 0 ∧ S.W t ω n k = 0) (hτ : n ≠ 1 ∨ P.tau = 0) (k : Mode) :
    P.fluxMode S.μ (S.g 0) n k - P.fluxMode S.μ (S.g 0) (n - 1) k +
      (P.nuM ν n + P.muPerp * P.kperpSq k ^ P.q) * (∫ ω, ‖S.g 0 ω n k‖ ^ 2 ∂S.μ) + (∫ z, S.work n k z ∂S.rho).re = 0 := by
  set a : ℝ × S.Ω → ℂ := fun z => P.drift ν (S.φ z.1 z.2) (S.g z.1 z.2) (S.f z.1 z.2) n k with ha
  set c : ℝ := P.kpar k * P.vth with hc
  set r : ℝ := P.nuM ν n + P.muPerp * P.kperpSq k ^ P.q with hr
  set H : ℝ × S.Ω → ℂ := fun z => conj (S.g z.1 z.2 n k) * a z with hH
  have hexp : ∀ z, H z = -S.work n k z -
      (Complex.I * c * √(n + 1 : ℝ)) * (conj (S.g z.1 z.2 n k) * S.g z.1 z.2 (n + 1) k) -
      (Complex.I * c * √(n : ℝ)) * (conj (S.g z.1 z.2 n k) * S.g z.1 z.2 (n - 1) k) -
      (r : ℂ) * (conj (S.g z.1 z.2 n k) * S.g z.1 z.2 n k) := by
    intro z
    have h1 : (if n = 1 then Complex.I * (P.kpar k * P.vth * P.tauAt k : ℝ) * S.g z.1 z.2 0 k else 0) = 0 := by
      rcases hτ with h | h
      · simp [h]
      · simp [tauAt, h]
    simp only [hH, ha, drift, h1, (hF z.1 z.2 k).1, work, hr, hc]
    push_cast; ring
  have i0 := S.integrable_work n k
  have i1 := integrable_conj_mul (S.memLp_rho n k) (S.memLp_rho (n + 1) k)
  have i2 := integrable_conj_mul (S.memLp_rho n k) (S.memLp_rho (n - 1) k)
  have i3 := integrable_conj_mul (S.memLp_rho n k) (S.memLp_rho n k)
  have iH : Integrable H S.rho := by
    refine (((i0.neg.sub (i1.const_mul (Complex.I * c * √(n + 1 : ℝ)))).sub (i2.const_mul (Complex.I * c * √(n : ℝ)))).sub
      (i3.const_mul (r : ℂ))).congr (Eventually.of_forall fun z => ?_)
    rw [hexp z]; rfl
  have eH : ∫ z, H z ∂S.rho = -(∫ z, S.work n k z ∂S.rho) -
      (Complex.I * c * √(n + 1 : ℝ)) * (∫ ω, conj (S.g 0 ω n k) * S.g 0 ω (n + 1) k ∂S.μ) -
      (Complex.I * c * √(n : ℝ)) * (∫ ω, conj (S.g 0 ω n k) * S.g 0 ω (n - 1) k ∂S.μ) -
      (r : ℂ) * (∫ ω, conj (S.g 0 ω n k) * S.g 0 ω n k ∂S.μ) := by
    simp only [hexp]
    have j0 : Integrable (fun z => -S.work n k z) S.rho := i0.neg
    have j1 := i1.const_mul (Complex.I * c * √(n + 1 : ℝ))
    have j2 := i2.const_mul (Complex.I * c * √(n : ℝ))
    have j3 := i3.const_mul (r : ℂ)
    have s1 : Integrable (fun z => -S.work n k z -
      (Complex.I * c * √(n + 1 : ℝ)) * (conj (S.g z.1 z.2 n k) * S.g z.1 z.2 (n + 1) k)) S.rho := j0.sub j1
    have s2 : Integrable (fun z => -S.work n k z -
      (Complex.I * c * √(n + 1 : ℝ)) * (conj (S.g z.1 z.2 n k) * S.g z.1 z.2 (n + 1) k) -
      (Complex.I * c * √(n : ℝ)) * (conj (S.g z.1 z.2 n k) * S.g z.1 z.2 (n - 1) k)) S.rho := s1.sub j2
    rw [integral_sub s2 j3, integral_sub s1 j2, integral_sub j0 j1, integral_neg, integral_const_mul, integral_const_mul, integral_const_mul, S.integral_rho_conj_mul, S.integral_rho_conj_mul,
      S.integral_rho_conj_mul]
  -- the product rule in time, averaged
  have hzero : (∫ z, H z ∂S.rho).re = 0 := by
    have iK : Integrable (fun z => conj (H z) + H z) S.rho := (integrable_conj iH).add iH
    have h1 : ∫ z, (conj (H z) + H z) ∂S.rho = conj (∫ z, H z ∂S.rho) + ∫ z, H z ∂S.rho := by
      rw [← integral_conj, ← integral_add (integrable_conj iH) iH]
    have h2 : ∫ z, (conj (H z) + H z) ∂S.rho = ∫ ω, (∫ t in Icc (0 : ℝ) 1, (conj (H (t, ω)) + H (t, ω))) ∂S.μ :=
      integral_prod_symm _ iK
    have h3 : ∀ᵐ ω ∂S.μ, ∫ t in Icc (0 : ℝ) 1, (conj (H (t, ω)) + H (t, ω)) =
        conj (S.g 1 ω n k) * S.g 1 ω n k - conj (S.g 0 ω n k) * S.g 0 ω n k := by
      filter_upwards [S.equation n k] with ω hω
      have h4 := (hω 1 zero_le_one).1
      have h5 : ∀ t, 0 ≤ t → t ≤ 1 → S.g t ω n k = S.g 0 ω n k + ∫ s in (0 : ℝ)..t, a (s, ω) := by
        intro t h0 _
        have := (hω t h0).2
        rw [(hF t ω k).2, add_zero] at this
        exact this
      have h6 := (integral_conj_mul_primitive (u := fun t => S.g t ω n k) (v := fun t => S.g t ω n k) zero_le_one h4 h4 h5 h5).2
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, ← h6]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hH, ha, map_mul, Complex.conj_conj]
      ring
    have h7 := integrable_conj_mul (S.memLp_time n k zero_le_one) (S.memLp_time n k zero_le_one)
    have h8 := integrable_conj_mul (S.memLp_time n k le_rfl) (S.memLp_time n k le_rfl)
    rw [integral_congr_ae h3, integral_sub h7 h8, S.stationary n n k 1 zero_le_one, sub_self, h1] at h2
    have h9 := congrArg Complex.re h2
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at h9
    linarith
  -- translate
  have hflip : (∫ ω, conj (S.g 0 ω n k) * S.g 0 ω (n - 1) k ∂S.μ).im = -(∫ ω, conj (S.g 0 ω (n - 1) k) * S.g 0 ω n k ∂S.μ).im := by
    rw [← Complex.conj_im, ← integral_conj]
    congr 2
    ext ω
    simp [mul_comm]
  have hself : (∫ ω, conj (S.g 0 ω n k) * S.g 0 ω n k ∂S.μ) = ((∫ ω, ‖S.g 0 ω n k‖ ^ 2 ∂S.μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by rw [Nat.cast_sub hn]; simp
  have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [eH, hself] at hzero
  simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, one_mul, sub_zero, zero_sub, add_zero, zero_add, hflip] at hzero
  unfold fluxMode
  rw [hsucc, hcast]
  rw [hc] at hzero
  linarith

lemma summable_variance (m : ℕ) : Summable fun k => ∫ ω, ‖S.g 0 ω m k‖ ^ 2 ∂S.μ := by
  have h := S.finite_energy m
  rw [lintegral_tsum fun k => ((S.measurable_section m k 0).enorm.pow_const 2).aemeasurable] at h
  refine (ENNReal.summable_toReal h.ne).congr fun k => ?_
  rw [toReal_lintegral_sq (S.measurable_section m k 0).aestronglyMeasurable]

/-- **The free-energy budget of a shell without forcing.** The perpendicular dissipation is a convergent sum, and the shell loses
what the flux brings in. -/
theorem shell_balance (hν : 0 ≤ ν) {n : ℕ} (hn : 1 ≤ n) (hF : ∀ t ω k, S.f t ω n k = 0 ∧ S.W t ω n k = 0) (hτ : n ≠ 1 ∨ P.tau = 0) :
    Summable (fun k => P.muPerp * (P.kperpSq k ^ P.q * ∫ ω, ‖S.g 0 ω n k‖ ^ 2 ∂S.μ)) ∧
      P.heating S.μ (S.g 0) ν n + P.perpLoss S.μ (S.g 0) n = P.flux S.μ (S.g 0) (n - 1) - P.flux S.μ (S.g 0) n := by
  set V : Mode → ℝ := fun k => ∫ ω, ‖S.g 0 ω n k‖ ^ 2 ∂S.μ with hV
  have hV0 : ∀ k, 0 ≤ V k := fun k => integral_nonneg fun ω => by positivity
  set X : Mode → ℝ := fun k => P.fluxMode S.μ (S.g 0) n k - P.fluxMode S.μ (S.g 0) (n - 1) k + P.nuM ν n * V k with hX
  set Y : Mode → ℝ := fun k => P.muPerp * (P.kperpSq k ^ P.q * V k) with hY
  have hY0 : ∀ k, 0 ≤ Y k := fun k =>
    mul_nonneg P.muPerp_nonneg (mul_nonneg (pow_nonneg (P.kperpSq_nonneg k) _) (hV0 k))
  have hXs : Summable X := ((S.flux_summable n).sub (S.flux_summable (n - 1))).add ((S.summable_variance n).mul_left _)
  obtain ⟨hZs, hZ⟩ := S.tendsto_work n
  set Z : Mode → ℝ := fun k => (∫ z, S.work n k z ∂S.rho).re with hZdef
  have hbal : ∀ k, X k + Y k + Z k = 0 := by
    intro k
    have := S.mode_balance hn hF hτ k
    simp only [hX, hY, hZdef, hV]
    linarith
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
    have h1 := ((hcut hXs ε hε).hasSum.neg).sub (hZs ε hε).hasSum
    have h2 : (fun k => P.cutoff ε k * Y k) = fun k => -(P.cutoff ε k * X k) - P.cutoff ε k * Z k := by
      ext k
      have h3 : Y k = -X k - Z k := by linarith [hbal k]
      rw [h3]; ring
    rw [h2]; exact h1
  have hYlim : Tendsto (fun ε => ∑' k, P.cutoff ε k * Y k) (𝓝[>] 0) (𝓝 (-∑' k, X k)) := by
    have h1 := (hcutlim hXs).neg.sub hZ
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
  refine ⟨hYs, ?_⟩
  have h1 := tendsto_nhds_unique (hcutlim hYs) hYlim
  have h2 : ∑' k, X k = P.flux S.μ (S.g 0) n - P.flux S.μ (S.g 0) (n - 1) + P.nuM ν n * shellVariance S.μ (S.g 0) n := by
    simp only [hX]
    rw [((S.flux_summable n).sub (S.flux_summable (n - 1))).tsum_add ((S.summable_variance n).mul_left _),
      (S.flux_summable n).tsum_sub (S.flux_summable (n - 1)), tsum_mul_left]
    rfl
  have h3 : ∑' k, Y k = P.perpLoss S.μ (S.g 0) n := by
    simp only [hY]; rw [tsum_mul_left]; rfl
  rw [h3, h2] at h1
  unfold heating
  linarith

end Stationary

end Plasma

end PlasmaEchoes
