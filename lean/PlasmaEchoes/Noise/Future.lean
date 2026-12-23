-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Noise.Rate

@[expose] public section

/-!
# The noise that is still to come

The increment `W(1) - W(t)` is independent of the past `𝓕 t` and has mean zero. So its products with the past average to zero.
-/

namespace PlasmaEchoes

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Plasma

namespace Stationary

variable {P : Plasma} {ν : ℝ} (S : P.Stationary ν)

/-- the noise in the mode `k` of shell `m` between the times `t` and `1` -/
def future (m : ℕ) (k : Mode) (z : ℝ × S.Ω) : ℂ := S.W 1 z.2 m k - S.W z.1 z.2 m k

lemma measurable_future (m : ℕ) (k : Mode) : Measurable (S.future m k) :=
  ((S.measurable_W m k).comp (measurable_const.prodMk measurable_snd)).sub (S.measurable_W m k)

lemma future_one (m : ℕ) (k : Mode) (ω : S.Ω) : S.future m k (1, ω) = 0 := sub_self _

lemma W_zero (m : ℕ) (k : Mode) : ∀ᵐ ω ∂S.μ, S.W 0 ω m k = 0 := by
  filter_upwards [S.equation m k] with ω hω
  have := (hω 0 le_rfl).2
  rw [intervalIntegral.integral_same, add_zero] at this
  linear_combination -this

/-- the process shifted by the noise that is still to come is an integral in time -/
lemma shifted (m : ℕ) (k : Mode) : ∀ᵐ ω ∂S.μ, IntervalIntegrable (fun t => S.rate m k (t, ω)) volume 0 1 ∧
    ∀ t, 0 ≤ t → t ≤ 1 → S.g t ω m k + S.future m k (t, ω) =
      (S.g 0 ω m k + S.future m k (0, ω)) + ∫ s in (0 : ℝ)..t, S.rate m k (s, ω) := by
  filter_upwards [S.equation m k, S.W_zero m k] with ω hω h0
  refine ⟨(hω 1 zero_le_one).1, fun t ht _ => ?_⟩
  have h1 := (hω t ht).2
  have h2 : ∫ s in (0 : ℝ)..t, S.rate m k (s, ω) = ∫ s in (0 : ℝ)..t, P.drift ν (S.φ s ω) (S.g s ω) (S.f s ω) m k := rfl
  simp only [future]
  rw [h2, h1, h0]; ring

variable {S} {Q : ℕ → ℕ → Mode → ℂ} (F : S.Forcing Q)
include F

lemma measurable_rate_past (t : ℝ) (m : ℕ) (k : Mode) : Measurable[F.𝓕 t] fun ω => S.rate m k (t, ω) :=
  @measurable_drift P S.Ω (F.𝓕 t) ν (S.φ t) (S.g t) (S.f t) (F.adapted_φ t) (F.adapted_g t) (F.adapted_f t) m k

lemma memLp_future {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (m : ℕ) (k : Mode) : MemLp (fun ω => S.future m k (t, ω)) 2 S.μ :=
  F.noise_memLp t 1 m k h0 h1

lemma integral_norm_future_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (m : ℕ) (k : Mode) :
    ∫ ω, ‖S.future m k (t, ω)‖ ∂S.μ ≤ 1 + 2 * ‖Q m m k‖ := by
  have h2 := memLp_future F h0 h1 m k
  have h3 : ((∫ ω, ‖S.future m k (t, ω)‖ ^ 2 ∂S.μ : ℝ) : ℂ) = (2 * (1 - t) : ℝ) * Q m m k := by
    rw [← F.noise_cov t 1 m m k h0 h1, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [future]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h4 : ∫ ω, ‖S.future m k (t, ω)‖ ^ 2 ∂S.μ ≤ 2 * ‖Q m m k‖ := by
    calc _ ≤ ‖((∫ ω, ‖S.future m k (t, ω)‖ ^ 2 ∂S.μ : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self _
      _ = 2 * (1 - t) * ‖Q m m k‖ := by
        rw [h3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      _ ≤ 2 * 1 * ‖Q m m k‖ := by gcongr; linarith
      _ = _ := by ring
  have i2 : Integrable (fun ω => ‖S.future m k (t, ω)‖ ^ 2) S.μ := h2.norm.integrable_sq
  calc _ ≤ ∫ ω, (1 + ‖S.future m k (t, ω)‖ ^ 2) ∂S.μ := by
        refine integral_mono (h2.integrable (by norm_num)).norm ((integrable_const _).add i2) fun ω => ?_
        simp only
        nlinarith [sq_nonneg (‖S.future m k (t, ω)‖ - 1), norm_nonneg (S.future m k (t, ω))]
    _ = 1 + ∫ ω, ‖S.future m k (t, ω)‖ ^ 2 ∂S.μ := by rw [integral_add (integrable_const _) i2]; simp
    _ ≤ _ := by gcongr

lemma indepFun_future {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {Z : S.Ω → ℂ} (hZ : Measurable[F.𝓕 t] Z) (m : ℕ) (k : Mode) :
    IndepFun Z (fun ω => S.future m k (t, ω)) S.μ := by
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (F.noise_indep t 1 h0 h1).symm ?_) hZ.comap_le
  exact ((measurable_pi_apply ((m, k) : ℕ × Mode)).comp
    (comap_measurable (fun ω (x : ℕ × Mode) => S.W 1 ω x.1 x.2 - S.W t ω x.1 x.2))).comap_le

/-- a variable of the past times the future noise has the average zero -/
lemma averages_mul_future {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {Z : S.Ω → ℂ} (hZ : Measurable[F.𝓕 t] Z) (hZi : Integrable Z S.μ)
    (m : ℕ) (k : Mode) : Averages S.μ (fun ω => Z ω * conj (S.future m k (t, ω))) 0 := by
  have hind : IndepFun Z (fun ω => conj (S.future m k (t, ω))) S.μ :=
    (indepFun_future F h0 h1 hZ m k).comp measurable_id Complex.continuous_conj.measurable
  have hi : Integrable (fun ω => conj (S.future m k (t, ω))) S.μ :=
    integrable_conj ((memLp_future F h0 h1 m k).integrable (by norm_num))
  refine ⟨hind.integrable_mul hZi hi, ?_⟩
  rw [hind.integral_fun_mul_eq_mul_integral hZi.1 hi.1, integral_conj]
  have h2 : ∫ ω, S.future m k (t, ω) ∂S.μ = 0 := F.noise_mean t 1 m k h0 h1
  rw [h2, map_zero, mul_zero]

/-- the time derivative of a mode times the future noise has the average zero over time and probability -/
lemma averages_rate_future (m n : ℕ) (k : Mode) :
    Averages S.rho (fun z => S.rate m k z * conj (S.future n k z)) 0 := by
  have hr := integrable_rate F m k
  have hsec : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), t ∈ Icc (0 : ℝ) 1 ∧ Integrable (fun ω => S.rate m k (t, ω)) S.μ :=
    (ae_restrict_mem measurableSet_Icc).and (Integrable.prod_right_ae hr)
  have hav : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      Averages S.μ (fun ω => S.rate m k (t, ω) * conj (S.future n k (t, ω))) 0 := by
    filter_upwards [hsec] with t ht using averages_mul_future F ht.1.1 ht.1.2 (measurable_rate_past F t m k) ht.2 n k
  have hm : AEStronglyMeasurable (fun z => S.rate m k z * conj (S.future n k z)) S.rho :=
    ((S.measurable_rate m k).mul (Complex.continuous_conj.measurable.comp (S.measurable_future n k))).aestronglyMeasurable
  have hi : Integrable (fun z => S.rate m k z * conj (S.future n k z)) S.rho := by
    refine (integrable_prod_iff hm).2 ⟨hav.mono fun t ht => ht.1, ?_⟩
    have hb : Integrable (fun t => ∫ ω, ‖S.rate m k (t, ω)‖ ∂S.μ) (volume.restrict (Icc (0 : ℝ) 1)) := hr.integral_norm_prod_left
    refine (hb.mul_const (1 + 2 * ‖Q n n k‖)).mono' hm.norm.integral_prod_right' ?_
    filter_upwards [hsec] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
    simp only [norm_mul, RCLike.norm_conj]
    have hind := (indepFun_future F ht.1.1 ht.1.2 (measurable_rate_past F t m k) n k).comp measurable_norm measurable_norm
    have he := hind.integral_fun_mul_eq_mul_integral ht.2.norm.1 ((memLp_future F ht.1.1 ht.1.2 n k).integrable (by norm_num)).norm.1
    simp only [Function.comp_apply] at he
    rw [he]
    gcongr
    exact integral_norm_future_le F ht.1.1 ht.1.2 n k
  refine ⟨hi, ?_⟩
  have h1 : ∫ z, S.rate m k z * conj (S.future n k z) ∂S.rho =
      ∫ t in Icc (0 : ℝ) 1, ∫ ω, S.rate m k (t, ω) * conj (S.future n k (t, ω)) ∂S.μ := integral_prod _ hi
  rw [h1, integral_congr_ae (hav.mono fun t ht => ht.2)]
  simp

end Stationary

end Plasma

end PlasmaEchoes
