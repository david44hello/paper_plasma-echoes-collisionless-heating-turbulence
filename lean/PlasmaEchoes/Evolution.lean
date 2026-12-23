-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Flute
public import PlasmaEchoes.Evolution.Product
public import PlasmaEchoes.Evolution.Flow
public import PlasmaEchoes.Evolution.Sums

@[expose] public section

/-!
# Theorem 3.2 (3): the closed evolution of the column covariance, without stationarity
-/

namespace PlasmaEchoes

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Plasma

namespace PassiveEvolution

variable {P : Plasma} {ν : ℝ} {Q : ℕ → ℕ → Mode → ℂ} (E : P.PassiveEvolution ν Q)

/-! ### The fields at one time and on `[0, T]` -/

lemma measurable_section (t : ℝ) (m : ℕ) (k : Mode) : Measurable fun ω => E.g t ω m k := (E.measurable_g m k).comp measurable_prodMk_left

lemma energy_lt_top (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : ∫⁻ ω, ∑' k, ‖E.g t ω m k‖ₑ ^ 2 ∂E.μ < ∞ := by
  obtain ⟨B, hB⟩ := E.finite_energy m t
  exact lt_of_le_of_lt (hB t ht le_rfl) ENNReal.coe_lt_top

lemma strip_energy_lt_top (m : ℕ) (T : ℝ) : ∫⁻ x, ∑' k, ‖E.g x.1 x.2 m k‖ₑ ^ 2 ∂(strip E.μ T) < ∞ := by
  obtain ⟨B, hB⟩ := E.finite_energy m T
  have hm : Measurable fun x : ℝ × E.Ω => ∑' k, ‖E.g x.1 x.2 m k‖ₑ ^ 2 := measurable_massOf (E.measurable_g m)
  have h1 : ∫⁻ x, ∑' k, ‖E.g x.1 x.2 m k‖ₑ ^ 2 ∂(strip E.μ T) = ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ ω, ∑' k, ‖E.g t ω m k‖ₑ ^ 2 ∂E.μ :=
    lintegral_prod _ hm.aemeasurable
  rw [h1]
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Icc fun t ht => hB t ht.1 ht.2) ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (by simp)

/-- the potential and one shell on `[0, T]` have the regularity that the advection needs -/
lemma stirred (hφ : ∀ t ω, P.IsFlute (E.φ t ω)) (m : ℕ) (T : ℝ) :
    Stirred P (strip E.μ T) (fun x => E.φ x.1 x.2) (fun x => E.g x.1 x.2 m) := by
  have hr : Measurable fun x : ℝ × E.Ω => P.roughness (E.φ x.1 x.2) := Measurable.tsum fun k => (E.measurable_φ k).enorm.const_mul _
  have h1 : ∫⁻ x, P.roughness (E.φ x.1 x.2) * (1 + massOf (E.g x.1 x.2 m)) ∂(strip E.μ T) < ∞ := by
    have h2 := E.regular m T
    have h3 : Measurable fun x : ℝ × E.Ω => P.roughness (E.φ x.1 x.2) * (1 + massOf (E.g x.1 x.2 m)) :=
      hr.mul (measurable_const.add (measurable_massOf (E.measurable_g m)))
    have h4 : ∫⁻ x, P.roughness (E.φ x.1 x.2) * (1 + massOf (E.g x.1 x.2 m)) ∂(strip E.μ T) =
        ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ ω, P.roughness (E.φ t ω) * (1 + massOf (E.g t ω m)) ∂E.μ := lintegral_prod _ h3.aemeasurable
    rw [h4]; exact h2
  exact
    { measurable_φ := E.measurable_φ
      measurable_g := E.measurable_g m
      flute := fun x => hφ x.1 x.2
      real := fun x => E.real_φ x.1 x.2
      rough := lt_of_le_of_lt (lintegral_mono fun x => le_mul_of_one_le_right' le_self_add) h1
      mass := E.strip_energy_lt_top m T
      regular := lt_of_le_of_lt (lintegral_mono fun x => by gcongr; exact le_add_self) h1 }

/-! ### One mode -/

/-- the time derivative of `g_{m,k}` without the noise -/
noncomputable def rate (m : ℕ) (k : Mode) (x : ℝ × E.Ω) : ℂ := P.drift ν (E.φ x.1 x.2) (E.g x.1 x.2) 0 m k

/-- the covariance of one mode at the time `t` -/
noncomputable def covAt (t : ℝ) (m n : ℕ) (k : Mode) : ℂ := ∫ ω, E.g t ω m k * conj (E.g t ω n k) ∂E.μ

/-- the covariance of one mode, integrated over `[0, T]` -/
noncomputable def covOn (T : ℝ) (m n : ℕ) (k : Mode) : ℂ := ∫ x, E.g x.1 x.2 m k * conj (E.g x.1 x.2 n k) ∂(strip E.μ T)

lemma conj_covOn (T : ℝ) (m n : ℕ) (k : Mode) : conj (E.covOn T m n k) = E.covOn T n m k := by
  unfold covOn
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_conj]; ring

lemma memLp_strip (m : ℕ) (k : Mode) (T : ℝ) : MemLp (fun x : ℝ × E.Ω => E.g x.1 x.2 m k) 2 (strip E.μ T) :=
  memLp_mode (E.measurable_g m) (E.strip_energy_lt_top m T) k

lemma rate_eq (hμ : P.muPerp = 0) (m : ℕ) (k : Mode) (x : ℝ × E.Ω) : E.rate m k x =
    -P.advection (E.φ x.1 x.2) (E.g x.1 x.2 m) k
      - Complex.I * (P.kpar k * P.vth : ℝ) * ((√(m + 1 : ℝ) : ℝ) * E.g x.1 x.2 (m + 1) k + (√(m : ℝ) : ℝ) * E.g x.1 x.2 (m - 1) k)
      - (P.nuM ν m : ℝ) * E.g x.1 x.2 m k := by
  simp [rate, drift, hμ, tauAt, E.passive]

/-- the phase mixing and the collisions of the covariance `C` of two shells, at the parallel wavenumber `κ` -/
noncomputable def mixing (P : Plasma) (ν κ : ℝ) (C : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  -(Complex.I * (κ * P.vth : ℝ) * ((√(m + 1 : ℝ) : ℝ) * C (m + 1) n + (√(m : ℝ) : ℝ) * C (m - 1) n))
    + Complex.I * (κ * P.vth : ℝ) * ((√(n + 1 : ℝ) : ℝ) * C m (n + 1) + (√(n : ℝ) : ℝ) * C m (n - 1))
    - (P.nuM ν m + P.nuM ν n : ℝ) * C m n

section Flute
variable (hμ : P.muPerp = 0) (hφ : ∀ t ω, P.IsFlute (E.φ t ω))
include hμ hφ

lemma integrable_rate (m : ℕ) (k : Mode) (T : ℝ) : Integrable (E.rate m k) (strip E.μ T) := by
  have h0 := (E.stirred hφ m T).integrable_advection k
  have hg : ∀ n, Integrable (fun x : ℝ × E.Ω => E.g x.1 x.2 n k) (strip E.μ T) := fun n => (E.memLp_strip n k T).integrable (by norm_num)
  refine ((h0.neg.sub ((((hg (m + 1)).const_mul ((√(m + 1 : ℝ) : ℝ) : ℂ)).add ((hg (m - 1)).const_mul ((√(m : ℝ) : ℝ) : ℂ))).const_mul
    (Complex.I * (P.kpar k * P.vth : ℝ)))).sub ((hg m).const_mul ((P.nuM ν m : ℝ) : ℂ))).congr (Eventually.of_forall fun x => ?_)
  rw [E.rate_eq hμ]; rfl

/-- the average of the time derivative of `g_m` times `g*_n` -/
lemma averages_rate_mul (m n : ℕ) (k : Mode) (T : ℝ) :
    Averages (strip E.μ T) (fun x => E.rate m k x * conj (E.g x.1 x.2 n k))
      (-(∫ x, Stirred.pair P (fun x : ℝ × E.Ω => E.φ x.1 x.2) (fun x => E.g x.1 x.2 m) (fun x => E.g x.1 x.2 n) k x ∂(strip E.μ T))
        - Complex.I * (P.kpar k * P.vth : ℝ) * ((√(m + 1 : ℝ) : ℝ) * E.covOn T (m + 1) n k + (√(m : ℝ) : ℝ) * E.covOn T (m - 1) n k)
        - (P.nuM ν m : ℝ) * E.covOn T m n k) := by
  have h0 : Averages (strip E.μ T) (fun x => P.advection (E.φ x.1 x.2) (E.g x.1 x.2 m) k * conj (E.g x.1 x.2 n k)) _ :=
    ⟨(E.stirred hφ m T).integrable_pair (E.stirred hφ n T) k, rfl⟩
  have hc : ∀ a, Averages (strip E.μ T) (fun x => E.g x.1 x.2 a k * conj (E.g x.1 x.2 n k)) (E.covOn T a n k) :=
    fun a => ⟨integrable_mul_star (E.memLp_strip a k T) (E.memLp_strip n k T), rfl⟩
  have h := ((h0.const_mul (-1)).add (((hc (m + 1)).const_mul (-(Complex.I * (P.kpar k * P.vth : ℝ) * (√(m + 1 : ℝ) : ℝ)))).add
    ((hc (m - 1)).const_mul (-(Complex.I * (P.kpar k * P.vth : ℝ) * (√(m : ℝ) : ℝ)))))).add ((hc m).const_mul (-((P.nuM ν m : ℝ) : ℂ)))
  refine h.congr (fun x => ?_) ?_
  · rw [E.rate_eq hμ]; ring
  · simp only [Stirred.pair]; ring

/-- one mode is driven by its rate and by the noise -/
lemma driven (k : Mode) (T : ℝ) : Driven E.μ T E.𝓕 (fun m t ω => E.g t ω m k) (fun m t ω => E.W t ω m k) (fun m => E.rate m k)
    (fun m n => Q m n k) where
  measurable_w := fun m => E.measurable_W m k
  measurable_a := fun m => P.measurable_drift E.measurable_φ E.measurable_g (fun _ _ => measurable_const) m k
  path := fun m => E.equation m k
  integrable_a := fun m => E.integrable_rate hμ hφ m k T
  integrable_ax := fun m n => (E.averages_rate_mul hμ hφ m n k T).1
  memLp_x := fun m t h0 _ => memLp_mode (E.measurable_section t m) (E.energy_lt_top m h0) k
  adapted_a := fun m t =>
    @measurable_drift P E.Ω (E.𝓕 t) ν (E.φ t) (E.g t) (fun _ => 0) (E.adapted_φ t) (E.adapted_g t) (fun _ _ => measurable_const) m k
  adapted_x := fun m => E.adapted_g 0 m k
  noise_indep := fun m t h0 h1 => by
    refine indep_of_indep_of_le_left (E.noise_indep t T h0 h1) ?_
    exact ((measurable_pi_apply ((m, k) : ℕ × Mode)).comp
      (comap_measurable (fun ω (x : ℕ × Mode) => E.W T ω x.1 x.2 - E.W t ω x.1 x.2))).comap_le
  noise_memLp := fun m t h0 h1 => E.noise_memLp t T m k h0 h1
  noise_mean := fun m t h0 h1 => E.noise_mean t T m k h0 h1
  noise_cov := fun m n t h0 h1 => E.noise_cov t T m n k h0 h1

/-- **The covariance balance of one mode** on `[0, T]` -/
lemma mode_evolution {T : ℝ} (hT : 0 ≤ T) (m n : ℕ) (k : Mode) :
    E.covAt T m n k = E.covAt 0 m n k + 2 * T * Q m n k + mixing P ν (P.kpar k) (fun a b => E.covOn T a b k) m n
      - Stirred.meanWork P (strip E.μ T) (fun x => E.φ x.1 x.2) (fun x => E.g x.1 x.2 m) (fun x => E.g x.1 x.2 n) k := by
  have h := (E.driven hμ hφ k T).covariance hT m n
  rw [(E.averages_rate_mul hμ hφ m n k T).2, (E.averages_rate_mul hμ hφ n m k T).2] at h
  simp only [map_add, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, E.conj_covOn] at h
  unfold covAt Stirred.meanWork mixing
  rw [h]
  push_cast
  ring

end Flute

/-! ### The sum over the column -/

lemma column_eq (z : ℤ) (t : ℝ) (m n : ℕ) : E.column z t m n = ∑' j : ℤ × ℤ, E.covAt t m n (j.1, j.2, z) := rfl

lemma hasSum_covAt (z : ℤ) {t : ℝ} (ht : 0 ≤ t) (m n : ℕ) : HasSum (fun j : ℤ × ℤ => E.covAt t m n (j.1, j.2, z)) (E.column z t m n) :=
  (summable_column (summable_integral_mul (E.measurable_section t m) (E.measurable_section t n) (E.energy_lt_top m ht)
    (E.energy_lt_top n ht)) z).hasSum

/-- the column is integrable over `[0, T]`, and its integral is the sum of the integrals of the modes -/
lemma column_integral (z : ℤ) (T : ℝ) (m n : ℕ) :
    Integrable (fun t => E.column z t m n) (volume.restrict (Icc (0 : ℝ) T)) ∧
    HasSum (fun j : ℤ × ℤ => E.covOn T m n (j.1, j.2, z)) (∫ t in Icc (0 : ℝ) T, E.column z t m n) :=
  hasSum_column_integral (g := fun x : ℝ × E.Ω => E.g x.1 x.2 m) (h := fun x : ℝ × E.Ω => E.g x.1 x.2 n)
    (E.measurable_g m) (E.measurable_g n) (E.strip_energy_lt_top m T) (E.strip_energy_lt_top n T) z

include E in
lemma hasSum_source {z : ℤ} (hQ : ∀ m, Summable fun j : ℤ × ℤ => (Q m m (j.1, j.2, z)).re) (m n : ℕ) :
    HasSum (fun j : ℤ × ℤ => Q m n (j.1, j.2, z)) (sourceTrace Q z m n) := by
  refine (Summable.of_norm_bounded ((hQ m).add (hQ n)) fun j => ?_).hasSum
  have h1 : ∀ a b, ∫ ω, (E.W 1 ω a (j.1, j.2, z) - E.W 0 ω a (j.1, j.2, z)) *
      conj (E.W 1 ω b (j.1, j.2, z) - E.W 0 ω b (j.1, j.2, z)) ∂E.μ = 2 * Q a b (j.1, j.2, z) := fun a b => by
    rw [E.noise_cov 0 1 a b _ le_rfl zero_le_one]; norm_num
  have h2 := variances_of_covariance (E.noise_memLp 0 1 m (j.1, j.2, z) le_rfl zero_le_one)
    (E.noise_memLp 0 1 n (j.1, j.2, z) le_rfl zero_le_one) (h1 m m) (h1 n n) (h1 m n)
  have h3 := norm_nonneg (Q m n (j.1, j.2, z))
  linarith

/-- the terms of phase mixing and collisions are linear in the covariance, so sums go through -/
lemma hasSum_mixing {ι : Type*} (κ : ℝ) {C : ι → ℕ → ℕ → ℂ} {D : ℕ → ℕ → ℂ} (h : ∀ a b, HasSum (fun j => C j a b) (D a b)) (m n : ℕ) :
    HasSum (fun j => mixing P ν κ (C j) m n) (mixing P ν κ D m n) :=
  ((((((h (m + 1) n).mul_left _).add ((h (m - 1) n).mul_left _)).mul_left _).neg).add
    ((((h m (n + 1)).mul_left _).add ((h m (n - 1)).mul_left _)).mul_left _)).sub ((h m n).mul_left _)

/-- the same for averages -/
lemma averages_mixing {α : Type*} [MeasurableSpace α] {τ : Measure α} (κ : ℝ) {C : α → ℕ → ℕ → ℂ} {D : ℕ → ℕ → ℂ}
    (h : ∀ a b, Averages τ (fun t => C t a b) (D a b)) (m n : ℕ) :
    Averages τ (fun t => mixing P ν κ (C t) m n) (mixing P ν κ D m n) := by
  have h1 := (((((h (m + 1) n).const_mul ((√(m + 1 : ℝ) : ℝ) : ℂ)).add ((h (m - 1) n).const_mul ((√(m : ℝ) : ℝ) : ℂ))).const_mul
    (-(Complex.I * (κ * P.vth : ℝ)))).add ((((h m (n + 1)).const_mul ((√(n + 1 : ℝ) : ℝ) : ℂ)).add
    ((h m (n - 1)).const_mul ((√(n : ℝ) : ℝ) : ℂ))).const_mul (Complex.I * (κ * P.vth : ℝ)))).add
    ((h m n).const_mul (-((P.nuM ν m + P.nuM ν n : ℝ) : ℂ)))
  refine h1.congr (fun t => ?_) ?_ <;> · unfold mixing; ring

/-- **Theorem 3.2 (3), the closed evolution.** Under passive advection by an arbitrary flute flow, with `μ_⊥ = 0`, the
perpendicular-integrated covariance obeys the equation of the linear 1D hierarchy without advection,
`∂_t 𝒞_{mn} = -i k_∥ v_th (√(m+1) 𝒞_{m+1,n} + √m 𝒞_{m-1,n}) + i k_∥ v_th (√(n+1) 𝒞_{m,n+1} + √n 𝒞_{m,n-1}) - (ν_m + ν_n) 𝒞_{mn} + 2 Tr Q_{mn}`,
here integrated over the time interval `[0, T]`. No stationarity is assumed. -/
theorem column_evolution (hμ : P.muPerp = 0) (hφ : ∀ t ω, P.IsFlute (E.φ t ω)) {z : ℤ}
    (hQ : ∀ m, Summable fun j : ℤ × ℤ => (Q m m (j.1, j.2, z)).re) (m n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => E.column z t m n) volume 0 T ∧
    E.column z T m n = E.column z 0 m n + 2 * T * sourceTrace Q z m n + ∫ t in (0 : ℝ)..T,
      (-(Complex.I * (P.kpar (0, 0, z) * P.vth : ℝ) * ((√(m + 1 : ℝ) : ℝ) * E.column z t (m + 1) n + (√(m : ℝ) : ℝ) * E.column z t (m - 1) n))
        + Complex.I * (P.kpar (0, 0, z) * P.vth : ℝ) * ((√(n + 1 : ℝ) : ℝ) * E.column z t m (n + 1) + (√(n : ℝ) : ℝ) * E.column z t m (n - 1))
        - (P.nuM ν m + P.nuM ν n : ℝ) * E.column z t m n) := by
  set I : ℕ → ℕ → ℂ := fun a b => ∫ t in Icc (0 : ℝ) T, E.column z t a b with hI
  have hav := averages_mixing (P := P) (ν := ν) (P.kpar (0, 0, z)) (C := fun t => E.column z t) (D := I)
    (fun a b => ⟨(E.column_integral z T a b).1, rfl⟩) m n
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 (E.column_integral z T m n).1, ?_⟩
  have hint : ∫ t in (0 : ℝ)..T, mixing P ν (P.kpar (0, 0, z)) (E.column z t) m n = mixing P ν (P.kpar (0, 0, z)) I m n := by
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]; exact hav.2
  refine Eq.trans ?_ (congrArg (E.column z 0 m n + 2 * T * sourceTrace Q z m n + ·) hint.symm)
  -- what is left of the balance of one mode without the work of the flow
  set R : ℤ × ℤ → ℂ := fun j => E.covAt T m n (j.1, j.2, z) - E.covAt 0 m n (j.1, j.2, z) - 2 * T * Q m n (j.1, j.2, z)
    - mixing P ν (P.kpar (0, 0, z)) (fun a b => E.covOn T a b (j.1, j.2, z)) m n with hR
  have hs : HasSum R (E.column z T m n - E.column z 0 m n - 2 * T * sourceTrace Q z m n - mixing P ν (P.kpar (0, 0, z)) I m n) :=
    (((E.hasSum_covAt z hT m n).sub (E.hasSum_covAt z le_rfl m n)).sub ((E.hasSum_source hQ m n).mul_left _)).sub
      (hasSum_mixing _ (fun a b => (E.column_integral z T a b).2) m n)
  have hw : ∀ j : ℤ × ℤ, R j = -Stirred.meanWork P (strip E.μ T) (fun x => E.φ x.1 x.2) (fun x => E.g x.1 x.2 m)
      (fun x => E.g x.1 x.2 n) (j.1, j.2, z) := fun j => by
    have h := E.mode_evolution hμ hφ hT m n (j.1, j.2, z)
    have hk : P.kpar (j.1, j.2, z) = P.kpar (0, 0, z) := rfl
    rw [hk] at h
    simp only [hR]
    linear_combination h
  -- the flow does no work on the column
  have h0 : ∑' j, R j = 0 := by
    refine tendsto_nhds_unique (P.tendsto_cutoff_column hs.summable z) ?_
    have h1 := ((E.stirred hφ m T).tendsto_meanWork (E.stirred hφ n T) z).2.neg
    simp only [neg_zero, ← tsum_neg, ← mul_neg, ← hw] at h1
    exact h1
  rw [hs.tsum_eq] at h0
  linear_combination h0

end PassiveEvolution

end Plasma

end PlasmaEchoes
