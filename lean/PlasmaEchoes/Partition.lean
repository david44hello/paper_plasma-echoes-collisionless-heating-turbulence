-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Noise
public import PlasmaEchoes.Tail
public import PlasmaEchoes.Response

@[expose] public section

/-!
# Theorem 3.4: the free-energy partition
-/

namespace PlasmaEchoes

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Plasma

namespace Stationary

variable {P : Plasma}

section Identity
variable {ν : ℝ} (S : P.Stationary ν)

lemma conj_cov (m n : ℕ) (k : Mode) : conj (S.cov m n k) = S.cov n m k := by
  unfold cov
  rw [← integral_conj]
  congr 1; ext ω
  simp [mul_comm]

lemma fluxMode_eq_cov (n : ℕ) (k : Mode) :
    P.fluxMode S.μ (S.g 0) n k = -P.kpar k * P.vth * √(n + 1 : ℝ) * (S.cov (n + 1) n k).im := by
  unfold fluxMode cov
  congr 3; ext ω; ring

lemma variance_eq_cov (n : ℕ) (k : Mode) : ((∫ ω, ‖S.g 0 ω n k‖ ^ 2 ∂S.μ : ℝ) : ℂ) = S.cov n n k := by
  unfold cov
  rw [← integral_complex_ofReal]
  congr 1; ext ω
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma forceWork_re {Q : ℕ → ℕ → Mode → ℂ} (F : S.Forcing Q) (n : ℕ) (k : Mode) :
    (S.forceWork n n k).re = ∫ t in Icc (0 : ℝ) 1, (∫ ω, conj (S.g t ω n k) * S.f t ω n k ∂S.μ).re := by
  have h1 : MemLp (fun z : ℝ × S.Ω => S.f z.1 z.2 n k) 2 S.rho := by
    refine memLp_two_of_lintegral (S.measurable_f n k).aestronglyMeasurable ?_
    rw [S.lintegral_rho ((S.measurable_f n k).enorm.pow_const 2)]
    exact F.finite_force n k
  have h2 := integrable_conj_mul (S.memLp_rho n k) h1
  have h3 : S.forceWork n n k = ∫ z, conj (S.g z.1 z.2 n k) * S.f z.1 z.2 n k ∂S.rho := by
    unfold forceWork; congr 1; ext z; ring
  have h4 : ∫ z, conj (S.g z.1 z.2 n k) * S.f z.1 z.2 n k ∂S.rho =
      ∫ t in Icc (0 : ℝ) 1, ∫ ω, conj (S.g t ω n k) * S.f t ω n k ∂S.μ := integral_prod _ h2
  have h5 : Integrable (fun t => ∫ ω, conj (S.g t ω n k) * S.f t ω n k ∂S.μ) (volume.restrict (Icc (0 : ℝ) 1)) := h2.integral_prod_left
  rw [h3, h4]
  exact (Complex.reCLM.integral_comp_comm h5).symm

/-- the power balance of one mode -/
lemma mode_power {Q : ℕ → ℕ → Mode → ℂ} (F : S.Forcing Q) (n : ℕ) (k : Mode) :
    (∫ z, S.work n k z ∂S.rho).re + P.fluxMode S.μ (S.g 0) n k - (if n = 0 then 0 else P.fluxMode S.μ (S.g 0) (n - 1) k)
      - (if n = 1 then P.tauAt k * P.fluxMode S.μ (S.g 0) 0 k else 0)
      + (P.nuM ν n + P.muPerp * P.kperpSq k ^ P.q) * (∫ ω, ‖S.g 0 ω n k‖ ^ 2 ∂S.μ) =
    (Q n n k).re + ∫ t in Icc (0 : ℝ) 1, (∫ ω, conj (S.g t ω n k) * S.f t ω n k ∂S.μ).re := by
  have h := (S.mode_covariance F n n k).2
  have e1 : ∫ z, S.pairWork n n k z ∂S.rho = ∫ z, S.work n k z ∂S.rho := by
    congr 1; ext z; simp only [pairWork, work]; ring
  rw [← S.forceWork_re F]
  rw [e1, ← S.variance_eq_cov, ← S.conj_cov (n + 1) n, ← S.conj_cov (n - 1) n] at h
  have h1 := congrArg Complex.re h
  rcases n with _ | j
  · simp only [S.fluxMode_eq_cov]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat] at h1
    simp at h1 ⊢
    linarith
  · have e2 : S.cov (j + 1 - 1) (j + 1) k = conj (S.cov (j + 1) j k) := by rw [Nat.add_sub_cancel, S.conj_cov]
    have e3 : (if j + 1 = 1 then S.cov 0 (j + 1) k else 0) = if j = 0 then conj (S.cov (j + 1) j k) else 0 := by
      by_cases hj : j = 0
      · subst hj; simp [S.conj_cov]
      · simp [hj]
    have e4 : (if j + 1 = 1 then S.cov (j + 1) 0 k else 0) = if j = 0 then S.cov (j + 1) j k else 0 := by
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj]
    rw [e2, e3, e4] at h1
    simp only [S.fluxMode_eq_cov, Nat.add_sub_cancel]
    by_cases hj : j = 0
    · subst hj
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, if_true] at h1
      simp at h1 ⊢
      linarith
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, if_neg hj] at h1
      simp [hj] at h1 ⊢
      linarith

/-- the weighted balance of one mode, summed over the shells `n ≤ N`: the fluxes between the shells cancel -/
lemma accumulated {Q : ℕ → ℕ → Mode → ℂ} (F : S.Forcing Q) (k : Mode) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (P.weight n k * (∫ z, S.work n k z ∂S.rho).re + P.nuM ν n * (∫ ω, ‖S.g 0 ω n k‖ ^ 2 ∂S.μ) +
        P.weight n k * (P.muPerp * P.kperpSq k ^ P.q * ∫ ω, ‖S.g 0 ω n k‖ ^ 2 ∂S.μ)) +
      P.fluxMode S.μ (S.g 0) N k + (if N = 0 then P.tauAt k * P.fluxMode S.μ (S.g 0) 0 k else 0) =
    ∑ n ∈ Finset.range (N + 1), S.injectionMode Q n k := by
  induction N with
  | zero =>
    have h := S.mode_power F 0 k
    have h0 : P.nuM ν 0 = 0 := by
      unfold nuM; rw [if_pos]; rcases P.conserved_eq with h | h <;> omega
    simp only [h0, if_true, if_neg (show (0 : ℕ) ≠ 1 by decide)] at h
    simp only [zero_add, Finset.sum_range_one, injectionMode, h0, if_true, ← h]
    simp only [weight, if_true]
    ring
  | succ N ih =>
    have h := S.mode_power F (N + 1) k
    have hw : P.weight (N + 1) k = 1 := by simp [weight]
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (N + 1), ← ih]
    simp only [injectionMode, hw, one_mul, ← h, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero N)]
    by_cases hN : N = 0
    · subst hN; simp; ring
    · have h1 : N + 1 ≠ 1 := by omega
      simp only [if_neg hN, if_neg h1]; ring

lemma weighted_work (hτ : P.tau ≠ 0 → ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ ω, P.roughness (S.φ t ω) ^ 2 * (1 + massOf (S.g t ω 0)) ∂S.μ < ∞) (n : ℕ) :
    (∀ ε, 0 < ε → Summable fun k => P.cutoff ε k * (P.weight n k * (∫ z, S.work n k z ∂S.rho).re)) ∧
      Tendsto (fun ε => ∑' k, P.cutoff ε k * (P.weight n k * (∫ z, S.work n k z ∂S.rho).re)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨h1, h2⟩ := S.tendsto_work n
  by_cases hn : n = 0
  · subst hn
    have h3 := S.hasSum_tau_work hτ
    obtain ⟨h4, h5⟩ := P.cutoff_summable h3.summable
    rw [h3.tsum_eq] at h5
    have e : ∀ ε k, P.cutoff ε k * (P.weight 0 k * (∫ z, S.work 0 k z ∂S.rho).re) =
        P.cutoff ε k * (∫ z, S.work 0 k z ∂S.rho).re + P.cutoff ε k * (P.tauAt k * (∫ z, S.work 0 k z ∂S.rho).re) := by
      intro ε k; simp only [weight, if_true]; ring
    simp only [e]
    refine ⟨fun ε hε => (h1 ε hε).add (h4 ε hε), ?_⟩
    have h6 := h2.add h5
    rw [add_zero] at h6
    refine h6.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using ((h1 ε hε).tsum_add (h4 ε hε)).symm
  · have e : ∀ k, P.weight n k = 1 := fun k => by simp [weight, hn]
    simp only [e, one_mul]
    exact ⟨h1, h2⟩

lemma weight_nonneg (n : ℕ) (k : Mode) : 0 ≤ P.weight n k := by
  unfold weight
  split_ifs
  · rcases P.tau_cases with h | h
    · simp [tauAt, h]
    · have := h (k.1, k.2.1); unfold tauAt; linarith
  · exact zero_le_one

/-- The power balance of all shells `n ≤ N`: what is not dissipated there leaves upwards. -/
lemma partial_balance {N : ℕ} (hN : P.mMin ≤ N) {Q : ℕ → ℕ → Mode → ℂ} (F : S.Forcing Q)
    (hQ : ∀ n ≤ N, Summable (S.injectionMode Q n))
    (hτ : P.tau ≠ 0 → ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ ω, P.roughness (S.φ t ω) ^ 2 * (1 + massOf (S.g t ω 0)) ∂S.μ < ∞) :
    (∀ n ≤ N, Summable fun k => P.weight n k * (P.muPerp * P.kperpSq k ^ P.q * ∫ ω, ‖S.g 0 ω n k‖ ^ 2 ∂S.μ)) ∧
      ∑ n ∈ Finset.range (N + 1), P.heating S.μ (S.g 0) ν n + ∑ n ∈ Finset.range (N + 1), S.weightedPerpLoss n + P.flux S.μ (S.g 0) N =
        S.injection Q N := by
  set V : ℕ → Mode → ℝ := fun n k => ∫ ω, ‖S.g 0 ω n k‖ ^ 2 ∂S.μ with hV
  have hV0 : ∀ n k, 0 ≤ V n k := fun n k => integral_nonneg fun ω => by positivity
  set y : ℕ → Mode → ℝ := fun n k => P.weight n k * (P.muPerp * P.kperpSq k ^ P.q * V n k) with hy
  have hy0 : ∀ n k, 0 ≤ y n k := fun n k => mul_nonneg (weight_nonneg n k)
    (mul_nonneg (mul_nonneg P.muPerp_nonneg (pow_nonneg (P.kperpSq_nonneg k) _)) (hV0 n k))
  set X : Mode → ℝ := fun k => P.fluxMode S.μ (S.g 0) N k + ∑ n ∈ Finset.range (N + 1), P.nuM ν n * V n k -
    ∑ n ∈ Finset.range (N + 1), S.injectionMode Q n k with hX
  set Y : Mode → ℝ := fun k => ∑ n ∈ Finset.range (N + 1), y n k with hY
  set Z : Mode → ℝ := fun k => ∑ n ∈ Finset.range (N + 1), P.weight n k * (∫ z, S.work n k z ∂S.rho).re with hZ
  have sV : ∀ n, Summable fun k => P.nuM ν n * V n k := fun n => (S.summable_variance n).mul_left _
  have sQ : ∀ n ∈ Finset.range (N + 1), Summable (S.injectionMode Q n) := fun n hn => hQ n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have s1 : Summable fun k => ∑ n ∈ Finset.range (N + 1), P.nuM ν n * V n k := summable_sum fun n _ => sV n
  have s2 : Summable fun k => ∑ n ∈ Finset.range (N + 1), S.injectionMode Q n k := summable_sum sQ
  have hXs : Summable X := ((S.flux_summable N).add s1).sub s2
  have hY0 : ∀ k, 0 ≤ Y k := fun k => Finset.sum_nonneg fun n _ => hy0 n k
  have hbal : ∀ k, X k + Y k + Z k = 0 := by
    intro k
    have h1 := S.accumulated F k N
    have h2 : (if N = 0 then P.tauAt k * P.fluxMode S.μ (S.g 0) 0 k else 0) = 0 := by
      split_ifs with h0
      · have h3 : P.tau = 0 := by
          by_contra hne
          have : P.mMin = 1 := by unfold mMin; rw [if_neg hne]
          omega
        simp [tauAt, h3]
      · rfl
    rw [h2, add_zero, Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    simp only [hX, hY, hZ, hy, hV]
    linarith
  have hw := fun n => S.weighted_work hτ n
  have hZs : ∀ ε, 0 < ε → Summable fun k => P.cutoff ε k * Z k := by
    intro ε hε
    simp only [hZ, Finset.mul_sum]
    exact summable_sum fun n _ => (hw n).1 ε hε
  have hZl : Tendsto (fun ε => ∑' k, P.cutoff ε k * Z k) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε => ∑ n ∈ Finset.range (N + 1), ∑' k, P.cutoff ε k * (P.weight n k * (∫ z, S.work n k z ∂S.rho).re))
        (𝓝[>] 0) (𝓝 (∑ n ∈ Finset.range (N + 1), (0 : ℝ))) := tendsto_finsetSum _ fun n _ => (hw n).2
    rw [Finset.sum_const_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [hZ, Finset.mul_sum]
    exact (Summable.tsum_finsetSum fun n _ => (hw n).1 ε hε).symm
  obtain ⟨sY, eY⟩ := P.cutoff_removal hXs hY0 hZs hZl hbal
  have sy : ∀ n ≤ N, Summable (y n) := fun n hn => Summable.of_nonneg_of_le (hy0 n)
    (fun k => Finset.single_le_sum (f := fun n => y n k) (fun i _ => hy0 i k) (Finset.mem_range.2 (Nat.lt_succ_iff.2 hn))) sY
  refine ⟨sy, ?_⟩
  have e1 : ∑' k, Y k = ∑ n ∈ Finset.range (N + 1), S.weightedPerpLoss n :=
    Summable.tsum_finsetSum fun n hn => sy n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have e2 : ∑' k, X k = P.flux S.μ (S.g 0) N + ∑ n ∈ Finset.range (N + 1), P.heating S.μ (S.g 0) ν n - S.injection Q N := by
    simp only [hX]
    rw [((S.flux_summable N).add s1).tsum_sub s2, (S.flux_summable N).tsum_add s1, Summable.tsum_finsetSum fun n _ => sV n,
      Summable.tsum_finsetSum sQ]
    congr 2
    exact Finset.sum_congr rfl fun n _ => by rw [tsum_mul_left]; rfl
  rw [e1, e2] at eY
  linarith

/-- **The power balance.** In a stationary state without flux at `m → ∞` all the injected power is dissipated: `P_inj = Q_i +
Q_e^mod`. Here `P_inj` is the power of the force, `Q_i` the total collisional heating and `Q_e^mod` the total perpendicular
dissipation, and all sums converge. With a field response the potential needs a little more regularity. -/
theorem power_balance (hν : 0 ≤ ν) {M : ℕ} (hF : S.ForcedUpTo M) (hup : S.NoUpperFlux) {Q : ℕ → ℕ → Mode → ℂ} (F : S.Forcing Q)
    (hQ : ∀ n ≤ M, Summable (S.injectionMode Q n))
    (hτ : P.tau ≠ 0 → ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ ω, P.roughness (S.φ t ω) ^ 2 * (1 + massOf (S.g t ω 0)) ∂S.μ < ∞) :
    Summable (P.heating S.μ (S.g 0) ν) ∧
      (∀ n, Summable fun k => P.weight n k * (P.muPerp * P.kperpSq k ^ P.q * ∫ ω, ‖S.g 0 ω n k‖ ^ 2 ∂S.μ)) ∧ Summable S.weightedPerpLoss ∧
      S.heatingTotal + S.electronHeating = S.injection Q M := by
  set m := max M P.mMin with hm
  have hMm : M ≤ m := le_max_left _ _
  -- the shells above `M` receive nothing
  have hnone : ∀ n, M < n → ∀ k, S.injectionMode Q n k = 0 := by
    intro n hn k
    have h1 : Q n n k = 0 := by
      have h2 := F.noise_cov 0 1 n n k le_rfl zero_le_one
      simpa [(hF n hn _ _ _).2] using h2
    simp [injectionMode, h1, (hF n hn _ _ _).1]
  have hQ' : ∀ n ≤ m, Summable (S.injectionMode Q n) := by
    intro n _
    by_cases h : n ≤ M
    · exact hQ n h
    · rw [show S.injectionMode Q n = fun _ => 0 from funext (hnone n (not_le.1 h))]; exact summable_zero
  have hinj : S.injection Q m = S.injection Q M := by
    unfold injection
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => ?_).symm
    have h1 : M < n := by rw [Finset.mem_range] at hn; omega
    simp [hnone n h1]
  obtain ⟨h1, h2⟩ := S.partial_balance (le_max_right _ _) F hQ' hτ
  obtain ⟨-, h3, h4⟩ := S.tail_balance hν hF hup (le_refl m)
  obtain ⟨h5, h6⟩ := S.heatingTotal_eq hν hF hup (le_refl m)
  have hw : ∀ j, S.weightedPerpLoss (m + 1 + j) = P.perpLoss S.μ (S.g 0) (m + 1 + j) := by
    intro j
    have h0 : m + 1 + j ≠ 0 := by omega
    unfold weightedPerpLoss perpLoss
    simp only [weight, if_neg h0, one_mul, mul_assoc, tsum_mul_left]
  have h7 : Summable fun j => S.weightedPerpLoss (j + (m + 1)) := h3.congr fun j => by rw [add_comm j, hw]
  have h8 := (summable_nat_add_iff (m + 1)).1 h7
  refine ⟨h5, fun n => ?_, h8, ?_⟩
  · by_cases hn : n ≤ m
    · exact h1 n hn
    · obtain ⟨j, rfl⟩ : ∃ j, n = m + 1 + j := ⟨n - (m + 1), by omega⟩
      have h0 : m + 1 + j ≠ 0 := by omega
      simpa only [weight, if_neg h0, one_mul, mul_assoc] using (balance_above hν hF (le_refl m) j).1
  · have h9 : S.electronHeating = ∑ n ∈ Finset.range (m + 1), S.weightedPerpLoss n + S.perpLossAbove m := by
      unfold electronHeating perpLossAbove
      rw [← h8.sum_add_tsum_nat_add (m + 1)]
      congr 1
      exact tsum_congr fun j => by rw [add_comm j, hw]
    rw [h6, h9, ← hinj, ← h2]
    unfold heatingUpTo
    linarith

/-- **Theorem 3.2 (3), the collisional fraction.** If `P_inj > 0` and collisions are the only sink (`μ_⊥ = 0`), all the injected
power becomes collisional heating, `f_coll = ε_v / P_inj = 1`. With `μ_⊥ > 0` the fraction `ε_v / (ε_v + ε_⊥)` is lowered by the perpendicular
loss alone: it is `1 - ε_⊥ / P_inj`. -/
theorem collisional_fraction (hν : 0 ≤ ν) {M : ℕ} (hF : S.ForcedUpTo M) (hup : S.NoUpperFlux) {Q : ℕ → ℕ → Mode → ℂ} (F : S.Forcing Q)
    (hQ : ∀ n ≤ M, Summable (S.injectionMode Q n))
    (hτ : P.tau ≠ 0 → ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ ω, P.roughness (S.φ t ω) ^ 2 * (1 + massOf (S.g t ω 0)) ∂S.μ < ∞)
    (hP : 0 < S.injection Q M) :
    (P.muPerp = 0 → S.heatingTotal / S.injection Q M = 1) ∧
      S.heatingTotal / (S.heatingTotal + S.electronHeating) = 1 - S.electronHeating / S.injection Q M := by
  have h1 := (S.power_balance hν hF hup F hQ hτ).2.2.2
  constructor
  · intro hμ
    have h2 : S.electronHeating = 0 := by simp [electronHeating, weightedPerpLoss, hμ]
    rw [h2, add_zero] at h1
    rw [h1, div_self hP.ne']
  · rw [h1, eq_sub_iff_add_eq, ← add_div, h1, div_self hP.ne']

/-- **Theorem 3.4, the partition identity at finite `ν`.** For every shell `m ≥ max(M_F, m_min)` with finite channels and `Γ⁺ > 0`,
`Q_i / (Q_i + Q_e^mod) = (ε_{v,≤m} + Γ⁺ (1 - R) - ε_{⊥,>m}) / P_inj` if `P_inj > 0`, as the paper assumes. -/
theorem partition_identity (hν : 0 ≤ ν) {M m : ℕ} (hF : S.ForcedUpTo M) (hup : S.NoUpperFlux) {Q : ℕ → ℕ → Mode → ℂ}
    (F : S.Forcing Q) (hQ : ∀ n ≤ M, Summable (S.injectionMode Q n))
    (hτ : P.tau ≠ 0 → ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ ω, P.roughness (S.φ t ω) ^ 2 * (1 + massOf (S.g t ω 0)) ∂S.μ < ∞)
    (hm : max M P.mMin ≤ m) (hfin : P.parallelVariance S.μ (S.g 0) m + P.parallelVariance S.μ (S.g 0) (m + 1) < ∞)
    (hpos : 0 < P.channel S.μ (S.g 0) 1 m) :
    S.heatingTotal + S.electronHeating = S.injection Q M ∧
    (0 < S.injection Q M → S.heatingTotal / (S.heatingTotal + S.electronHeating) =
      (S.heatingUpTo m + (P.channel S.μ (S.g 0) 1 m).toReal * (1 - P.reflection S.μ (S.g 0) m) - S.perpLossAbove m) / S.injection Q M) := by
  have h1 := (S.power_balance hν hF hup F hQ hτ).2.2.2
  have h2 := (S.heatingTotal_eq hν hF hup hm).2
  have h3 := ((S.tail_balance_reflection hν hF hup hm hfin).2 hpos).2
  refine ⟨h1, fun _ => ?_⟩
  rw [h1, h2]
  congr 1
  linarith

end Identity

section Limit
variable {ι : Type*} {l : Filter ι} {ν : ι → ℝ} (S : ∀ i, P.Stationary (ν i))

/-- The heating of the low shells is a vanishing part of the injected power, if the low-order energy is bounded and the injected power
stays above a positive number as `ν → 0+`. -/
theorem low_shells_negligible (hν : Tendsto ν l (𝓝[>] 0)) {M m : ℕ} {Q : ι → ℕ → ℕ → Mode → ℂ}
    (hb : ∃ B, ∀ᶠ i in l, ∀ n ≤ m, shellVariance (S i).μ ((S i).g 0) n ≤ B) {c : ℝ} (hc : 0 < c)
    (hP : ∀ᶠ i in l, c ≤ (S i).injection (Q i) M) :
    Tendsto (fun i => (S i).heatingUpTo m / (S i).injection (Q i) M) l (𝓝 0) := by
  have h0 := tendsto_heatingUpTo S hν m hb
  have h1 : Tendsto (fun i => |(S i).heatingUpTo m| / c) l (𝓝 0) := by simpa using h0.abs.div_const c
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hP] with i hi
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hc.trans_le hi)]
  gcongr

/-- **Theorem 3.4, the collisionless limit.** If `P_inj > 0` and the heating of the low shells is a vanishing part of `P_inj`, then
`Q_i / (Q_i + Q_e^mod)` and `(Γ⁺ (1 - R) - ε_{⊥,>m}) / P_inj` have the same limit as `ν → 0+`: if one limit exists, so does the
other. -/
theorem partition_limit (hν : Tendsto ν l (𝓝[>] 0)) {M m : ℕ} (hF : ∀ i, (S i).ForcedUpTo M) (hup : ∀ i, (S i).NoUpperFlux)
    {Q : ι → ℕ → ℕ → Mode → ℂ} (F : ∀ i, (S i).Forcing (Q i)) (hQ : ∀ i, ∀ n ≤ M, Summable ((S i).injectionMode (Q i) n))
    (hτ : P.tau ≠ 0 → ∀ i,
      ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ ω, P.roughness ((S i).φ t ω) ^ 2 * (1 + massOf ((S i).g t ω 0)) ∂(S i).μ < ∞)
    (hm : max M P.mMin ≤ m)
    (hfin : ∀ᶠ i in l, P.parallelVariance (S i).μ ((S i).g 0) m + P.parallelVariance (S i).μ ((S i).g 0) (m + 1) < ∞ ∧
      0 < P.channel (S i).μ ((S i).g 0) 1 m)
    (hinj : ∀ᶠ i in l, 0 < (S i).injection (Q i) M)
    (hlow : Tendsto (fun i => (S i).heatingUpTo m / (S i).injection (Q i) M) l (𝓝 0)) (e : ℝ) :
    Tendsto (fun i => (S i).heatingTotal / ((S i).heatingTotal + (S i).electronHeating)) l (𝓝 e) ↔
      Tendsto (fun i => ((P.channel (S i).μ ((S i).g 0) 1 m).toReal * (1 - P.reflection (S i).μ ((S i).g 0) m) - (S i).perpLossAbove m) /
        (S i).injection (Q i) M) l (𝓝 e) := by
  have hpos : ∀ᶠ i in l, 0 < ν i := hν.eventually self_mem_nhdsWithin
  have h1 : ∀ᶠ i in l, (S i).heatingTotal / ((S i).heatingTotal + (S i).electronHeating) = (S i).heatingUpTo m / (S i).injection (Q i) M +
      ((P.channel (S i).μ ((S i).g 0) 1 m).toReal * (1 - P.reflection (S i).μ ((S i).g 0) m) - (S i).perpLossAbove m) /
        (S i).injection (Q i) M := by
    filter_upwards [hpos, hfin, hinj] with i hi hfi hii
    rw [((S i).partition_identity hi.le (hF i) (hup i) (F i) (hQ i) (fun h => hτ h i) hm hfi.1 hfi.2).2 hii]
    ring
  constructor
  · intro h
    have h2 := h.sub hlow
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [h1] with i hi
    rw [hi]; ring
  · intro h
    have h2 := hlow.add h
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [h1] with i hi using hi.symm

/-- **Theorem 3.4, the collisionless limit,** with the hypotheses of the paper: bounded low-order energy and an injected power that
stays above a positive number as `ν → 0+`. -/
theorem partition_limit_of_bounded (hν : Tendsto ν l (𝓝[>] 0)) {M m : ℕ} (hF : ∀ i, (S i).ForcedUpTo M) (hup : ∀ i, (S i).NoUpperFlux)
    {Q : ι → ℕ → ℕ → Mode → ℂ} (F : ∀ i, (S i).Forcing (Q i)) (hQ : ∀ i, ∀ n ≤ M, Summable ((S i).injectionMode (Q i) n))
    (hτ : P.tau ≠ 0 → ∀ i,
      ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ ω, P.roughness ((S i).φ t ω) ^ 2 * (1 + massOf ((S i).g t ω 0)) ∂(S i).μ < ∞)
    (hm : max M P.mMin ≤ m)
    (hfin : ∀ᶠ i in l, P.parallelVariance (S i).μ ((S i).g 0) m + P.parallelVariance (S i).μ ((S i).g 0) (m + 1) < ∞ ∧
      0 < P.channel (S i).μ ((S i).g 0) 1 m)
    (hb : ∃ B, ∀ᶠ i in l, ∀ n ≤ m, shellVariance (S i).μ ((S i).g 0) n ≤ B) {c : ℝ} (hc : 0 < c)
    (hP : ∀ᶠ i in l, c ≤ (S i).injection (Q i) M) (e : ℝ) :
    Tendsto (fun i => (S i).heatingTotal / ((S i).heatingTotal + (S i).electronHeating)) l (𝓝 e) ↔
      Tendsto (fun i => ((P.channel (S i).μ ((S i).g 0) 1 m).toReal * (1 - P.reflection (S i).μ ((S i).g 0) m) - (S i).perpLossAbove m) /
        (S i).injection (Q i) M) l (𝓝 e) :=
  partition_limit S hν hF hup F hQ hτ hm hfin (hP.mono fun _ hi => hc.trans_le hi) (low_shells_negligible S hν hb hc hP) e

end Limit

end Stationary

end Plasma

end PlasmaEchoes
