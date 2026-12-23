-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Triple
public import PlasmaEchoes.Moments

@[expose] public section

/-!
# Theorem 3.3 (1): the closed equations at finite correlation time
-/

namespace PlasmaEchoes

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate ComplexOrder

/-- Cauchy–Schwarz for second moments -/
lemma norm_integral_mul_conj_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {w : Ω → ℝ} (hw : ∀ ω, |w ω| ≤ 1) :
    ‖∫ ω, w ω * (f ω * conj (g ω)) ∂μ‖ ^ 2 ≤ (∫ ω, ‖f ω‖ ^ 2 ∂μ) * ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
  have hf2 := hf.norm.integrable_sq
  have hg2 := hg.norm.integrable_sq
  have hfg : Integrable (fun ω => ‖f ω‖ * ‖g ω‖) μ := MemLp.integrable_mul (p := 2) (q := 2) hf.norm hg.norm
  set c := ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ
  have h1 : ‖∫ ω, w ω * (f ω * conj (g ω)) ∂μ‖ ≤ c := by
    refine norm_integral_le_of_norm_le hfg (Eventually.of_forall fun ω => ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (by positivity) (hw ω)
  have h2 : ∀ t : ℝ, 0 ≤ (∫ ω, ‖f ω‖ ^ 2 ∂μ) * (t * t) + (-2 * c) * t + ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
    intro t
    have h3 : 0 ≤ ∫ ω, (t * ‖f ω‖ - ‖g ω‖) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    have h4 : ∀ ω, (t * ‖f ω‖ - ‖g ω‖) ^ 2 = t * t * ‖f ω‖ ^ 2 - 2 * t * (‖f ω‖ * ‖g ω‖) + ‖g ω‖ ^ 2 := fun ω => by ring
    simp only [h4] at h3
    have i1 : Integrable (fun ω => t * t * ‖f ω‖ ^ 2 - 2 * t * (‖f ω‖ * ‖g ω‖)) μ := (hf2.const_mul _).sub (hfg.const_mul _)
    rw [integral_add i1 hg2, integral_sub (hf2.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at h3
    linarith
  have h5 := discrim_le_zero h2
  unfold discrim at h5
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith

lemma integral_lincomb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ} (c : Fin k → ℂ) (F : Fin k → Ω → ℂ) (h : ∀ i, Integrable (F i) μ) :
    ∫ ω, ∑ i, c i * F i ω ∂μ = ∑ i, c i * ∫ ω, F i ω ∂μ := by
  rw [integral_finsetSum _ fun i _ => (h i).const_mul _]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

namespace Ladder

variable {L : Ladder} {γ₁ r ωp : ℝ}

/-- The diagonal equations add up to the free-energy budget. -/
theorem budget (hL : L.Admissible) {C : ℕ → ℕ → ℂ} (hpos : ∀ m, 0 ≤ (C m m).re) (htr : Summable fun m => (C m m).re)
    (hherm : ∀ m n, C n m = conj (C m n)) (hoff : ∀ m n, ‖C m n‖ ≤ ((C m m).re + (C n n).re) / 2)
    (h : ∀ m, L.lyapunov C m m = L.source m m) : HasSum (fun m => L.damping m * (C m m).re) L.Q := by
  have hω := hL.omega_pos.le
  have hterm : ∀ m, 0 ≤ L.damping m * (C m m).re := fun m => mul_nonneg (damping_nonneg hL m) (hpos m)
  have hdiag : ∀ m, L.link (m + 1) * (C m (m + 1)).re - L.link m * (C (m - 1) m).re + L.damping m * (C m m).re = if m = 0 then L.Q else 0 := by
    intro m
    have h1 := congrArg Complex.re (h m)
    have h2 : (C (m + 1) m).re = (C m (m + 1)).re := by rw [hherm m (m + 1), Complex.conj_re]
    have h3 : (C m (m - 1)).re = (C (m - 1) m).re := by rw [hherm (m - 1) m, Complex.conj_re]
    simp only [lyapunov, stream, source, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, h2, h3, and_self] at h1
    split_ifs at h1 ⊢ with h0
    · rw [Complex.ofReal_re] at h1; linarith
    · rw [Complex.zero_re] at h1; linarith
  have hpart : ∀ N, 1 ≤ N → ∑ m ∈ Finset.range N, L.damping m * (C m m).re = L.Q - L.link N * (C (N - 1) N).re := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => have := hdiag 0; simp [link_zero] at this ⊢; linarith
    | succ N hN ih =>
      rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel]
      have := hdiag N
      rw [if_neg (by omega)] at this
      linarith
  have hedge : ∀ N, |L.link N * (C (N - 1) N).re| ≤ L.link N * ((C (N - 1) (N - 1)).re + (C N N).re) := by
    intro N
    rw [abs_mul, abs_of_nonneg (link_nonneg hω N)]
    have := link_nonneg hω N
    gcongr
    have h1 := (Complex.abs_re_le_norm (C (N - 1) N)).trans (hoff (N - 1) N)
    linarith [hpos (N - 1), hpos N]
  -- the partial sums are monotone and come close to `Q` for arbitrarily large `N`
  have hmono : Monotone fun N => ∑ m ∈ Finset.range N, L.damping m * (C m m).re := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun m _ _ => hterm m
  rw [hasSum_iff_tendsto_nat_of_nonneg hterm]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, -, h1N, h1⟩ := exists_small_edge (L := L) hω hpos htr hε 1
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨N', hN', h1N', h2⟩ := exists_small_edge (L := L) hω hpos htr hε N
  have a1 := hpart N₀ h1N
  have a2 := hpart N' h1N'
  have b1 := (abs_le.1 (hedge N₀)).2
  have b2 := (abs_le.1 (hedge N')).1
  have c1 := hmono hN
  have c2 := hmono hN'
  simp only at c1 c2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

namespace TwoMode
variable (T : L.TwoMode γ₁ r ωp)

/-- `⟨g_s g_{s'}†⟩` and `⟨ξ g_s g_{s'}†⟩` at time `0` -/
noncomputable def mom (s s' : ℤˣ) (m n : ℕ) : ℂ := ∫ ω, T.g 0 ω s m * conj (T.g 0 ω s' n) ∂T.μ
noncomputable def momξ (s s' : ℤˣ) (m n : ℕ) : ℂ := ∫ ω, T.ξ 0 ω * (T.g 0 ω s m * conj (T.g 0 ω s' n)) ∂T.μ

lemma integrable_P {t : ℝ} (ht : 0 ≤ t) (s s' : ℤˣ) (m n : ℕ) : Integrable (fun ω => T.g t ω s m * conj (T.g t ω s' n)) T.μ :=
  integrable_mul_conj (T.memLp_g ht s m) (T.memLp_g ht s' n)

lemma integrable_R {t : ℝ} (ht : 0 ≤ t) (s s' : ℤˣ) (m n : ℕ) : Integrable (fun ω => (T.ξ t ω : ℂ) * (T.g t ω s m * conj (T.g t ω s' n))) T.μ :=
  integrable_weight_mul (T.measurable_ξ_time t) (T.abs_ξ t) (T.integrable_P ht s s' m n)

lemma ξ_mul_self (t : ℝ) (ω : T.Ω) : (T.ξ t ω : ℂ) * T.ξ t ω = 1 := by rcases T.telegraph t ω with h | h <;> simp [h]

/-- the averaged rate of change of `⟨g_s g_{s'}†⟩` -/
lemma rate_one {t : ℝ} (ht : 0 ≤ t) (s s' : ℤˣ) (m n : ℕ) :
    ∫ ω, (T.slope s m (t, ω) * conj (T.g t ω s' n) + T.g t ω s m * conj (T.slope s' n (t, ω))) ∂T.μ =
      -L.lyapunov (T.mom s s') m n + (((s : ℤ) : ℂ) - ((s' : ℤ) : ℂ)) * Complex.I * (ωp / 2) * T.mom s s' m n -
        Complex.I * γ₁ * ((-1) ^ m * T.momξ (-s) s' m n - T.momξ s (-s') m n * (-1) ^ n) := by
  have h := integral_lincomb (μ := T.μ)
    ![-(L.link (m + 1) : ℂ), (L.link m : ℂ), -(L.link (n + 1) : ℂ), (L.link n : ℂ),
      -((L.damping m + L.damping n : ℝ) : ℂ) + (((s : ℤ) : ℂ) - ((s' : ℤ) : ℂ)) * Complex.I * (ωp / 2),
      -(Complex.I * γ₁ * (-1) ^ m), Complex.I * γ₁ * (-1) ^ n]
    ![fun ω => T.g t ω s (m + 1) * conj (T.g t ω s' n), fun ω => T.g t ω s (m - 1) * conj (T.g t ω s' n),
      fun ω => T.g t ω s m * conj (T.g t ω s' (n + 1)), fun ω => T.g t ω s m * conj (T.g t ω s' (n - 1)),
      fun ω => T.g t ω s m * conj (T.g t ω s' n),
      fun ω => (T.ξ t ω : ℂ) * (T.g t ω (-s) m * conj (T.g t ω s' n)), fun ω => (T.ξ t ω : ℂ) * (T.g t ω s m * conj (T.g t ω (-s') n))]
    (by
      intro i
      fin_cases i
      · exact T.integrable_P ht _ _ _ _
      · exact T.integrable_P ht _ _ _ _
      · exact T.integrable_P ht _ _ _ _
      · exact T.integrable_P ht _ _ _ _
      · exact T.integrable_P ht _ _ _ _
      · exact T.integrable_R ht _ _ _ _
      · exact T.integrable_R ht _ _ _ _)
  simp only [Fin.sum_univ_seven, Matrix.cons_val] at h
  simp only [T.stationary t _ _ _ _ ht, T.stationary_ξ t _ _ _ _ ht] at h
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_)) (h.trans ?_)
  · simp only [slope, drift, stream, map_add, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_pow, map_one, map_div₀,
      Complex.conj_ofNat, map_intCast]
    push_cast; ring
  · simp only [mom, momξ, lyapunov, stream]; push_cast; ring

/-- the averaged rate of change of `⟨ξ g_s g_{s'}†⟩`, apart from the switching -/
lemma rate_ξ {t : ℝ} (ht : 0 ≤ t) (s s' : ℤˣ) (m n : ℕ) :
    ∫ ω, T.ξ t ω * (T.slope s m (t, ω) * conj (T.g t ω s' n) + T.g t ω s m * conj (T.slope s' n (t, ω))) ∂T.μ =
      -L.lyapunov (T.momξ s s') m n + (((s : ℤ) : ℂ) - ((s' : ℤ) : ℂ)) * Complex.I * (ωp / 2) * T.momξ s s' m n -
        Complex.I * γ₁ * ((-1) ^ m * T.mom (-s) s' m n - T.mom s (-s') m n * (-1) ^ n) := by
  have h := integral_lincomb (μ := T.μ)
    ![-(L.link (m + 1) : ℂ), (L.link m : ℂ), -(L.link (n + 1) : ℂ), (L.link n : ℂ),
      -((L.damping m + L.damping n : ℝ) : ℂ) + (((s : ℤ) : ℂ) - ((s' : ℤ) : ℂ)) * Complex.I * (ωp / 2),
      -(Complex.I * γ₁ * (-1) ^ m), Complex.I * γ₁ * (-1) ^ n]
    ![fun ω => (T.ξ t ω : ℂ) * (T.g t ω s (m + 1) * conj (T.g t ω s' n)), fun ω => (T.ξ t ω : ℂ) * (T.g t ω s (m - 1) * conj (T.g t ω s' n)),
      fun ω => (T.ξ t ω : ℂ) * (T.g t ω s m * conj (T.g t ω s' (n + 1))), fun ω => (T.ξ t ω : ℂ) * (T.g t ω s m * conj (T.g t ω s' (n - 1))),
      fun ω => (T.ξ t ω : ℂ) * (T.g t ω s m * conj (T.g t ω s' n)),
      fun ω => T.g t ω (-s) m * conj (T.g t ω s' n), fun ω => T.g t ω s m * conj (T.g t ω (-s') n)]
    (by
      intro i
      fin_cases i
      · exact T.integrable_R ht _ _ _ _
      · exact T.integrable_R ht _ _ _ _
      · exact T.integrable_R ht _ _ _ _
      · exact T.integrable_R ht _ _ _ _
      · exact T.integrable_R ht _ _ _ _
      · exact T.integrable_P ht _ _ _ _
      · exact T.integrable_P ht _ _ _ _)
  simp only [Fin.sum_univ_seven, Matrix.cons_val] at h
  simp only [T.stationary t _ _ _ _ ht, T.stationary_ξ t _ _ _ _ ht] at h
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_)) (h.trans ?_)
  · have hξ := T.ξ_mul_self t ω
    simp only [slope, drift, stream, map_add, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_pow, map_one, map_div₀,
      Complex.conj_ofNat, map_intCast]
    push_cast
    linear_combination (-(Complex.I * γ₁ * (-1) ^ m) * (T.g t ω (-s) m * conj (T.g t ω s' n)) +
      Complex.I * γ₁ * (-1) ^ n * (T.g t ω s m * conj (T.g t ω (-s') n))) * hξ
  · simp only [mom, momξ, lyapunov, stream]; push_cast; ring

lemma mom_inside (s s' : ℤˣ) : L.Inside (T.mom s s') := by
  intro m n h
  unfold mom
  rcases not_and_or.1 h with h | h
  · simp [T.inside 0 _ s m h]
  · simp [T.inside 0 _ s' n h]

lemma momξ_inside (s s' : ℤˣ) : L.Inside (T.momξ s s') := by
  intro m n h
  unfold momξ
  rcases not_and_or.1 h with h | h
  · simp [T.inside 0 _ s m h]
  · simp [T.inside 0 _ s' n h]

/-- the equation for the covariance of two branches -/
lemma mom_equation (hL : L.Admissible) (s s' : ℤˣ) (m n : ℕ) :
    L.lyapunov (T.mom s s') m n - (((s : ℤ) : ℂ) - ((s' : ℤ) : ℂ)) * Complex.I * (ωp / 2) * T.mom s s' m n +
      Complex.I * γ₁ * ((-1) ^ m * T.momξ (-s) s' m n - T.momξ s (-s') m n * (-1) ^ n) = if s = s' then L.source m n else 0 := by
  by_cases hin : (m : ℕ∞) < L.M ∧ (n : ℕ∞) < L.M
  · have h := T.weighted_moment hL T.weight_one s s' hin.1 hin.2
    simp only [Complex.ofReal_one, one_mul, neg_zero, Real.exp_zero, zero_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h
    rw [setIntegral_congr_fun measurableSet_Icc (fun t ht => T.rate_one ht.1 s s' m n), T.stationary 1 s s' m n zero_le_one] at h
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter, Real.volume_real_Icc, sub_zero, zero_le_one, sup_of_le_left,
      one_smul] at h
    have h2 : (if m = 0 ∧ n = 0 ∧ s = s' then ((2 * L.Q : ℝ) : ℂ) else 0) = if s = s' then L.source m n else 0 := by
      unfold source; by_cases h1 : m = 0 <;> by_cases h2 : n = 0 <;> by_cases h3 : s = s' <;> simp [h1, h2, h3]
    rw [h2] at h
    linear_combination h
  · have h1 := T.mom_inside s s'
    have h2 : L.source m n = 0 := by
      unfold source
      refine if_neg fun h => hin ?_
      have : ((0 : ℕ) : ℕ∞) < L.M := lt_of_lt_of_le (by norm_num) hL.size.1
      rw [h.1, h.2]; exact ⟨this, this⟩
    have lk : ∀ {k : ℕ}, ¬ (k : ℕ∞) < L.M → L.link k = 0 ∧ L.link (k + 1) = 0 := fun {k} hk => by
      constructor
      · unfold link; exact if_neg hk
      · unfold link; refine if_neg fun h => hk (lt_of_le_of_lt ?_ h); exact_mod_cast Nat.le_succ k
    have hz : L.lyapunov (T.mom s s') m n = 0 := by
      unfold lyapunov stream
      rw [h1 m n hin]
      rcases not_and_or.1 hin with h | h
      · rw [(lk h).1, (lk h).2]; beta_reduce; rw [h1 m (n + 1) (fun h' => h h'.1), h1 m (n - 1) (fun h' => h h'.1)]; simp
      · rw [(lk h).1, (lk h).2]; beta_reduce; rw [h1 (m + 1) n (fun h' => h h'.2), h1 (m - 1) n (fun h' => h h'.2)]; simp
    rw [hz, h1 m n hin, T.momξ_inside _ _ m n hin, T.momξ_inside _ _ m n hin, h2]; simp

/-- the equation for the noise-weighted cross-covariance -/
lemma momξ_equation (hL : L.Admissible) (hr : 0 ≤ r) (m n : ℕ) :
    L.lyapunov (T.momξ 1 (-1)) m n + (r - Complex.I * ωp) * T.momξ 1 (-1) m n +
      Complex.I * γ₁ * ((-1) ^ m * T.mom (-1) (-1) m n - T.mom 1 1 m n * (-1) ^ n) = 0 := by
  by_cases hin : (m : ℕ∞) < L.M ∧ (n : ℕ∞) < L.M
  · have h := T.weighted_moment hL T.weight_ξ 1 (-1) hin.1 hin.2
    have hne : ¬ (m = 0 ∧ n = 0 ∧ (1 : ℤˣ) = -1) := fun h => by have := h.2.2; revert this; decide
    rw [if_neg hne, mul_zero, add_zero, T.stationary_ξ 1 1 (-1) m n zero_le_one] at h
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1, (Real.exp (-r * (1 - t)) : ℂ) *
        ∫ ω, T.ξ t ω * (T.slope 1 m (t, ω) * conj (T.g t ω (-1) n) + T.g t ω 1 m * conj (T.slope (-1) n (t, ω))) ∂T.μ =
        (Real.exp (-r * (1 - t)) : ℂ) * (-L.lyapunov (T.momξ 1 (-1)) m n + Complex.I * ωp * T.momξ 1 (-1) m n -
          Complex.I * γ₁ * ((-1) ^ m * T.mom (-1) (-1) m n - T.mom 1 1 m n * (-1) ^ n)) := fun t ht => by
      rw [T.rate_ξ ht.1]; congr 1
      simp only [neg_neg]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Icc h1, integral_mul_const] at h
    set c := -L.lyapunov (T.momξ 1 (-1)) m n + Complex.I * ωp * T.momξ 1 (-1) m n -
          Complex.I * γ₁ * ((-1) ^ m * T.mom (-1) (-1) m n - T.mom 1 1 m n * (-1) ^ n) with hc
    set w : ℝ := ∫ t in Icc (0 : ℝ) 1, Real.exp (-r * (1 - t)) with hw
    have hwc : ∫ t in Icc (0 : ℝ) 1, (Real.exp (-r * (1 - t)) : ℂ) = (w : ℂ) := integral_ofReal
    have hw0 : 0 < w := by
      have h2 : Real.exp (-r) ≤ w := by
        have h3 : ∫ t in Icc (0 : ℝ) 1, Real.exp (-r) ≤ w := by
          refine setIntegral_mono_on (by simp) (Continuous.integrableOn_Icc (by fun_prop)) measurableSet_Icc fun t ht => ?_
          exact Real.exp_le_exp.2 (by nlinarith [ht.1, ht.2])
        simpa using h3
      exact lt_of_lt_of_le (Real.exp_pos _) h2
    have hrw : r * w = 1 - Real.exp (-r) := by
      have h2 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => Real.exp (-r * (1 - t))) (r * Real.exp (-r * (1 - t))) t := fun t _ => by
        have h3 : HasDerivAt (fun t : ℝ => -r * (1 - t)) r t := by
          have := ((hasDerivAt_id t).const_sub 1).const_mul (-r)
          simpa using this
        convert h3.exp using 1; ring
      have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt h2 (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at h4
      rw [hw]; simpa using h4
    rw [hwc] at h
    have h5 : T.momξ 1 (-1) m n = (Real.exp (-r) : ℂ) * T.momξ 1 (-1) m n + w * c := h
    have h6 : (w : ℂ) * (r * T.momξ 1 (-1) m n - c) = 0 := by
      have h7 : (r : ℂ) * w = 1 - (Real.exp (-r) : ℂ) := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hrw
      linear_combination h5 + T.momξ 1 (-1) m n * h7
    have h8 := (mul_eq_zero.1 h6).resolve_left (by exact_mod_cast hw0.ne')
    rw [hc] at h8
    linear_combination h8
  · have h1 := T.momξ_inside 1 (-1)
    have lk : ∀ {k : ℕ}, ¬ (k : ℕ∞) < L.M → L.link k = 0 ∧ L.link (k + 1) = 0 := fun {k} hk => by
      constructor
      · unfold link; exact if_neg hk
      · unfold link; refine if_neg fun h => hk (lt_of_le_of_lt ?_ h); exact_mod_cast Nat.le_succ k
    have hz : L.lyapunov (T.momξ 1 (-1)) m n = 0 := by
      unfold lyapunov stream
      rw [h1 m n hin]
      rcases not_and_or.1 hin with h | h
      · rw [(lk h).1, (lk h).2]; beta_reduce; rw [h1 m (n + 1) (fun h' => h h'.1), h1 m (n - 1) (fun h' => h h'.1)]; simp
      · rw [(lk h).1, (lk h).2]; beta_reduce; rw [h1 (m + 1) n (fun h' => h h'.2), h1 (m - 1) n (fun h' => h h'.2)]; simp
    rw [hz, h1 m n hin, T.mom_inside _ _ m n hin, T.mom_inside _ _ m n hin]; simp

/-! ### Finite energy -/

lemma summable_variance (s : ℤˣ) : Summable fun m => ∫ ω, ‖T.g 0 ω s m‖ ^ 2 ∂T.μ := by
  have h := T.finite_energy s
  rw [lintegral_tsum fun m => ((T.measurable_g_time 0 s m).enorm.pow_const 2).aemeasurable] at h
  refine (ENNReal.summable_toReal h.ne).congr fun m => ?_
  rw [toReal_lintegral_sq (T.measurable_g_time 0 s m).aestronglyMeasurable]

lemma sqSummable_of_le {X : ℕ → ℕ → ℂ} {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b) (ha0 : ∀ m, 0 ≤ a m) (hb0 : ∀ m, 0 ≤ b m)
    (h : ∀ m n, ‖X m n‖ ^ 2 ≤ a m * b n) : SqSummable X :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => h x.1 x.2) (ha.mul_of_nonneg hb ha0 hb0)

lemma sqSummable_mom (s s' : ℤˣ) : SqSummable (T.mom s s') :=
  sqSummable_of_le (T.summable_variance s) (T.summable_variance s') (fun _ => integral_nonneg fun _ => by positivity)
    (fun _ => integral_nonneg fun _ => by positivity) fun m n => by
      simpa [mom] using norm_integral_mul_conj_sq_le (T.memLp_g le_rfl s m) (T.memLp_g le_rfl s' n) (w := fun _ => 1) (fun _ => by simp)

lemma sqSummable_momξ (s s' : ℤˣ) : SqSummable (T.momξ s s') :=
  sqSummable_of_le (T.summable_variance s) (T.summable_variance s') (fun _ => integral_nonneg fun _ => by positivity)
    (fun _ => integral_nonneg fun _ => by positivity) fun m n =>
      norm_integral_mul_conj_sq_le (T.memLp_g le_rfl s m) (T.memLp_g le_rfl s' n) (T.abs_ξ 0)

lemma mom_conj (s s' : ℤˣ) (m n : ℕ) : conj (T.mom s s' m n) = T.mom s' s n m := by
  unfold mom; rw [← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [map_mul, Complex.conj_conj]; ring)

lemma momξ_conj (s s' : ℤˣ) (m n : ℕ) : conj (T.momξ s s' m n) = T.momξ s' s n m := by
  unfold momξ; rw [← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring)

lemma mom_diag (s : ℤˣ) (m : ℕ) : T.mom s s m m = ((∫ ω, ‖T.g 0 ω s m‖ ^ 2 ∂T.μ : ℝ) : ℂ) := by
  unfold mom; rw [← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq])

lemma isCovariance (s : ℤˣ) : L.IsCovariance (T.mom s s) := by
  refine ⟨⟨?_, fun x => ?_⟩, ?_, T.mom_inside s s⟩
  · ext m n
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def]
    exact T.mom_conj s s n m
  · have hterm : ∀ i j, star (x i) * (Matrix.of (T.mom s s)) i j * x j =
        ∫ ω, star (x i) * (T.g 0 ω s i * conj (T.g 0 ω s j)) * x j ∂T.μ := by
      intro i j
      rw [integral_mul_const, integral_const_mul]; rfl
    have hint : ∀ i j, Integrable (fun ω => star (x i) * (T.g 0 ω s i * conj (T.g 0 ω s j)) * x j) T.μ :=
      fun i j => ((T.integrable_P le_rfl s s i j).const_mul _).mul_const _
    have hsum : (x.sum fun i xi => x.sum fun j xj => star xi * (Matrix.of (T.mom s s)) i j * xj) =
        ((∫ ω, ‖∑ i ∈ x.support, star (x i) * T.g 0 ω s i‖ ^ 2 ∂T.μ : ℝ) : ℂ) := by
      simp only [Finsupp.sum, hterm]
      rw [← integral_complex_ofReal, Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hint i j).symm,
        ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [RCLike.star_def, map_mul, Complex.conj_conj]; ring
    rw [hsum]
    exact_mod_cast integral_nonneg fun ω => by positivity
  · refine (T.summable_variance s).congr fun m => ?_
    rw [T.mom_diag, Complex.ofReal_re]

lemma mom_offdiag (s : ℤˣ) (m n : ℕ) : ‖T.mom s s m n‖ ≤ ((T.mom s s m m).re + (T.mom s s n n).re) / 2 := by
  have h := norm_integral_mul_conj_sq_le (T.memLp_g le_rfl s m) (T.memLp_g le_rfl s n) (w := fun _ => 1) (fun _ => by simp)
  simp only [Complex.ofReal_one, one_mul] at h
  rw [T.mom_diag, T.mom_diag, Complex.ofReal_re, Complex.ofReal_re]
  set a := ∫ ω, ‖T.g 0 ω s m‖ ^ 2 ∂T.μ
  set b := ∫ ω, ‖T.g 0 ω s n‖ ^ 2 ∂T.μ
  have ha : 0 ≤ a := integral_nonneg fun _ => by positivity
  have hb : 0 ≤ b := integral_nonneg fun _ => by positivity
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  change ‖T.mom s s m n‖ ^ 2 ≤ a * b at h
  nlinarith [sq_nonneg (a - b)]

end TwoMode

/-- **Theorem 3.3 (1).** The covariances `C₊`, `C₋` and `K` of a stationary solution of finite energy satisfy the closed system. -/
theorem shapiroLoginov_closure (hL : L.Admissible) (hr : 0 ≤ r) (T : L.TwoMode γ₁ r ωp) :
    L.IsCovariance (T.covariance 1) ∧ (∀ m n, T.covariance (-1) m n = T.covariance 1 n m) ∧
    L.ShapiroLoginov γ₁ r ωp (T.covariance 1) T.cross ∧
    (∀ m n, T.cross n m = -T.cross m n) ∧
    (∀ m, (-1) ^ m * conj (T.cross m m) + T.cross m m * (-1) ^ m = 0) ∧
    Summable (fun m : ℕ => L.nu * (m : ℝ) ^ L.p * (T.covariance 1 m m).re) ∧
    ∑' m : ℕ, L.nu * (m : ℝ) ^ L.p * (T.covariance 1 m m).re + L.gamma * ∑' m, (T.covariance 1 m m).re = L.Q ∧
    (ωp = 0 → (∀ m n, conj (T.covariance 1 m n) = T.covariance 1 m n) ∧ (∀ m n, conj (T.cross m n) = T.cross m n) ∧
      ∀ m n, -((-1) ^ m * conj (T.cross n m) + T.cross m n * (-1) ^ n) = (-1) ^ m * T.cross m n - T.cross m n * (-1) ^ n) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have defC : ∀ s, T.covariance s = T.mom s s := fun s => rfl
  have defK : ∀ m n, T.cross m n = Complex.I * T.momξ 1 (-1) m n := fun m n => rfl
  set A := T.mom 1 1 with hA
  set B := T.mom (-1) (-1) with hB
  set J := T.momξ 1 (-1) with hJ
  have hAh : ∀ m n, A n m = conj (A m n) := fun m n => (T.mom_conj 1 1 m n).symm
  have hBh : ∀ m n, B n m = conj (B m n) := fun m n => (T.mom_conj (-1) (-1) m n).symm
  have hJc : ∀ m n, T.momξ (-1) 1 m n = conj (J n m) := fun m n => (T.momξ_conj 1 (-1) n m).symm
  have eA : ∀ m n, L.lyapunov A m n + Complex.I * γ₁ * ((-1) ^ m * conj (J n m) - J m n * (-1) ^ n) = L.source m n := fun m n => by
    have h := T.mom_equation hL 1 1 m n
    rw [if_pos rfl, sub_self, hJc] at h
    linear_combination h
  have eB : ∀ m n, L.lyapunov B m n + Complex.I * γ₁ * ((-1) ^ m * J m n - conj (J n m) * (-1) ^ n) = L.source m n := fun m n => by
    have h := T.mom_equation hL (-1) (-1) m n
    rw [if_pos rfl, sub_self, neg_neg, hJc] at h
    linear_combination h
  have eJ : ∀ m n, L.lyapunov J m n + (r - Complex.I * ωp) * J m n + Complex.I * γ₁ * ((-1) ^ m * B m n - A m n * (-1) ^ n) = 0 :=
    T.momξ_equation hL hr
  have iA : L.Inside A := T.mom_inside 1 1
  have iB : L.Inside B := T.mom_inside (-1) (-1)
  have iJ : L.Inside J := T.momξ_inside 1 (-1)
  have sA := T.sqSummable_mom 1 1
  have sB := T.sqSummable_mom (-1) (-1)
  have sJ := T.sqSummable_momξ 1 (-1)
  have swapI : ∀ {X : ℕ → ℕ → ℂ}, L.Inside X → L.Inside fun m n => X n m := fun hX m n h => hX n m fun h' => h ⟨h'.2, h'.1⟩
  have subI : ∀ {X Y : ℕ → ℕ → ℂ}, L.Inside X → L.Inside Y → L.Inside fun m n => X m n - Y m n := fun hX hY m n h => by
    simp only; rw [hX m n h, hY m n h, sub_zero]
  have lsub : ∀ (X Y : ℕ → ℕ → ℂ) m n, L.lyapunov (fun m n => X m n - Y n m) m n = L.lyapunov X m n - L.lyapunov Y n m := fun X Y m n => by
    unfold lyapunov stream; push_cast; ring
  have ladd : ∀ (X Y : ℕ → ℕ → ℂ) m n, L.lyapunov (fun m n => X m n + Y n m) m n = L.lyapunov X m n + L.lyapunov Y n m := fun X Y m n => by
    unfold lyapunov stream; push_cast; ring
  have hsrc : ∀ m n, L.source n m = L.source m n := fun m n => by unfold source; simp only [and_comm]
  -- the transposed solution with exchanged branches solves the same equations
  obtain ⟨z1, -, z3⟩ := triple_zero (γ₁ := γ₁) (ωp := ωp) hL hr (A := fun m n => A m n - B n m) (B := fun m n => B m n - A n m)
    (J := fun m n => J m n + J n m) (subI iA (swapI iB)) (subI iB (swapI iA))
    (fun m n h => by simp only; rw [iJ m n h, iJ n m fun h' => h ⟨h'.2, h'.1⟩, add_zero]) (sA.sub sB.swap) (sB.sub sA.swap) (sJ.add sJ.swap)
    (fun m n => by simp only [map_sub]; rw [hAh m n, hBh n m]) (fun m n => by simp only [map_sub]; rw [hBh m n, hAh n m])
    (fun m n => by
      rw [lsub]; simp only [map_add]
      linear_combination eA m n - eB n m - hsrc m n)
    (fun m n => by
      rw [lsub]; simp only [map_add]
      linear_combination eB m n - eA n m - hsrc m n)
    (fun m n => by
      rw [ladd]
      linear_combination eJ m n + eJ n m)
  have hBA : ∀ m n, B m n = A n m := fun m n => by
    have := congrFun (congrFun z1 n) m
    simp only [Pi.zero_apply] at this
    linear_combination -this
  have hJs : ∀ m n, J n m = -J m n := fun m n => by
    have := congrFun (congrFun z3 m) n
    simp only [Pi.zero_apply] at this
    linear_combination this
  have hK : ∀ m n, T.cross n m = -T.cross m n := fun m n => by rw [defK, defK, hJs m n]; ring
  have hSL : L.ShapiroLoginov γ₁ r ωp A T.cross := by
    constructor
    · intro m n
      rw [defK, defK, map_mul, Complex.conj_I]
      linear_combination eA m n
    · intro m n
      have h1 := eJ m n
      rw [hBA] at h1
      have h2 : L.lyapunov T.cross m n = Complex.I * L.lyapunov J m n := by
        unfold lyapunov stream; simp only [defK]; ring
      rw [h2, defK]
      linear_combination Complex.I * h1 - γ₁ * ((-1) ^ m * A n m - A m n * (-1) ^ n) * hI
  have hdiagK : ∀ m, T.cross m m = 0 := fun m => by
    have := hK m m
    exact self_eq_neg.1 this
  have hcov := T.isCovariance 1
  have hbud := budget hL (C := A) (fun m => by rw [hA, T.mom_diag, Complex.ofReal_re]; exact integral_nonneg fun _ => by positivity)
    hcov.finite_trace hAh (T.mom_offdiag 1) (fun m => by
      have := hSL.1 m m
      rw [hdiagK] at this
      simpa using this)
  have hγs := hcov.finite_trace.mul_left L.gamma
  have hνs : Summable fun m : ℕ => L.nu * (m : ℝ) ^ L.p * (A m m).re := (hbud.summable.sub hγs).congr fun m => by unfold damping; ring
  refine ⟨hcov, fun m n => hBA m n, hSL, hK, fun m => by rw [hdiagK]; simp, hνs, ?_, fun hω0 => ?_⟩
  · change ∑' m : ℕ, L.nu * (m : ℝ) ^ L.p * (A m m).re + L.gamma * ∑' m, (A m m).re = L.Q
    rw [← tsum_mul_left, ← hνs.tsum_add hγs, ← hbud.tsum_eq]
    exact tsum_congr fun m => by unfold damping; ring
  · have sK : SqSummable T.cross := by
      have := sJ.const_mul Complex.I
      exact this
    have iK : L.Inside T.cross := fun m n h => by rw [defK, iJ m n h, mul_zero]
    have nc : ∀ {X : ℕ → ℕ → ℂ}, SqSummable X → SqSummable fun m n => conj (X m n) := fun hX => by
      refine Summable.congr hX fun x => ?_
      rw [RCLike.norm_conj]
    have lconj : ∀ (X : ℕ → ℕ → ℂ) m n, L.lyapunov (fun m n => conj (X m n)) m n = conj (L.lyapunov X m n) := fun X m n => by
      unfold lyapunov stream
      simp only [map_add, map_sub, map_mul, Complex.conj_ofReal]
    have at_zero : ∀ (K : ℕ → ℕ → ℂ) (w : ℝ), w = 0 → L.ShapiroLoginov γ₁ r w A K → L.ShapiroLoginov γ₁ r 0 A K := by
      rintro K _ rfl h; exact h
    have hsl2 := at_zero _ _ hω0 hSL
    have hconjSL : L.ShapiroLoginov γ₁ r 0 (fun m n => conj (A m n)) (fun m n => conj (T.cross m n)) := by
      constructor
      · intro m n
        have h1 := congrArg conj (hsl2.1 m n)
        have h2 : conj (L.source m n) = L.source m n := by unfold source; split_ifs <;> [exact Complex.conj_ofReal _; exact map_zero _]
        rw [h2] at h1
        rw [lconj]
        simp only [map_sub, map_mul, map_add, map_pow, map_neg, map_one, Complex.conj_ofReal, Complex.conj_conj] at h1 ⊢
        exact h1
      · intro m n
        have h1 := congrArg conj (hsl2.2 m n)
        rw [lconj]
        simp only [map_sub, map_mul, map_add, map_pow, map_neg, map_one, Complex.conj_ofReal, Complex.ofReal_zero, mul_zero, map_zero] at h1 ⊢
        exact h1
    have iA' : L.Inside fun m n => conj (A m n) := fun m n h => by simp only; rw [iA m n h, map_zero]
    have iK' : L.Inside fun m n => conj (T.cross m n) := fun m n h => by simp only; rw [iK m n h, map_zero]
    have sA' : SqSummable fun m n => conj (A m n) := nc sA
    have sK' : SqSummable fun m n => conj (T.cross m n) := nc sK
    have hAh' : ∀ m n, (fun m n => conj (A m n)) n m = conj ((fun m n => conj (A m n)) m n) := fun m n => by simp only; rw [hAh m n]
    generalize T.cross = K at *
    obtain ⟨u1, u2⟩ := shapiroLoginov_unique (C := A) (C' := fun m n => conj (A m n)) (K := K) (K' := fun m n => conj (K m n)) hL hr
      ⟨iA, hAh, sA⟩ ⟨iA', hAh', sA'⟩ ⟨iK, sK⟩ ⟨iK', sK'⟩ hsl2 hconjSL
    have r1 : ∀ m n, conj (A m n) = A m n := fun m n => (congrFun (congrFun u1 m) n).symm
    have r2 : ∀ m n, conj (K m n) = K m n := fun m n => (congrFun (congrFun u2 m) n).symm
    refine ⟨r1, r2, fun m n => ?_⟩
    rw [r2, hK m n]; ring

/-- **Theorem 3.3, uniqueness of `C₊`, `C₋` and `K`.** For `r ≥ 0` two solutions of the two-mode system with the same admissible constants, stationary second
moments and finite energy have the same covariance of each branch and the same cross-covariance weighted with the switching process.
They may live on different probability spaces. -/
theorem second_moments_unique (hL : L.Admissible) (hr : 0 ≤ r) (T T' : L.TwoMode γ₁ r ωp) :
    (∀ s, T.covariance s = T'.covariance s) ∧ T.cross = T'.cross := by
  obtain ⟨-, h1, h2, -⟩ := shapiroLoginov_closure hL hr T
  obtain ⟨-, h1', h2', -⟩ := shapiroLoginov_closure hL hr T'
  have inside (S : L.TwoMode γ₁ r ωp) : L.Inside S.cross := fun m n h => by
    change Complex.I * S.momξ 1 (-1) m n = 0
    rw [S.momξ_inside 1 (-1) m n h, mul_zero]
  obtain ⟨e1, e2⟩ := shapiroLoginov_unique hL hr
    ⟨T.mom_inside 1 1, fun m n => (T.mom_conj 1 1 m n).symm, T.sqSummable_mom 1 1⟩
    ⟨T'.mom_inside 1 1, fun m n => (T'.mom_conj 1 1 m n).symm, T'.sqSummable_mom 1 1⟩
    ⟨inside T, (T.sqSummable_momξ 1 (-1)).const_mul Complex.I⟩ ⟨inside T', (T'.sqSummable_momξ 1 (-1)).const_mul Complex.I⟩ h2 h2'
  have e : T.covariance 1 = T'.covariance 1 := e1
  refine ⟨fun s => ?_, e2⟩
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact e
  · ext m n; rw [h1, h1', e]

end Ladder

end PlasmaEchoes
