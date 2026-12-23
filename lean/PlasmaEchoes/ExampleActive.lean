-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Example
public import PlasmaEchoes.Partition

@[expose] public section

/-!
# The hypotheses of Theorems 3.1 and 3.4 hold together, with a bracket that is not zero

The solution of `example_tail` with one more pair of modes `±(0, 1, 0)` on shell `0`, which the force holds. These modes have
`k_∥ = 0`, so they do not reach shell `1`, but the potential `2 cos x` advects them.
-/

namespace PlasmaEchoes

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Plasma

private def activeBump (k : Mode) : ℂ :=
  if k = (0, 1, 0) ∨ k = (0, -1, 0) then 1 else 0

private noncomputable def activeField (m : ℕ) (k : Mode) : ℂ :=
  pair ladder m k + if m = 0 then activeBump k else 0

private lemma activeBump_real (k : Mode) :
    activeBump (-k) = conj (activeBump k) := by
  classical
  have hn :
      (-k = (0, 1, 0) ∨ -k = (0, -1, 0)) ↔
        (k = (0, 1, 0) ∨ k = (0, -1, 0)) := by
    rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg]
    change (k = (0, -1, 0) ∨ k = (0, 1, 0)) ↔
      (k = (0, 1, 0) ∨ k = (0, -1, 0))
    exact or_comm
  simp only [activeBump, hn]
  split_ifs <;> simp

private lemma activeBump_finite : activeBump.support.Finite := by
  classical
  have hs : ({(0, 1, 0), (0, -1, 0)} : Set Mode).Finite := by
    simp
  refine hs.subset ?_
  intro k hk
  by_contra h
  have h' : ¬(k = (0, 1, 0) ∨ k = (0, -1, 0)) := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h
  exact hk (by simp [activeBump, h'])

private lemma activeField_real (m : ℕ) (k : Mode) :
    activeField m (-k) = conj (activeField m k) := by
  by_cases hm : m = 0
  · simp [activeField, hm, pair_real, activeBump_real]
  · simp [activeField, hm, pair_real]

private lemma activeField_finite (m : ℕ) :
    (activeField m).support.Finite := by
  classical
  refine ((pair_finite ladder m).union activeBump_finite).subset ?_
  intro k hk
  by_contra h
  have hp : pair ladder m k = 0 := by
    by_contra hp
    exact h (Or.inl hp)
  have hb : activeBump k = 0 := by
    by_contra hb
    exact h (Or.inr hb)
  exact hk (by simp [activeField, hp, hb])

private lemma activeField_of_pos {m : ℕ} (hm : 0 < m) (k : Mode) :
    activeField m k = pair ladder m k := by
  simp [activeField, ne_of_gt hm]

private lemma activeField_of_parallel (m : ℕ) (k : Mode)
    (hk : unitPlasma.kpar k ≠ 0) :
    activeField m k = pair ladder m k := by
  have hb : activeBump k = 0 := by
    unfold activeBump
    split_ifs with h
    · rcases h with rfl | rfl <;> norm_num [unit_kpar] at hk
    · rfl
  simp [activeField, hb]

private noncomputable def activeSolution : unitPlasma.Stationary 1 :=
  steady unitPlasma rfl 1 wave activeField wave_real activeField_real
    wave_finite activeField_finite

private lemma active_drift {m : ℕ} (hm : 0 < m) (k : Mode) :
    unitPlasma.drift 1 wave activeField 0 m k =
      unitPlasma.drift 1 wave (pair ladder) 0 m k := by
  have hcur : activeField m = pair ladder m :=
    funext (activeField_of_pos hm)
  have hnext : activeField (m + 1) = pair ladder (m + 1) :=
    funext (activeField_of_pos (Nat.succ_pos m))
  by_cases hk : unitPlasma.kpar k = 0
  · simp [drift, hcur, hnext, hk]
  · simp only [drift, hcur, hnext,
      activeField_of_parallel (m - 1) k hk,
      activeField_of_parallel 0 k hk]

private lemma active_forced : activeSolution.ForcedUpTo 0 := by
  have hpair : (pairSolution 1 ladder).ForcedUpTo 0 :=
    forcedUpTo_pair (fun n hn => ladder_steady n hn)
  intro m hm t ω k
  change -unitPlasma.drift 1 wave activeField 0 m k = 0 ∧ (0 : ℂ) = 0
  constructor
  · rw [active_drift hm k]
    exact (hpair m hm t () k).1
  · rfl

private lemma active_advection :
    unitPlasma.advection wave (activeField 0) (1, 1, 0) = -1 := by
  classical
  have hzero :
      ∀ p ∉ ({(1, 0, 0), (-1, 0, 0)} : Finset Mode),
        (unitPlasma.coupling p ((1, 1, 0) - p) : ℂ) *
          wave p * activeField 0 ((1, 1, 0) - p) = 0 := by
    intro p hp
    have hw : wave p = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      simp [wave, hp]
    simp [hw]
  rw [advection, tsum_eq_sum (s := ({(1, 0, 0), (-1, 0, 0)} : Finset Mode)) hzero]
  norm_num [wave, activeField, activeBump, pair, k₁, coupling,
    unit_kx, unit_ky]

private lemma active_flux (m : ℕ) :
    unitPlasma.flux activeSolution.μ (activeSolution.g 0) m =
      unitPlasma.flux (pairSolution 1 ladder).μ
        ((pairSolution 1 ladder).g 0) m := by
  change unitPlasma.flux (Measure.dirac ()) (fun _ : Unit => activeField) m =
    unitPlasma.flux (Measure.dirac ()) (fun _ : Unit => pair ladder) m
  unfold flux
  apply tsum_congr
  intro k
  by_cases hk : unitPlasma.kpar k = 0
  · simp [fluxMode, hk]
  · simp only [fluxMode, activeField_of_parallel m k hk,
      activeField_of_parallel (m + 1) k hk]

private lemma active_parallelVariance (m : ℕ) :
    unitPlasma.parallelVariance activeSolution.μ (activeSolution.g 0) m =
      unitPlasma.parallelVariance (pairSolution 1 ladder).μ
        ((pairSolution 1 ladder).g 0) m := by
  change unitPlasma.parallelVariance (Measure.dirac ())
      (fun _ : Unit => activeField) m =
    unitPlasma.parallelVariance (Measure.dirac ())
      (fun _ : Unit => pair ladder) m
  unfold parallelVariance
  apply tsum_congr
  intro k
  change
    ENNReal.ofReal |unitPlasma.kpar k| *
        (∫⁻ _ : Unit, ‖activeField m k‖ₑ ^ 2 ∂(Measure.dirac ())) =
      ENNReal.ofReal |unitPlasma.kpar k| *
        (∫⁻ _ : Unit, ‖pair ladder m k‖ₑ ^ 2 ∂(Measure.dirac ()))
  by_cases hk : unitPlasma.kpar k = 0
  · simp only [hk, abs_zero, ENNReal.ofReal_zero, zero_mul]
  · rw [activeField_of_parallel m k hk]

private lemma active_variance_finite (m : ℕ) :
    unitPlasma.parallelVariance activeSolution.μ (activeSolution.g 0) m < ∞ := by
  rw [active_parallelVariance, parallelVariance_pair]
  finiteness

private lemma active_flux_zero_pos :
    0 < unitPlasma.flux activeSolution.μ (activeSolution.g 0) 0 := by
  rw [active_flux, flux_pair, ladder_flux]
  have h0 := amp_pos 0
  have h1 := amp_pos 1
  norm_num <;> positivity

private lemma active_channel_pos :
    0 < unitPlasma.channel activeSolution.μ (activeSolution.g 0) 1 0 := by
  have hfin :
      unitPlasma.parallelVariance activeSolution.μ (activeSolution.g 0) 0 +
        unitPlasma.parallelVariance activeSolution.μ (activeSolution.g 0) (0 + 1) < ∞ :=
    ENNReal.add_lt_top.2
      ⟨active_variance_finite 0, active_variance_finite (0 + 1)⟩
  obtain ⟨_, _, _, hflux⟩ :=
    unitPlasma.flux_eq_channel_sub
      (μ := activeSolution.μ) (u := activeSolution.g 0)
      (fun m k => activeSolution.measurable_g_zero m k) 0 hfin
  apply bot_lt_iff_ne_bot.mpr
  intro hz
  have hp := active_flux_zero_pos
  rw [hflux, hz] at hp
  have hzero : (⊥ : ℝ≥0∞).toReal = 0 := by simp
  rw [hzero] at hp
  have hn :
      0 ≤ (unitPlasma.channel activeSolution.μ
        (activeSolution.g 0) (-1) 0).toReal :=
    ENNReal.toReal_nonneg
  linarith

private lemma active_injection_summable (n : ℕ) :
    Summable (activeSolution.injectionMode 0 n) := by
  classical
  refine summable_of_ne_finset_zero
    (s := (activeField_finite n).toFinset) ?_
  intro k hk
  have hg : activeField n k = 0 := by
    simpa using hk
  have hg' : ∀ t ω, activeSolution.g t ω n k = 0 := by
    intro t ω
    exact hg
  simp [Stationary.injectionMode, hg']

private lemma active_shellVariance {m : ℕ} (hm : 0 < m) :
    shellVariance activeSolution.μ (activeSolution.g 0) m =
      shellVariance (pairSolution 1 ladder).μ
        ((pairSolution 1 ladder).g 0) m := by
  change
    (∑' k, ∫ _ : Unit, ‖activeField m k‖ ^ 2 ∂(Measure.dirac ())) =
      ∑' k, ∫ _ : Unit, ‖pair ladder m k‖ ^ 2 ∂(Measure.dirac ())
  simp only [activeField_of_pos hm]

private lemma active_heating_eq {m : ℕ} (hm : 0 < m) :
    unitPlasma.heating activeSolution.μ (activeSolution.g 0) 1 m =
      unitPlasma.heating (pairSolution 1 ladder).μ
        ((pairSolution 1 ladder).g 0) 1 m := by
  unfold heating
  rw [active_shellVariance hm]

private lemma active_perpLoss_eq {m : ℕ} (hm : 0 < m) :
    unitPlasma.perpLoss activeSolution.μ (activeSolution.g 0) m =
      unitPlasma.perpLoss (pairSolution 1 ladder).μ
        ((pairSolution 1 ladder).g 0) m := by
  change unitPlasma.perpLoss (Measure.dirac ())
      (fun _ : Unit => activeField) m =
    unitPlasma.perpLoss (Measure.dirac ())
      (fun _ : Unit => pair ladder) m
  unfold perpLoss
  simp only [activeField_of_pos hm]

private lemma active_ladder_one_norm_pos : 0 < ‖ladder 1‖ := by
  simpa [ladder, norm_mul, Real.norm_eq_abs, abs_of_pos (amp_pos 1)]
    using amp_pos 1

private lemma active_heating_one_pos :
    0 < unitPlasma.heating activeSolution.μ (activeSolution.g 0) 1 1 := by
  rw [active_heating_eq (m := 1) (by decide), heating, shellVariance_pair]
  have hν : unitPlasma.nuM 1 1 = 1 := by
    norm_num [nuM, unitPlasma]
  rw [hν, one_mul]
  have hn := active_ladder_one_norm_pos
  positivity

private lemma active_perpLoss_one_pos :
    0 < unitPlasma.perpLoss activeSolution.μ (activeSolution.g 0) 1 := by
  rw [active_perpLoss_eq (m := 1) (by decide), perpLoss_pair]
  have hn := active_ladder_one_norm_pos
  positivity

private lemma active_weightedPerpLoss (m : ℕ) :
    activeSolution.weightedPerpLoss m =
      unitPlasma.perpLoss activeSolution.μ (activeSolution.g 0) m := by
  have hw : ∀ k, unitPlasma.weight m k = 1 := by
    intro k
    simp [weight, tauAt, unitPlasma]
  have hμ : unitPlasma.muPerp = 1 := rfl
  simp only [Stationary.weightedPerpLoss, hw, perpLoss, hμ, one_mul]

private lemma partition_tsum_pos {f : ℕ → ℝ} (hf : Summable f)
    (hnonneg : ∀ i, 0 ≤ f i) {n : ℕ} (hn : 0 < f n) :
    0 < ∑' i, f i := by
  have hle : (∑ i ∈ ({n} : Finset ℕ), f i) ≤ ∑' i, f i := by
    apply_rules [Summable.sum_le_tsum] <;> aesop
  exact hn.trans_le (by simpa only [Finset.sum_singleton] using hle)

/-- The zero-noise forcing structure and upper-flux limit. -/
private lemma active_upper_and_forcing :
    ∃ _ : activeSolution.Forcing 0, activeSolution.NoUpperFlux := by
  classical
  have hup : activeSolution.NoUpperFlux := by
    change Tendsto
      (fun m => unitPlasma.flux activeSolution.μ (activeSolution.g 0) m)
      atTop (𝓝 0)
    simp only [active_flux, flux_pair, ladder_flux]
    have hfac :
        Tendsto (fun m : ℕ => (m.factorial : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop
    have hlim :
        Tendsto
          (fun m : ℕ => (2 * Real.exp 1 ^ 2) / (m.factorial : ℝ))
          atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hfac
    refine squeeze_zero (fun m => ?_) (fun m => ?_) hlim
    · have h0 := (amp_pos m).le
      have h1 := (amp_pos (m + 1)).le
      positivity
    · have hprod :
          amp m * amp (m + 1) ≤ Real.exp 1 * Real.exp 1 :=
        mul_le_mul (amp_le m) (amp_le (m + 1))
          (amp_pos (m + 1)).le (Real.exp_pos 1).le
      calc
        2 * (amp m * amp (m + 1) / (m.factorial : ℝ)) ≤
            2 * (Real.exp 1 * Real.exp 1 / (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hprod (Nat.cast_nonneg _))
            (by norm_num)
        _ = (2 * Real.exp 1 ^ 2) / (m.factorial : ℝ) := by ring
  exact ⟨{
    𝓕 := fun _ => ⊥
    𝓕_mono := fun _ _ _ => le_rfl
    𝓕_le := fun _ => bot_le
    adapted_φ := fun _ _ => measurable_const
    adapted_g := fun _ _ _ => measurable_const
    adapted_f := fun _ _ _ => measurable_const
    adapted_W := fun _ _ _ => measurable_const
    noise_indep := by
      intro t u ht htu
      change ProbabilityTheory.Indep
        (MeasurableSpace.comap
          (fun _ : Unit => fun _ : ℕ × Mode => (0 : ℂ) - 0)
          inferInstance)
        ⊥ (Measure.dirac ())
      rw [MeasurableSpace.comap_const]
      exact ProbabilityTheory.indep_bot_left _
    noise_memLp := by
      intro t u m k ht htu
      change MemLp (fun _ : Unit => (0 : ℂ) - 0) 2 (Measure.dirac ())
      refine memLp_two_of_lintegral measurable_const.aestronglyMeasurable ?_
      simp
    noise_mean := by
      intro t u m k ht htu
      change (∫ _ : Unit, (0 : ℂ) - 0 ∂(Measure.dirac ())) = 0
      simp
    noise_cov := by
      intro t u m n k ht htu
      change
        (∫ _ : Unit, ((0 : ℂ) - 0) * conj ((0 : ℂ) - 0)
          ∂(Measure.dirac ())) =
          (2 * (u - t) : ℝ) * (0 : ℂ)
      simp
    finite_force := by
      intro m k
      change
        (∫⁻ _ in Icc (0 : ℝ) 1, ∫⁻ _ : Unit,
          ‖-unitPlasma.drift 1 wave activeField 0 m k‖ₑ ^ 2
            ∂(Measure.dirac ())) < ∞
      simp only [lintegral_const, measure_univ, mul_one,
        Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top (by finiteness) (by simp)
    regular_φ := by
      have hφ :
          (∑' p, ENNReal.ofReal (unitPlasma.kperpSq p) * ‖wave p‖ₑ) < ∞ := by
        rw [tsum_eq_sum (s := wave_finite.toFinset) (fun k hk => by
          have hw : wave k = 0 := by simpa using hk
          simp [hw])]
        exact ENNReal.sum_lt_top.2 fun k _ =>
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top
      change
        (∫⁻ _ in Icc (0 : ℝ) 1, ∫⁻ _ : Unit,
          (∑' p, ENNReal.ofReal (unitPlasma.kperpSq p) * ‖wave p‖ₑ)
            ∂(Measure.dirac ())) < ∞
      simp only [lintegral_const, measure_univ, mul_one,
        Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top hφ (by simp)
  }, hup⟩

/-- **The hypotheses of Theorem 3.4 hold together,** in a solution whose bracket, injected power, collisional heating and
perpendicular dissipation are not zero. -/
theorem example_partition : ∃ (P : Plasma) (S : P.Stationary 1) (Q : ℕ → ℕ → Mode → ℂ) (_ : S.Forcing Q), S.ForcedUpTo 0 ∧ S.NoUpperFlux ∧
    P.mMin = 0 ∧ P.tau = 0 ∧ (∀ n ≤ 0, Summable (S.injectionMode Q n)) ∧ (∀ m, P.parallelVariance S.μ (S.g 0) m < ∞) ∧
    0 < P.channel S.μ (S.g 0) 1 0 ∧ (∃ k, ∀ t ω, P.advection (S.φ t ω) (S.g t ω 0) k ≠ 0) ∧
    0 < S.injection Q 0 ∧ 0 < S.heatingTotal ∧ 0 < S.electronHeating := by
  obtain ⟨F, hup⟩ := active_upper_and_forcing
  have hQ : ∀ n ≤ 0, Summable (activeSolution.injectionMode 0 n) :=
    fun n _ => active_injection_summable n
  obtain ⟨hheatSum, _, hperpSum, hbalance⟩ :=
    activeSolution.power_balance (by norm_num : (0 : ℝ) ≤ 1)
      active_forced hup F hQ (by
        intro h
        exact (h rfl).elim)
  have hheat : 0 < activeSolution.heatingTotal := by
    apply partition_tsum_pos (n := 1) hheatSum
    · intro n
      exact heating_nonneg (by norm_num) _ _ n
    · exact active_heating_one_pos
  have helec : 0 < activeSolution.electronHeating := by
    apply partition_tsum_pos (n := 1) hperpSum
    · intro n
      rw [active_weightedPerpLoss]
      exact perpLoss_nonneg _ _ n
    · rw [active_weightedPerpLoss]
      exact active_perpLoss_one_pos
  have hinj : 0 < activeSolution.injection 0 0 := by
    rw [← hbalance]
    exact add_pos hheat helec
  refine ⟨unitPlasma, activeSolution, 0, F, active_forced, hup, ?_, rfl,
    hQ, active_variance_finite, active_channel_pos, ?_, hinj, hheat, helec⟩
  · simp [mMin, unitPlasma]
  · refine ⟨(1, 1, 0), ?_⟩
    intro t ω
    change unitPlasma.advection wave (activeField 0) (1, 1, 0) ≠ 0
    rw [active_advection]
    norm_num

end Plasma

end PlasmaEchoes
