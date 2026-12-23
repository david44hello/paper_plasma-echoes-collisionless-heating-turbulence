-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Balance

@[expose] public section

/-!
# Theorem 3.1, parts (2) and (3): the tail balance and the roughness criterion
-/

namespace PlasmaEchoes

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Plasma

variable {P : Plasma}

lemma nuM_nonneg {ν : ℝ} (hν : 0 ≤ ν) (m : ℕ) : 0 ≤ P.nuM ν m := by
  unfold nuM; split_ifs <;> positivity

lemma shellVariance_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u : Ω → ℕ → Mode → ℂ) (m : ℕ) :
    0 ≤ shellVariance μ u m := tsum_nonneg fun k => integral_nonneg fun ω => by positivity

lemma heating_nonneg {ν : ℝ} (hν : 0 ≤ ν) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u : Ω → ℕ → Mode → ℂ) (m : ℕ) :
    0 ≤ P.heating μ u ν m := mul_nonneg (nuM_nonneg hν m) (shellVariance_nonneg μ u m)

lemma perpLoss_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u : Ω → ℕ → Mode → ℂ) (m : ℕ) :
    0 ≤ P.perpLoss μ u m :=
  mul_nonneg P.muPerp_nonneg (tsum_nonneg fun k => mul_nonneg (pow_nonneg (P.kperpSq_nonneg k) _)
    (integral_nonneg fun ω => by positivity))

namespace Stationary

variable {ν : ℝ} (S : P.Stationary ν)

lemma measurable_g_zero (m : ℕ) (k : Mode) : Measurable fun ω => S.g 0 ω m k := S.measurable_section m k 0

lemma balance_above {S : P.Stationary ν} (hν : 0 ≤ ν) {M m : ℕ} (hF : S.ForcedUpTo M) (hm : max M P.mMin ≤ m) (j : ℕ) :
    Summable (fun k => P.muPerp * (P.kperpSq k ^ P.q * ∫ ω, ‖S.g 0 ω (m + 1 + j) k‖ ^ 2 ∂S.μ)) ∧
      P.heating S.μ (S.g 0) ν (m + 1 + j) + P.perpLoss S.μ (S.g 0) (m + 1 + j) =
        P.flux S.μ (S.g 0) (m + j) - P.flux S.μ (S.g 0) (m + (j + 1)) := by
  have hM : M ≤ m := (le_max_left _ _).trans hm
  have hτ : m + 1 + j ≠ 1 ∨ P.tau = 0 := by
    by_cases h : P.tau = 0
    · exact Or.inr h
    · left
      have : P.mMin = 1 := by simp [mMin, h]
      have := (le_max_right M P.mMin).trans hm
      omega
  have h := S.shell_balance hν (n := m + 1 + j) (by omega) (hF _ (by omega)) hτ
  rw [show m + 1 + j - 1 = m + j by omega] at h
  rw [show m + (j + 1) = m + 1 + j by omega]
  exact h

/-- **Theorem 3.1 (2), the tail balance.** Above the forced shells (and from `m = 1` on if `τ ≠ 0`), without flux at `m → ∞`, the collisional heating and the
perpendicular dissipation add up to the flux through `m + 1/2`. All sums converge. -/
theorem tail_balance (hν : 0 ≤ ν) {M m : ℕ} (hF : S.ForcedUpTo M) (hup : S.NoUpperFlux) (hm : max M P.mMin ≤ m) :
    Summable (fun j => P.heating S.μ (S.g 0) ν (m + 1 + j)) ∧ Summable (fun j => P.perpLoss S.μ (S.g 0) (m + 1 + j)) ∧
      S.heatingAbove m + S.perpLossAbove m = P.flux S.μ (S.g 0) m := by
  set a : ℕ → ℝ := fun j => P.heating S.μ (S.g 0) ν (m + 1 + j)
  set b : ℕ → ℝ := fun j => P.perpLoss S.μ (S.g 0) (m + 1 + j)
  have ha0 : ∀ j, 0 ≤ a j := fun j => heating_nonneg hν _ _ _
  have hb0 : ∀ j, 0 ≤ b j := fun j => perpLoss_nonneg _ _ _
  have hpart : ∀ N, ∑ j ∈ Finset.range N, (a j + b j) = P.flux S.μ (S.g 0) m - P.flux S.μ (S.g 0) (m + N) := by
    intro N
    rw [Finset.sum_congr rfl fun j _ => (balance_above hν hF hm j).2, Finset.sum_range_sub' (fun j => P.flux S.μ (S.g 0) (m + j))]
    simp
  have hlim : Tendsto (fun N => ∑ j ∈ Finset.range N, (a j + b j)) atTop (𝓝 (P.flux S.μ (S.g 0) m)) := by
    simp only [hpart]
    have h1 : Tendsto (fun N => P.flux S.μ (S.g 0) (m + N)) atTop (𝓝 0) := by
      have := hup.comp (tendsto_add_atTop_nat m)
      refine this.congr fun N => ?_
      simp [add_comm]
    simpa using tendsto_const_nhds.sub h1
  have hab : HasSum (fun j => a j + b j) (P.flux S.μ (S.g 0) m) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun j => add_nonneg (ha0 j) (hb0 j)) _).2 hlim
  have hsa : Summable a := Summable.of_nonneg_of_le ha0 (fun j => le_add_of_nonneg_right (hb0 j)) hab.summable
  have hsb : Summable b := Summable.of_nonneg_of_le hb0 (fun j => le_add_of_nonneg_left (ha0 j)) hab.summable
  exact ⟨hsa, hsb, (hsa.tsum_add hsb).symm.trans hab.tsum_eq⟩

lemma heatingAbove_nonneg (hν : 0 ≤ ν) (m : ℕ) : 0 ≤ S.heatingAbove m := tsum_nonneg fun _ => heating_nonneg hν _ _ _
lemma perpLossAbove_nonneg (m : ℕ) : 0 ≤ S.perpLossAbove m := tsum_nonneg fun _ => perpLoss_nonneg _ _ _

/-- **Theorem 3.1 (2), the reflection ratio.** Above the forced shells (and from `m = 1` on if `τ ≠ 0`), with finite channels, `Γ⁺ > 0` and no
flux at `m → ∞`, the tail loses `Γ⁺ (1 - R)`, `0 ≤ R ≤ 1`. -/
theorem tail_balance_reflection (hν : 0 ≤ ν) {M m : ℕ} (hF : S.ForcedUpTo M) (hup : S.NoUpperFlux) (hm : max M P.mMin ≤ m)
    (hfin : P.parallelVariance S.μ (S.g 0) m + P.parallelVariance S.μ (S.g 0) (m + 1) < ∞) :
    S.heatingAbove m + S.perpLossAbove m = (P.channel S.μ (S.g 0) 1 m).toReal - (P.channel S.μ (S.g 0) (-1) m).toReal ∧
      (0 < P.channel S.μ (S.g 0) 1 m → P.reflection S.μ (S.g 0) m ∈ Icc 0 1 ∧
        S.heatingAbove m + S.perpLossAbove m = (P.channel S.μ (S.g 0) 1 m).toReal * (1 - P.reflection S.μ (S.g 0) m)) := by
  obtain ⟨h1, h2, -, h4⟩ := P.flux_eq_channel_sub (μ := S.μ) S.measurable_g_zero m hfin
  have h5 := (S.tail_balance hν hF hup hm).2.2
  rw [h4] at h5
  refine ⟨h5, fun h0 => ?_⟩
  have h6 : 0 < (P.channel S.μ (S.g 0) 1 m).toReal := ENNReal.toReal_pos h0.ne' h1.ne
  have h7 := S.heatingAbove_nonneg hν m
  have h8 := S.perpLossAbove_nonneg m
  unfold reflection
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one h6]; linarith
  · rw [h5]; field_simp

lemma heatingTotal_eq (hν : 0 ≤ ν) {M m : ℕ} (hF : S.ForcedUpTo M) (hup : S.NoUpperFlux) (hm : max M P.mMin ≤ m) :
    Summable (P.heating S.μ (S.g 0) ν) ∧ S.heatingTotal = S.heatingUpTo m + S.heatingAbove m := by
  have h1 := (S.tail_balance hν hF hup hm).1
  have h2 : Summable fun j => P.heating S.μ (S.g 0) ν (j + (m + 1)) := h1.congr fun j => by rw [add_comm j]
  have h3 := (summable_nat_add_iff (m + 1)).1 h2
  refine ⟨h3, ?_⟩
  unfold heatingTotal heatingUpTo heatingAbove
  rw [← h3.sum_add_tsum_nat_add (m + 1)]
  congr 1
  exact tsum_congr fun j => by rw [add_comm j]

/-! ### The collisionless limit -/

section Limit
variable {ι : Type*} {l : Filter ι} {ν : ι → ℝ} (S : ∀ i, P.Stationary (ν i))

/-- With bounded low-order energy the collisional heating of the low shells vanishes. -/
theorem tendsto_heatingUpTo (hν : Tendsto ν l (𝓝[>] 0)) (m : ℕ)
    (hb : ∃ B, ∀ᶠ i in l, ∀ n ≤ m, shellVariance (S i).μ ((S i).g 0) n ≤ B) :
    Tendsto (fun i => (S i).heatingUpTo m) l (𝓝 0) := by
  obtain ⟨B, hB⟩ := hb
  have hν0 : Tendsto ν l (𝓝 0) := hν.mono_right nhdsWithin_le_nhds
  have hpos : ∀ᶠ i in l, 0 < ν i := hν.eventually self_mem_nhdsWithin
  have hsum : Tendsto (fun i => ∑ n ∈ Finset.range (m + 1), P.heating (S i).μ ((S i).g 0) (ν i) n) l
      (𝓝 (∑ n ∈ Finset.range (m + 1), (0 : ℝ))) := by
    refine tendsto_finsetSum _ fun n hn => ?_
    have h1 : Tendsto (fun i => ν i * ((n : ℝ) ^ P.p * B)) l (𝓝 0) := by simpa using hν0.mul_const ((n : ℝ) ^ P.p * B)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [hpos] with i hi using heating_nonneg hi.le _ _ _
    · filter_upwards [hpos, hB] with i hi hBi
      have h2 := hBi n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
      have h3 := shellVariance_nonneg (S i).μ ((S i).g 0) n
      have h4 : P.nuM (ν i) n ≤ ν i * (n : ℝ) ^ P.p := by unfold nuM; split_ifs <;> [positivity; exact le_rfl]
      unfold heating
      calc _ ≤ (ν i * (n : ℝ) ^ P.p) * B := by
            apply mul_le_mul h4 h2 h3; positivity
        _ = _ := by ring
  simpa [heatingUpTo] using hsum

/-- **Theorem 3.1 (2), the anomalous dissipation.** For a family of solutions with `ν → 0+`, bounded low-order energy and no flux at
`m → ∞`, the sum that gives the total heating converges, the heating of the low shells vanishes, and the total collisional heating
has the same limit as `Γ_{m+1/2} - ε_{⊥,>m}`, and also as `Γ⁺ - Γ⁻ - ε_{⊥,>m}` when the channels are finite: if one limit exists, so
does the other. -/
theorem anomalous_dissipation (hν : Tendsto ν l (𝓝[>] 0)) {M m : ℕ} (hF : ∀ i, (S i).ForcedUpTo M) (hup : ∀ i, (S i).NoUpperFlux)
    (hm : max M P.mMin ≤ m) (hb : ∃ B, ∀ᶠ i in l, ∀ n ≤ m, shellVariance (S i).μ ((S i).g 0) n ≤ B) :
    (∀ᶠ i in l, Summable (P.heating (S i).μ ((S i).g 0) (ν i))) ∧ Tendsto (fun i => (S i).heatingUpTo m) l (𝓝 0) ∧
    (∀ e : ℝ, Tendsto (fun i => (S i).heatingTotal) l (𝓝 e) ↔
      Tendsto (fun i => P.flux (S i).μ ((S i).g 0) m - (S i).perpLossAbove m) l (𝓝 e)) ∧
    ((∀ᶠ i in l, P.parallelVariance (S i).μ ((S i).g 0) m + P.parallelVariance (S i).μ ((S i).g 0) (m + 1) < ∞) →
      ∀ e : ℝ, Tendsto (fun i => (S i).heatingTotal) l (𝓝 e) ↔
        Tendsto (fun i => (P.channel (S i).μ ((S i).g 0) 1 m).toReal - (P.channel (S i).μ ((S i).g 0) (-1) m).toReal -
          (S i).perpLossAbove m) l (𝓝 e)) := by
  have h0 := tendsto_heatingUpTo S hν m hb
  have hpos : ∀ᶠ i in l, 0 < ν i := hν.eventually self_mem_nhdsWithin
  have key : ∀ e : ℝ, Tendsto (fun i => (S i).heatingTotal) l (𝓝 e) ↔
      Tendsto (fun i => P.flux (S i).μ ((S i).g 0) m - (S i).perpLossAbove m) l (𝓝 e) := by
    intro e
    have h1 : ∀ᶠ i in l, (S i).heatingTotal = (S i).heatingUpTo m + (P.flux (S i).μ ((S i).g 0) m - (S i).perpLossAbove m) := by
      filter_upwards [hpos] with i hi
      rw [((S i).heatingTotal_eq hi.le (hF i) (hup i) hm).2, ← ((S i).tail_balance hi.le (hF i) (hup i) hm).2.2]
      ring
    constructor
    · intro h
      have h2 := h.sub h0
      rw [sub_zero] at h2
      refine h2.congr' ?_
      filter_upwards [h1] with i hi
      rw [hi]; ring
    · intro h
      have h2 := h0.add h
      rw [zero_add] at h2
      refine h2.congr' ?_
      filter_upwards [h1] with i hi using hi.symm
  refine ⟨?_, h0, key, fun hfin e => (key e).trans (tendsto_congr' ?_)⟩
  · filter_upwards [hpos] with i hi using ((S i).heatingTotal_eq hi.le (hF i) (hup i) hm).1
  filter_upwards [hfin] with i hi
  rw [(P.flux_eq_channel_sub (μ := (S i).μ) (S i).measurable_g_zero m hi).2.2.2]

/-- **Theorem 3.1 (3), the velocity-space Onsager criterion.** If the low-order energy is bounded and
`∑_k |k_∥| ⟨|g_{m,k}|²⟩ ≤ C m^(-α)` for all `m ≥ m₀` with some `α > 1/2`, uniformly as `ν → 0+`, then the collisional heating
tends to zero (as a convergent sum over the shells). -/
theorem onsager_criterion (hν : Tendsto ν l (𝓝[>] 0)) {M m₀ : ℕ} (hF : ∀ i, (S i).ForcedUpTo M) (hup : ∀ i, (S i).NoUpperFlux)
    (hm₀ : max (max M P.mMin) 1 ≤ m₀) (hb : ∀ m ≥ m₀, ∃ B, ∀ᶠ i in l, ∀ n ≤ m, shellVariance (S i).μ ((S i).g 0) n ≤ B)
    {C α : ℝ} (hα : 1 / 2 < α)
    (hrough : ∀ᶠ i in l, ∀ m ≥ m₀, P.parallelVariance (S i).μ ((S i).g 0) m ≤ ENNReal.ofReal (C * (m : ℝ) ^ (-α))) :
    (∀ᶠ i in l, Summable (P.heating (S i).μ ((S i).g 0) (ν i))) ∧ Tendsto (fun i => (S i).heatingTotal) l (𝓝 0) := by
  have hpos : ∀ᶠ i in l, 0 < ν i := hν.eventually self_mem_nhdsWithin
  refine ⟨?_, ?_⟩
  · filter_upwards [hpos] with i hi using ((S i).heatingTotal_eq hi.le (hF i) (hup i) ((le_max_left _ _).trans hm₀)).1
  have hv := P.vth_pos
  set K : ℝ := √2 * |C| * P.vth with hK
  have hK0 : 0 ≤ K := by positivity
  -- the flux bound at a fixed shell
  have hbound : ∀ m ≥ m₀, ∀ᶠ i in l, (S i).heatingTotal ≤ (S i).heatingUpTo m + K * (m : ℝ) ^ (1 / 2 - α) := by
    intro m hm
    have hm1 : 1 ≤ m := (le_max_right _ _).trans (hm₀.trans hm)
    have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hmM : max M P.mMin ≤ m := (le_max_left _ _).trans (hm₀.trans hm)
    filter_upwards [hpos, hrough] with i hi hr
    have h1 := hr m hm
    have h2 := hr (m + 1) (Nat.le_succ_of_le hm)
    have hC : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal (C * x) ≤ ENNReal.ofReal (|C| * x) := fun x hx =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) hx)
    have h2' : P.parallelVariance (S i).μ ((S i).g 0) (m + 1) ≤ ENNReal.ofReal (|C| * (m : ℝ) ^ (-α)) := by
      refine h2.trans ((hC _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
      have : ((m + 1 : ℕ) : ℝ) ^ (-α) ≤ (m : ℝ) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by push_cast; linarith) (by linarith)
      gcongr
    have h1' := h1.trans (hC _ (by positivity))
    have hfin : P.parallelVariance (S i).μ ((S i).g 0) m + P.parallelVariance (S i).μ ((S i).g 0) (m + 1) < ∞ :=
      ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt h1' ENNReal.ofReal_lt_top, lt_of_le_of_lt h2' ENNReal.ofReal_lt_top⟩
    obtain ⟨c1, c2, -, hflux⟩ := P.flux_eq_channel_sub (μ := (S i).μ) (S i).measurable_g_zero m hfin
    have h3 : (P.channel (S i).μ ((S i).g 0) 1 m).toReal ≤ K * (m : ℝ) ^ (1 / 2 - α) := by
      have h4 : P.channel (S i).μ ((S i).g 0) 1 m ≤ ENNReal.ofReal (K * (m : ℝ) ^ (1 / 2 - α)) := by
        calc P.channel (S i).μ ((S i).g 0) 1 m ≤ P.channel (S i).μ ((S i).g 0) 1 m + P.channel (S i).μ ((S i).g 0) (-1) m := le_self_add
          _ = _ := P.channel_add_channel (μ := (S i).μ) (S i).measurable_g_zero m
          _ ≤ ENNReal.ofReal (1 / 2 * P.vth * √(m + 1 : ℝ)) *
              (ENNReal.ofReal (|C| * (m : ℝ) ^ (-α)) + ENNReal.ofReal (|C| * (m : ℝ) ^ (-α))) := by gcongr
          _ = ENNReal.ofReal (P.vth * √(m + 1 : ℝ) * (|C| * (m : ℝ) ^ (-α))) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
          _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            have h5 : √(m + 1 : ℝ) ≤ √2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
              exact Real.sqrt_le_sqrt (by linarith)
            have h6 : (m : ℝ) ^ (1 / 2 - α) = (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (-α) := by
              rw [← Real.rpow_add (by linarith)]; ring_nf
            rw [h6, hK]
            calc _ ≤ P.vth * (√2 * (m : ℝ) ^ (1 / 2 : ℝ)) * (|C| * (m : ℝ) ^ (-α)) := by gcongr
              _ = _ := by ring
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) h4
    have h7 := ((S i).tail_balance hi.le (hF i) (hup i) hmM).2.2
    have h8 := (S i).perpLossAbove_nonneg m
    have h9 : 0 ≤ (P.channel (S i).μ ((S i).g 0) (-1) m).toReal := ENNReal.toReal_nonneg
    rw [((S i).heatingTotal_eq hi.le (hF i) (hup i) hmM).2]
    linarith
  -- first `ν → 0` at a fixed shell, then the shell to infinity
  have hdecay : Tendsto (fun m : ℕ => K * (m : ℝ) ^ (1 / 2 - α)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (show 0 < α - 1 / 2 by linarith)).comp tendsto_natCast_atTop_atTop
    have h2 := h1.const_mul K
    rw [mul_zero] at h2
    refine h2.congr fun m => ?_
    simp only [Function.comp_apply, neg_sub]
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [hpos] with i hi
    exact lt_of_lt_of_le ha (tsum_nonneg fun _ => heating_nonneg hi.le _ _ _)
  · intro a ha
    obtain ⟨m, hm1, hm2⟩ := ((hdecay.eventually (gt_mem_nhds (half_pos ha))).and (eventually_ge_atTop m₀)).exists
    have h3 := (tendsto_heatingUpTo S hν m (hb m hm2)).eventually (gt_mem_nhds (half_pos ha))
    filter_upwards [hbound m hm2, h3] with i h4 h5
    linarith

/-- **Theorem 3.1 (3), the consequence.** If the collisional heating does not tend to zero, then the roughness bound fails for every
`α > 1/2`, every constant and every starting shell. -/
theorem anomaly_needs_roughness (hν : Tendsto ν l (𝓝[>] 0)) {M : ℕ} (hF : ∀ i, (S i).ForcedUpTo M) (hup : ∀ i, (S i).NoUpperFlux)
    (hb : ∀ m, ∃ B, ∀ᶠ i in l, ∀ n ≤ m, shellVariance (S i).μ ((S i).g 0) n ≤ B)
    (hanom : ¬ Tendsto (fun i => (S i).heatingTotal) l (𝓝 0)) {C α : ℝ} (hα : 1 / 2 < α) {m₀ : ℕ} (hm₀ : max (max M P.mMin) 1 ≤ m₀) :
    ∃ᶠ i in l, ∃ m ≥ m₀, ENNReal.ofReal (C * (m : ℝ) ^ (-α)) < P.parallelVariance (S i).μ ((S i).g 0) m := by
  intro h
  refine hanom (onsager_criterion S hν hF hup hm₀ (fun m _ => hb m) hα (C := C) ?_).2
  filter_upwards [h] with i hi m hm
  exact not_lt.1 fun h' => hi ⟨m, hm, h'⟩

end Limit

end Stationary

end Plasma

end PlasmaEchoes
