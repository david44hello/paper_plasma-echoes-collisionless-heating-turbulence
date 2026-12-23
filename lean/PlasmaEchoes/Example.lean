-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Tail

@[expose] public section

/-!
# The hypotheses of Theorem 3.1 hold together

An explicit steady solution, forced on shell `0` only, in which the flux, the collisional heating and the perpendicular
dissipation above shell `0` are all positive. In the rotated basis its amplitudes are `(m!)^(-1/2) ∫₀¹ x^m (1 - x) e^x dx`.
A second example has all hypotheses of the roughness criterion for every `ν > 0`.
-/

namespace PlasmaEchoes

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Plasma

lemma tsum_enorm_sq_lt_top {g : Mode → ℂ} (hg : g.support.Finite) : ∑' k, ‖g k‖ₑ ^ 2 < ∞ := by
  rw [tsum_eq_sum (s := hg.toFinset) (fun k hk => by simpa using hk)]
  exact ENNReal.sum_lt_top.2 fun k _ => by simp [enorm_lt_top]

/-- A steady field with finitely many modes in each shell is a solution, with the force that holds it. -/
noncomputable def steady (P : Plasma) (hτ : P.tau = 0) (ν : ℝ) (φ : Mode → ℂ) (g : ℕ → Mode → ℂ)
    (hφr : ∀ k, φ (-k) = conj (φ k)) (hgr : ∀ m k, g m (-k) = conj (g m k)) (hφ : φ.support.Finite)
    (hg : ∀ m, (g m).support.Finite) : P.Stationary ν where
  Ω := Unit
  μ := Measure.dirac ()
  φ _ _ := φ
  g _ _ := g
  f _ _ m k := -P.drift ν φ g 0 m k
  W _ _ _ _ := 0
  measurable_φ _ := measurable_const
  measurable_g _ _ := measurable_const
  measurable_f _ _ := measurable_const
  measurable_W _ _ := measurable_const
  real_φ _ _ := hφr
  real_g _ _ := hgr
  quasineutral h := absurd hτ h
  equation m k := Eventually.of_forall fun ω t ht => by
    have : P.drift ν φ g (fun m k => -P.drift ν φ g 0 m k) m k = 0 := by
      simp only [drift, Pi.zero_apply, add_zero]; ring
    simp [this]
  finite_energy m := by
    simpa using tsum_enorm_sq_lt_top (hg m)
  regular m T := by
    have h1 : ∑' p, ENNReal.ofReal (P.kperpSq p) * ‖φ p‖ₑ < ∞ := by
      rw [tsum_eq_sum (s := hφ.toFinset) (fun k hk => by
        have : φ k = 0 := by simpa using hk
        simp [this])]
      exact ENNReal.sum_lt_top.2 fun k _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top
    simp only [lintegral_const, measure_univ, mul_one, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top h1 (tsum_enorm_sq_lt_top (hg m))) (by simp)
  flux_summable m := by
    refine summable_of_ne_finset_zero (s := (hg m).toFinset) fun k hk => ?_
    have h0 : g m k = 0 := by simpa using hk
    simp [fluxMode, h0]
  stationary _ _ _ _ _ := rfl
  stationary_energy _ _ _ _ := rfl

/-- the box `[0, 2π]³` with `v_th = 1`, collisions `ν m`, perpendicular dissipation `k_⊥²`, prescribed potential -/
noncomputable def unitPlasma : Plasma where
  Lperp := 2 * Real.pi
  Lpar := 2 * Real.pi
  vth := 1
  Lperp_pos := by positivity
  Lpar_pos := by positivity
  vth_pos := one_pos
  p := 1
  p_pos := one_pos
  conserved := 1
  conserved_eq := Or.inl rfl
  muPerp := 1
  muPerp_nonneg := zero_le_one
  q := 1
  q_pos := one_pos
  tau := 0
  tau_cases := Or.inl rfl
  tau_symm _ := rfl
  charge := 1
  charge_ne := one_ne_zero

lemma unit_kx (k : Mode) : unitPlasma.kx k = k.1 := by
  have := Real.pi_pos; simp only [kx, unitPlasma]; rw [div_self (by positivity), one_mul]
lemma unit_ky (k : Mode) : unitPlasma.ky k = k.2.1 := by
  have := Real.pi_pos; simp only [ky, unitPlasma]; rw [div_self (by positivity), one_mul]
lemma unit_kpar (k : Mode) : unitPlasma.kpar k = k.2.2 := by
  have := Real.pi_pos; simp only [kpar, unitPlasma]; rw [div_self (by positivity), one_mul]

/-- the wavevector of the example -/
def k₁ : Mode := (1, 0, 1)

lemma k₁_ne : -k₁ ≠ k₁ := by decide

/-- the potential `φ = 2 cos x` -/
def wave (k : Mode) : ℂ := if k = (1, 0, 0) ∨ k = (-1, 0, 0) then 1 else 0

lemma wave_real (k : Mode) : wave (-k) = conj (wave k) := by
  have : (-k = ((1, 0, 0) : Mode) ∨ -k = ((-1, 0, 0) : Mode)) ↔ (k = (1, 0, 0) ∨ k = (-1, 0, 0)) := by
    rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, or_comm]; exact Iff.rfl
  unfold wave
  by_cases h : k = (1, 0, 0) ∨ k = (-1, 0, 0)
  · rw [if_pos h, if_pos (this.2 h), map_one]
  · rw [if_neg h, if_neg (fun h' => h (this.1 h')), map_zero]

lemma wave_finite : wave.support.Finite := by
  refine (Set.toFinite {((1, 0, 0) : Mode), (-1, 0, 0)}).subset fun k hk => ?_
  by_contra h
  simp only [mem_insert_iff, mem_singleton_iff] at h
  simp [wave, h] at hk

/-- a field with the amplitudes `z m` at `k₁` and their conjugates at `-k₁` -/
noncomputable def pair (z : ℕ → ℂ) (m : ℕ) (k : Mode) : ℂ := if k = k₁ then z m else if k = -k₁ then conj (z m) else 0

lemma pair_k₁ (z : ℕ → ℂ) (m : ℕ) : pair z m k₁ = z m := if_pos rfl
lemma pair_neg_k₁ (z : ℕ → ℂ) (m : ℕ) : pair z m (-k₁) = conj (z m) := by
  unfold pair; rw [if_neg k₁_ne, if_pos rfl]
lemma pair_other (z : ℕ → ℂ) (m : ℕ) {k : Mode} (h1 : k ≠ k₁) (h2 : k ≠ -k₁) : pair z m k = 0 := by
  unfold pair; rw [if_neg h1, if_neg h2]

lemma pair_real (z : ℕ → ℂ) (m : ℕ) (k : Mode) : pair z m (-k) = conj (pair z m k) := by
  by_cases h1 : k = k₁
  · rw [h1, pair_neg_k₁, pair_k₁]
  by_cases h2 : k = -k₁
  · rw [h2, neg_neg, pair_neg_k₁, pair_k₁, Complex.conj_conj]
  · rw [pair_other z m h1 h2, pair_other z m (fun h => h2 (neg_eq_iff_eq_neg.1 h)) (fun h => h1 (neg_injective h)), map_zero]

lemma pair_support (z : ℕ → ℂ) (m : ℕ) : (pair z m).support ⊆ ({k₁, -k₁} : Finset Mode) := by
  intro k hk
  by_contra h
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff, not_or] at h
  exact hk (pair_other z m h.1 h.2)

lemma pair_finite (z : ℕ → ℂ) (m : ℕ) : (pair z m).support.Finite := (Finset.finite_toSet _).subset (pair_support z m)

lemma tsum_pair {β : Type*} [AddCommMonoid β] [TopologicalSpace β] (F : Mode → β)
    (h : ∀ k, k ≠ k₁ → k ≠ -k₁ → F k = 0) : ∑' k, F k = F k₁ + F (-k₁) := by
  rw [tsum_eq_sum (s := {k₁, -k₁}) (fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; exact h k hk.1 hk.2), Finset.sum_pair k₁_ne.symm]

lemma advection_pair (z : ℕ → ℂ) (m : ℕ) (k : Mode) : unitPlasma.advection wave (pair z m) k = 0 := by
  unfold advection
  refine (tsum_congr fun p => ?_).trans tsum_zero
  by_cases hp : p = (1, 0, 0) ∨ p = (-1, 0, 0)
  · by_cases hq : k - p = k₁ ∨ k - p = -k₁
    · have h1 : p.2.1 = 0 := by rcases hp with h | h <;> rw [h]
      have h2 : (k - p).2.1 = 0 := by rcases hq with h | h <;> rw [h] <;> rfl
      have h3 : unitPlasma.coupling p (k - p) = 0 := by
        unfold coupling; rw [unit_ky, unit_ky, h1, h2]; simp
      rw [h3]; simp
    · rw [not_or] at hq
      rw [pair_other z m hq.1 hq.2, mul_zero]
  · simp [wave, hp]

/-- the steady field with the amplitudes `z` -/
noncomputable def pairSolution (ν : ℝ) (z : ℕ → ℂ) : unitPlasma.Stationary ν :=
  steady unitPlasma rfl ν wave (pair z) wave_real (pair_real z) wave_finite (pair_finite z)

lemma kperp_k₁ : unitPlasma.kperpSq k₁ = 1 ∧ unitPlasma.kperpSq (-k₁) = 1 := by
  simp [kperpSq, unit_kx, unit_ky, k₁]

lemma drift_pair (ν : ℝ) (z : ℕ → ℂ) (m : ℕ) (k : Mode) : unitPlasma.drift ν wave (pair z) 0 m k =
    pair (fun m => -Complex.I * ((√(m + 1 : ℝ) : ℝ) * z (m + 1) + (√(m : ℝ) : ℝ) * z (m - 1)) - (unitPlasma.nuM ν m : ℝ) * z m - z m) m k := by
  have hτ : (if m = 1 then Complex.I * (unitPlasma.kpar k * unitPlasma.vth * unitPlasma.tauAt k : ℝ) * pair z 0 k else 0) = 0 := by
    simp [tauAt, unitPlasma]
  unfold drift
  rw [hτ, advection_pair]
  have hv : unitPlasma.vth = 1 := rfl
  have hq : unitPlasma.q = 1 := rfl
  have hmu : unitPlasma.muPerp = 1 := rfl
  by_cases h1 : k = k₁
  · rw [h1]
    simp only [pair_k₁, kperp_k₁.1, unit_kpar, hv, hq, hmu, Pi.zero_apply]
    simp [k₁]
  by_cases h2 : k = -k₁
  · rw [h2]
    simp only [pair_neg_k₁, kperp_k₁.2, unit_kpar, hv, hq, hmu, Pi.zero_apply]
    simp [k₁]
  · simp [pair_other _ _ h1 h2]

lemma forcedUpTo_pair {ν : ℝ} {z : ℕ → ℂ} {M : ℕ} (h : ∀ m, M < m →
    -Complex.I * ((√(m + 1 : ℝ) : ℝ) * z (m + 1) + (√(m : ℝ) : ℝ) * z (m - 1)) - (unitPlasma.nuM ν m : ℝ) * z m - z m = 0) :
    (pairSolution ν z).ForcedUpTo M := by
  intro n hn t ω k
  refine ⟨?_, rfl⟩
  change -unitPlasma.drift ν wave (pair z) 0 n k = 0
  rw [drift_pair, neg_eq_zero]
  unfold pair
  simp only [h n hn]; simp

lemma integral_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (F : Unit → E) :
    ∫ ω, F ω ∂(Measure.dirac ()) = F () := by simp

section Values
variable (ν : ℝ) (z : ℕ → ℂ) (m : ℕ)

lemma flux_pair : unitPlasma.flux (pairSolution ν z).μ ((pairSolution ν z).g 0) m = -2 * √(m + 1 : ℝ) * (conj (z m) * z (m + 1)).im := by
  have hF : ∀ k, unitPlasma.fluxMode (pairSolution ν z).μ ((pairSolution ν z).g 0) m k =
      -(k.2.2 : ℝ) * √(m + 1 : ℝ) * (conj (pair z m k) * pair z (m + 1) k).im := by
    intro k
    change -unitPlasma.kpar k * 1 * √(m + 1 : ℝ) * (∫ ω, conj (pair z m k) * pair z (m + 1) k ∂(Measure.dirac ())).im = _
    rw [integral_unit, unit_kpar]; ring
  unfold flux
  simp only [hF]
  rw [tsum_pair _ (fun k h1 h2 => by rw [pair_other z m h1 h2]; simp)]
  simp only [pair_k₁, pair_neg_k₁]
  simp [k₁]; ring

lemma variance_pair (k : Mode) : ∫ ω, ‖(pairSolution ν z).g 0 ω m k‖ ^ 2 ∂(pairSolution ν z).μ = ‖pair z m k‖ ^ 2 :=
  integral_unit fun _ => ‖pair z m k‖ ^ 2

lemma shellVariance_pair : shellVariance (pairSolution ν z).μ ((pairSolution ν z).g 0) m = 2 * ‖z m‖ ^ 2 := by
  unfold shellVariance
  simp only [variance_pair]
  rw [tsum_pair _ (fun k h1 h2 => by rw [pair_other z m h1 h2]; simp), pair_k₁, pair_neg_k₁, RCLike.norm_conj]; ring

lemma perpLoss_pair : unitPlasma.perpLoss (pairSolution ν z).μ ((pairSolution ν z).g 0) m = 2 * ‖z m‖ ^ 2 := by
  unfold perpLoss
  simp only [variance_pair]
  rw [tsum_pair _ (fun k h1 h2 => by rw [pair_other z m h1 h2]; simp), pair_k₁, pair_neg_k₁, RCLike.norm_conj, kperp_k₁.1, kperp_k₁.2]
  simp [unitPlasma]; ring

lemma parallelVariance_pair : unitPlasma.parallelVariance (pairSolution ν z).μ ((pairSolution ν z).g 0) m = 2 * ‖z m‖ₑ ^ 2 := by
  have h : ∀ k, ∫⁻ ω, ‖(pairSolution ν z).g 0 ω m k‖ₑ ^ 2 ∂(pairSolution ν z).μ = ‖pair z m k‖ₑ ^ 2 := fun k => by
    change ∫⁻ ω, ‖pair z m k‖ₑ ^ 2 ∂(Measure.dirac ()) = _
    simp
  unfold parallelVariance
  simp only [h]
  rw [tsum_pair _ (fun k h1 h2 => by rw [pair_other z m h1 h2]; simp), pair_k₁, pair_neg_k₁, unit_kpar, unit_kpar]
  have : ‖conj (z m)‖ₑ = ‖z m‖ₑ := by rw [← ofReal_norm_eq_enorm, RCLike.norm_conj, ofReal_norm_eq_enorm]
  rw [this]; simp [k₁]; ring

end Values

/-! ### The amplitudes of the first example -/

/-- `∫₀¹ x^m e^x dx` -/
noncomputable def expMoment (m : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, x ^ m * Real.exp x

lemma expMoment_succ (m : ℕ) : expMoment (m + 1) + (m + 1) * expMoment m = Real.exp 1 := by
  have h1 : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x => x ^ (m + 1) * Real.exp x) (x ^ (m + 1) * Real.exp x + (m + 1) * (x ^ m * Real.exp x)) x := by
    intro x _
    have := (hasDerivAt_pow (m + 1) x).mul (Real.hasDerivAt_exp x)
    convert this using 1
    rw [Nat.add_sub_cancel]; push_cast; ring
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul] at h2
  simpa [expMoment] using h2

/-- `∫₀¹ x^m (1 - x) e^x dx` -/
noncomputable def amp (m : ℕ) : ℝ := expMoment m - expMoment (m + 1)

lemma amp_eq (m : ℕ) : amp m = ∫ x in (0 : ℝ)..1, x ^ m * (1 - x) * Real.exp x := by
  unfold amp expMoment
  rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

lemma amp_pos (m : ℕ) : 0 < amp m := by
  rw [amp_eq]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x hx => ?_) one_pos
  have h1 : 0 < x := hx.1
  have h2 : 0 < 1 - x := sub_pos.2 hx.2
  positivity

lemma amp_le (m : ℕ) : amp m ≤ Real.exp 1 := by
  have h1 := expMoment_succ m
  have h2 : 0 ≤ expMoment (m + 1) := intervalIntegral.integral_nonneg zero_le_one fun x hx => by have := hx.1; positivity
  have h3 : 0 ≤ expMoment m := intervalIntegral.integral_nonneg zero_le_one fun x hx => by have := hx.1; positivity
  unfold amp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) h3]

lemma amp_rec (m : ℕ) (hm : 1 ≤ m) : amp (m + 1) + (m + 1) * amp m = m * amp (m - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h1 := expMoment_succ n
  have h2 := expMoment_succ (n + 1)
  have h3 := expMoment_succ (n + 1 + 1)
  simp only [amp, Nat.add_sub_cancel]
  push_cast at h2 h3 ⊢
  linear_combination -h1 + 2 * h2 - h3

/-- the amplitudes `(-i)^m (m!)^(-1/2) amp m` -/
noncomputable def ladder (m : ℕ) : ℂ := (-Complex.I) ^ m * ((amp m / √(m.factorial : ℝ) : ℝ) : ℂ)

lemma sqrt_factorial_succ (m : ℕ) : √((m + 1).factorial : ℝ) = √(m + 1 : ℝ) * √(m.factorial : ℝ) := by
  rw [Nat.factorial_succ]; push_cast; rw [Real.sqrt_mul (by positivity)]

lemma ladder_steady (m : ℕ) (hm : 0 < m) :
    -Complex.I * ((√(m + 1 : ℝ) : ℝ) * ladder (m + 1) + (√(m : ℝ) : ℝ) * ladder (m - 1)) - (unitPlasma.nuM 1 m : ℝ) * ladder m - ladder m = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hnu : unitPlasma.nuM 1 (n + 1) = (n + 1 : ℝ) := by simp [nuM, unitPlasma]
  have hrec := amp_rec (n + 1) (by omega)
  have h0 : √(n.factorial : ℝ) ≠ 0 := by positivity
  have h1 : √(n + 1 : ℝ) ≠ 0 := by positivity
  have h2 : √(n + 1 + 1 : ℝ) ≠ 0 := by positivity
  have hsq : √(n + 1 : ℝ) * √(n + 1 : ℝ) = n + 1 := Real.mul_self_sqrt (by positivity)
  have e1 : √((n + 1 : ℕ) + 1 : ℝ) * (amp (n + 1 + 1) / √((n + 1 + 1).factorial : ℝ)) = amp (n + 1 + 1) / (√(n + 1 : ℝ) * √(n.factorial : ℝ)) := by
    rw [sqrt_factorial_succ (n + 1), sqrt_factorial_succ n]; push_cast; field_simp
  have e2 : √((n + 1 : ℕ) : ℝ) * (amp n / √(n.factorial : ℝ)) = (n + 1) * amp n / (√(n + 1 : ℝ) * √(n.factorial : ℝ)) := by
    push_cast; rw [eq_div_iff (by positivity)]
    field_simp
    rw [sq, hsq]
  have e3 : -(√((n + 1 : ℕ) + 1 : ℝ) * (amp (n + 1 + 1) / √((n + 1 + 1).factorial : ℝ))) + √((n + 1 : ℕ) : ℝ) * (amp n / √(n.factorial : ℝ)) -
      (n + 1 + 1) * (amp (n + 1) / √((n + 1).factorial : ℝ)) = 0 := by
    rw [e1, e2, sqrt_factorial_succ n]
    rw [show n + 1 - 1 = n from rfl] at hrec
    push_cast at hrec
    field_simp
    linear_combination -hrec
  have e4 := congrArg (fun x : ℝ => (x : ℂ)) e3
  simp only [ladder, Nat.add_sub_cancel, hnu]
  push_cast at e4 ⊢
  linear_combination ((-Complex.I) ^ (n + 1)) * e4 +
    ((-Complex.I) ^ n * (√(n + 1 : ℝ) : ℂ) * ((amp n : ℂ) / (√(n.factorial : ℝ) : ℂ))) * 0 +
    ((-Complex.I) ^ (n + 1) * (√((n : ℝ) + 1 + 1) : ℂ) * ((amp (n + 1 + 1) : ℂ) / (√((n + 1 + 1).factorial : ℝ) : ℂ))) * Complex.I_mul_I

lemma ladder_flux (m : ℕ) : -2 * √(m + 1 : ℝ) * (conj (ladder m) * ladder (m + 1)).im = 2 * (amp m * amp (m + 1) / (m.factorial : ℝ)) := by
  have h1 : conj (ladder m) * ladder (m + 1) = -Complex.I * ((amp m / √(m.factorial : ℝ) * (amp (m + 1) / √((m + 1).factorial : ℝ)) : ℝ) : ℂ) := by
    simp only [ladder, map_mul, map_pow, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    have h2 : Complex.I ^ m * (-Complex.I) ^ m = 1 := by rw [← mul_pow]; simp
    push_cast
    rw [pow_succ]
    linear_combination (((amp m : ℂ) / (√(m.factorial : ℝ) : ℂ)) * (-Complex.I) * ((amp (m + 1) : ℂ) / (√((m + 1).factorial : ℝ) : ℂ))) * h2
  rw [h1, sqrt_factorial_succ]
  have h3 : √(m.factorial : ℝ) * √(m.factorial : ℝ) = (m.factorial : ℝ) := Real.mul_self_sqrt (by positivity)
  have h4 : √(m + 1 : ℝ) ≠ 0 := by positivity
  have h5 : √(m.factorial : ℝ) ≠ 0 := by positivity
  generalize √(m.factorial : ℝ) = s at h3 h5 ⊢
  simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [← h3]
  field_simp
  ring

/-- **The hypotheses of the tail balance hold together,** in a solution with a nonzero potential, forced on shell `0` only, whose
flux, collisional heating and perpendicular dissipation are positive. -/
theorem example_tail : ∃ (P : Plasma) (S : P.Stationary 1), S.ForcedUpTo 0 ∧ S.NoUpperFlux ∧ P.mMin = 0 ∧
    (∀ m, P.parallelVariance S.μ (S.g 0) m < ∞) ∧ (∃ p, ∀ t ω, S.φ t ω p ≠ 0) ∧ 0 < P.flux S.μ (S.g 0) 0 ∧
    0 < P.channel S.μ (S.g 0) 1 0 ∧ 0 < S.heatingAbove 0 ∧ 0 < S.perpLossAbove 0 := by
  have hF : (pairSolution 1 ladder).ForcedUpTo 0 := forcedUpTo_pair fun m hm => ladder_steady m hm
  have hflux : ∀ m, unitPlasma.flux (pairSolution 1 ladder).μ ((pairSolution 1 ladder).g 0) m = 2 * (amp m * amp (m + 1) / (m.factorial : ℝ)) :=
    fun m => (flux_pair 1 ladder m).trans (ladder_flux m)
  have hup : (pairSolution 1 ladder).NoUpperFlux := by
    unfold Stationary.NoUpperFlux
    have h1 : Tendsto (fun m : ℕ => 2 * (Real.exp 1 * Real.exp 1) * (1 / (m.factorial : ℝ))) atTop (𝓝 0) := by
      have := (FloorSemiring.tendsto_pow_div_factorial_atTop (1 : ℝ)).const_mul (2 * (Real.exp 1 * Real.exp 1))
      simpa using this
    refine squeeze_zero (fun m => ?_) (fun m => ?_) h1
    · rw [hflux]; have := amp_pos m; have := amp_pos (m + 1); positivity
    · rw [hflux]
      have h2 := amp_pos m
      have h3 := amp_pos (m + 1)
      have h4 := amp_le m
      have h5 := amp_le (m + 1)
      calc 2 * (amp m * amp (m + 1) / (m.factorial : ℝ)) ≤ 2 * (Real.exp 1 * Real.exp 1 / (m.factorial : ℝ)) := by gcongr
        _ = _ := by ring
  have hm : unitPlasma.mMin = 0 := by simp [mMin, unitPlasma]
  have hfin : ∀ m, unitPlasma.parallelVariance (pairSolution 1 ladder).μ ((pairSolution 1 ladder).g 0) m < ∞ := by
    intro m
    rw [parallelVariance_pair]
    exact ENNReal.mul_lt_top (by norm_num) (by simp [enorm_lt_top])
  have hb := (pairSolution 1 ladder).tail_balance zero_le_one hF hup (m := 0) (by rw [hm]; simp)
  have hpos : ∀ m, 0 < ‖ladder m‖ := by
    intro m
    have h1 := amp_pos m
    have h2 : 0 < amp m / √(m.factorial : ℝ) := by positivity
    simp only [ladder, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2]
    exact h2
  have hflux0 : 0 < unitPlasma.flux (pairSolution 1 ladder).μ ((pairSolution 1 ladder).g 0) 0 := by
    rw [hflux]; have := amp_pos 0; have := amp_pos (0 + 1); positivity
  refine ⟨unitPlasma, pairSolution 1 ladder, hF, hup, hm, hfin, ⟨(1, 0, 0), fun t ω => ?_⟩, hflux0, ?_, ?_, ?_⟩
  · change wave (1, 0, 0) ≠ 0
    simp [wave]
  · obtain ⟨h1, h2, -, h4⟩ := unitPlasma.flux_eq_channel_sub (μ := (pairSolution 1 ladder).μ) (pairSolution 1 ladder).measurable_g_zero 0
      (ENNReal.add_lt_top.2 ⟨hfin 0, hfin (0 + 1)⟩)
    rw [h4] at hflux0
    have h5 : 0 ≤ (unitPlasma.channel (pairSolution 1 ladder).μ ((pairSolution 1 ladder).g 0) (-1) 0).toReal := ENNReal.toReal_nonneg
    exact (ENNReal.toReal_pos_iff.1 (by linarith)).1
  · refine hb.1.tsum_pos (fun j => heating_nonneg zero_le_one _ _ _) 0 ?_
    unfold heating
    rw [shellVariance_pair]
    have := hpos (0 + 1 + 0)
    have h6 : unitPlasma.nuM 1 (0 + 1 + 0) = 1 := by simp [nuM, unitPlasma]
    rw [h6]; positivity
  · refine hb.2.1.tsum_pos (fun j => perpLoss_nonneg _ _ _) 0 ?_
    rw [perpLoss_pair]
    have := hpos (0 + 1 + 0)
    positivity

/-- **The hypotheses of the roughness criterion hold together** for a family with collisional heating at every `ν > 0`. -/
theorem example_onsager : ∃ (P : Plasma) (S : ∀ ν : ℝ, P.Stationary ν), (∀ ν, (S ν).ForcedUpTo 2) ∧ (∀ ν, (S ν).NoUpperFlux) ∧
    P.mMin = 0 ∧ (∀ m ≥ 2, ∃ B, ∀ ν, ∀ n ≤ m, shellVariance (S ν).μ ((S ν).g 0) n ≤ B) ∧
    (∀ ν, ∀ m ≥ 2, P.parallelVariance (S ν).μ ((S ν).g 0) m ≤ ENNReal.ofReal (1 * (m : ℝ) ^ (-(1 : ℝ)))) ∧
    ∀ ν > 0, 0 < (S ν).heatingTotal := by
  set z : ℕ → ℂ := fun m => if m ≤ 1 then 1 else 0 with hz
  have hz0 : ∀ m, 2 ≤ m → z m = 0 := fun m hm => if_neg (by omega)
  have hF : ∀ ν, (pairSolution ν z).ForcedUpTo 2 := fun ν => forcedUpTo_pair fun m hm => by
    rw [hz0 (m + 1) (by omega), hz0 (m - 1) (by omega), hz0 m (by omega)]; simp
  have hup : ∀ ν, (pairSolution ν z).NoUpperFlux := fun ν => by
    unfold Stationary.NoUpperFlux
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    rw [flux_pair, hz0 m hm]; simp
  have hm : unitPlasma.mMin = 0 := by simp [mMin, unitPlasma]
  refine ⟨unitPlasma, fun ν => pairSolution ν z, hF, hup, hm, fun m _ => ⟨2, fun ν n _ => ?_⟩, fun ν m hm => ?_, fun ν hν => ?_⟩
  · rw [shellVariance_pair]
    have : ‖z n‖ ≤ 1 := by simp only [hz]; split_ifs <;> simp
    nlinarith [norm_nonneg (z n)]
  · rw [parallelVariance_pair, hz0 m hm]; simp
  · have hs := ((pairSolution ν z).heatingTotal_eq hν.le (hF ν) (hup ν) (m := 2) (by rw [hm]; simp)).1
    refine hs.tsum_pos (fun j => heating_nonneg hν.le _ _ _) 1 ?_
    unfold heating
    rw [shellVariance_pair]
    have h6 : unitPlasma.nuM ν 1 = ν := by simp [nuM, unitPlasma]
    rw [h6]; simp [hz, hν]

end Plasma

end PlasmaEchoes
