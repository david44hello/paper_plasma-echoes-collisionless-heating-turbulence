-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.HalfLine

@[expose] public section

/-!
# Theorem 3.3 (3): the closed form at `ν = 0`, its moments and its reflection ratio
-/

namespace PlasmaEchoes

open Filter Set MeasureTheory Asymptotics
open scoped Topology ComplexConjugate ComplexOrder

/-! ### Moments -/

lemma hasSum_descFactorial_exp (y : ℝ) (k : ℕ) :
    HasSum (fun m : ℕ => (m.descFactorial k : ℝ) * (y ^ m / (m.factorial : ℝ))) (Real.exp y * y ^ k) := by
  rw [← hasSum_nat_add_iff' k]
  have h0 : ∑ i ∈ Finset.range k, ((i.descFactorial k : ℝ) * (y ^ i / (i.factorial : ℝ))) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hi)]; simp
  rw [h0, sub_zero]
  have h1 : HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp y
  refine (h1.mul_right (y ^ k)).congr_fun ?_ |> fun h => h
  intro n
  have h2 : ((n.factorial : ℝ)) * ((n + k).descFactorial k : ℝ) = ((n + k).factorial : ℝ) := by
    have := Nat.factorial_mul_descFactorial (Nat.le_add_left k n)
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this
  have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h4 : ((n + k).factorial : ℝ) ≠ 0 := by positivity
  rw [pow_add, ← h2]
  have h5 : ((n + k).descFactorial k : ℝ) ≠ 0 := by
    intro h; rw [h, mul_zero] at h2; exact h4 h2.symm
  field_simp

lemma hasSum_pow_exp (y : ℝ) (p : ℕ) : HasSum (fun m : ℕ => (m : ℝ) ^ p * (y ^ m / (m.factorial : ℝ)))
    (Real.exp y * ∑ k ∈ Finset.range (p + 1), (Nat.stirlingSecond p k : ℝ) * y ^ k) := by
  have h := hasSum_sum (s := Finset.range (p + 1)) fun k _ => (hasSum_descFactorial_exp y k).mul_left (Nat.stirlingSecond p k : ℝ)
  rw [Finset.mul_sum]
  convert h using 1
  · ext m
    have : ((m : ℝ)) ^ p = ∑ k ∈ Finset.range (p + 1), (Nat.stirlingSecond p k : ℝ) * (m.descFactorial k : ℝ) := by
      exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial m p
    rw [this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun k _ => by ring

lemma integrableOn_pow_exp {l : ℝ} (hl : 0 < l) (k : ℕ) : IntegrableOn (fun x : ℝ => x ^ k * Real.exp (-l * x)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := l) (by have := Nat.cast_nonneg (α := ℝ) k; linarith) one_pos hl
  simpa only [Real.rpow_natCast, Real.rpow_one] using h

lemma integral_pow_exp {l : ℝ} (hl : 0 < l) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ k * Real.exp (-l * x) = (k.factorial : ℝ) / l ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := l) (by positivity) hl
  rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] at h
  simp only [Real.rpow_natCast, ← neg_mul] at h
  rw [h, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, one_div, inv_pow]
  ring

lemma hasSum_halfMoment {l : ℝ} (hl : 0 < l) (p : ℕ) : HasSum (fun m : ℕ => (m : ℝ) ^ p * (halfMoment l (2 * m) / (m.factorial : ℝ)))
    (∑ k ∈ Finset.range (p + 1), (Nat.stirlingSecond p k : ℝ) * (((2 * k).factorial : ℝ) / l ^ (2 * k + 1))) := by
  set F : ℕ → ℝ → ℝ := fun m x => (m : ℝ) ^ p / (m.factorial : ℝ) * (x ^ (2 * m) * Real.exp (-l * x - x ^ 2)) with hF
  set f : ℝ → ℝ := fun x => ∑ k ∈ Finset.range (p + 1), (Nat.stirlingSecond p k : ℝ) * (x ^ (2 * k) * Real.exp (-l * x)) with hf
  have hsum : ∀ x, HasSum (fun m => F m x) (f x) := by
    intro x
    have h := (hasSum_pow_exp (x ^ 2) p).mul_right (Real.exp (-l * x - x ^ 2))
    convert h using 1
    · ext m; simp only [hF, pow_mul]; ring
    · simp only [hf]
      have h1 : Real.exp (-l * x) = Real.exp (x ^ 2) * Real.exp (-l * x - x ^ 2) := by rw [← Real.exp_add]; ring_nf
      rw [h1, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [pow_mul]; ring
  have hint : Integrable f (volume.restrict (Ioi 0)) := integrable_finsetSum _ fun k _ => (integrableOn_pow_exp hl (2 * k)).const_mul _
  have hpos : ∀ m x, x ∈ Ioi (0 : ℝ) → 0 ≤ F m x := fun m x hx => by
    have hx' : (0 : ℝ) < x := hx
    simp only [hF]; positivity
  have key := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (f := f) F
    (fun m => ((integrableOn_halfMoment hl.le (2 * m)).const_mul _).aestronglyMeasurable)
    (fun m => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos m x hx)])
    (Eventually.of_forall fun x => (hsum x).summable)
    (hint.congr (Eventually.of_forall fun x => (hsum x).tsum_eq.symm))
    (Eventually.of_forall hsum)
  convert key using 1
  · ext m
    simp only [hF]; rw [integral_const_mul]; unfold halfMoment; ring
  · simp only [hf]
    rw [integral_finsetSum _ fun k _ => (integrableOn_pow_exp hl (2 * k)).const_mul _]
    exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, integral_pow_exp hl]

section Analysis
variable {ω₀ γ D Q : ℝ}

lemma closedForm_moment' (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) (Q : ℝ) (p : ℕ) :
    HasSum (fun m : ℕ => (m : ℝ) ^ p * closedForm ω₀ γ D Q m m) (2 * Q * (√(1 + 2 * D / γ) / ω₀) *
      ∑ k ∈ Finset.range (p + 1), (Nat.stirlingSecond p k : ℝ) * (((2 * k).factorial : ℝ) / decayRate ω₀ γ D ^ (2 * k + 1))) := by
  refine ((hasSum_halfMoment (decayRate_pos hω hγ hD) p).mul_left (2 * Q * (√(1 + 2 * D / γ) / ω₀))).congr_fun ?_ |> fun h => h
  intro m
  rw [closedForm_diag hω hγ hD]; ring

/-- The weighted trace of the closed form is the Touchard coefficient times `Q₀`. -/
theorem closedForm_moment (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) (hQ : 0 < Q) {p : ℕ} (hp : 0 < p) :
    HasSum (fun m : ℕ => (m : ℝ) ^ p * closedForm ω₀ γ D Q m m) (Q * touchard ω₀ γ D p) := by
  convert closedForm_moment' hω hγ hD Q p using 1
  unfold touchard
  have h0 : Nat.stirlingSecond p 0 = 0 := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    simp
  have h1 : ∑ k ∈ Finset.range (p + 1), (Nat.stirlingSecond p k : ℝ) * (((2 * k).factorial : ℝ) / decayRate ω₀ γ D ^ (2 * k + 1)) =
      ∑ k ∈ Finset.Icc 1 p, (Nat.stirlingSecond p k : ℝ) * ((2 * k).factorial : ℝ) / decayRate ω₀ γ D ^ (2 * k + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos p), h0]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [show Finset.Ico 1 (p + 1) = Finset.Icc 1 p from Finset.Ico_add_one_right_eq_Icc 1 p]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1]; ring

lemma closedForm_symm (m n : ℕ) : closedForm ω₀ γ D Q m n = closedForm ω₀ γ D Q n m := by
  unfold closedForm
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)

lemma kineticDensity_nonneg (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) (x : ℝ) : 0 ≤ kineticDensity ω₀ γ D x := by
  obtain ⟨h1, h2⟩ := amp_pos' hω hγ hD
  unfold ampPlus at h1; unfold ampMinus at h2
  unfold kineticDensity
  split_ifs <;> positivity

lemma integrable_closedForm (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) (m n : ℕ) :
    Integrable fun x => kineticDensity ω₀ γ D x * hermiteWave m x * hermiteWave n x := by
  obtain ⟨h1, h2⟩ := integrable_density_mul hω hγ hD m n
  exact (integral_split (F := fun x => kineticDensity ω₀ γ D x * hermiteWave m x * hermiteWave n x) h1 h2).1

lemma closedForm_posSemidef (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) (hQ : 0 < Q) :
    Matrix.PosSemidef (Matrix.of fun m n => (closedForm ω₀ γ D Q m n : ℂ)) := by
  refine ⟨?_, fun x => ?_⟩
  · ext m n
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, Complex.conj_ofReal]
    rw [closedForm_symm]
  · have hterm : ∀ i j, star (x i) * (Matrix.of fun m n => (closedForm ω₀ γ D Q m n : ℂ)) i j * x j =
        ∫ t, star (x i) * ((2 * Q * (kineticDensity ω₀ γ D t * hermiteWave i t * hermiteWave j t) : ℝ) : ℂ) * x j := by
      intro i j
      rw [integral_mul_const, integral_const_mul]
      have h1 : ∫ t, ((2 * Q * (kineticDensity ω₀ γ D t * hermiteWave i t * hermiteWave j t) : ℝ) : ℂ) = (closedForm ω₀ γ D Q i j : ℂ) := by
        rw [integral_complex_ofReal, integral_const_mul]; rfl
      rw [h1]; rfl
    have hint : ∀ i j, Integrable fun t => star (x i) * ((2 * Q * (kineticDensity ω₀ γ D t * hermiteWave i t * hermiteWave j t) : ℝ) : ℂ) * x j :=
      fun i j => (((integrable_closedForm hω hγ hD i j).const_mul (2 * Q)).ofReal.const_mul _).mul_const _
    have hsum : (x.sum fun i xi => x.sum fun j xj => star xi * (Matrix.of fun m n => (closedForm ω₀ γ D Q m n : ℂ)) i j * xj) =
        ((∫ t, 2 * Q * kineticDensity ω₀ γ D t * ‖∑ i ∈ x.support, (hermiteWave i t : ℂ) * x i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Finsupp.sum]
      simp only [hterm]
      rw [← integral_complex_ofReal]
      have h2 : ∀ i ∈ x.support, ∑ j ∈ x.support, ∫ t, star (x i) * ((2 * Q * (kineticDensity ω₀ γ D t * hermiteWave i t * hermiteWave j t) : ℝ) : ℂ) * x j =
          ∫ t, ∑ j ∈ x.support, star (x i) * ((2 * Q * (kineticDensity ω₀ γ D t * hermiteWave i t * hermiteWave j t) : ℝ) : ℂ) * x j :=
        fun i _ => (integral_finsetSum _ fun j _ => hint i j).symm
      rw [Finset.sum_congr rfl h2, ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only
      have h3 : ((‖∑ i ∈ x.support, (hermiteWave i t : ℂ) * x i‖ ^ 2 : ℝ) : ℂ) =
          (∑ i ∈ x.support, (hermiteWave i t : ℂ) * star (x i)) * ∑ j ∈ x.support, (hermiteWave j t : ℂ) * x j := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, map_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by simp
      rw [Complex.ofReal_mul, h3, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [hsum]
    have : 0 ≤ ∫ t, 2 * Q * kineticDensity ω₀ γ D t * ‖∑ i ∈ x.support, (hermiteWave i t : ℂ) * x i‖ ^ 2 :=
      integral_nonneg fun t => by have := kineticDensity_nonneg hω hγ hD t; positivity
    exact_mod_cast this

/-! ### The equation -/

lemma halfMoment_rec {l : ℝ} (hl : 0 ≤ l) (s : ℕ) :
    2 * halfMoment l (s + 1) - s * halfMoment l (s - 1) = (if s = 0 then 1 else 0) - l * halfMoment l s := by
  rcases s with _ | s
  · have := halfMoment_zero hl
    simp; linarith
  · have := halfMoment_succ hl s
    simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, if_false]
    push_cast; linarith

/-- the real form of the equation at `ν = 0` -/
lemma closedForm_equation (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) (Q : ℝ) (m n : ℕ) :
    ω₀ * √(m + 1 : ℝ) * closedForm ω₀ γ D Q (m + 1) n - ω₀ * √(m : ℝ) * closedForm ω₀ γ D Q (m - 1) n +
      (ω₀ * √(n + 1 : ℝ) * closedForm ω₀ γ D Q m (n + 1) - ω₀ * √(n : ℝ) * closedForm ω₀ γ D Q m (n - 1)) +
      2 * γ * closedForm ω₀ γ D Q m n + 2 * D * (1 - (-1) ^ (m + n)) * closedForm ω₀ γ D Q m n =
    if m = 0 ∧ n = 0 then 2 * Q else 0 := by
  have hl := (decayRate_pos hω hγ hD).le
  have hjump := amp_jump hω hγ hD
  obtain ⟨hr1, hr2⟩ := amp_relations hω hγ hD
  have cf := fun m n => closedForm_eq hω hγ hD Q m n
  set l := decayRate ω₀ γ D
  set Ap := ampPlus ω₀ γ D
  set Am := ampMinus ω₀ γ D
  set W : ℝ := √(m.factorial : ℝ) * √(n.factorial : ℝ) with hW
  have hW0 : 0 < W := by positivity
  have sf : ∀ k : ℕ, √((k + 1).factorial : ℝ) = √(k + 1 : ℝ) * √(k.factorial : ℝ) := fun k => by
    rw [Nat.factorial_succ]; push_cast; rw [Real.sqrt_mul (by positivity)]
  set B : ℕ → ℝ := fun s => Ap + (-1) ^ s * Am with hB
  have hBs : ∀ s, B (s + 2) = B s := fun s => by simp only [hB, pow_add]; norm_num
  have e0 : closedForm ω₀ γ D Q m n = 2 * Q * B (m + n) * halfMoment l (m + n) / W := cf m n
  have e1 : √(m + 1 : ℝ) * closedForm ω₀ γ D Q (m + 1) n = 2 * Q * B (m + n + 1) * halfMoment l (m + n + 1) / W := by
    rw [cf, sf, show m + 1 + n = m + n + 1 by ring]
    simp only [hW, hB]; field_simp
  have e2 : √(n + 1 : ℝ) * closedForm ω₀ γ D Q m (n + 1) = 2 * Q * B (m + n + 1) * halfMoment l (m + n + 1) / W := by
    rw [cf, sf, show m + (n + 1) = m + n + 1 by ring]
    simp only [hW, hB]; field_simp
  have e3 : √(m : ℝ) * closedForm ω₀ γ D Q (m - 1) n = 2 * Q * B (m + n + 1) * (m * halfMoment l (m + n - 1)) / W := by
    rcases m with _ | k
    · simp
    · rw [Nat.add_sub_cancel, cf, show k + 1 + n + 1 = k + n + 2 by ring, hBs, show k + 1 + n - 1 = k + n by omega]
      simp only [hW, sf, hB]
      have h1 : √((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
      push_cast at h1 ⊢
      rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (2 * Q * (Ap + (-1) ^ (k + n) * Am) * halfMoment l (k + n) * √(k.factorial : ℝ) * √(n.factorial : ℝ)) * h1
  have e4 : √(n : ℝ) * closedForm ω₀ γ D Q m (n - 1) = 2 * Q * B (m + n + 1) * (n * halfMoment l (m + n - 1)) / W := by
    rcases n with _ | k
    · simp
    · rw [Nat.add_sub_cancel, cf, show m + (k + 1) + 1 = m + k + 2 by ring, hBs, show m + (k + 1) - 1 = m + k by omega]
      simp only [hW, sf, hB]
      have h1 : √((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
      push_cast at h1 ⊢
      rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (2 * Q * (Ap + (-1) ^ (m + k) * Am) * halfMoment l (m + k) * √(m.factorial : ℝ) * √(k.factorial : ℝ)) * h1
  have hrec := halfMoment_rec hl (m + n)
  have hmn : ((m + n : ℕ) : ℝ) = m + n := by push_cast; ring
  rw [hmn] at hrec
  have hall : ω₀ * √(m + 1 : ℝ) * closedForm ω₀ γ D Q (m + 1) n - ω₀ * √(m : ℝ) * closedForm ω₀ γ D Q (m - 1) n +
      (ω₀ * √(n + 1 : ℝ) * closedForm ω₀ γ D Q m (n + 1) - ω₀ * √(n : ℝ) * closedForm ω₀ γ D Q m (n - 1)) +
      2 * γ * closedForm ω₀ γ D Q m n + 2 * D * (1 - (-1) ^ (m + n)) * closedForm ω₀ γ D Q m n =
      2 * Q / W * (ω₀ * B (m + n + 1) * (2 * halfMoment l (m + n + 1) - (m + n) * halfMoment l (m + n - 1)) +
        (2 * γ + 2 * D * (1 - (-1) ^ (m + n))) * (B (m + n) * halfMoment l (m + n))) := by
    have : ∀ a b : ℝ, ω₀ * a * b = ω₀ * (a * b) := fun a b => mul_assoc _ _ _
    rw [this, this, this, this, e1, e2, e3, e4, e0]; ring
  rw [hall, hrec]
  by_cases h0 : m = 0 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := h0
    simp only [hW, hB]
    simp only [Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, mul_one, div_one, add_zero, zero_add, pow_zero, pow_one, if_true, and_self,
      one_mul, neg_mul, sub_self, mul_zero]
    linear_combination (2 * Q) * hjump + (2 * Q * halfMoment l 0) * (hr1 + hr2) / 1 * 1
  · have hs : m + n ≠ 0 := by omega
    rw [if_neg h0, if_neg hs]
    rcases Nat.even_or_odd (m + n) with he | ho
    · simp only [hB, he.neg_one_pow, pow_succ]
      linear_combination (2 * Q / W * halfMoment l (m + n)) * (hr1 + hr2)
    · simp only [hB, ho.neg_one_pow, pow_succ]
      linear_combination (2 * Q / W * halfMoment l (m + n)) * (hr1 - hr2)

end Analysis

/-! ### The reflection ratio -/

/-- `J_{k+1}² ≤ J_k J_{k+2}` -/
lemma halfMoment_sq_le {l : ℝ} (hl : 0 ≤ l) (k : ℕ) : halfMoment l (k + 1) ^ 2 ≤ halfMoment l k * halfMoment l (k + 2) := by
  have h0 := integrableOn_halfMoment hl k
  have h1 := integrableOn_halfMoment hl (k + 1)
  have h2 := integrableOn_halfMoment hl (k + 2)
  have hp := halfMoment_pos hl k
  set t := halfMoment l (k + 1) / halfMoment l k with ht
  have h3 : 0 ≤ ∫ x in Ioi (0 : ℝ), (x ^ (k + 2) * Real.exp (-l * x - x ^ 2) - 2 * t * (x ^ (k + 1) * Real.exp (-l * x - x ^ 2)) +
      t ^ 2 * (x ^ k * Real.exp (-l * x - x ^ 2))) := by
    refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
    have hx' : (0 : ℝ) < x := hx
    have : x ^ (k + 2) * Real.exp (-l * x - x ^ 2) - 2 * t * (x ^ (k + 1) * Real.exp (-l * x - x ^ 2)) +
      t ^ 2 * (x ^ k * Real.exp (-l * x - x ^ 2)) = x ^ k * Real.exp (-l * x - x ^ 2) * (x - t) ^ 2 := by ring
    rw [this]; positivity
  rw [integral_add (h2.fun_sub (h1.const_mul _)) (h0.const_mul _), integral_sub h2 (h1.const_mul _), integral_const_mul, integral_const_mul] at h3
  change 0 ≤ halfMoment l (k + 2) - 2 * t * halfMoment l (k + 1) + t ^ 2 * halfMoment l k at h3
  have h4 : halfMoment l (k + 1) = t * halfMoment l k := by rw [ht]; field_simp
  rw [h4] at h3 ⊢
  nlinarith

lemma tendsto_ratios {l : ℝ} (hl : 0 ≤ l) :
    Tendsto (fun m : ℕ => halfMoment l (2 * m + 1) / halfMoment l (2 * m) / √(m + 1 : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun m : ℕ => halfMoment l (2 * m + 2) / halfMoment l (2 * m) / (m + 1 : ℝ)) atTop (𝓝 1) := by
  set r : ℕ → ℝ := fun k => halfMoment l (k + 1) / halfMoment l k with hr
  have hJ := halfMoment_pos hl
  have hr0 : ∀ k, 0 < r k := fun k => div_pos (hJ _) (hJ _)
  have hrec : ∀ k : ℕ, (k : ℝ) + 1 = l * r k + 2 * (r k * r (k + 1)) := by
    intro k
    have h1 := halfMoment_succ hl k
    have h2 := (hJ k).ne'
    have h3 := (hJ (k + 1)).ne'
    simp only [hr]; field_simp; linarith
  have hmono : ∀ k, r k ≤ r (k + 1) := by
    intro k
    simp only [hr]
    rw [div_le_div_iff₀ (hJ _) (hJ _)]
    nlinarith [halfMoment_sq_le hl k]
  have hup : ∀ k : ℕ, 2 * r k ^ 2 ≤ k + 1 := fun k => by
    rw [hrec k]; nlinarith [hmono k, hr0 k, mul_nonneg hl (hr0 k).le]
  -- with `s = √(m + 1)`
  have hs0 : ∀ m : ℕ, 0 < √(m + 1 : ℝ) := fun m => by positivity
  have hsq : ∀ m : ℕ, √(m + 1 : ℝ) ^ 2 = m + 1 := fun m => Real.sq_sqrt (by positivity)
  have hub : ∀ m : ℕ, r (2 * m) / √(m + 1 : ℝ) ≤ 1 := by
    intro m
    rw [div_le_one (hs0 m)]
    refine le_of_sq_le_sq ?_ (hs0 m).le
    have := hup (2 * m)
    push_cast at this
    rw [hsq]; nlinarith
  have hub1 : ∀ m : ℕ, r (2 * m + 1) ≤ √(m + 1 : ℝ) := by
    intro m
    refine le_of_sq_le_sq ?_ (hs0 m).le
    have := hup (2 * m + 1)
    push_cast at this
    rw [hsq]; nlinarith
  have hinv : Tendsto (fun m : ℕ => 1 / √(m + 1 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => √(m + 1 : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact h1.inv_tendsto_atTop.congr fun m => by simp
  have hlb : ∀ m : ℕ, 1 - (l + 1) * (1 / √(m + 1 : ℝ)) ≤ r (2 * m) / √(m + 1 : ℝ) := by
    intro m
    have h1 := hrec (2 * m)
    have h2 := hub1 m
    have h3 := hs0 m
    have h4 := hsq m
    have h5 := hr0 (2 * m)
    push_cast at h1
    set s := √(m + 1 : ℝ)
    have hs1 : 1 ≤ s := by
      have : (1 : ℝ) ^ 2 ≤ s ^ 2 := by rw [h4]; have := Nat.cast_nonneg (α := ℝ) m; linarith
      exact le_of_sq_le_sq this h3.le
    have h6 : 2 * s ^ 2 - 1 ≤ r (2 * m) * (l + 2 * s) := by nlinarith
    rw [show 1 - (l + 1) * (1 / s) = (s - (l + 1)) / s by field_simp]
    gcongr
    by_contra hc
    rw [not_le] at hc
    have h7 : 0 < l + 2 * s := by linarith
    nlinarith [mul_lt_mul_of_pos_right hc h7, mul_nonneg hl hl, mul_nonneg hl h3.le]
  have T1 : Tendsto (fun m : ℕ => r (2 * m) / √(m + 1 : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlb hub
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul (l + 1))
  refine ⟨T1, ?_⟩
  have hprod : ∀ m : ℕ, halfMoment l (2 * m + 2) / halfMoment l (2 * m) / (m + 1 : ℝ) =
      1 - 1 / 2 * (1 / √(m + 1 : ℝ)) ^ 2 - l / 2 * (r (2 * m) / √(m + 1 : ℝ)) * (1 / √(m + 1 : ℝ)) := by
    intro m
    have h1 := hrec (2 * m)
    push_cast at h1
    have h2 : halfMoment l (2 * m + 2) / halfMoment l (2 * m) = r (2 * m) * r (2 * m + 1) := by
      simp only [hr]
      have h2 := (hJ (2 * m)).ne'
      have h3 := (hJ (2 * m + 1)).ne'
      field_simp
    have h3 := hs0 m
    have h4 := hsq m
    rw [h2]
    set s := √(m + 1 : ℝ)
    have h5 : r (2 * m) * r (2 * m + 1) = (2 * s ^ 2 - 1 - l * r (2 * m)) / 2 := by rw [h4]; linarith
    rw [h5, ← h4]
    field_simp
  simp only [hprod]
  have T2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub ((hinv.pow 2).const_mul (1 / 2))).sub ((T1.const_mul (l / 2)).mul hinv)
  simpa using T2

namespace Ladder

variable {L : Ladder}

lemma link_top (hM : L.M = ⊤) (m : ℕ) : L.link m = L.omega * √(m : ℝ) := by
  unfold link; rw [hM, if_pos (ENat.coe_lt_top m)]

/-- **Theorem 3.3 (3), the closed form.** On all shells, at `ν = 0`, the matrix `2 Q₀ ∫ ρ v_m v_n` is a covariance matrix and solves the equation. -/
theorem closedForm_solves (hL : L.Admissible) (hM : L.M = ⊤) (hν : L.nu = 0) {D : ℝ} (hD : 0 ≤ D) :
    L.IsCovariance (fun m n => (closedForm L.omega L.gamma D L.Q m n : ℂ)) ∧
      L.Kraichnan D fun m n => (closedForm L.omega L.gamma D L.Q m n : ℂ) := by
  have hω := hL.omega_pos
  have hγ : 0 < L.gamma := by have := hL.sink; rwa [hν, add_zero] at this
  refine ⟨⟨closedForm_posSemidef hω hγ hD hL.Q_pos, ?_, ?_⟩, ?_⟩
  · have := (closedForm_moment' hω hγ hD L.Q 0).summable
    simpa using this
  · intro m n h
    exact absurd ⟨by rw [hM]; exact ENat.coe_lt_top m, by rw [hM]; exact ENat.coe_lt_top n⟩ h
  · intro m n
    have h := closedForm_equation hω hγ hD L.Q m n
    have h1 := congrArg (fun x : ℝ => (x : ℂ)) h
    simp only [lyapunov, stream, link_top hM, damping, hν, source]
    push_cast at h1 ⊢
    split_ifs at h1 ⊢
    · rw [pow_add] at h1
      push_cast at h1
      linear_combination h1
    · rw [pow_add] at h1
      push_cast at h1
      linear_combination h1

/-- **Theorem 3.3 (3a).** On all shells the reflection ratio of the closed form tends to the constant `R_∞ ∈ [0, 1)`. -/
theorem reflection_limit (hM : L.M = ⊤) (hω : 0 < L.omega) (hγ : 0 < L.gamma) (hQ : 0 < L.Q) {D : ℝ} (hD : 0 ≤ D) :
    Tendsto (L.reflection fun m n => (closedForm L.omega L.gamma D L.Q m n : ℂ)) atTop (𝓝 (limitReflection L.gamma D)) ∧
      limitReflection L.gamma D ∈ Ico 0 1 ∧ (0 < D → 0 < limitReflection L.gamma D) ∧ (D = 0 → limitReflection L.gamma D = 0) := by
  have hR := limitReflection_mem hγ hD
  refine ⟨?_, hR, fun h => ?_, fun h => ?_⟩
  · obtain ⟨hAp, hAm⟩ := amp_pos' hω hγ hD
    have hAR : ampMinus L.omega L.gamma D = limitReflection L.gamma D * ampPlus L.omega L.gamma D := by unfold ampMinus ampPlus; ring
    have hl := (decayRate_pos hω hγ hD).le
    obtain ⟨T1, T2⟩ := tendsto_ratios hl
    have hJ := halfMoment_pos hl
    have cf := fun m n => closedForm_eq hω hγ hD L.Q m n
    set l := decayRate L.omega L.gamma D
    set Ap := ampPlus L.omega L.gamma D
    set R := limitReflection L.gamma D
    set x : ℕ → ℝ := fun m => halfMoment l (2 * m + 2) / halfMoment l (2 * m) / (m + 1 : ℝ) with hx
    set y : ℕ → ℝ := fun m => halfMoment l (2 * m + 1) / halfMoment l (2 * m) / √(m + 1 : ℝ) with hy
    have key : ∀ m : ℕ, L.reflection (fun m n => (closedForm L.omega L.gamma D L.Q m n : ℂ)) m =
        ((1 + R) * (1 + x m) - 2 * ((1 - R) * y m)) / ((1 + R) * (1 + x m) + 2 * ((1 - R) * y m)) := by
      intro m
      have hlink : 0 < L.link (m + 1) := by rw [link_top hM]; positivity
      set c : ℝ := 2 * L.Q * Ap * halfMoment l (2 * m) / (m.factorial : ℝ) with hc
      have hc0 : 0 < c := by have := hJ (2 * m); positivity
      have hs : √((m : ℝ) + 1) ≠ 0 := by positivity
      have hsq : √((m : ℝ) + 1) * √((m : ℝ) + 1) = m + 1 := Real.mul_self_sqrt (by positivity)
      have hfs : √((m + 1).factorial : ℝ) = √(m + 1 : ℝ) * √(m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; rw [Real.sqrt_mul (by positivity)]
      have hff : √(m.factorial : ℝ) * √(m.factorial : ℝ) = (m.factorial : ℝ) := Real.mul_self_sqrt (by positivity)
      have hJ0 := (hJ (2 * m)).ne'
      have c1 : closedForm L.omega L.gamma D L.Q m m = c * (1 + R) := by
        rw [cf, hff, ← two_mul, (even_two_mul m).neg_one_pow, hAR, hc]; ring
      have c2 : closedForm L.omega L.gamma D L.Q (m + 1) (m + 1) = c * ((1 + R) * x m) := by
        rw [cf, hfs, show m + 1 + (m + 1) = 2 * m + 2 by ring, show 2 * m + 2 = 2 * (m + 1) by ring,
          (even_two_mul (m + 1)).neg_one_pow, hAR, hc, hx,
          show √((m : ℝ) + 1) * √(m.factorial : ℝ) * (√((m : ℝ) + 1) * √(m.factorial : ℝ)) = (m + 1) * (m.factorial : ℝ) by
            linear_combination (√(m.factorial : ℝ) * √(m.factorial : ℝ)) * hsq + (m + 1 : ℝ) * hff]
        simp only [show 2 * (m + 1) = 2 * m + 2 by ring]
        field_simp
      have c3 : closedForm L.omega L.gamma D L.Q m (m + 1) = c * ((1 - R) * y m) := by
        rw [cf, hfs, show m + (m + 1) = 2 * m + 1 by ring, pow_succ, (even_two_mul m).neg_one_pow, hAR, hc, hy,
          show √(m.factorial : ℝ) * (√((m : ℝ) + 1) * √(m.factorial : ℝ)) = √((m : ℝ) + 1) * (m.factorial : ℝ) by
            linear_combination √((m : ℝ) + 1) * hff]
        simp only
        field_simp
        ring
      unfold reflection channel
      simp only [Complex.ofReal_re, c1, c2, c3, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      rw [show L.link (m + 1) * ((c * (1 + R) + c * ((1 + R) * x m) + 2 * -1 * (c * ((1 - R) * y m))) / 4) =
          (L.link (m + 1) * c / 4) * ((1 + R) * (1 + x m) - 2 * ((1 - R) * y m)) by ring,
        show L.link (m + 1) * ((c * (1 + R) + c * ((1 + R) * x m) + 2 * 1 * (c * ((1 - R) * y m))) / 4) =
          (L.link (m + 1) * c / 4) * ((1 + R) * (1 + x m) + 2 * ((1 - R) * y m)) by ring]
      exact mul_div_mul_left _ _ (by positivity)
    have hlim : Tendsto (fun m => ((1 + R) * (1 + x m) - 2 * ((1 - R) * y m)) / ((1 + R) * (1 + x m) + 2 * ((1 - R) * y m))) atTop
        (𝓝 (((1 + R) * (1 + 1) - 2 * ((1 - R) * 1)) / ((1 + R) * (1 + 1) + 2 * ((1 - R) * 1)))) := by
      have a1 := (T2.const_add 1).const_mul (1 + R)
      have a2 := (T1.const_mul (1 - R)).const_mul 2
      exact (a1.sub a2).div (a1.add a2) (by norm_num; ring_nf; norm_num)
    have hval : ((1 + R) * (1 + 1) - 2 * ((1 - R) * 1)) / ((1 + R) * (1 + 1) + 2 * ((1 - R) * 1)) = R := by
      rw [div_eq_iff (by ring_nf; norm_num)]; ring
    rw [hval] at hlim
    exact hlim.congr fun m => (key m).symm
  · unfold limitReflection; positivity
  · unfold limitReflection; rw [h]; simp

end Ladder

end PlasmaEchoes
