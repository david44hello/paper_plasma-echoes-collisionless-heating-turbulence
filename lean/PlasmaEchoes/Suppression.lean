-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Defs

@[expose] public section

/-!
# Theorem 3.3 (3c): the suppression ratio
-/

namespace PlasmaEchoes

open Filter Set MeasureTheory Asymptotics
open scoped Topology ComplexConjugate ComplexOrder

section Analysis
variable {ω₀ γ D Q : ℝ}

private lemma touchard_expansion (hω : 0 < ω₀) (hγ : 0 < γ)
    (hD : 0 ≤ D) (p : ℕ) :
    touchard ω₀ γ D p =
      (2 / ω₀) *
        ∑ k ∈ Finset.Icc 1 p,
          touchardWeight ω₀ γ p k / (1 + 2 * D / γ) ^ k := by
  have ha : 0 < 1 + 2 * D / γ := by positivity
  have hlam : 2 * γ / ω₀ ≠ 0 := ne_of_gt (by positivity)
  have hs : Real.sqrt (1 + 2 * D / γ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 ha)
  have hrad :
      γ * (γ + 2 * D) = γ ^ 2 * (1 + 2 * D / γ) := by
    field_simp [ne_of_gt hγ] <;> ring
  have hfactor :
      decayRate ω₀ γ D =
        (2 * γ / ω₀) * Real.sqrt (1 + 2 * D / γ) := by
    unfold decayRate
    rw [hrad, Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq (le_of_lt hγ)]
    ring
  have hcancel (c u v t : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (ht : t ≠ 0) :
      t * (c / (u * (v * t))) = c / u / v := by
    field_simp [hu, hv, ht] <;> ring
  unfold touchard
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hpow :
      Real.sqrt (1 + 2 * D / γ) ^ (2 * k + 1) =
        (1 + 2 * D / γ) ^ k * Real.sqrt (1 + 2 * D / γ) := by
    rw [pow_add, pow_one, pow_mul, Real.sq_sqrt (le_of_lt ha)]
  rw [hfactor, mul_pow, hpow]
  unfold touchardWeight
  exact hcancel _ _ _ _ (pow_ne_zero _ hlam)
    (pow_ne_zero _ (ne_of_gt ha)) hs

private lemma touchardWeight_nonneg (hω : 0 < ω₀) (hγ : 0 < γ)
    (p k : ℕ) :
    0 ≤ touchardWeight ω₀ γ p k := by
  unfold touchardWeight
  positivity

/-- **Theorem 3.3 (3c), the suppression ratio** with `a = 1 + 2 D / γ`. -/
theorem suppression_ratio (hω : 0 < ω₀) (hγ : 0 < γ) (hD : 0 ≤ D) {p : ℕ} (hp : 0 < p) :
    touchard ω₀ γ D p / touchard ω₀ γ 0 p =
      (∑ k ∈ Finset.Icc 1 p, touchardWeight ω₀ γ p k / (1 + 2 * D / γ) ^ k) / ∑ k ∈ Finset.Icc 1 p, touchardWeight ω₀ γ p k ∧
    (p = 1 → touchard ω₀ γ D p / touchard ω₀ γ 0 p = (1 + 2 * D / γ)⁻¹) := by
  have hzero :
      touchard ω₀ γ 0 p =
        (2 / ω₀) * ∑ k ∈ Finset.Icc 1 p, touchardWeight ω₀ γ p k := by
    simpa using
      (touchard_expansion (D := 0) hω hγ (by norm_num) p)
  have hc : (2 / ω₀ : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hratio :
      touchard ω₀ γ D p / touchard ω₀ γ 0 p =
        (∑ k ∈ Finset.Icc 1 p,
          touchardWeight ω₀ γ p k / (1 + 2 * D / γ) ^ k) /
          ∑ k ∈ Finset.Icc 1 p, touchardWeight ω₀ γ p k := by
    rw [touchard_expansion hω hγ hD p, hzero]
    exact mul_div_mul_left _ _ hc
  refine ⟨hratio, ?_⟩
  intro hp1
  subst p
  rw [hratio]
  simp only [Finset.Icc_self, Finset.sum_singleton, pow_one]
  have hw : 0 < touchardWeight ω₀ γ 1 1 := by
    norm_num [touchardWeight, Nat.stirlingSecond] <;> positivity
  calc
    _ = (touchardWeight ω₀ γ 1 1 / touchardWeight ω₀ γ 1 1) /
        (1 + 2 * D / γ) := by
      rw [div_div, div_div,
        mul_comm (1 + 2 * D / γ) (touchardWeight ω₀ γ 1 1)]
    _ = _ := by
      rw [div_self (ne_of_gt hw), one_div]

/-- At fixed `γ` and `ω₀` the ratio behaves like `w₁ / ∑ w_k · a⁻¹` as `a → ∞`. -/
theorem suppression_strong_echo (hω : 0 < ω₀) (hγ : 0 < γ) {p : ℕ} (hp : 0 < p) :
    Tendsto (fun D : ℝ => (1 + 2 * D / γ) * (touchard ω₀ γ D p / touchard ω₀ γ 0 p)) atTop
      (𝓝 (touchardWeight ω₀ γ p 1 / ∑ k ∈ Finset.Icc 1 p, touchardWeight ω₀ γ p k)) := by
  classical
  let a : ℝ → ℝ := fun D => 1 + 2 * D / γ
  let w : ℕ → ℝ := touchardWeight ω₀ γ p
  let W : ℝ := ∑ k ∈ Finset.Icc 1 p, w k
  have haTop : Tendsto a atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop ((b - 1) * γ / 2)] with D hD
    change b ≤ 1 + 2 * D / γ
    have hmul : (b - 1) * γ ≤ 2 * D := by linarith
    have hdiv : b - 1 ≤ 2 * D / γ := (le_div_iff₀ hγ).2 hmul
    linarith
  have hinv :
      Tendsto (fun D : ℝ => (a D)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp haTop
  have hsum :
      Tendsto
        (fun D : ℝ =>
          ∑ k ∈ Finset.Icc 1 p, w k * (a D)⁻¹ ^ (k - 1))
        atTop
        (𝓝 (∑ k ∈ Finset.Icc 1 p, w k * (0 : ℝ) ^ (k - 1))) := by
    apply tendsto_finset_sum
    intro k hk
    exact tendsto_const_nhds.mul (hinv.pow (k - 1))
  have hmem : 1 ∈ Finset.Icc 1 p := by
    simp only [Finset.mem_Icc]
    omega
  have hsum0 :
      (∑ k ∈ Finset.Icc 1 p, w k * (0 : ℝ) ^ (k - 1)) = w 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro k hk hne
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hexp : k - 1 ≠ 0 := by omega
      simp [hexp]
    · intro hn
      exact (hn hmem).elim
  have hlim :
      Tendsto
        (fun D : ℝ =>
          (∑ k ∈ Finset.Icc 1 p, w k * (a D)⁻¹ ^ (k - 1)) / W)
        atTop (𝓝 (w 1 / W)) := by
    simpa only [hsum0] using hsum.div_const W
  have heq :
      (fun D : ℝ =>
        (∑ k ∈ Finset.Icc 1 p, w k * (a D)⁻¹ ^ (k - 1)) / W) =ᶠ[atTop]
      (fun D : ℝ =>
        a D * (touchard ω₀ γ D p / touchard ω₀ γ 0 p)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with D hD
    have ha : 0 < a D := by
      dsimp [a]
      positivity
    rw [(suppression_ratio hω hγ hD hp).1]
    change
      (∑ k ∈ Finset.Icc 1 p, w k * (a D)⁻¹ ^ (k - 1)) / W =
        a D * ((∑ k ∈ Finset.Icc 1 p, w k / a D ^ k) / W)
    rw [← mul_div_assoc]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow : a D ^ k = a D ^ (k - 1) * a D := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpow]
    simp only [← one_div, div_pow, one_pow]
    field_simp [ne_of_gt ha] <;> ring
  exact (tendsto_congr' heq).mp hlim

private noncomputable def suppressionPoly (p : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 p,
    (Nat.stirlingSecond p k : ℝ) * ((2 * k).factorial : ℝ) * x ^ (p - k)

private lemma suppression_scaled_sum {x a : ℝ}
    (hx : x ≠ 0) (ha : a ≠ 0) (p : ℕ) :
    x ^ (2 * p + 1) * a ^ p *
      (∑ k ∈ Finset.Icc 1 p,
        ((Nat.stirlingSecond p k : ℝ) * ((2 * k).factorial : ℝ) /
          x ^ (2 * k + 1)) / a ^ k) =
      suppressionPoly p (x ^ 2 * a) := by
  unfold suppressionPoly
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkp : k ≤ p := (Finset.mem_Icc.mp hk).2
  have hxp :
      x ^ (2 * p + 1) = x ^ (2 * k + 1) * (x ^ 2) ^ (p - k) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hap : a ^ p = a ^ k * a ^ (p - k) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hxp, hap, mul_pow]
  field_simp [hx, ha] <;> ring

private lemma touchard_normalized (hω : 0 < ω₀) (hγ : 0 < γ)
    (hD : 0 ≤ D) {p : ℕ} (hp : 0 < p) :
    (1 + 2 * D / γ) ^ p * (touchard ω₀ γ D p / touchard ω₀ γ 0 p) =
      suppressionPoly p ((2 * γ / ω₀) ^ 2 * (1 + 2 * D / γ)) /
        suppressionPoly p ((2 * γ / ω₀) ^ 2) := by
  let x : ℝ := 2 * γ / ω₀
  let a : ℝ := 1 + 2 * D / γ
  have hx : x ≠ 0 := ne_of_gt (by
    dsimp [x]
    positivity)
  have ha : a ≠ 0 := ne_of_gt (by
    dsimp [a]
    positivity)
  have hnum :
      x ^ (2 * p + 1) * a ^ p *
        (∑ k ∈ Finset.Icc 1 p, touchardWeight ω₀ γ p k / a ^ k) =
      suppressionPoly p (x ^ 2 * a) := by
    simpa only [touchardWeight, x] using
      (suppression_scaled_sum (x := x) (a := a) hx ha p)
  have hden :
      x ^ (2 * p + 1) *
        (∑ k ∈ Finset.Icc 1 p, touchardWeight ω₀ γ p k) =
      suppressionPoly p (x ^ 2) := by
    simpa only [one_pow, mul_one, div_one, touchardWeight, x] using
      (suppression_scaled_sum (x := x) (a := 1) hx one_ne_zero p)
  rw [(suppression_ratio hω hγ hD hp).1]
  change
    a ^ p *
      ((∑ k ∈ Finset.Icc 1 p, touchardWeight ω₀ γ p k / a ^ k) /
        ∑ k ∈ Finset.Icc 1 p, touchardWeight ω₀ γ p k) =
      suppressionPoly p (x ^ 2 * a) / suppressionPoly p (x ^ 2)
  rw [← hnum, ← hden, mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero (2 * p + 1) hx), mul_div_assoc]

private lemma suppressionPoly_zero {p : ℕ} (hp : 0 < p) :
    suppressionPoly p 0 = ((2 * p).factorial : ℝ) := by
  have hmem : p ∈ Finset.Icc 1 p := by
    simp only [Finset.mem_Icc]
    omega
  unfold suppressionPoly
  rw [Finset.sum_eq_single p]
  · simp [Nat.stirlingSecond_self]
  · intro k hk hne
    have hkp : k ≤ p := (Finset.mem_Icc.mp hk).2
    have hexp : p - k ≠ 0 := by omega
    simp [hexp]
  · intro hn
    exact (hn hmem).elim

private lemma suppressionPoly_tendsto_zero {ι : Type*} {l : Filter ι}
    {f : ι → ℝ} (hf : Tendsto f l (𝓝 0)) (p : ℕ) :
    Tendsto (fun i => suppressionPoly p (f i)) l
      (𝓝 (suppressionPoly p 0)) := by
  unfold suppressionPoly
  apply tendsto_finset_sum
  intro k hk
  exact tendsto_const_nhds.mul (hf.pow (p - k))

/-- In the weak-drainage window `γ ≪ D ≪ ω₀² / γ` the ratio behaves like `a^(-p)`. -/
theorem suppression_window {ι : Type*} {l : Filter ι} {ω g d : ι → ℝ} (hpos : ∀ᶠ i in l, 0 < ω i ∧ 0 < g i ∧ 0 < d i)
    (h1 : Tendsto (fun i => d i / g i) l atTop) (h2 : Tendsto (fun i => d i / (ω i ^ 2 / g i)) l (𝓝 0)) {p : ℕ} (hp : 0 < p) :
    Tendsto (fun i => (1 + 2 * d i / g i) ^ p * (touchard (ω i) (g i) (d i) p / touchard (ω i) (g i) 0 p)) l (𝓝 1) := by
  have hbase :
      Tendsto (fun i => (2 * g i / ω i) ^ 2) l (𝓝 (0 : ℝ)) := by
    have hfour : Tendsto (fun _ : ι => (4 : ℝ)) l (𝓝 4) :=
      tendsto_const_nhds
    have hlim := hfour.mul (h2.div_atTop h1)
    have heq :
        (fun i => 4 * ((d i / (ω i ^ 2 / g i)) / (d i / g i))) =ᶠ[l]
        (fun i => (2 * g i / ω i) ^ 2) := by
      filter_upwards [hpos] with i hi
      rcases hi with ⟨hωi, hgi, hdi⟩
      field_simp [ne_of_gt hωi, ne_of_gt hgi, ne_of_gt hdi] <;> ring
    exact (tendsto_congr' heq).mp (by
      simpa only [mul_zero] using hlim)
  have hproduct :
      Tendsto
        (fun i => (2 * g i / ω i) ^ 2 * (1 + 2 * d i / g i))
        l (𝓝 (0 : ℝ)) := by
    have height : Tendsto (fun _ : ι => (8 : ℝ)) l (𝓝 8) :=
      tendsto_const_nhds
    have hlim := hbase.add (height.mul h2)
    have heq :
        (fun i => (2 * g i / ω i) ^ 2 + 8 * (d i / (ω i ^ 2 / g i))) =ᶠ[l]
        (fun i => (2 * g i / ω i) ^ 2 * (1 + 2 * d i / g i)) := by
      filter_upwards [hpos] with i hi
      rcases hi with ⟨hωi, hgi, hdi⟩
      field_simp [ne_of_gt hωi, ne_of_gt hgi, ne_of_gt hdi] <;> ring
    exact (tendsto_congr' heq).mp (by
      simpa only [mul_zero, add_zero] using hlim)
  have hnum :
      Tendsto
        (fun i =>
          suppressionPoly p ((2 * g i / ω i) ^ 2 * (1 + 2 * d i / g i)))
        l (𝓝 ((2 * p).factorial : ℝ)) := by
    simpa only [suppressionPoly_zero hp] using
      (suppressionPoly_tendsto_zero hproduct p)
  have hden :
      Tendsto (fun i => suppressionPoly p ((2 * g i / ω i) ^ 2))
        l (𝓝 ((2 * p).factorial : ℝ)) := by
    simpa only [suppressionPoly_zero hp] using
      (suppressionPoly_tendsto_zero hbase p)
  have hc : ((2 * p).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero (2 * p))
  have hlim :
      Tendsto
        (fun i =>
          suppressionPoly p ((2 * g i / ω i) ^ 2 * (1 + 2 * d i / g i)) /
            suppressionPoly p ((2 * g i / ω i) ^ 2))
        l (𝓝 1) := by
    convert hnum.div hden hc using 1 <;>
      (try funext i) <;>
      simp only [Pi.div_apply, div_self hc]
  have heq :
      (fun i =>
        suppressionPoly p ((2 * g i / ω i) ^ 2 * (1 + 2 * d i / g i)) /
          suppressionPoly p ((2 * g i / ω i) ^ 2)) =ᶠ[l]
      (fun i =>
        (1 + 2 * d i / g i) ^ p *
          (touchard (ω i) (g i) (d i) p /
            touchard (ω i) (g i) 0 p)) := by
    filter_upwards [hpos] with i hi
    exact (touchard_normalized hi.1 hi.2.1 (le_of_lt hi.2.2) hp).symm
  exact (tendsto_congr' heq).mp hlim

end Analysis

end PlasmaEchoes
