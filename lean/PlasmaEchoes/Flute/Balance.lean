-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Flute.Work

@[expose] public section

/-!
# The covariance balance of a column with a flute flow

The balance of one mode, summed over the column with the cut-off, and the removal of the cut-off.
-/

namespace PlasmaEchoes

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Plasma

variable (P : Plasma)

lemma norm_cutoff_mul_le {ε : ℝ} (hε : 0 ≤ ε) (k : Mode) (w : ℂ) : ‖(P.cutoff ε k : ℂ) * w‖ ≤ ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.cutoff_nonneg ε k)]
  exact mul_le_of_le_one_left (norm_nonneg _) (P.cutoff_le_one hε k)

section Limit
variable {F : ℤ × ℤ → ℂ} (hF : Summable F) (z : ℤ)
include hF

lemma summable_cutoff_column {ε : ℝ} (hε : 0 ≤ ε) : Summable fun j : ℤ × ℤ => (P.cutoff ε (j.1, j.2, z) : ℂ) * F j :=
  Summable.of_norm_bounded hF.norm fun _ => P.norm_cutoff_mul_le hε _ _

lemma tendsto_cutoff_column :
    Tendsto (fun ε => ∑' j : ℤ × ℤ, (P.cutoff ε (j.1, j.2, z) : ℂ) * F j) (𝓝[>] 0) (𝓝 (∑' j, F j)) := by
  refine tendsto_tsum_of_dominated_convergence hF.norm (fun j => ?_) ?_
  · have h := ((Complex.continuous_ofReal.tendsto _).comp (P.tendsto_cutoff (j.1, j.2, z))).mul_const (F j)
    simpa using h
  · filter_upwards [self_mem_nhdsWithin] with ε hε j using P.norm_cutoff_mul_le (le_of_lt hε) _ _

end Limit

namespace Stationary

variable {P} {ν : ℝ} (S : P.Stationary ν) {Q : ℕ → ℕ → Mode → ℂ} (F : S.Forcing Q)

include F in
/-- the covariance of the noise is Hermitian and nonnegative -/
lemma norm_source_le (m n : ℕ) (k : Mode) : 0 ≤ (Q m m k).re ∧ 2 * ‖Q m n k‖ ≤ (Q m m k).re + (Q n n k).re := by
  have hL : ∀ i, MemLp (fun ω => S.W 1 ω i k - S.W 0 ω i k) 2 S.μ := fun i => F.noise_memLp 0 1 i k le_rfl zero_le_one
  have hd : ∀ i, ∫ ω, ‖S.W 1 ω i k - S.W 0 ω i k‖ ^ 2 ∂S.μ = 2 * (Q i i k).re := by
    intro i
    have h1 := F.noise_cov 0 1 i i k le_rfl zero_le_one
    have h2 : ∫ ω, (S.W 1 ω i k - S.W 0 ω i k) * conj (S.W 1 ω i k - S.W 0 ω i k) ∂S.μ =
        ((∫ ω, ‖S.W 1 ω i k - S.W 0 ω i k‖ ^ 2 ∂S.μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h2] at h1
    have h3 := congrArg Complex.re h1
    rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h3
    rw [h3]; ring
  have h4 := two_mul_norm_integral_le (hL m) (hL n) zero_le_one
  rw [F.noise_cov 0 1 m n k le_rfl zero_le_one, hd, hd, norm_mul, Complex.norm_real] at h4
  have h5 : 0 ≤ ∫ ω, ‖S.W 1 ω m k - S.W 0 ω m k‖ ^ 2 ∂S.μ := integral_nonneg fun ω => by positivity
  rw [hd] at h5
  norm_num at h4
  exact ⟨by linarith, by linarith⟩

include F in
lemma summable_source {z : ℤ} (hQ : ∀ m, Summable fun j : ℤ × ℤ => (Q m m (j.1, j.2, z)).re) (m n : ℕ) :
    Summable fun j : ℤ × ℤ => Q m n (j.1, j.2, z) := by
  refine Summable.of_norm_bounded ((hQ m).add (hQ n)) fun j => ?_
  have h1 := (S.norm_source_le F m n (j.1, j.2, z)).2
  have h2 := norm_nonneg (Q m n (j.1, j.2, z))
  linarith

/-- the part of the balance of one mode that comes from phase mixing, collisions and the source -/
noncomputable def linearPart (Q : ℕ → ℕ → Mode → ℂ) (z : ℤ) (m n : ℕ) (j : ℤ × ℤ) : ℂ :=
  Complex.I * (P.kpar (0, 0, z) * P.vth : ℝ) *
      ((√(m + 1 : ℝ) : ℝ) * S.cov (m + 1) n (j.1, j.2, z) + (√(m : ℝ) : ℝ) * S.cov (m - 1) n (j.1, j.2, z))
    - Complex.I * (P.kpar (0, 0, z) * P.vth : ℝ) *
      ((√(n + 1 : ℝ) : ℝ) * S.cov m (n + 1) (j.1, j.2, z) + (√(n : ℝ) : ℝ) * S.cov m (n - 1) (j.1, j.2, z))
    + (P.nuM ν m + P.nuM ν n : ℝ) * S.cov m n (j.1, j.2, z) - 2 * Q m n (j.1, j.2, z)

/-- the perpendicular loss of one mode of the column -/
noncomputable def lossPart (z : ℤ) (m n : ℕ) (j : ℤ × ℤ) : ℂ :=
  ((P.muPerp * P.kperpSq (j.1, j.2, z) ^ P.q : ℝ) : ℂ) * S.cov m n (j.1, j.2, z)

include F in
lemma mode_balance_column (hτ : P.tau = 0) (hf : ∀ t ω m k, S.f t ω m k = 0) (z : ℤ) (m n : ℕ) (j : ℤ × ℤ) :
    S.meanWork m n (j.1, j.2, z) + S.linearPart Q z m n j + 2 * S.lossPart z m n j = 0 := by
  have h := (S.mode_covariance F m n (j.1, j.2, z)).2
  have hw : ∀ a b, S.forceWork a b (j.1, j.2, z) = 0 := fun a b => by simp [forceWork, hf]
  have ht : P.tauAt (j.1, j.2, z) = 0 := by simp [tauAt, hτ]
  have hk : P.kpar (j.1, j.2, z) = P.kpar (0, 0, z) := rfl
  rw [hw, hw, ht, hk] at h
  simp only [map_zero, mul_zero, Complex.ofReal_zero, zero_mul, add_zero, zero_add] at h
  unfold meanWork linearPart lossPart
  push_cast at h ⊢
  linear_combination h

include F in
lemma hasSum_linearPart {z : ℤ} (hQ : ∀ m, Summable fun j : ℤ × ℤ => (Q m m (j.1, j.2, z)).re) (m n : ℕ) :
    HasSum (S.linearPart Q z m n) (Complex.I * (P.kpar (0, 0, z) * P.vth : ℝ) *
        ((√(m + 1 : ℝ) : ℝ) * S.column z (m + 1) n + (√(m : ℝ) : ℝ) * S.column z (m - 1) n)
      - Complex.I * (P.kpar (0, 0, z) * P.vth : ℝ) *
        ((√(n + 1 : ℝ) : ℝ) * S.column z m (n + 1) + (√(n : ℝ) : ℝ) * S.column z m (n - 1))
      + (P.nuM ν m + P.nuM ν n : ℝ) * S.column z m n - 2 * sourceTrace Q z m n) := by
  have hc : ∀ a b, HasSum (fun j : ℤ × ℤ => S.cov a b (j.1, j.2, z)) (S.column z a b) :=
    fun a b => (S.summable_cov_column z a b).hasSum
  have hs : HasSum (fun j : ℤ × ℤ => Q m n (j.1, j.2, z)) (sourceTrace Q z m n) :=
    (S.summable_source F hQ m n).hasSum
  exact (((((hc (m + 1) n).mul_left _).add ((hc (m - 1) n).mul_left _)).mul_left _).sub
    ((((hc m (n + 1)).mul_left _).add ((hc m (n - 1)).mul_left _)).mul_left _)).add ((hc m n).mul_left _) |>.sub (hs.mul_left 2)

section Column
variable (hτ : P.tau = 0) (hφ : ∀ t ω, P.IsFlute (S.φ t ω)) (hf : ∀ t ω m k, S.f t ω m k = 0)
  {z : ℤ} (hQ : ∀ m, Summable fun j : ℤ × ℤ => (Q m m (j.1, j.2, z)).re)
include F hτ hφ hf hQ

/-- the loss of the column with the cut-off -/
lemma tendsto_lossPart (m n : ℕ) :
    (∀ ε, 0 < ε → Summable fun j : ℤ × ℤ => (P.cutoff ε (j.1, j.2, z) : ℂ) * S.lossPart z m n j) ∧
    Tendsto (fun ε => ∑' j : ℤ × ℤ, (P.cutoff ε (j.1, j.2, z) : ℂ) * S.lossPart z m n j) (𝓝[>] 0)
      (𝓝 (-(∑' j, S.linearPart Q z m n j) / 2)) := by
  obtain ⟨w1, w2⟩ := S.tendsto_meanWork hφ F z m n
  have hl := (S.hasSum_linearPart F hQ m n).summable
  have h1 : ∀ ε, 0 < ε → HasSum (fun j : ℤ × ℤ => (P.cutoff ε (j.1, j.2, z) : ℂ) * S.lossPart z m n j)
      (-((∑' j : ℤ × ℤ, (P.cutoff ε (j.1, j.2, z) : ℂ) * S.meanWork m n (j.1, j.2, z)) +
        ∑' j : ℤ × ℤ, (P.cutoff ε (j.1, j.2, z) : ℂ) * S.linearPart Q z m n j) / 2) := by
    intro ε hε
    have h2 := (((w1 ε hε).hasSum.add (P.summable_cutoff_column hl z hε.le).hasSum).neg).div_const 2
    have h3 : (fun j : ℤ × ℤ => (P.cutoff ε (j.1, j.2, z) : ℂ) * S.lossPart z m n j) = fun j : ℤ × ℤ =>
        -((P.cutoff ε (j.1, j.2, z) : ℂ) * S.meanWork m n (j.1, j.2, z) + (P.cutoff ε (j.1, j.2, z) : ℂ) * S.linearPart Q z m n j) / 2 := by
      funext j
      linear_combination ((P.cutoff ε (j.1, j.2, z) : ℂ) / 2) * S.mode_balance_column F hτ hf z m n j
    rw [h3]; exact h2
  refine ⟨fun ε hε => (h1 ε hε).summable, ?_⟩
  have h4 := ((w2.add (P.tendsto_cutoff_column hl z)).neg).div_const 2
  rw [zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using (h1 ε hε).tsum_eq.symm

/-- the loss of the energy of a column is a convergent sum -/
lemma summable_lossPart_self (m : ℕ) :
    Summable fun j : ℤ × ℤ => P.muPerp * P.kperpSq (j.1, j.2, z) ^ P.q * ∫ ω, ‖S.g 0 ω m (j.1, j.2, z)‖ ^ 2 ∂S.μ := by
  obtain ⟨h1, h2⟩ := S.tendsto_lossPart F hτ hφ hf hQ m m
  set Y : ℤ × ℤ → ℝ := fun j => P.muPerp * P.kperpSq (j.1, j.2, z) ^ P.q * ∫ ω, ‖S.g 0 ω m (j.1, j.2, z)‖ ^ 2 ∂S.μ with hY
  have hY0 : ∀ j, 0 ≤ Y j := fun j => mul_nonneg (mul_nonneg P.muPerp_nonneg (pow_nonneg (P.kperpSq_nonneg _) _))
    (integral_nonneg fun ω => by positivity)
  have hYL : ∀ j, S.lossPart z m m j = (Y j : ℂ) := fun j => by
    simp only [lossPart, hY, S.cov_self]; push_cast; ring
  simp only [hYL] at h1 h2
  have h3 : ∀ ε, 0 < ε → HasSum (fun j : ℤ × ℤ => P.cutoff ε (j.1, j.2, z) * Y j)
      (∑' j : ℤ × ℤ, (P.cutoff ε (j.1, j.2, z) : ℂ) * (Y j : ℂ)).re := by
    intro ε hε
    have h4 := Complex.hasSum_re (h1 ε hε).hasSum
    simpa only [Complex.re_ofReal_mul, Complex.ofReal_re] using h4
  refine summable_of_sum_le (c := (-(∑' j, S.linearPart Q z m m j) / 2).re) hY0 fun A => ?_
  have h5 : Tendsto (fun ε => ∑ j ∈ A, P.cutoff ε (j.1, j.2, z) * Y j) (𝓝[>] 0) (𝓝 (∑ j ∈ A, 1 * Y j)) :=
    tendsto_finsetSum _ fun j _ => (P.tendsto_cutoff _).mul_const _
  simp only [one_mul] at h5
  refine le_of_tendsto_of_tendsto h5 ((Complex.continuous_re.tendsto _).comp h2) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h6 := h3 ε hε
  simp only [Function.comp_apply]
  rw [← h6.tsum_eq]
  exact h6.summable.sum_le_tsum A fun j _ => mul_nonneg (P.cutoff_nonneg ε _) (hY0 j)

lemma summable_lossPart (m n : ℕ) : Summable (S.lossPart z m n) := by
  refine Summable.of_norm_bounded
    ((S.summable_lossPart_self F hτ hφ hf hQ m).add (S.summable_lossPart_self F hτ hφ hf hQ n)) fun j => ?_
  have h1 := S.two_mul_norm_cov_le m n (j.1, j.2, z) zero_le_one
  have h2 := norm_nonneg (S.cov m n (j.1, j.2, z))
  have h3 : 0 ≤ P.muPerp * P.kperpSq (j.1, j.2, z) ^ P.q := mul_nonneg P.muPerp_nonneg (pow_nonneg (P.kperpSq_nonneg _) _)
  rw [lossPart, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h3, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) h3

/-- the balance of a column -/
lemma tsum_lossPart (m n : ℕ) : ∑' j, S.lossPart z m n j = -(∑' j, S.linearPart Q z m n j) / 2 :=
  tendsto_nhds_unique (P.tendsto_cutoff_column (S.summable_lossPart F hτ hφ hf hQ m n) z)
    (S.tendsto_lossPart F hτ hφ hf hQ m n).2

end Column

end Stationary

end Plasma

end PlasmaEchoes
