-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Noise
public import PlasmaEchoes.Tail

@[expose] public section

/-!
# The columns of fixed parallel wavenumber

Sums over a column, the Cauchy–Schwarz inequality for the covariance of a column, and the shell energies and channels of a slice as
functions of this covariance.
-/

namespace PlasmaEchoes

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

/-! ### Sums over a column -/

lemma column_injective (z : ℤ) : Function.Injective fun j : ℤ × ℤ => ((j.1, j.2, z) : Mode) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Prod.mk.injEq, and_true] at h
  exact Prod.ext h.1 h.2

lemma tsum_column {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [T2Space E] (z : ℤ) (F : Mode → E) :
    ∑' k : Mode, (if k.2.2 = z then F k else 0) = ∑' j : ℤ × ℤ, F (j.1, j.2, z) := by
  have h := (column_injective z).tsum_eq (f := fun k : Mode => if k.2.2 = z then F k else 0) (by
    intro k hk
    have h1 : k.2.2 = z := by
      by_contra h2
      simp [h2] at hk
    exact ⟨(k.1, k.2.1), by simp [← h1]⟩)
  rw [← h]
  simp

lemma summable_column {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {F : Mode → E} (hF : Summable F) (z : ℤ) :
    Summable fun j : ℤ × ℤ => F (j.1, j.2, z) := hF.comp_injective (column_injective z)

/-! ### Cauchy–Schwarz -/

lemma two_mul_norm_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {t : ℝ} (ht : 0 ≤ t) : 2 * t * ‖∫ ω, f ω * conj (g ω) ∂μ‖ ≤ t ^ 2 * (∫ ω, ‖f ω‖ ^ 2 ∂μ) + ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
  have i1 := hf.norm.integrable_sq
  have i2 := hg.norm.integrable_sq
  calc 2 * t * ‖∫ ω, f ω * conj (g ω) ∂μ‖ = ‖∫ ω, ((2 * t : ℝ) : ℂ) * (f ω * conj (g ω)) ∂μ‖ := by
        rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ ∫ ω, (t ^ 2 * ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) ∂μ := by
        refine norm_integral_le_of_norm_le ((i1.const_mul _).add i2) (Eventually.of_forall fun ω => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, RCLike.norm_conj]
        nlinarith [sq_nonneg (t * ‖f ω‖ - ‖g ω‖)]
    _ = _ := by rw [integral_add (i1.const_mul _) i2, integral_const_mul]

lemma sq_le_mul_of_forall {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (h : ∀ t : ℝ, 0 ≤ t → 2 * t * x ≤ t ^ 2 * a + b) : x ^ 2 ≤ a * b := by
  rcases ha.eq_or_lt with rfl | ha
  · rcases hx.eq_or_lt with rfl | hx
    · simp
    · exfalso
      have h0 := h 0 le_rfl
      have hb : 0 ≤ b := by linarith
      have h1 := h ((b + 1) / (2 * x)) (by positivity)
      have h2 : 2 * ((b + 1) / (2 * x)) * x = b + 1 := by field_simp
      rw [h2] at h1
      linarith
  · have h1 := h (x / a) (by positivity)
    have h2 : 2 * (x / a) * x = 2 * (x ^ 2 / a) := by ring
    have h3 : (x / a) ^ 2 * a = x ^ 2 / a := by field_simp
    rw [h2, h3] at h1
    have h4 : x ^ 2 / a ≤ b := by linarith
    rw [div_le_iff₀ ha] at h4
    linarith

namespace Plasma

variable {P : Plasma}

lemma kpar_ne_zero {k : Mode} (hk : k.2.2 ≠ 0) : P.kpar k ≠ 0 := by
  have h1 := P.Lpar_pos
  have h2 : (k.2.2 : ℝ) ≠ 0 := by exact_mod_cast hk
  unfold kpar
  positivity

lemma shellVariance_slice {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u : Ω → ℕ → Mode → ℂ) (z : ℤ) (m : ℕ) :
    shellVariance μ (slice z u) m = ∑' j : ℤ × ℤ, ∫ ω, ‖u ω m (j.1, j.2, z)‖ ^ 2 ∂μ := by
  rw [← tsum_column z fun k => ∫ ω, ‖u ω m k‖ ^ 2 ∂μ]
  refine tsum_congr fun k => ?_
  by_cases h : k.2.2 = z <;> simp [slice, h]

lemma polarized_slice {Ω : Type*} (s : ℤˣ) (u : Ω → ℕ → Mode → ℂ) (z : ℤ) (ω : Ω) (m : ℕ) (k : Mode) :
    P.polarized s (slice z u ω) m k = if k.2.2 = z then P.polarized s (u ω) m k else 0 := by
  by_cases h : k.2.2 = z <;> simp [polarized, rotated, slice, h]

lemma channel_slice {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u : Ω → ℕ → Mode → ℂ) (z : ℤ) (s : ℤˣ) (m : ℕ) :
    P.channel μ (slice z u) s m = ENNReal.ofReal (|P.kpar (0, 0, z)| * P.vth * √(m + 1 : ℝ)) *
      ∑' j : ℤ × ℤ, ∫⁻ ω, ‖P.polarized s (u ω) m (j.1, j.2, z)‖ₑ ^ 2 ∂μ := by
  have h1 : ∀ k : Mode, ENNReal.ofReal (|P.kpar k| * P.vth * √(m + 1 : ℝ)) * ∫⁻ ω, ‖P.polarized s (slice z u ω) m k‖ₑ ^ 2 ∂μ =
      if k.2.2 = z then ENNReal.ofReal (|P.kpar k| * P.vth * √(m + 1 : ℝ)) * ∫⁻ ω, ‖P.polarized s (u ω) m k‖ₑ ^ 2 ∂μ else 0 := by
    intro k
    simp only [polarized_slice]
    by_cases h : k.2.2 = z <;> simp [h]
  have h2 := (Subtype.val_injective (p := fun k : Mode => P.kpar k ≠ 0)).tsum_eq
    (f := fun k => ENNReal.ofReal (|P.kpar k| * P.vth * √(m + 1 : ℝ)) * ∫⁻ ω, ‖P.polarized s (slice z u ω) m k‖ₑ ^ 2 ∂μ) (by
      intro k hk
      refine ⟨⟨k, fun h => ?_⟩, rfl⟩
      simp [h] at hk)
  refine Eq.trans h2 ?_
  simp only [h1]
  rw [tsum_column z fun k => ENNReal.ofReal (|P.kpar k| * P.vth * √(m + 1 : ℝ)) * ∫⁻ ω, ‖P.polarized s (u ω) m k‖ₑ ^ 2 ∂μ,
    ← ENNReal.tsum_mul_left]
  rfl

namespace Stationary

variable {ν : ℝ} (S : P.Stationary ν)

lemma memLp_zero (m : ℕ) (k : Mode) : MemLp (fun ω => S.g 0 ω m k) 2 S.μ := S.memLp_time m k le_rfl

lemma two_mul_norm_cov_le (m n : ℕ) (k : Mode) {t : ℝ} (ht : 0 ≤ t) :
    2 * t * ‖S.cov m n k‖ ≤ t ^ 2 * (∫ ω, ‖S.g 0 ω m k‖ ^ 2 ∂S.μ) + ∫ ω, ‖S.g 0 ω n k‖ ^ 2 ∂S.μ :=
  two_mul_norm_integral_le (S.memLp_zero m k) (S.memLp_zero n k) ht

lemma cov_self (m : ℕ) (k : Mode) : S.cov m m k = ((∫ ω, ‖S.g 0 ω m k‖ ^ 2 ∂S.μ : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma summable_cov (m n : ℕ) : Summable (S.cov m n) := by
  refine Summable.of_norm_bounded ((S.summable_variance m).add (S.summable_variance n)) fun k => ?_
  have h1 := S.two_mul_norm_cov_le m n k zero_le_one
  have h2 := norm_nonneg (S.cov m n k)
  linarith

lemma column_eq (z : ℤ) (m n : ℕ) : S.column z m n = ∑' j : ℤ × ℤ, S.cov m n (j.1, j.2, z) := rfl

lemma summable_cov_column (z : ℤ) (m n : ℕ) : Summable fun j : ℤ × ℤ => S.cov m n (j.1, j.2, z) :=
  summable_column (S.summable_cov m n) z

lemma summable_variance_column (z : ℤ) (m : ℕ) : Summable fun j : ℤ × ℤ => ∫ ω, ‖S.g 0 ω m (j.1, j.2, z)‖ ^ 2 ∂S.μ :=
  summable_column (S.summable_variance m) z

/-- the diagonal of the column is the energy of the slice -/
lemma column_self (z : ℤ) (m : ℕ) : S.column z m m = (shellVariance S.μ (slice z (S.g 0)) m : ℂ) := by
  rw [column_eq, shellVariance_slice, Complex.ofReal_tsum]
  exact tsum_congr fun j => S.cov_self m _

lemma norm_column_sq_le (z : ℤ) (m n : ℕ) :
    ‖S.column z m n‖ ^ 2 ≤ shellVariance S.μ (slice z (S.g 0)) m * shellVariance S.μ (slice z (S.g 0)) n := by
  refine sq_le_mul_of_forall (norm_nonneg _) (shellVariance_nonneg _ _ _) fun t ht => ?_
  have h1 := (S.summable_cov_column z m n).norm
  have h2 : ‖S.column z m n‖ ≤ ∑' j : ℤ × ℤ, ‖S.cov m n (j.1, j.2, z)‖ := norm_tsum_le_tsum_norm h1
  have h3 := (S.summable_variance_column z m).mul_left (t ^ 2)
  rw [shellVariance_slice, shellVariance_slice, ← tsum_mul_left, ← h3.tsum_add (S.summable_variance_column z n)]
  calc 2 * t * ‖S.column z m n‖ ≤ 2 * t * ∑' j : ℤ × ℤ, ‖S.cov m n (j.1, j.2, z)‖ := by gcongr
    _ = ∑' j : ℤ × ℤ, 2 * t * ‖S.cov m n (j.1, j.2, z)‖ := tsum_mul_left.symm
    _ ≤ _ := (h1.mul_left _).tsum_le_tsum (fun j => S.two_mul_norm_cov_le m n _ ht) (h3.add (S.summable_variance_column z n))

lemma summable_column_sq {z : ℤ} (hE : Summable fun m => shellVariance S.μ (slice z (S.g 0)) m) :
    Summable fun x : ℕ × ℕ => ‖S.column z x.1 x.2‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun x => by positivity) (fun x => S.norm_column_sq_le z x.1 x.2)
    (hE.mul_of_nonneg hE (fun m => shellVariance_nonneg _ _ _) fun m => shellVariance_nonneg _ _ _)

/-- the rotation factor `(i sgn k_∥)^m ((i sgn k_∥)^(m+1))*` -/
noncomputable def rotFactor (P : Plasma) (m : ℕ) (k : Mode) : ℂ :=
  (Complex.I * (SignType.sign (P.kpar k) : ℝ)) ^ m * conj ((Complex.I * (SignType.sign (P.kpar k) : ℝ)) ^ (m + 1))

lemma norm_polarized_sq {k : Mode} (hk : P.kpar k ≠ 0) (s : ℤˣ) (w : ℕ → Mode → ℂ) (m : ℕ) :
    ‖P.polarized s w m k‖ ^ 2 = (‖w m k‖ ^ 2 + ‖w (m + 1) k‖ ^ 2 +
      2 * ((s : ℤ) : ℝ) * (rotFactor P m k * (w m k * conj (w (m + 1) k))).re) / 4 := by
  have h1 : rotFactor P m k * (w m k * conj (w (m + 1) k)) = P.rotated w m k * conj (P.rotated w (m + 1) k) := by
    simp only [rotFactor, rotated, map_mul]; ring
  rw [h1, ← P.norm_rotated hk w m, ← P.norm_rotated hk w (m + 1)]
  simp only [polarized]
  set a := P.rotated w m k
  set b := P.rotated w (m + 1) k
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_add]
    simp [Complex.normSq_ofNat]; ring
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_div, Complex.normSq_add, map_neg, Complex.normSq_neg]
    simp [Complex.normSq_ofNat]; ring

/-- the energy of a polarization component in one mode -/
lemma integral_polarized {k : Mode} (hk : P.kpar k ≠ 0) (s : ℤˣ) (m : ℕ) :
    Integrable (fun ω => ‖P.polarized s (S.g 0 ω) m k‖ ^ 2) S.μ ∧
    ∫ ω, ‖P.polarized s (S.g 0 ω) m k‖ ^ 2 ∂S.μ = (S.cov m m k + S.cov (m + 1) (m + 1) k +
      2 * ((s : ℤ) : ℂ) * (rotFactor P m k * S.cov m (m + 1) k)).re / 4 := by
  have i1 := (S.memLp_zero m k).norm.integrable_sq
  have i2 := (S.memLp_zero (m + 1) k).norm.integrable_sq
  have i3 : Integrable (fun ω => S.g 0 ω m k * conj (S.g 0 ω (m + 1) k)) S.μ := by
    refine (integrable_conj_mul (S.memLp_zero (m + 1) k) (S.memLp_zero m k)).congr (Eventually.of_forall fun ω => ?_)
    simp only; ring
  have i4 : Integrable (fun ω => (rotFactor P m k * (S.g 0 ω m k * conj (S.g 0 ω (m + 1) k))).re) S.μ :=
    (i3.const_mul (rotFactor P m k)).re
  have i5 := i4.const_mul (2 * ((s : ℤ) : ℝ))
  have i6 : Integrable (fun ω => ‖S.g 0 ω m k‖ ^ 2 + ‖S.g 0 ω (m + 1) k‖ ^ 2) S.μ := i1.add i2
  have e1 : (rotFactor P m k * S.cov m (m + 1) k).re =
      ∫ ω, (rotFactor P m k * (S.g 0 ω m k * conj (S.g 0 ω (m + 1) k))).re ∂S.μ := by
    have h := Complex.reCLM.integral_comp_comm (i3.const_mul (rotFactor P m k))
    rw [integral_const_mul] at h
    exact h.symm
  have e3 : (2 * ((s : ℤ) : ℂ) * (rotFactor P m k * S.cov m (m + 1) k)).re =
      2 * ((s : ℤ) : ℝ) * (rotFactor P m k * S.cov m (m + 1) k).re := by
    rw [← Complex.re_ofReal_mul]; push_cast; rfl
  simp only [norm_polarized_sq hk]
  refine ⟨(i6.add i5).div_const 4, ?_⟩
  rw [Complex.add_re, Complex.add_re, e3, e1, S.cov_self, S.cov_self, Complex.ofReal_re, Complex.ofReal_re,
    integral_div, integral_add i6 i5, integral_add i1 i2, integral_const_mul]

lemma lintegral_polarized {k : Mode} (hk : P.kpar k ≠ 0) (s : ℤˣ) (m : ℕ) :
    ∫⁻ ω, ‖P.polarized s (S.g 0 ω) m k‖ₑ ^ 2 ∂S.μ = ENNReal.ofReal ((S.cov m m k + S.cov (m + 1) (m + 1) k +
      2 * ((s : ℤ) : ℂ) * (rotFactor P m k * S.cov m (m + 1) k)).re / 4) := by
  obtain ⟨h1, h2⟩ := S.integral_polarized hk s m
  rw [← h2, ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun ω => by positivity)]
  simp only [enorm_sq_eq]

/-- the channel of a slice is a function of the column -/
lemma channel_column {z : ℤ} (hz : z ≠ 0) (s : ℤˣ) (m : ℕ) :
    P.channel S.μ (slice z (S.g 0)) s m = ENNReal.ofReal (|P.kpar (0, 0, z)| * P.vth * √(m + 1 : ℝ)) *
      ENNReal.ofReal ((S.column z m m + S.column z (m + 1) (m + 1) +
        2 * ((s : ℤ) : ℂ) * (rotFactor P m (0, 0, z) * S.column z m (m + 1))).re / 4) := by
  rw [channel_slice]
  congr 1
  have h0 : ∀ j : ℤ × ℤ, P.kpar (j.1, j.2, z) ≠ 0 := fun j => kpar_ne_zero hz
  have hs := (((S.summable_cov_column z m m).add (S.summable_cov_column z (m + 1) (m + 1))).add
    (((S.summable_cov_column z m (m + 1)).mul_left (rotFactor P m (0, 0, z))).mul_left (2 * ((s : ℤ) : ℂ))))
  have h1 : (S.column z m m + S.column z (m + 1) (m + 1) + 2 * ((s : ℤ) : ℂ) * (rotFactor P m (0, 0, z) * S.column z m (m + 1))) =
      ∑' j : ℤ × ℤ, (S.cov m m (j.1, j.2, z) + S.cov (m + 1) (m + 1) (j.1, j.2, z) +
        2 * ((s : ℤ) : ℂ) * (rotFactor P m (0, 0, z) * S.cov m (m + 1) (j.1, j.2, z))) := by
    rw [((S.summable_cov_column z m m).add (S.summable_cov_column z (m + 1) (m + 1))).tsum_add
      (((S.summable_cov_column z m (m + 1)).mul_left (rotFactor P m (0, 0, z))).mul_left (2 * ((s : ℤ) : ℂ))),
      (S.summable_cov_column z m m).tsum_add (S.summable_cov_column z (m + 1) (m + 1)), tsum_mul_left, tsum_mul_left]
    rfl
  have hre := Complex.hasSum_re hs.hasSum
  rw [h1, ← hre.tsum_eq, ← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg _ (hre.summable.div_const 4)]
  · exact tsum_congr fun j => S.lintegral_polarized (h0 j) s m
  · intro j
    have h2 : 0 ≤ ∫ ω, ‖P.polarized s (S.g 0 ω) m (j.1, j.2, z)‖ ^ 2 ∂S.μ := integral_nonneg fun ω => by positivity
    rw [(S.integral_polarized (h0 j) s m).2] at h2
    exact h2

end Stationary

end Plasma

end PlasmaEchoes
