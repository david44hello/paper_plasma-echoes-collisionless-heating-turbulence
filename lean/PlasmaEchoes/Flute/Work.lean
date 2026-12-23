-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Flute.Column

@[expose] public section

/-!
# The advection by a flute flow does no work on a column

The cut-off lemmas of Cutoff.lean for two Hermite shells, restricted to the modes of one parallel wavenumber, and averaged.
-/

namespace PlasmaEchoes

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Plasma

variable (P : Plasma)

/-! ### Two fields -/

/-- With a cut-off the energy sum of the advection of two fields converges absolutely. -/
lemma tsum_enorm_cutoff_pair_le (φ g h : Mode → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∑' k, ‖(P.cutoff ε k : ℂ) * (conj (h k) * P.advection φ g k)‖ₑ ≤
      ENNReal.ofReal (1 / ε * (P.Lperp / (2 * Real.pi))) * (P.roughness φ * (massOf g + massOf h)) := by
  have hc : 0 ≤ 1 / ε * (P.Lperp / (2 * Real.pi)) := by have := P.Lperp_pos; positivity
  have h1 : ∀ k, ‖(P.cutoff ε k : ℂ) * (conj (h k) * P.advection φ g k)‖ₑ ≤
      ∑' p, ENNReal.ofReal (1 / ε * (P.Lperp / (2 * Real.pi))) * (ENNReal.ofReal (P.kperpSq p) * ‖φ p‖ₑ * (‖g (k - p)‖ₑ * ‖h k‖ₑ)) := by
    intro k
    have h2 : (P.cutoff ε k : ℂ) * (conj (h k) * P.advection φ g k) = ∑' p, P.triadTerm ε φ g h (p, k) := by
      simp only [triadTerm, advection, tsum_mul_left]
    rw [h2]
    refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun p => ?_)
    have h3 := P.norm_triadTerm_le (φ := φ) (g := g) (h := h) hε (p, k)
    simp only [abs_norm] at h3
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (P.kperpSq_nonneg p), ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (P.kperpSq_nonneg p) (norm_nonneg _)), ← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal (h3.trans (le_of_eq ?_))
    ring
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left]
  gcongr
  unfold roughness
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun p => ?_
  gcongr
  calc ∑' k, ‖g (k - p)‖ₑ * ‖h k‖ₑ ≤ ∑' k, (‖g (k - p)‖ₑ ^ 2 + ‖h k‖ₑ ^ 2) := ENNReal.tsum_le_tsum fun k => enorm_mul_le _ _
    _ = massOf g + massOf h := by
      rw [ENNReal.tsum_add]; congr 1
      exact (Equiv.subRight p).tsum_eq (fun k => ‖g k‖ₑ ^ 2)

/-- the cut-off energy sum of two fields -/
noncomputable def cutPair (ε : ℝ) (φ g h : Mode → ℂ) : ℂ :=
  (∑' k, (P.cutoff ε k : ℂ) * (conj (h k) * P.advection φ g k)) +
    conj (∑' k, (P.cutoff ε k : ℂ) * (conj (g k) * P.advection φ h k))

section Pair
variable {φ g h : Mode → ℂ} (hr : ∀ p, φ (-p) = conj (φ p)) (h0 : P.roughness φ ≠ ∞) (h1 : massOf g ≠ ∞) (h2 : massOf h ≠ ∞)
include hr h0 h1 h2

lemma norm_cutPair_le {ε : ℝ} (hε : 0 < ε) : ‖P.cutPair ε φ g h‖ ≤ (P.roughness φ * (massOf g + massOf h)).toReal := by
  have hφ := P.roughness_real h0
  have hg := summable_sq_of_enorm h1
  have hh := summable_sq_of_enorm h2
  refine (P.norm_cutoff_energy_le hφ.1 hg.1 hh.1 hr hε).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_add h1 h2, hφ.2, hg.2, hh.2]
  have h3 : 0 ≤ (P.roughness φ).toReal * ((massOf g).toReal + (massOf h).toReal) := by positivity
  unfold massOf at h3 ⊢
  linarith

lemma tendsto_cutPair : Tendsto (fun ε => P.cutPair ε φ g h) (𝓝[>] 0) (𝓝 0) :=
  P.tendsto_cutoff_energy (P.roughness_real h0).1 (summable_sq_of_enorm h1).1 (summable_sq_of_enorm h2).1 hr

end Pair

/-! ### Restriction to a column -/

/-- the restriction of a field to the modes with `k_∥ = 2π z / L_∥` -/
def onColumn (z : ℤ) (g : Mode → ℂ) (k : Mode) : ℂ := if k.2.2 = z then g k else 0

lemma massOf_onColumn_le (z : ℤ) (g : Mode → ℂ) : massOf (onColumn z g) ≤ massOf g := by
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases h : k.2.2 = z <;> simp [onColumn, h]

variable {P} in
/-- a flute flow does not leave the column -/
lemma advection_onColumn {φ : Mode → ℂ} (hφ : P.IsFlute φ) {z : ℤ} (g : Mode → ℂ) {k : Mode} (hk : k.2.2 = z) :
    P.advection φ (onColumn z g) k = P.advection φ g k := by
  refine tsum_congr fun p => ?_
  by_cases hp : p.2.2 = 0
  · have : (k - p).2.2 = z := by simp [hp, hk]
    simp only [onColumn, this, ↓reduceIte]
  · rw [hφ p (kpar_ne_zero hp)]; simp

variable {P} in
lemma conj_mul_advection_onColumn {φ : Mode → ℂ} (hφ : P.IsFlute φ) (z : ℤ) (g h : Mode → ℂ) (ε : ℝ) (k : Mode) :
    (P.cutoff ε k : ℂ) * (conj (onColumn z h k) * P.advection φ (onColumn z g) k) =
      if k.2.2 = z then (P.cutoff ε k : ℂ) * (P.advection φ g k * conj (h k)) else 0 := by
  by_cases hk : k.2.2 = z
  · rw [advection_onColumn hφ g hk]
    simp only [onColumn, hk, ↓reduceIte]; ring
  · simp [onColumn, hk]

variable {P} in
lemma cutPair_onColumn {φ : Mode → ℂ} (hφ : P.IsFlute φ) (z : ℤ) (g h : Mode → ℂ) (ε : ℝ) :
    P.cutPair ε φ (onColumn z g) (onColumn z h) =
      (∑' j : ℤ × ℤ, (P.cutoff ε (j.1, j.2, z) : ℂ) * (P.advection φ g (j.1, j.2, z) * conj (h (j.1, j.2, z)))) +
      conj (∑' j : ℤ × ℤ, (P.cutoff ε (j.1, j.2, z) : ℂ) * (P.advection φ h (j.1, j.2, z) * conj (g (j.1, j.2, z)))) := by
  unfold cutPair
  simp only [conj_mul_advection_onColumn hφ]
  rw [tsum_column z fun k => (P.cutoff ε k : ℂ) * (P.advection φ g k * conj (h k)),
    tsum_column z fun k => (P.cutoff ε k : ℂ) * (P.advection φ h k * conj (g k))]

variable {P} in
lemma tsum_enorm_onColumn_le {φ : Mode → ℂ} (hφ : P.IsFlute φ) (z : ℤ) (g h : Mode → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∑' j : ℤ × ℤ, ‖(P.cutoff ε (j.1, j.2, z) : ℂ) * (P.advection φ g (j.1, j.2, z) * conj (h (j.1, j.2, z)))‖ₑ ≤
      ENNReal.ofReal (1 / ε * (P.Lperp / (2 * Real.pi))) * (P.roughness φ * (massOf g + massOf h)) := by
  have h1 := P.tsum_enorm_cutoff_pair_le φ (onColumn z g) (onColumn z h) hε
  simp only [conj_mul_advection_onColumn hφ] at h1
  have h2 : ∀ k : Mode, ‖if k.2.2 = z then (P.cutoff ε k : ℂ) * (P.advection φ g k * conj (h k)) else 0‖ₑ =
      if k.2.2 = z then ‖(P.cutoff ε k : ℂ) * (P.advection φ g k * conj (h k))‖ₑ else 0 := fun k => by
    split_ifs <;> simp
  simp only [h2] at h1
  rw [tsum_column z fun k => ‖(P.cutoff ε k : ℂ) * (P.advection φ g k * conj (h k))‖ₑ] at h1
  refine h1.trans ?_
  gcongr <;> exact massOf_onColumn_le z _

/-! ### Averages -/

namespace Stationary

variable {P} {ν : ℝ} (S : P.Stationary ν) (hφ : ∀ t ω, P.IsFlute (S.φ t ω)) {Q : ℕ → ℕ → Mode → ℂ} (F : S.Forcing Q)

lemma lintegral_pair_lt_top (m n : ℕ) :
    ∫⁻ x, P.roughness (S.φ x.1 x.2) * (massOf (S.g x.1 x.2 m) + massOf (S.g x.1 x.2 n)) ∂S.rho < ∞ := by
  have h : Measurable fun x : ℝ × S.Ω => P.roughness (S.φ x.1 x.2) * massOf (S.g x.1 x.2 m) :=
    S.measurable_roughness.mul (S.measurable_mass m)
  simp only [mul_add]
  rw [lintegral_add_left h]
  exact ENNReal.add_lt_top.2 ⟨S.lintegral_regular m, S.lintegral_regular n⟩

include F in
lemma ae_roughness : ∀ᵐ x ∂S.rho, P.roughness (S.φ x.1 x.2) ≠ ∞ := by
  have h : ∫⁻ x, P.roughness (S.φ x.1 x.2) ∂S.rho < ∞ := by
    rw [S.lintegral_rho S.measurable_roughness]; exact F.regular_φ
  filter_upwards [ae_lt_top S.measurable_roughness h.ne] with x hx using hx.ne

lemma ae_mass (m : ℕ) : ∀ᵐ x ∂S.rho, massOf (S.g x.1 x.2 m) ≠ ∞ := by
  filter_upwards [S.ae_good m] with x hx using hx.1.ne

/-- the cut-off sum of the work over a column, at one time and realization -/
noncomputable def columnWork (ε : ℝ) (z : ℤ) (m n : ℕ) (x : ℝ × S.Ω) : ℂ :=
  ∑' j : ℤ × ℤ, (P.cutoff ε (j.1, j.2, z) : ℂ) * S.pairWork m n (j.1, j.2, z) x

include hφ F in
lemma columnWork_average {ε : ℝ} (hε : 0 < ε) (z : ℤ) (m n : ℕ) :
    Integrable (S.columnWork ε z m n) S.rho ∧
      HasSum (fun j : ℤ × ℤ => (P.cutoff ε (j.1, j.2, z) : ℂ) * ∫ x, S.pairWork m n (j.1, j.2, z) x ∂S.rho)
        (∫ x, S.columnWork ε z m n x ∂S.rho) := by
  have hi : ∀ j : ℤ × ℤ, Integrable (fun x => (P.cutoff ε (j.1, j.2, z) : ℂ) * S.pairWork m n (j.1, j.2, z) x) S.rho :=
    fun j => (S.mode_covariance F m n (j.1, j.2, z)).1.const_mul _
  have hbound : ∫⁻ x, ∑' j : ℤ × ℤ, ‖(P.cutoff ε (j.1, j.2, z) : ℂ) * S.pairWork m n (j.1, j.2, z) x‖ₑ ∂S.rho < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun x => tsum_enorm_onColumn_le (hφ x.1 x.2) z (S.g x.1 x.2 m) (S.g x.1 x.2 n) hε) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (S.lintegral_pair_lt_top m n)
  have hsum : ∑' j : ℤ × ℤ, ∫⁻ x, ‖(P.cutoff ε (j.1, j.2, z) : ℂ) * S.pairWork m n (j.1, j.2, z) x‖ₑ ∂S.rho < ∞ := by
    rwa [← lintegral_tsum fun j => (hi j).aestronglyMeasurable.enorm]
  have hae : ∀ᵐ x ∂S.rho, Summable fun j : ℤ × ℤ => (P.cutoff ε (j.1, j.2, z) : ℂ) * S.pairWork m n (j.1, j.2, z) x := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun j => (hi j).aestronglyMeasurable.enorm) hbound.ne] with x hx
    exact Summable.of_enorm hx.ne
  constructor
  · exact ⟨aestronglyMeasurable_tsum (fun j => (hi j).aestronglyMeasurable) hae,
      lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm) hbound⟩
  · have h3 : Summable fun j : ℤ × ℤ => ∫ x, ‖(P.cutoff ε (j.1, j.2, z) : ℂ) * S.pairWork m n (j.1, j.2, z) x‖ ∂S.rho := by
      refine (ENNReal.summable_toReal hsum.ne).congr fun j => ?_
      rw [integral_norm_eq_lintegral_enorm (hi j).aestronglyMeasurable]
    have h5 := hasSum_integral_of_summable_integral_norm hi h3
    simp only [integral_const_mul] at h5
    exact h5

/-- the averaged work of the advection on a pair of shells in one mode -/
noncomputable def meanWork (m n : ℕ) (k : Mode) : ℂ :=
  (∫ x, S.pairWork m n k x ∂S.rho) + conj (∫ x, S.pairWork n m k x ∂S.rho)

include hφ F in
/-- **A flute flow does no work on a column**, when the cut-off is removed. -/
lemma tendsto_meanWork (z : ℤ) (m n : ℕ) :
    (∀ ε, 0 < ε → Summable fun j : ℤ × ℤ => (P.cutoff ε (j.1, j.2, z) : ℂ) * S.meanWork m n (j.1, j.2, z)) ∧
    Tendsto (fun ε => ∑' j : ℤ × ℤ, (P.cutoff ε (j.1, j.2, z) : ℂ) * S.meanWork m n (j.1, j.2, z)) (𝓝[>] 0) (𝓝 0) := by
  have hsum : ∀ ε, 0 < ε → HasSum (fun j : ℤ × ℤ => (P.cutoff ε (j.1, j.2, z) : ℂ) * S.meanWork m n (j.1, j.2, z))
      (∫ x, P.cutPair ε (S.φ x.1 x.2) (onColumn z (S.g x.1 x.2 m)) (onColumn z (S.g x.1 x.2 n)) ∂S.rho) := by
    intro ε hε
    obtain ⟨i1, s1⟩ := S.columnWork_average hφ F hε z m n
    obtain ⟨i2, s2⟩ := S.columnWork_average hφ F hε z n m
    have h1 : ∫ x, P.cutPair ε (S.φ x.1 x.2) (onColumn z (S.g x.1 x.2 m)) (onColumn z (S.g x.1 x.2 n)) ∂S.rho =
        (∫ x, S.columnWork ε z m n x ∂S.rho) + conj (∫ x, S.columnWork ε z n m x ∂S.rho) := by
      rw [← integral_conj, ← integral_add i1 (integrable_conj i2)]
      exact integral_congr_ae (Eventually.of_forall fun x => cutPair_onColumn (hφ x.1 x.2) z _ _ ε)
    rw [h1]
    refine (s1.add ((Complex.hasSum_conj').2 s2)).congr_fun fun j => ?_
    simp only [meanWork, map_mul, Complex.conj_ofReal]; ring
  refine ⟨fun ε hε => (hsum ε hε).summable, ?_⟩
  have hlim : Tendsto (fun ε => ∫ x, P.cutPair ε (S.φ x.1 x.2) (onColumn z (S.g x.1 x.2 m)) (onColumn z (S.g x.1 x.2 n)) ∂S.rho)
      (𝓝[>] 0) (𝓝 (∫ _, (0 : ℂ) ∂S.rho)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (P.roughness (S.φ x.1 x.2) * (massOf (S.g x.1 x.2 m) + massOf (S.g x.1 x.2 n))).toReal) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have h1 := (S.columnWork_average hφ F hε z m n).1.add (integrable_conj (S.columnWork_average hφ F hε z n m).1)
      refine h1.aestronglyMeasurable.congr (Eventually.of_forall fun x => ?_)
      exact (cutPair_onColumn (hφ x.1 x.2) z _ _ ε).symm
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [S.ae_roughness F, S.ae_mass m, S.ae_mass n] with x h0 h1 h2
      refine (P.norm_cutPair_le (S.real_φ x.1 x.2) h0 (ne_top_of_le_ne_top h1 (massOf_onColumn_le z _))
        (ne_top_of_le_ne_top h2 (massOf_onColumn_le z _)) hε).trans ?_
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top h0 (ENNReal.add_ne_top.2 ⟨h1, h2⟩)) ?_
      gcongr <;> exact massOf_onColumn_le z _
    · exact integrable_toReal_of_lintegral_ne_top
        (S.measurable_roughness.mul ((S.measurable_mass m).add (S.measurable_mass n))).aemeasurable (S.lintegral_pair_lt_top m n).ne
    · filter_upwards [S.ae_roughness F, S.ae_mass m, S.ae_mass n] with x h0 h1 h2
      exact P.tendsto_cutPair (S.real_φ x.1 x.2) h0 (ne_top_of_le_ne_top h1 (massOf_onColumn_le z _))
        (ne_top_of_le_ne_top h2 (massOf_onColumn_le z _))
  rw [integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using (hsum ε hε).tsum_eq.symm

end Stationary

end Plasma

end PlasmaEchoes
