-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Flute.Balance

@[expose] public section

/-!
# A flute flow does no work on a column, for random fields on any measure space

The averages of Flute/Work.lean for fields `φ`, `g`, `h` that depend on a point of a measure space, for example on time in `[0, T]` and
on the realization. Nothing is stationary here.
-/

namespace PlasmaEchoes

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Plasma

variable {P : Plasma} {α : Type*} [MeasurableSpace α] {κ : Measure α}

/-- A random real flute potential `φ` and a random field `g` with the regularity in the mean that makes the advection integrable. -/
structure Stirred (P : Plasma) (κ : Measure α) (φ g : α → Mode → ℂ) : Prop where
  measurable_φ : ∀ k, Measurable fun x => φ x k
  measurable_g : ∀ k, Measurable fun x => g x k
  flute : ∀ x, P.IsFlute (φ x)
  real : ∀ x k, φ x (-k) = conj (φ x k)
  rough : ∫⁻ x, P.roughness (φ x) ∂κ < ∞
  mass : ∫⁻ x, massOf (g x) ∂κ < ∞
  regular : ∫⁻ x, P.roughness (φ x) * massOf (g x) ∂κ < ∞

lemma measurable_massOf {g : α → Mode → ℂ} (hg : ∀ k, Measurable fun x => g x k) : Measurable fun x => massOf (g x) :=
  Measurable.tsum fun k => (hg k).enorm.pow_const 2

namespace Stirred

variable {φ g h : α → Mode → ℂ}

lemma measurable_rough (G : Stirred P κ φ g) : Measurable fun x => P.roughness (φ x) :=
  Measurable.tsum fun k => (G.measurable_φ k).enorm.const_mul _

lemma ae_rough (G : Stirred P κ φ g) : ∀ᵐ x ∂κ, P.roughness (φ x) ≠ ∞ := by
  filter_upwards [ae_lt_top G.measurable_rough G.rough.ne] with x hx using hx.ne

lemma ae_mass (G : Stirred P κ φ g) : ∀ᵐ x ∂κ, massOf (g x) ≠ ∞ := by
  filter_upwards [ae_lt_top (measurable_massOf G.measurable_g) G.mass.ne] with x hx using hx.ne

/-- the advection sum times a function `y` with `∑_p |p_⊥|² |φ_p| |y|²` integrable -/
lemma integrable_advection_mul (G : Stirred P κ φ g) (k : Mode) {y : α → ℂ} (hy : Measurable y)
    (hr : ∫⁻ x, P.roughness (φ x) * ‖y x‖ₑ ^ 2 ∂κ < ∞) : Integrable (fun x => P.advection (φ x) (g x) k * y x) κ := by
  refine ⟨((P.measurable_advection G.measurable_φ G.measurable_g k).mul hy).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (b := ∫⁻ x, ENNReal.ofReal (P.Lperp / (2 * Real.pi) * ‖P.perp k‖) *
    (P.roughness (φ x) * massOf (g x) + P.roughness (φ x) * ‖y x‖ₑ ^ 2) ∂κ) ?_
  · rw [enorm_mul, ← mul_add]
    exact P.enorm_advection_mul_le _ _ k _
  · have h1 : Measurable fun x => P.roughness (φ x) * massOf (g x) := G.measurable_rough.mul (measurable_massOf G.measurable_g)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left h1]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨G.regular, hr⟩)

lemma integrable_advection (G : Stirred P κ φ g) (k : Mode) : Integrable (fun x => P.advection (φ x) (g x) k) κ := by
  have h := G.integrable_advection_mul k (y := fun _ => 1) measurable_const (by simpa using G.rough)
  simpa only [mul_one] using h

/-- `N_k[φ, g] h*_k` -/
noncomputable def pair (P : Plasma) (φ g h : α → Mode → ℂ) (k : Mode) (x : α) : ℂ := P.advection (φ x) (g x) k * conj (h x k)

lemma integrable_pair (G : Stirred P κ φ g) (H : Stirred P κ φ h) (k : Mode) : Integrable (pair P φ g h k) κ := by
  refine G.integrable_advection_mul k (Complex.continuous_conj.measurable.comp (H.measurable_g k)) ?_
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) H.regular
  gcongr
  simp only [RCLike.enorm_conj]
  exact ENNReal.le_tsum (f := fun k => ‖h x k‖ₑ ^ 2) k

lemma lintegral_two_lt_top (G : Stirred P κ φ g) (H : Stirred P κ φ h) :
    ∫⁻ x, P.roughness (φ x) * (massOf (g x) + massOf (h x)) ∂κ < ∞ := by
  have h1 : Measurable fun x => P.roughness (φ x) * massOf (g x) := G.measurable_rough.mul (measurable_massOf G.measurable_g)
  simp only [mul_add]
  rw [lintegral_add_left h1]
  exact ENNReal.add_lt_top.2 ⟨G.regular, H.regular⟩

/-- the cut-off sum of the work over a column at one point -/
noncomputable def columnWork (P : Plasma) (φ g h : α → Mode → ℂ) (ε : ℝ) (z : ℤ) (x : α) : ℂ :=
  ∑' j : ℤ × ℤ, (P.cutoff ε (j.1, j.2, z) : ℂ) * pair P φ g h (j.1, j.2, z) x

lemma columnWork_average (G : Stirred P κ φ g) (H : Stirred P κ φ h) {ε : ℝ} (hε : 0 < ε) (z : ℤ) :
    Integrable (columnWork P φ g h ε z) κ ∧
      HasSum (fun j : ℤ × ℤ => (P.cutoff ε (j.1, j.2, z) : ℂ) * ∫ x, pair P φ g h (j.1, j.2, z) x ∂κ)
        (∫ x, columnWork P φ g h ε z x ∂κ) := by
  have hi : ∀ j : ℤ × ℤ, Integrable (fun x => (P.cutoff ε (j.1, j.2, z) : ℂ) * pair P φ g h (j.1, j.2, z) x) κ :=
    fun j => (G.integrable_pair H (j.1, j.2, z)).const_mul _
  have hbound : ∫⁻ x, ∑' j : ℤ × ℤ, ‖(P.cutoff ε (j.1, j.2, z) : ℂ) * pair P φ g h (j.1, j.2, z) x‖ₑ ∂κ < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun x => tsum_enorm_onColumn_le (G.flute x) z (g x) (h x) hε) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (G.lintegral_two_lt_top H)
  have hsum : ∑' j : ℤ × ℤ, ∫⁻ x, ‖(P.cutoff ε (j.1, j.2, z) : ℂ) * pair P φ g h (j.1, j.2, z) x‖ₑ ∂κ < ∞ := by
    rwa [← lintegral_tsum fun j => (hi j).aestronglyMeasurable.enorm]
  have hae : ∀ᵐ x ∂κ, Summable fun j : ℤ × ℤ => (P.cutoff ε (j.1, j.2, z) : ℂ) * pair P φ g h (j.1, j.2, z) x := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun j => (hi j).aestronglyMeasurable.enorm) hbound.ne] with x hx
    exact Summable.of_enorm hx.ne
  constructor
  · exact ⟨aestronglyMeasurable_tsum (fun j => (hi j).aestronglyMeasurable) hae,
      lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm) hbound⟩
  · have h3 : Summable fun j : ℤ × ℤ => ∫ x, ‖(P.cutoff ε (j.1, j.2, z) : ℂ) * pair P φ g h (j.1, j.2, z) x‖ ∂κ := by
      refine (ENNReal.summable_toReal hsum.ne).congr fun j => ?_
      rw [integral_norm_eq_lintegral_enorm (hi j).aestronglyMeasurable]
    have h5 := hasSum_integral_of_summable_integral_norm hi h3
    simp only [integral_const_mul] at h5
    exact h5

/-- the averaged work of the advection on a pair of fields in one mode -/
noncomputable def meanWork (P : Plasma) (κ : Measure α) (φ g h : α → Mode → ℂ) (k : Mode) : ℂ :=
  (∫ x, pair P φ g h k x ∂κ) + conj (∫ x, pair P φ h g k x ∂κ)

/-- **A flute flow does no work on a column**, when the cut-off is removed. -/
theorem tendsto_meanWork (G : Stirred P κ φ g) (H : Stirred P κ φ h) (z : ℤ) :
    (∀ ε, 0 < ε → Summable fun j : ℤ × ℤ => (P.cutoff ε (j.1, j.2, z) : ℂ) * meanWork P κ φ g h (j.1, j.2, z)) ∧
    Tendsto (fun ε => ∑' j : ℤ × ℤ, (P.cutoff ε (j.1, j.2, z) : ℂ) * meanWork P κ φ g h (j.1, j.2, z)) (𝓝[>] 0) (𝓝 0) := by
  have hsum : ∀ ε, 0 < ε → HasSum (fun j : ℤ × ℤ => (P.cutoff ε (j.1, j.2, z) : ℂ) * meanWork P κ φ g h (j.1, j.2, z))
      (∫ x, P.cutPair ε (φ x) (onColumn z (g x)) (onColumn z (h x)) ∂κ) := by
    intro ε hε
    obtain ⟨i1, s1⟩ := G.columnWork_average H hε z
    obtain ⟨i2, s2⟩ := H.columnWork_average G hε z
    have h1 : ∫ x, P.cutPair ε (φ x) (onColumn z (g x)) (onColumn z (h x)) ∂κ =
        (∫ x, columnWork P φ g h ε z x ∂κ) + conj (∫ x, columnWork P φ h g ε z x ∂κ) := by
      rw [← integral_conj, ← integral_add i1 (integrable_conj i2)]
      exact integral_congr_ae (Eventually.of_forall fun x => cutPair_onColumn (G.flute x) z _ _ ε)
    rw [h1]
    refine (s1.add ((Complex.hasSum_conj').2 s2)).congr_fun fun j => ?_
    simp only [meanWork, map_mul, Complex.conj_ofReal]; ring
  refine ⟨fun ε hε => (hsum ε hε).summable, ?_⟩
  have hlim : Tendsto (fun ε => ∫ x, P.cutPair ε (φ x) (onColumn z (g x)) (onColumn z (h x)) ∂κ) (𝓝[>] 0) (𝓝 (∫ _, (0 : ℂ) ∂κ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (P.roughness (φ x) * (massOf (g x) + massOf (h x))).toReal) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have h1 := (G.columnWork_average H hε z).1.add (integrable_conj (H.columnWork_average G hε z).1)
      refine h1.aestronglyMeasurable.congr (Eventually.of_forall fun x => ?_)
      exact (cutPair_onColumn (G.flute x) z _ _ ε).symm
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [G.ae_rough, G.ae_mass, H.ae_mass] with x h0 h1 h2
      refine (P.norm_cutPair_le (G.real x) h0 (ne_top_of_le_ne_top h1 (massOf_onColumn_le z _))
        (ne_top_of_le_ne_top h2 (massOf_onColumn_le z _)) hε).trans ?_
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top h0 (ENNReal.add_ne_top.2 ⟨h1, h2⟩)) ?_
      gcongr <;> exact massOf_onColumn_le z _
    · exact integrable_toReal_of_lintegral_ne_top
        (G.measurable_rough.mul ((measurable_massOf G.measurable_g).add (measurable_massOf H.measurable_g))).aemeasurable
        (G.lintegral_two_lt_top H).ne
    · filter_upwards [G.ae_rough, G.ae_mass, H.ae_mass] with x h0 h1 h2
      exact P.tendsto_cutPair (G.real x) h0 (ne_top_of_le_ne_top h1 (massOf_onColumn_le z _))
        (ne_top_of_le_ne_top h2 (massOf_onColumn_le z _))
  rw [integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using (hsum ε hε).tsum_eq.symm

end Stirred

end Plasma

end PlasmaEchoes
