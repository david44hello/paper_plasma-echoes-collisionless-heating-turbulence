-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Defs

@[expose] public section

/-!
# Theorem 3.2 (3): the Lagrangian pull-back in physical space

These statements describe the mechanism of the no-echo theorem in physical space. They are three separate theorems.
`pullback_landau` assumes a differentiable solution, a potential that is differentiable in space, a force that is a function of time and
space, and the trajectories of the drift velocity in the plane. `pullback_unitary` assumes an invertible measure-preserving map. That the flow at each time is such a map is an
assumption, as in the paper. `covariance_conjugate` holds for every unitary operator, so for one realization of the flow. The theorem
itself, for white noise and for every flute potential, is proved in Flute.lean without the pull-back.
-/

namespace PlasmaEchoes

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

namespace Plasma

variable (P : Plasma)

/-- **Theorem 3.2 (3), the pull-back removes the advection.** At one `k_∥ = κ`, with `μ_⊥ = 0`, `τ_eff = 0` and a potential
that is differentiable in space, let `g` solve the hierarchy with advection by the flow. Then `g^L(t, x) = g(t, X(t; x))` solves the
linear 1D hierarchy at each point `x`, driven by the pulled-back force `F^L(t, x) = F(t, X(t; x))`. -/
theorem pullback_landau {ν κ : ℝ} {φ : ℝ → ℝ × ℝ → ℝ} {X : ℝ → ℝ × ℝ → ℝ × ℝ} (hφ : ∀ t, Differentiable ℝ (φ t)) (hX : IsFlow φ X)
    {g F : ℝ → ℕ → ℝ × ℝ → ℂ}
    (hg : ∀ m, Differentiable ℝ fun z : ℝ × (ℝ × ℝ) => g z.1 m z.2)
    (heq : ∀ t m x, deriv (fun s => g s m x) t + fderiv ℝ (g t m) x (velocity φ t x)
      + Complex.I * (κ * P.vth : ℝ) * ((√(m + 1 : ℝ) : ℝ) * g t (m + 1) x + (√(m : ℝ) : ℝ) * g t (m - 1) x)
      = -(P.nuM ν m : ℝ) * g t m x + F t m x) (t : ℝ) (m : ℕ) (x : ℝ × ℝ) :
    HasDerivAt (fun s => g s m (X s x))
      (-(Complex.I * (κ * P.vth : ℝ) * ((√(m + 1 : ℝ) : ℝ) * g t (m + 1) (X t x) + (√(m : ℝ) : ℝ) * g t (m - 1) (X t x)))
        - (P.nuM ν m : ℝ) * g t m (X t x) + F t m (X t x)) t := by
  set y := X t x with hy
  set v := velocity φ t y with hv
  set A := fderiv ℝ (fun z : ℝ × (ℝ × ℝ) => g z.1 m z.2) (t, y) with hA
  have hG : HasFDerivAt (fun z : ℝ × (ℝ × ℝ) => g z.1 m z.2) A (t, y) := (hg m (t, y)).hasFDerivAt
  have h1 : HasDerivAt (fun s => g s m y) (A (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt t (f := fun s => (s, y)) hG ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  have h2 : HasFDerivAt (g t m) (A.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) y :=
    hG.comp y (hasFDerivAt_prodMk_right t y)
  have h3 : HasDerivAt (fun s => g s m (X s x)) (A (1, v)) t :=
    HasFDerivAt.comp_hasDerivAt t (f := fun s => (s, X s x)) hG ((hasDerivAt_id t).prodMk (hX.2 t x))
  have h4 := heq t m y
  rw [h1.deriv, h2.fderiv] at h4
  have h5 : A (1, v) = A (1, 0) + A (0, v) := by rw [← map_add]; simp
  convert h3 using 1
  rw [h5]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h4
  linear_combination -h4

/-! ### The pull-back is unitary and keeps the trace -/

section Trace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

lemma pullback_surjective (X : α ≃ᵐ α) (hX : MeasurePreserving X μ μ) :
    Function.Surjective (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ X hX) := by
  intro f
  have hXinv : MeasurePreserving X.symm μ μ := hX.symm X
  refine ⟨Lp.compMeasurePreserving X.symm hXinv f, ?_⟩
  change Lp.compMeasurePreserving X hX (Lp.compMeasurePreserving X.symm hXinv f) = f
  apply Lp.ext
  have hi : (fun x => (Lp.compMeasurePreserving X.symm hXinv f) (X x)) =ᵐ[μ] fun x => f (X.symm (X x)) :=
    hX.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hXinv)
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving X.symm hXinv f) hX, hi] with x hx hxi
  exact hx.trans (hxi.trans (congrArg (fun z => f z) (X.symm_apply_apply x)))

/-- the pull-back `f ↦ f ∘ X` on `L²` by an invertible area-preserving map `X` -/
noncomputable def pullback (X : α ≃ᵐ α) (hX : MeasurePreserving X μ μ) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ X hX) (pullback_surjective X hX)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- the trace of `∑ⱼ ⟨bⱼ, ·⟩ aⱼ` in an orthonormal basis is `∑ⱼ ⟨bⱼ, aⱼ⟩` -/
lemma hasSum_trace {T : H → H} {a b : ℕ → H} (hs : Summable fun j => ‖a j‖ * ‖b j‖) (hT : ∀ x, HasSum (fun j => ⟪b j, x⟫_ℂ • a j) (T x))
    {ι : Type*} (e : HilbertBasis ι ℂ H) : HasSum (fun i => ⟪e i, T (e i)⟫_ℂ) (∑' j, ⟪b j, a j⟫_ℂ) := by
  set F : ℕ × ι → ℂ := fun x => ⟪b x.1, e x.2⟫_ℂ * ⟪e x.2, a x.1⟫_ℂ with hF
  have hfin : ∀ j (s : Finset ι), ∑ i ∈ s, ‖F (j, i)‖ ≤ ‖a j‖ * ‖b j‖ := by
    intro j s
    have h1 : ∑ i ∈ s, ‖⟪e i, b j⟫_ℂ‖ ^ 2 ≤ ‖b j‖ ^ 2 := e.orthonormal.sum_inner_products_le (b j)
    have h2 : ∑ i ∈ s, ‖⟪e i, a j⟫_ℂ‖ ^ 2 ≤ ‖a j‖ ^ 2 := e.orthonormal.sum_inner_products_le (a j)
    calc ∑ i ∈ s, ‖F (j, i)‖ = ∑ i ∈ s, ‖⟪e i, b j⟫_ℂ‖ * ‖⟪e i, a j⟫_ℂ‖ :=
          Finset.sum_congr rfl fun i _ => by simp only [hF, norm_mul]; rw [norm_inner_symm]
      _ ≤ √(∑ i ∈ s, ‖⟪e i, b j⟫_ℂ‖ ^ 2) * √(∑ i ∈ s, ‖⟪e i, a j⟫_ℂ‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ √(‖b j‖ ^ 2) * √(‖a j‖ ^ 2) := by gcongr
      _ = ‖a j‖ * ‖b j‖ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm]
  have hrow : ∀ j, Summable fun i => ‖F (j, i)‖ := fun j => summable_of_sum_le (fun _ => norm_nonneg _) (hfin j)
  have hsum : Summable F := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨hrow, ?_⟩)
    exact Summable.of_nonneg_of_le (fun j => tsum_nonneg fun _ => norm_nonneg _)
      (fun j => Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) (hfin j)) hs
  have h1 : HasSum (fun j => ⟪b j, a j⟫_ℂ) (∑' x, F x) :=
    hsum.hasSum.prod_fiberwise fun j => e.hasSum_inner_mul_inner (b j) (a j)
  have h2 : HasSum (fun i => ⟪e i, T (e i)⟫_ℂ) (∑' x, F x) := by
    have h3 : HasSum (fun x : ι × ℕ => F x.swap) (∑' x, F x) := (Equiv.prodComm ι ℕ).hasSum_iff.2 hsum.hasSum
    refine h3.prod_fiberwise fun i => ?_
    have h4 := (hT (e i)).mapL (innerSL ℂ (e i))
    simp only [innerSL_apply_apply, inner_smul_right] at h4
    exact h4
  rw [h1.tsum_eq]
  exact h2

/-- **Theorem 3.2 (3), the trace.** For a trace-class covariance operator `T` and a unitary `U`, the operator `U T U†` has the same trace
as `T`, whichever orthonormal bases are used. -/
theorem trace_conjugate {T : H →L[ℂ] H} (hT : IsTraceClass T) (U : H ≃ₗᵢ[ℂ] H) {ι ι' : Type*} (e : HilbertBasis ι ℂ H)
    (e' : HilbertBasis ι' ℂ H) :
    (Summable fun i => ⟪e i, T (e i)⟫_ℂ) ∧ (Summable fun i => ⟪e' i, U (T (U.symm (e' i)))⟫_ℂ) ∧
      ∑' i, ⟪e' i, U (T (U.symm (e' i)))⟫_ℂ = ∑' i, ⟪e i, T (e i)⟫_ℂ := by
  obtain ⟨a, b, hs, hT⟩ := hT
  have h1 := hasSum_trace hs hT e
  have h2 : HasSum (fun i => ⟪e' i, U (T (U.symm (e' i)))⟫_ℂ) (∑' j, ⟪U (b j), U (a j)⟫_ℂ) := by
    refine hasSum_trace (T := fun x => U (T (U.symm x))) (a := fun j => U (a j)) (b := fun j => U (b j)) ?_ (fun x => ?_) e'
    · simpa only [LinearIsometryEquiv.norm_map] using hs
    · have h3 := (hT (U.symm x)).mapL (U.toContinuousLinearEquiv : H →L[ℂ] H)
      have h4 : ∀ j, ⟪U (b j), x⟫_ℂ = ⟪b j, U.symm x⟫_ℂ := fun j => by
        conv_lhs => rw [← U.apply_symm_apply x]
        rw [U.inner_map_map]
      simp only [h4]
      simpa using h3
  simp only [LinearIsometryEquiv.inner_map_map] at h2
  exact ⟨h1.summable, h2.summable, h2.tsum_eq.trans h1.tsum_eq.symm⟩

/-- **Theorem 3.2 (3), the pull-back is unitary and keeps the trace.** For an invertible measure-preserving map `X` there is a unitary
operator `U` on `L²` with `U f = f ∘ X`. For every trace-class operator `T` the operator `U T U†` has the same trace as `T`, whichever
orthonormal bases are used. -/
theorem pullback_unitary (X : α ≃ᵐ α) (hX : MeasurePreserving X μ μ) :
    ∃ U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ, (∀ f, U f =ᵐ[μ] fun x => f (X x)) ∧
      ∀ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, IsTraceClass T → ∀ {ι ι' : Type*} (e : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (e' : HilbertBasis ι' ℂ (Lp ℂ 2 μ)),
        (Summable fun i => ⟪e i, T (e i)⟫_ℂ) ∧ (Summable fun i => ⟪e' i, U (T (U.symm (e' i)))⟫_ℂ) ∧
          ∑' i, ⟪e' i, U (T (U.symm (e' i)))⟫_ℂ = ∑' i, ⟪e i, T (e i)⟫_ℂ := by
  exact ⟨pullback X hX, fun f => Lp.coeFn_compMeasurePreserving f hX, fun T hT _ _ e e' => trace_conjugate hT _ e e'⟩

/-- **Theorem 3.2 (3), the pulled-back source.** If the random fields `Y₁, Y₂` have finite second moments and the covariance operator `T`,
`⟨(a, Y₁) (b, Y₂)*⟩ = (a, T b)`, then `U Y₁, U Y₂` have the covariance operator `U T U†`, for every unitary `U`. -/
theorem covariance_conjugate {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {Y₁ Y₂ : Ω → H} {T : H →L[ℂ] H}
    (_h₁ : MemLp Y₁ 2 ρ) (_h₂ : MemLp Y₂ 2 ρ) (hY : ∀ a b, ∫ ω, ⟪a, Y₁ ω⟫_ℂ * conj ⟪b, Y₂ ω⟫_ℂ ∂ρ = ⟪a, T b⟫_ℂ) (U : H ≃ₗᵢ[ℂ] H) (a b : H) :
    ∫ ω, ⟪a, U (Y₁ ω)⟫_ℂ * conj ⟪b, U (Y₂ ω)⟫_ℂ ∂ρ = ⟪a, U (T (U.symm b))⟫_ℂ := by
  have h : ∀ c y, ⟪c, U y⟫_ℂ = ⟪U.symm c, y⟫_ℂ := fun c y => by
    conv_lhs => rw [← U.apply_symm_apply c]
    rw [U.inner_map_map]
  simp only [h]
  exact hY _ _

end Trace

end Plasma

end PlasmaEchoes
