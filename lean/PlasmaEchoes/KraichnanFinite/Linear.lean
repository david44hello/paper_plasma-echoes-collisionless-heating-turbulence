-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.KraichnanFinite.Energy

@[expose] public section

/-!
# Linear equations on the finite-dimensional space of truncated matrices

An injective operator is bijective, and the solution of a perturbed equation converges.
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate ComplexOrder

namespace Ladder

namespace Truncated

/-- Let `F` be injective on a finite-dimensional space `U`. If `F x + τ G x = F x₀` then `x → x₀` as `τ → 0`. -/
lemma tendsto_of_perturbed {V : Type*} [AddCommGroup V] [Module ℝ V] {U : Submodule ℝ V} [FiniteDimensional ℝ U] {F G : V →ₗ[ℝ] V}
    (hF : ∀ x ∈ U, F x ∈ U) (hG : ∀ x ∈ U, G x ∈ U) (hinj : ∀ x ∈ U, F x = 0 → x = 0) {x : ℝ → V} {x₀ : V} (hx₀ : x₀ ∈ U)
    (h : ∀ᶠ τ in 𝓝[>] 0, x τ ∈ U ∧ F (x τ) + τ • G (x τ) = F x₀) (φ : V →ₗ[ℝ] ℂ) :
    Tendsto (fun τ => φ (x τ)) (𝓝[>] 0) (𝓝 (φ x₀)) := by
  classical
  let e := (Module.finBasis ℝ U).equivFun
  let F' := e.toLinearMap ∘ₗ F.restrict hF ∘ₗ e.symm.toLinearMap
  let G' := e.toLinearMap ∘ₗ G.restrict hG ∘ₗ e.symm.toLinearMap
  have hker : LinearMap.ker F' = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    have h1 : F.restrict hF (e.symm y) = 0 := by simpa [F'] using hy
    have h2 : e.symm y = 0 := Subtype.ext (hinj _ (e.symm y).2 (congrArg Subtype.val h1))
    simpa using h2
  obtain ⟨K, hK0, hK⟩ := F'.exists_antilipschitzWith hker
  let g := G'.toContinuousLinearMap
  let y : ℝ → (Fin (Module.finrank ℝ U) → ℝ) := fun τ => if hh : x τ ∈ U then e ⟨x τ, hh⟩ else 0
  let y₀ := e ⟨x₀, hx₀⟩
  have h1 : ∀ᶠ τ in 𝓝[>] 0, φ (x τ) = (φ ∘ₗ U.subtype ∘ₗ e.symm.toLinearMap) (y τ) := by
    filter_upwards [h] with τ hτ
    simp [y, hτ.1]
  have h2 : ∀ᶠ τ in 𝓝[>] 0, F' (y τ - y₀) = -(τ • G' (y τ)) := by
    filter_upwards [h] with τ hτ
    have h3 : F.restrict hF ⟨x τ, hτ.1⟩ + τ • G.restrict hG ⟨x τ, hτ.1⟩ = F.restrict hF ⟨x₀, hx₀⟩ := Subtype.ext hτ.2
    have h4 := congrArg e h3
    rw [map_add, map_smul] at h4
    have h5 : F' (y τ) = e (F.restrict hF ⟨x τ, hτ.1⟩) := by simp [F', y, hτ.1]
    have h6 : G' (y τ) = e (G.restrict hG ⟨x τ, hτ.1⟩) := by simp [G', y, hτ.1]
    have h7 : F' y₀ = e (F.restrict hF ⟨x₀, hx₀⟩) := by simp [F', y₀]
    rw [map_sub, h5, h6, h7, ← h4]
    abel
  have h3 : ∀ᶠ τ : ℝ in 𝓝[>] 0, K * ‖g‖ * τ ≤ 1 / 2 := by
    have : Tendsto (fun τ : ℝ => K * ‖g‖ * τ) (𝓝[>] 0) (𝓝 (K * ‖g‖ * 0)) :=
      (tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  have h4 : ∀ᶠ τ : ℝ in 𝓝[>] 0, ‖y τ - y₀‖ ≤ 2 * (K * ‖g‖ * ‖y₀‖) * τ := by
    filter_upwards [h2, h3, self_mem_nhdsWithin] with τ h2 h3 (hτ : 0 < τ)
    have h5 := hK.le_mul_dist (y τ - y₀) 0
    rw [dist_zero_right, map_zero, dist_zero_right, h2, norm_neg, norm_smul, Real.norm_of_nonneg hτ.le] at h5
    have h6 : ‖G' (y τ)‖ ≤ ‖g‖ * (‖y τ - y₀‖ + ‖y₀‖) := by
      refine (g.le_opNorm (y τ)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      simpa using norm_add_le (y τ - y₀) y₀
    have h7 : (K : ℝ) * (τ * ‖G' (y τ)‖) ≤ K * (τ * (‖g‖ * (‖y τ - y₀‖ + ‖y₀‖))) := by gcongr
    have h8 : K * ‖g‖ * τ * ‖y τ - y₀‖ ≤ 1 / 2 * ‖y τ - y₀‖ := by gcongr
    linarith
  have h5 : Tendsto y (𝓝[>] 0) (𝓝 y₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have : Tendsto (fun τ : ℝ => 2 * (K * ‖g‖ * ‖y₀‖) * τ) (𝓝[>] 0) (𝓝 (2 * (K * ‖g‖ * ‖y₀‖) * 0)) :=
      (tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at this
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) h4 this
  have h6 : Continuous (φ ∘ₗ U.subtype ∘ₗ e.symm.toLinearMap) := LinearMap.continuous_of_finiteDimensional _
  have h7 : (φ ∘ₗ U.subtype ∘ₗ e.symm.toLinearMap) y₀ = φ x₀ := by simp [y₀]
  rw [← h7]
  exact ((h6.tendsto y₀).comp h5).congr' (h1.mono fun τ hτ => hτ.symm)

/-- An operator that is injective on a finite-dimensional space is onto. -/
lemma exists_of_injective {V : Type*} [AddCommGroup V] [Module ℝ V] {U : Submodule ℝ V} [FiniteDimensional ℝ U] {F : V →ₗ[ℝ] V}
    (hF : ∀ x ∈ U, F x ∈ U) (hinj : ∀ x ∈ U, F x = 0 → x = 0) {y : V} (hy : y ∈ U) : ∃ x ∈ U, F x = y := by
  have h1 : Set.InjOn F U := fun a ha b hb hab =>
    sub_eq_zero.1 (hinj _ (U.sub_mem ha hb) (by rw [map_sub, hab, sub_self]))
  exact (LinearMap.injOn_iff_surjOn hF).1 h1 hy

variable {L : Ladder}

/-- the matrices inside the truncation -/
def _root_.PlasmaEchoes.Ladder.insideSub (L : Ladder) : Submodule ℝ (ℕ → ℕ → ℂ) where
  carrier := {X | L.Inside X}
  add_mem' ha hb m n h := by simp [ha m n h, hb m n h]
  zero_mem' m n _ := rfl
  smul_mem' c X hX m n h := by simp [hX m n h]

lemma mem_insideSub {X : ℕ → ℕ → ℂ} : X ∈ L.insideSub ↔ L.Inside X := Iff.rfl

lemma finite_insideSub (hM : L.M ≠ ⊤) : FiniteDimensional ℝ L.insideSub := by
  obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.1 hM
  let f : L.insideSub →ₗ[ℝ] (Fin M → Fin M → ℂ) :=
    { toFun := fun X i j => X.1 i j
      map_add' := fun X Y => rfl
      map_smul' := fun c X => rfl }
  refine Module.Finite.of_injective f ((injective_iff_map_eq_zero f).2 fun X hX => Subtype.ext ?_)
  funext m n
  by_cases h : m < M ∧ n < M
  · exact congrFun (congrFun hX ⟨m, h.1⟩) ⟨n, h.2⟩
  · exact X.2 m n (by simpa [← hM] using h)

lemma finite_insidePair (hM : L.M ≠ ⊤) : FiniteDimensional ℝ (L.insideSub.prod L.insideSub) := by
  have := finite_insideSub hM
  exact Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 this).prod (Module.Finite.iff_fg.1 this))

/-- the Lyapunov operator as a linear map -/
noncomputable def _root_.PlasmaEchoes.Ladder.lyapunovMap (L : Ladder) : (ℕ → ℕ → ℂ) →ₗ[ℝ] (ℕ → ℕ → ℂ) where
  toFun := L.lyapunov
  map_add' X Y := by funext m n; simp only [lyapunov, stream, Pi.add_apply]; ring
  map_smul' c X := by funext m n; simp only [lyapunov, stream, Pi.smul_apply, Complex.real_smul, RingHom.id_apply]; ring

end Truncated

end Ladder

end PlasmaEchoes
