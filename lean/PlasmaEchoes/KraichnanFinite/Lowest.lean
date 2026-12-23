-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# The lowest eigenvector of a Hermitian matrix, and positive semidefinite matrices with finitely many entries
-/

namespace PlasmaEchoes

open scoped ComplexConjugate ComplexOrder

namespace Ladder.Truncated

/-- A Hermitian matrix that is not positive semidefinite has a negative lowest eigenvalue. -/
lemma exists_lowest {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) (hn : ¬ A.PosSemidef) :
    ∃ (l : ℝ) (v : n → ℂ), l < 0 ∧ v ≠ 0 ∧ A.mulVec v = (l : ℂ) • v ∧
      ∀ w : n → ℂ, l * ∑ i, ‖w i‖ ^ 2 ≤ (star w ⬝ᵥ A.mulVec w).re := by
  rw [hA.posSemidef_iff_eigenvalues_nonneg, Pi.le_def, not_forall] at hn
  obtain ⟨i₁, hi₁⟩ := hn
  have : Nonempty n := ⟨i₁⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min hA.eigenvalues
  refine ⟨hA.eigenvalues i₀, ⇑(hA.eigenvectorBasis i₀), lt_of_le_of_lt (hi₀ i₁) (not_le.1 hi₁), fun h => ?_, ?_, fun w => ?_⟩
  · have h1 := hA.eigenvectorBasis.orthonormal.1 i₀
    have h2 : hA.eigenvectorBasis i₀ = 0 := by ext j; exact congrFun h j
    rw [h2, norm_zero] at h1
    exact zero_ne_one h1
  · rw [hA.mulVec_eigenvectorBasis i₀]
    ext j
    simp
  · have h1 : (A - ((hA.eigenvalues i₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
      have h2 : A - ((hA.eigenvalues i₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ) = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
          (Matrix.diagonal fun i => ((hA.eigenvalues i - hA.eigenvalues i₀ : ℝ) : ℂ)) := by
        have h3 : (Matrix.diagonal fun i => ((hA.eigenvalues i - hA.eigenvalues i₀ : ℝ) : ℂ)) =
            Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) - ((hA.eigenvalues i₀ : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        rw [h3, map_sub, map_smul, map_one, ← hA.spectral_theorem]
      rw [h2, Unitary.conjStarAlgAut_apply]
      refine Matrix.PosSemidef.mul_mul_conjTranspose_same (Matrix.PosSemidef.diagonal fun i => ?_) _
      simpa using hi₀ i
    have h2 := h1.dotProduct_mulVec_nonneg w
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul] at h2
    have h3 := (Complex.le_def.1 h2).1
    have h4 : star w ⬝ᵥ w = ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h4, Complex.sub_re, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.zero_re] at h3
    linarith

/-- An infinite Hermitian matrix with entries only in the first `M` rows and columns is positive semidefinite if this block is. -/
lemma posSemidef_of_block {C : ℕ → ℕ → ℂ} {M : ℕ} (hC : ∀ m n, ¬ (m < M ∧ n < M) → C m n = 0) (hH : ∀ m n, C n m = conj (C m n))
    (h : (Matrix.of fun i j : Fin M => C i j).PosSemidef) : (Matrix.of C).PosSemidef := by
  refine ⟨Matrix.IsHermitian.ext fun i j => (hH j i).symm, fun x => ?_⟩
  have h1 : (x.sum fun i xi => x.sum fun j xj => star xi * Matrix.of C i j * xj) =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, star (x i) * C i j * x j := by
    have h2 : ∀ F : ℕ → ℂ, (∀ i, x i = 0 → F i = 0) → (∀ i, ¬ i < M → F i = 0) →
        ∑ i ∈ x.support, F i = ∑ i ∈ Finset.range M, F i := fun F h3 h4 => by
      rw [Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.range M)) fun i _ hi => h3 i (by simpa using hi)]
      exact (Finset.sum_subset Finset.subset_union_right fun i _ hi => h4 i (by simpa using hi)).symm
    simp only [Finsupp.sum, Matrix.of_apply]
    rw [h2]
    · refine Finset.sum_congr rfl fun i _ => h2 _ (fun j hj => by simp [hj]) fun j hj => ?_
      rw [hC i j fun h => hj h.2]; simp
    · intro i hi; simp [hi]
    · intro i hi
      exact Finset.sum_eq_zero fun j _ => by rw [hC i j fun h => hi h.1]; simp
  rw [h1]
  have h2 := h.dotProduct_mulVec_nonneg fun i => x i
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, Finset.mul_sum] at h2
  rw [Finset.sum_range]
  simp only [Finset.sum_range, mul_assoc]
  exact h2

end Ladder.Truncated

end PlasmaEchoes
