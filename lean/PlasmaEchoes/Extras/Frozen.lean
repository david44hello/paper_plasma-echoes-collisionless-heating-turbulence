-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.KraichnanFinite
public import PlasmaEchoes.Triple

@[expose] public section

/-!
# The closed system on a finite truncation for every correlation time

The homogeneous system for `(C, K)` has only the zero solution, also for the frozen eddy `r = 0`. On a finite truncation the operator
is then onto.
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate ComplexOrder

namespace Ladder.Frozen

variable {L : Ladder} {γ₁ r ωp : ℝ}

/-- on a finite truncation every matrix is square-summable -/
theorem sqSummable_of_inside (hM : L.M ≠ ⊤) {X : ℕ → ℕ → ℂ} (hX : L.Inside X) : SqSummable X := by
  obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.1 hM
  refine summable_of_ne_finset_zero (s := Finset.range M ×ˢ Finset.range M) fun x hx => ?_
  have h : ¬ ((x.1 : ℕ∞) < L.M ∧ (x.2 : ℕ∞) < L.M) := fun h => hx (by simpa [← hM] using h)
  rw [hX _ _ h]; simp

/-- the homogeneous system has only the zero solution of finite energy with a Hermitian covariance -/
theorem homogeneous_zero (hL : L.Admissible) (hr : 0 ≤ r) {C K : ℕ → ℕ → ℂ} (iC : L.Inside C) (iK : L.Inside K) (sC : SqSummable C)
    (sK : SqSummable K) (hC : ∀ m n, C n m = conj (C m n))
    (h1 : ∀ m n, L.lyapunov C m n - γ₁ * ((-1) ^ m * conj (K n m) + K m n * (-1) ^ n) = 0)
    (h2 : ∀ m n, L.lyapunov K m n + (r - Complex.I * ωp) * K m n = γ₁ * ((-1) ^ m * C n m - C m n * (-1) ^ n)) :
    C = 0 ∧ K = 0 := by
  -- first `K` is skew-symmetric
  have hK : ∀ m n, K n m = -K m n := fun m n => by
    have h3 := shifted_zero (ωp := ωp) hL hr (X := fun m n => K m n + K n m)
      (fun m n hmn => by simp only; rw [iK m n hmn, iK n m (fun h => hmn ⟨h.2, h.1⟩), add_zero]) (sK.add sK.swap) (fun m n => by
        have a := h2 m n
        have b := h2 n m
        have c : L.lyapunov (fun m n => K m n + K n m) m n = L.lyapunov K m n + L.lyapunov K n m := by
          unfold lyapunov stream; push_cast; ring
        rw [c]
        linear_combination a + b)
    have h4 := congrFun (congrFun h3 m) n
    simp only [Pi.zero_apply] at h4
    linear_combination h4
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  set J : ℕ → ℕ → ℂ := fun m n => -Complex.I * K m n with hJ
  have lJ : ∀ m n, L.lyapunov J m n = -Complex.I * L.lyapunov K m n := fun m n => by
    simp only [hJ]; unfold lyapunov stream; push_cast; ring
  have cJ : ∀ m n, conj (J n m) = Complex.I * conj (K n m) := fun m n => by
    simp only [hJ, map_mul, map_neg, Complex.conj_I, neg_neg]
  obtain ⟨z1, -, z3⟩ := triple_zero (γ₁ := γ₁) (ωp := ωp) hL hr (A := C) (B := fun m n => C n m) (J := J) iC
    (fun m n hmn => iC n m fun h => hmn ⟨h.2, h.1⟩) (fun m n hmn => by simp only [hJ]; rw [iK m n hmn, mul_zero])
    sC sC.swap (sK.const_mul _) hC (fun m n => hC n m)
    (fun m n => by
      rw [cJ]; simp only [hJ]
      linear_combination h1 m n + (γ₁ * ((-1) ^ m * conj (K n m) + K m n * (-1) ^ n)) * hI)
    (fun m n => by
      rw [lyapunov_swap, cJ]; simp only [hJ]
      have e1 := h1 n m
      rw [hK m n] at e1
      rw [hK m n, map_neg]
      linear_combination e1 - (γ₁ * ((-1) ^ m * K m n - conj (K m n) * (-1) ^ n)) * hI)
    (fun m n => by
      rw [lJ]; simp only [hJ]
      linear_combination (-Complex.I) * h2 m n)
  refine ⟨z1, ?_⟩
  ext m n
  have := congrFun (congrFun z3 m) n
  simp only [hJ, Pi.zero_apply] at this ⊢
  linear_combination Complex.I * this + K m n * hI

open Truncated in
/-- **Existence and uniqueness on a finite truncation,** for every rate `r ≥ 0`. -/
theorem existsUnique (hL : L.Admissible) (hM : L.M ≠ ⊤) (hr : 0 ≤ r) :
    ∃! X : (ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ), L.Inside X.1 ∧ L.Inside X.2 ∧ (∀ m n, X.1 n m = conj (X.1 m n)) ∧
      L.ShapiroLoginov γ₁ r ωp X.1 X.2 := by
  have := finite_insidePair hM
  have hinj : ∀ X ∈ L.insideSub.prod L.insideSub, L.pairMap 1 (r - Complex.I * ωp) γ₁ γ₁ X = 0 → X = 0 := fun X hX h => by
    obtain ⟨iC, iK⟩ := Submodule.mem_prod.1 hX
    have h1 : ∀ m n, L.lyapunov X.1 m n - γ₁ * couple X.2 m n = 0 := fun m n =>
      congrFun (congrFun (congrArg Prod.fst h) m) n
    have h2 : ∀ m n, ((1 : ℝ) : ℂ) * L.lyapunov X.2 m n + (r - Complex.I * ωp) * X.2 m n - γ₁ * drive X.1 m n = 0 := fun m n =>
      congrFun (congrFun (congrArg Prod.snd h) m) n
    have h3 := homogeneous_zero hL hr iC iK (sqSummable_of_inside hM iC) (sqSummable_of_inside hM iK)
      (hermitian_of_pair hL hM iC (S := fun _ _ => 0) (fun _ _ => map_zero _) h1) h1 fun m n => by
        have h4 := h2 m n
        rw [Complex.ofReal_one, one_mul, drive] at h4
        exact sub_eq_zero.1 h4
    exact Prod.ext h3.1 h3.2
  obtain ⟨X, hX, h⟩ := exists_of_injective (U := L.insideSub.prod L.insideSub) (F := L.pairMap 1 (r - Complex.I * ωp) γ₁ γ₁)
    (y := (L.source, 0)) pairMap_mem hinj (Submodule.mem_prod.2 ⟨source_inside hL, L.insideSub.zero_mem⟩)
  obtain ⟨iC, iK⟩ := Submodule.mem_prod.1 hX
  have hS : L.ShapiroLoginov γ₁ r ωp X.1 X.2 := shapiroLoginov_iff.2 h
  have hH : ∀ m n, X.1 n m = conj (X.1 m n) := hermitian_of_pair hL hM iC (g₁ := γ₁) (K := X.2) (S := L.source)
    (fun m n => by rw [conj_source, source_symm]) hS.1
  refine ⟨X, ⟨iC, iK, hH, hS⟩, fun Y hY => ?_⟩
  obtain ⟨jC, jK, jH, jS⟩ := hY
  obtain ⟨e1, e2⟩ := shapiroLoginov_unique hL hr ⟨jC, jH, sqSummable_of_inside hM jC⟩ ⟨iC, hH, sqSummable_of_inside hM iC⟩
    ⟨jK, sqSummable_of_inside hM jK⟩ ⟨iK, sqSummable_of_inside hM iK⟩ jS hS
  exact Prod.ext e1 e2

end Ladder.Frozen

end PlasmaEchoes
