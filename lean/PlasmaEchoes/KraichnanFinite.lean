-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.Defs
public import PlasmaEchoes.KraichnanFinite.White
public import PlasmaEchoes.KraichnanFinite.Telegraph
public import PlasmaEchoes.KraichnanFinite.Reduced

@[expose] public section

/-!
# Theorem 3.3 (2): the white-noise limit on a finite truncation, and the parity-reduced operator
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate ComplexOrder

namespace Ladder

variable {L : Ladder}

open Truncated

/-- On a finite truncation the white-noise equation has exactly one solution, and it is a real covariance matrix. -/
theorem kraichnan_finite (hL : L.Admissible) (hM : L.M ≠ ⊤) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C, L.IsCovariance C ∧ L.Kraichnan D C ∧ (∀ m n, conj (C m n) = C m n) ∧ ∀ C', L.Inside C' → L.Kraichnan D C' → C' = C :=
  kraichnan_solution hL hM hD

/-- On a finite truncation, for every `τ > 0`, the closed system with `γ₁ = √(D₀ / τ)`, `ω_p = Ω / τ` has one solution, `C` Hermitian. -/
theorem shapiroLoginov_finite (hL : L.Admissible) (hM : L.M ≠ ⊤) {D₀ Ω τ : ℝ} (hD : 0 ≤ D₀) (hτ : 0 < τ) :
    ∃! X : (ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ), L.Inside X.1 ∧ L.Inside X.2 ∧ (∀ m n, X.1 n m = conj (X.1 m n)) ∧
      L.ShapiroLoginov √(D₀ / τ) (1 / τ) (Ω / τ) X.1 X.2 :=
  have _ := hD
  shapiroLoginov_solution hL hM (one_div_pos.2 hτ)

/-- **Theorem 3.3 (2), the limit**, on a finite truncation. As `τ_c → 0` with `D₀ = γ₁² τ_c` and `Ω = ω_p τ_c` fixed, the covariance converges to the solution
of the white-noise equation with `D_flip = D₀ / (1 + Ω²)`. -/
theorem kraichnan_limit (hL : L.Admissible) (hM : L.M ≠ ⊤) {D₀ Ω : ℝ} (hD : 0 ≤ D₀) {C K : ℝ → ℕ → ℕ → ℂ} {C₀ : ℕ → ℕ → ℂ}
    (hC : ∀ᶠ τ in 𝓝[>] 0, L.Inside (C τ) ∧ L.Inside (K τ) ∧ (∀ m n, C τ n m = conj (C τ m n)) ∧
      L.ShapiroLoginov √(D₀ / τ) (1 / τ) (Ω / τ) (C τ) (K τ))
    (hC₀ : L.Inside C₀ ∧ L.Kraichnan (D₀ / (1 + Ω ^ 2)) C₀) (m n : ℕ) :
    Tendsto (fun τ => C τ m n) (𝓝[>] 0) (𝓝 (C₀ m n)) :=
  tendsto_white hL hM hD (hC.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩) hC₀.1 hC₀.2 m n

/-- **Theorem 3.3 (2), the echo operator.** It vanishes on the even entries and is `4 D C_{mn}` on the odd ones. -/
theorem echo_entries (D : ℝ) (C : ℕ → ℕ → ℂ) (m n : ℕ) :
    2 * D * (C m n - (-1) ^ m * C m n * (-1) ^ n) = if Even (m + n) then 0 else 4 * D * C m n := by
  have h : (-1 : ℂ) ^ m * C m n * (-1) ^ n = (-1) ^ (m + n) * C m n := by ring
  rw [h]
  split_ifs with hmn
  · rw [hmn.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.1 hmn).neg_one_pow]; ring

lemma oddFrom_eq (D : ℝ) (X : ℕ → ℕ → ℂ) :
    L.oddFrom D X = fun m n => -L.flow X m n / ((L.damping m + 2 * D + (L.damping n + 2 * D) : ℝ) : ℂ) := rfl

lemma reduced_eq (D : ℝ) (X : ℕ → ℕ → ℂ) :
    L.reduced D X = fun m n => ((L.damping m + L.damping n : ℝ) : ℂ) * X m n + L.flow (L.oddFrom D X) m n := by
  funext m n; simp only [reduced, flow, add_assoc]

lemma flow_evenPart (C : ℕ → ℕ → ℂ) {m n : ℕ} (h : Even (m + n)) : L.flow (evenPart C) m n = 0 :=
  flow_eq_zero_of_parity fun _ _ hij => ite_eq_right fun h' => hij ⟨fun _ => h, fun _ => h'⟩

/-- `oddFrom` has odd entries only -/
lemma oddFrom_evenPart (D : ℝ) (C : ℕ → ℕ → ℂ) {m n : ℕ} (h : Even (m + n)) : L.oddFrom D (evenPart C) m n = 0 := by
  rw [oddFrom_eq]; simp only [flow_evenPart C h, neg_zero, zero_div]

/-- **Theorem 3.3 (2), the elimination of the odd entries.** -/
theorem kraichnan_iff_reduced (hL : L.Admissible) {D : ℝ} (hD : 0 ≤ D) (C : ℕ → ℕ → ℂ) :
    L.Kraichnan D C ↔ oddPart C = L.oddFrom D (evenPart C) ∧ ∀ m n, L.reduced D (evenPart C) m n = L.source m n := by
  have hsplit : ∀ m n, L.flow C m n = L.flow (evenPart C) m n + L.flow (oddPart C) m n := fun m n => by
    rw [← flow_add]; congr 1; funext i j; simp only [evenPart, oddPart]; split_ifs <;> simp
  have heven : ∀ m n, Even (m + n) → (L.lyapunov C m n + 2 * D * (C m n - (-1) ^ m * C m n * (-1) ^ n) =
      ((L.damping m + L.damping n : ℝ) : ℂ) * evenPart C m n + L.flow (oddPart C) m n) := fun m n h => by
    rw [echo_entries, ite_eq_left h, lyapunov_eq, hsplit, flow_evenPart C h, evenPart, ite_eq_left h]; ring
  have hodd : ∀ m n, ¬ Even (m + n) → (L.lyapunov C m n + 2 * D * (C m n - (-1) ^ m * C m n * (-1) ^ n) =
      L.flow (evenPart C) m n + ((L.damping m + 2 * D + (L.damping n + 2 * D) : ℝ) : ℂ) * oddPart C m n) := fun m n h => by
    have h1 : L.flow (oddPart C) m n = 0 := flow_eq_zero_of_parity fun i j hij => ite_eq_left (by tauto)
    rw [echo_entries, ite_eq_right h, lyapunov_eq, hsplit, h1, oddPart, ite_eq_right h]; push_cast; ring
  have hsource : ∀ m n, ¬ Even (m + n) → L.source m n = 0 := fun m n h => ite_eq_right fun h' => h (by simp [h'.1, h'.2])
  have hw : ∀ m n, ¬ Even (m + n) → ((L.damping m + 2 * D + (L.damping n + 2 * D) : ℝ) : ℂ) ≠ 0 := fun m n h => by
    have h1 := zero_lt_damping_add hL (m := m) (n := n) fun h' => h (by simp [h'.1, h'.2])
    exact_mod_cast (by linarith : 0 < L.damping m + 2 * D + (L.damping n + 2 * D)).ne'
  have hreduced : ∀ m n, ¬ Even (m + n) → L.reduced D (evenPart C) m n = 0 := fun m n h => by
    have h1 : L.flow (L.oddFrom D (evenPart C)) m n = 0 :=
      flow_eq_zero_of_parity fun i j hij => oddFrom_evenPart D C (by tauto)
    simp only [reduced_eq, h1, evenPart, ite_eq_right h, mul_zero, add_zero]
  constructor
  · intro hC
    have h1 : oddPart C = L.oddFrom D (evenPart C) := by
      funext m n
      by_cases h : Even (m + n)
      · rw [oddFrom_evenPart D C h, oddPart, ite_eq_left h]
      · have h2 := hC m n
        rw [hodd m n h, hsource m n h] at h2
        rw [oddFrom_eq]
        simp only
        rw [eq_div_iff (hw m n h)]
        linear_combination h2
    refine ⟨h1, fun m n => ?_⟩
    by_cases h : Even (m + n)
    · rw [reduced_eq, ← h1, ← hC m n, heven m n h]
    · rw [hreduced m n h, hsource m n h]
  · rintro ⟨h1, h2⟩ m n
    by_cases h : Even (m + n)
    · rw [heven m n h, ← h2 m n, reduced_eq, ← h1]
    · have h3 := congrFun (congrFun h1 m) n
      rw [oddFrom_eq] at h3
      simp only at h3
      rw [eq_div_iff (hw m n h)] at h3
      rw [hodd m n h, hsource m n h]
      linear_combination h3

/-- the quadratic form of the reduced operator -/
lemma ip_reduced {M : ℕ} (hM : L.M = M) (D : ℝ) (X Y : ℕ → ℕ → ℂ) :
    ip M X (L.reduced D Y) = (ip M X fun m n => ((L.damping m + L.damping n : ℝ) : ℂ) * Y m n) +
      ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
        conj (L.flow X m n) * L.flow Y m n / ((L.damping m + 2 * D + (L.damping n + 2 * D) : ℝ) : ℂ) := by
  rw [reduced_eq, ip_add, oddFrom_eq]
  congr 1
  exact ip_flow_div hM X Y fun m n => L.damping m + 2 * D + (L.damping n + 2 * D)

/-- the reduced operator is symmetric -/
lemma ip_reduced_symm {M : ℕ} (hM : L.M = M) (D : ℝ) (X Y : ℕ → ℕ → ℂ) : ip M X (L.reduced D Y) = ip M (L.reduced D X) Y := by
  rw [← conj_ip M Y, ip_reduced hM, ip_reduced hM]
  simp only [ip, map_add, map_sum, map_mul, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring

/-- the reduced operator is positive definite -/
lemma re_ip_reduced_pos (hL : L.Admissible) {M : ℕ} (hM : L.M = M) {D : ℝ} (hD : 0 ≤ D) {X : ℕ → ℕ → ℂ} (hX : L.Inside X)
    (h0 : X ≠ 0) : 0 < (ip M X (L.reduced D X)).re := by
  let w : ℕ → ℕ → ℝ := fun m n => (L.damping m + 2 * D + (L.damping n + 2 * D))⁻¹
  have hd : ∀ m n, 0 ≤ L.damping m + L.damping n := fun m n => add_nonneg (zero_le_damping hL m) (zero_le_damping hL n)
  have hw : ∀ m n, 0 ≤ w m n := fun m n => inv_nonneg.2 (by linarith [hd m n])
  have h1 : (∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
      conj (L.flow X m n) * L.flow X m n / ((L.damping m + 2 * D + (L.damping n + 2 * D) : ℝ) : ℂ)).re =
      ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, w m n * ‖L.flow X m n‖ ^ 2 := by
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, Complex.ofReal_re, div_eq_inv_mul]
  rw [ip_reduced hM, Complex.add_re, h1, re_ip_diag]
  simp only [Complex.ofReal_re]
  have h2 : 0 ≤ ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, (L.damping m + L.damping n) * ‖X m n‖ ^ 2 :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => mul_nonneg (hd m n) (by positivity)
  have h3 : 0 ≤ ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, w m n * ‖L.flow X m n‖ ^ 2 :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => mul_nonneg (hw m n) (by positivity)
  by_contra hcon
  have h4 := terms_eq_zero hM hX hd (by linarith)
  have h5 := terms_eq_zero hM (flow_inside hX) hw (by linarith) 0 1
  have h6 : 0 < w 0 1 := inv_pos.2 (by linarith [zero_lt_damping_add hL (m := 0) (n := 1) (by simp)])
  have h7 : L.flow X 0 1 = 0 * X 0 1 := by simpa [h6.ne'] using h5
  exact h0 (funext fun m => funext fun n => eq_zero_of_damped hL h4 h7 m n)

/-- **Theorem 3.3 (2), the reduced operator.** On a finite truncation it is symmetric and positive definite on the matrices with even
entries only, and each of its values depends on at most nine entries. -/
theorem reduced_symmetric_posDef (hL : L.Admissible) {M : ℕ} (hM : L.M = M) {D : ℝ} (hD : 0 ≤ D) :
    (∀ X Y : ℕ → ℕ → ℂ, L.Inside X → L.Inside Y → evenPart X = X → evenPart Y = Y →
      ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, conj (X m n) * L.reduced D Y m n =
        ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, conj (L.reduced D X m n) * Y m n) ∧
    (∀ X : ℕ → ℕ → ℂ, L.Inside X → evenPart X = X → X ≠ 0 →
      0 < (∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, conj (X m n) * L.reduced D X m n).re) ∧
    ∀ (X Y : ℕ → ℕ → ℂ) (m n : ℕ), evenPart X = X → evenPart Y = Y →
      (∀ i j : ℕ, |(i : ℤ) - m| + |(j : ℤ) - n| = 0 ∨ |(i : ℤ) - m| + |(j : ℤ) - n| = 2 →
      X i j = Y i j) → L.reduced D X m n = L.reduced D Y m n := by
  refine ⟨fun X Y _ _ _ _ => ip_reduced_symm hM D X Y, fun X hX _ h0 => re_ip_reduced_pos hL hM hD hX h0, fun X Y m n _ _ h => ?_⟩
  have h1 : L.flow (L.oddFrom D X) m n = L.flow (L.oddFrom D Y) m n := flow_congr fun a b hab => by
    have h2 : L.flow X a b = L.flow Y a b := flow_congr fun i j hij => h i j (by
      simp only [Int.abs_eq_natAbs] at hab hij ⊢; omega)
    simp only [oddFrom_eq, h2]
  simp only [reduced_eq, h1, h m n (Or.inl (by simp))]

end Ladder

end PlasmaEchoes
