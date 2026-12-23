-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlasmaEchoes.KraichnanFinite.White

@[expose] public section

/-!
# The Shapiro-Loginov system on a finite truncation, and its white-noise limit

The pair `(C, κ)` with `κ = γ₁ K` solves a linear system that is a regular perturbation in `τ`. At `τ = 0` it is the white-noise
equation.
-/

namespace PlasmaEchoes

open Filter Set
open scoped Topology ComplexConjugate ComplexOrder

namespace Ladder

variable {L : Ladder}

namespace Truncated

/-- the coupling `P K† + K P` in the first equation -/
noncomputable def couple (K : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ := (-1) ^ m * conj (K n m) + K m n * (-1) ^ n
/-- the coupling `P Cᵀ - C P` in the second equation -/
noncomputable def drive (C : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ := (-1) ^ m * C n m - C m n * (-1) ^ n

/-- the left side `(L C + C Lᵀ - g₁ (P K† + K P), a (L K + K Lᵀ) + z K - g₂ (P Cᵀ - C P))` -/
noncomputable def _root_.PlasmaEchoes.Ladder.pairMap (L : Ladder) (a : ℝ) (z : ℂ) (g₁ g₂ : ℝ) :
    ((ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ)) →ₗ[ℝ] ((ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ)) where
  toFun X := (fun m n => L.lyapunov X.1 m n - g₁ * couple X.2 m n, fun m n => a * L.lyapunov X.2 m n + z * X.2 m n - g₂ * drive X.1 m n)
  map_add' X Y := by
    refine Prod.ext ?_ ?_ <;> funext m n <;>
      simp only [lyapunov, stream, couple, drive, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add] <;> ring
  map_smul' c X := by
    refine Prod.ext ?_ ?_ <;> funext m n <;>
      simp only [lyapunov, stream, couple, drive, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.real_smul, map_mul,
        Complex.conj_ofReal, RingHom.id_apply] <;> ring

lemma couple_inside {K : ℕ → ℕ → ℂ} (hK : L.Inside K) : L.Inside (couple K) := fun m n h => by
  simp [couple, hK m n h, hK n m fun h' => h h'.symm]

lemma drive_inside {C : ℕ → ℕ → ℂ} (hC : L.Inside C) : L.Inside (drive C) := fun m n h => by
  simp [drive, hC m n h, hC n m fun h' => h h'.symm]

lemma pairMap_mem {a : ℝ} {z : ℂ} {g₁ g₂ : ℝ} (X : (ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ)) (hX : X ∈ L.insideSub.prod L.insideSub) :
    L.pairMap a z g₁ g₂ X ∈ L.insideSub.prod L.insideSub := by
  obtain ⟨h1, h2⟩ := Submodule.mem_prod.1 hX
  refine Submodule.mem_prod.2 ⟨fun m n h => ?_, fun m n h => ?_⟩
  · change L.lyapunov X.1 m n - g₁ * couple X.2 m n = 0
    rw [lyapunov_inside h1 m n h, couple_inside h2 m n h]; simp
  · change a * L.lyapunov X.2 m n + z * X.2 m n - g₂ * drive X.1 m n = 0
    rw [lyapunov_inside h2 m n h, h2 m n h, drive_inside h1 m n h]; simp

/-- the resolvent equation has only the zero solution -/
lemma eq_zero_of_resolvent (hL : L.Admissible) (hM : L.M ≠ ⊤) {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : 0 < z.re) {X : ℕ → ℕ → ℂ}
    (hX : L.Inside X) (h : (ip (L.M.toNat) X fun m n => a * L.lyapunov X m n + z * X m n).re ≤ 0) : X = 0 := by
  obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.1 hM
  rw [← hM, ENat.toNat_natCast] at h
  have h0 : (ip M X fun m n => (a : ℂ) * L.lyapunov X m n) = a * ip M X (L.lyapunov X) := by
    simp only [ip, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
  rw [ip_add, Complex.add_re, h0, Complex.re_ofReal_mul, re_ip_lyapunov hM.symm, re_ip_diag, Finset.mul_sum,
    ← Finset.sum_add_distrib] at h
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_assoc, ← add_mul] at h
  have h1 : ∀ m n, 0 < a * (L.damping m + L.damping n) + z.re := fun m n =>
    add_pos_of_nonneg_of_pos (mul_nonneg ha (add_nonneg (zero_le_damping hL m) (zero_le_damping hL n))) hz
  have h2 := terms_eq_zero hM.symm hX (w := fun m n => a * (L.damping m + L.damping n) + z.re) (fun m n => (h1 m n).le) h
  funext m n
  simpa [(h1 m n).ne'] using h2 m n

/-- the covariance is Hermitian by the first equation -/
lemma hermitian_of_pair (hL : L.Admissible) (hM : L.M ≠ ⊤) {g₁ : ℝ} {C K S : ℕ → ℕ → ℂ} (hC : L.Inside C)
    (hS : ∀ m n, conj (S n m) = S m n) (h : ∀ m n, L.lyapunov C m n - g₁ * couple K m n = S m n) (m n : ℕ) : C n m = conj (C m n) := by
  have h1 : L.Inside (C - fun m n => conj (C n m)) := L.insideSub.sub_mem hC (inside_conj (inside_transpose hC))
  have h2 : L.lyapunov (C - fun m n => conj (C n m)) = L.lyapunov C - L.lyapunov fun m n => conj (C n m) :=
    map_sub L.lyapunovMap C _
  have h3 := eq_zero_of_dissipative hL hM h1 (w := fun _ _ => 0) (fun _ _ => le_rfl) fun m n => by
    have h4 : L.lyapunov (fun m n => conj (C n m)) m n = conj (L.lyapunov C n m) := by
      rw [lyapunov_conj (fun i j => C j i), lyapunov_transpose]
    have h5 := congrArg conj (h n m)
    rw [hS, ← h m n] at h5
    simp only [couple, map_sub, map_mul, map_add, map_pow, map_neg, map_one, Complex.conj_conj, Complex.conj_ofReal] at h5
    rw [h2]
    simp only [Pi.sub_apply, h4, zero_mul, add_zero]
    linear_combination -h5
  have h6 := congrFun (congrFun h3 n) m
  simp only [Pi.sub_apply, Pi.zero_apply] at h6
  exact sub_eq_zero.1 h6

/-- **The energy identity of the pair.** The coupling terms cancel, and the homogeneous system has only the zero solution. -/
lemma pair_eq_zero (hL : L.Admissible) (hM : L.M ≠ ⊤) {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : 0 < z.re) {g₁ g₂ b : ℝ} (hb : 0 ≤ b)
    (hg : g₂ = b * g₁) {C K : ℕ → ℕ → ℂ} (hC : L.Inside C) (hK : L.Inside K) (h1 : ∀ m n, L.lyapunov C m n - g₁ * couple K m n = 0)
    (h2 : ∀ m n, a * L.lyapunov K m n + z * K m n - g₂ * drive C m n = 0) : C = 0 ∧ K = 0 := by
  have hH := hermitian_of_pair hL hM hC (S := fun _ _ => 0) (fun _ _ => map_zero _) h1
  have hKT : ∀ m n, K n m = -K m n := fun m n => by
    have h3 : L.Inside (K + fun m n => K n m) := L.insideSub.add_mem hK (inside_transpose hK)
    have h4 : L.lyapunov (K + fun m n => K n m) = L.lyapunov K + L.lyapunov fun m n => K n m := map_add L.lyapunovMap K _
    have h5 := eq_zero_of_resolvent hL hM ha hz h3 (by
      have h6 : ∀ m n, a * L.lyapunov (K + fun m n => K n m) m n + z * (K + fun m n => K n m) m n = 0 := fun m n => by
        have h7 := h2 m n
        have h8 := h2 n m
        rw [h4]
        simp only [Pi.add_apply, lyapunov_transpose, drive] at h7 h8 ⊢
        linear_combination h7 + h8
      simp only [h6]; simp [ip])
    have h6 := congrFun (congrFun h5 m) n
    simp only [Pi.add_apply, Pi.zero_apply] at h6
    linear_combination h6
  have hcancel : ∀ N, (ip N C (couple K)).re = -(ip N K (drive C)).re := fun N => by
    rw [← sub_eq_zero, sub_neg_eq_add]
    simp only [ip, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
    rw [couple, drive, hKT m n, hH m n, ← Complex.add_re]
    have h3 : conj (C m n) * ((-1) ^ m * conj (-K m n) + K m n * (-1) ^ n) + conj (K m n) * ((-1) ^ m * conj (C m n) - C m n * (-1) ^ n) =
        (((-1) ^ n : ℝ) : ℂ) * (conj (C m n) * K m n - conj (conj (C m n) * K m n)) := by
      simp only [map_neg, map_mul, Complex.conj_conj]; push_cast; ring
    rw [h3, Complex.re_ofReal_mul, Complex.sub_re, Complex.conj_re, sub_self, mul_zero]
  have hK0 : K = 0 := by
    refine eq_zero_of_resolvent hL hM ha hz hK ?_
    obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.1 hM
    rw [← hM, ENat.toNat_natCast]
    have h3 : ∀ m n, a * L.lyapunov K m n + z * K m n = g₂ * drive C m n := fun m n => sub_eq_zero.1 (h2 m n)
    have h4 : ∀ m n, L.lyapunov C m n = g₁ * couple K m n := fun m n => sub_eq_zero.1 (h1 m n)
    have h5 : ∀ (g : ℝ) (X Y : ℕ → ℕ → ℂ), (ip M X fun m n => (g : ℂ) * Y m n).re = g * (ip M X Y).re := fun g X Y => by
      rw [← Complex.re_ofReal_mul]
      simp only [ip, Finset.mul_sum, mul_left_comm]
    have h6 := re_ip_lyapunov hM.symm C
    rw [show L.lyapunov C = fun m n => (g₁ : ℂ) * couple K m n from funext fun m => funext fun n => h4 m n, h5] at h6
    have h7 : 0 ≤ g₁ * (ip M C (couple K)).re := by
      rw [h6]
      exact Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ =>
        mul_nonneg (add_nonneg (zero_le_damping hL m) (zero_le_damping hL n)) (by positivity)
    simp only [h3]
    rw [h5, hg]
    have h8 := mul_nonneg hb h7
    rw [hcancel] at h8
    linarith
  refine ⟨eq_zero_of_dissipative hL hM hC (w := fun _ _ => 0) (fun _ _ => le_rfl) fun m n => ?_, hK0⟩
  have h3 := h1 m n
  simp only [hK0, couple, Pi.zero_apply, map_zero, mul_zero, zero_mul, add_zero, sub_zero] at h3
  rw [h3, zero_mul, add_zero]

lemma pairMap_injective (hL : L.Admissible) (hM : L.M ≠ ⊤) {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : 0 < z.re) {g₁ g₂ b : ℝ} (hb : 0 ≤ b)
    (hg : g₂ = b * g₁) (X : (ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ)) (hX : X ∈ L.insideSub.prod L.insideSub) (h : L.pairMap a z g₁ g₂ X = 0) :
    X = 0 := by
  obtain ⟨h1, h2⟩ := Submodule.mem_prod.1 hX
  have h3 := pair_eq_zero hL hM ha hz hb hg h1 h2 (fun m n => congrFun (congrFun (congrArg Prod.fst h) m) n)
    fun m n => congrFun (congrFun (congrArg Prod.snd h) m) n
  exact Prod.ext h3.1 h3.2

/-- the closed equations as one linear equation -/
lemma shapiroLoginov_iff {γ₁ r ωp : ℝ} {C K : ℕ → ℕ → ℂ} :
    L.ShapiroLoginov γ₁ r ωp C K ↔ L.pairMap 1 (r - Complex.I * ωp) γ₁ γ₁ (C, K) = (L.source, 0) := by
  have h : ∀ X Y Z : ℂ, ((1 : ℝ) : ℂ) * X + Y - Z = 0 ↔ X + Y = Z := fun X Y Z => by rw [Complex.ofReal_one, one_mul, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact Prod.ext (funext fun m => funext fun n => h1 m n) (funext fun m => funext fun n => (h _ _ _).2 (h2 m n))
  · intro h1
    exact ⟨fun m n => congrFun (congrFun (congrArg Prod.fst h1) m) n,
      fun m n => (h _ _ _).1 (congrFun (congrFun (congrArg Prod.snd h1) m) n)⟩

/-- For every rate `r > 0` the closed system has exactly one solution. -/
lemma shapiroLoginov_solution (hL : L.Admissible) (hM : L.M ≠ ⊤) {γ₁ r ωp : ℝ} (hr : 0 < r) :
    ∃! X : (ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ), L.Inside X.1 ∧ L.Inside X.2 ∧ (∀ m n, X.1 n m = conj (X.1 m n)) ∧
      L.ShapiroLoginov γ₁ r ωp X.1 X.2 := by
  have := finite_insidePair hM
  have hz : 0 < ((r : ℂ) - Complex.I * ωp).re := by simpa using hr
  have hinj := pairMap_injective hL hM (a := 1) zero_le_one hz (b := 1) (g₁ := γ₁) zero_le_one (one_mul _).symm
  obtain ⟨X, hX, h⟩ := exists_of_injective pairMap_mem hinj (y := (L.source, 0))
    (Submodule.mem_prod.2 ⟨source_inside hL, L.insideSub.zero_mem⟩)
  have hX' := Submodule.mem_prod.1 hX
  refine ⟨X, ⟨hX'.1, hX'.2, ?_, shapiroLoginov_iff.2 h⟩, ?_⟩
  · exact hermitian_of_pair hL hM hX'.1 (fun m n => by rw [conj_source, source_symm]) (shapiroLoginov_iff.2 h).1
  · rintro Y ⟨hY1, hY2, -, hY⟩
    refine sub_eq_zero.1 (hinj _ (Submodule.sub_mem _ (Submodule.mem_prod.2 ⟨hY1, hY2⟩) hX) ?_)
    rw [map_sub, h, shapiroLoginov_iff.1 hY, sub_self]

/-! ### The limit -/

/-- the part of the system that is multiplied by `τ` -/
noncomputable def _root_.PlasmaEchoes.Ladder.pairLyapunov (L : Ladder) : ((ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ)) →ₗ[ℝ] ((ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ)) :=
  LinearMap.inr ℝ _ _ ∘ₗ L.lyapunovMap ∘ₗ LinearMap.snd ℝ _ _

/-- The white-noise solution and `κ₀ = D₀ / (1 - i Ω) (P C₀ᵀ - C₀ P)` solve the system at `τ = 0`. -/
lemma pairMap_white {D₀ Ω : ℝ} {C₀ : ℕ → ℕ → ℂ} (h : L.Kraichnan (D₀ / (1 + Ω ^ 2)) C₀) (hreal : ∀ m n, conj (C₀ m n) = C₀ m n)
    (hsymm : ∀ m n, C₀ n m = C₀ m n) :
    L.pairMap 0 (1 - Complex.I * Ω) 1 D₀ (C₀, fun m n => D₀ / (1 - Complex.I * Ω) * drive C₀ m n) = (L.source, 0) := by
  have h1 : (1 - Complex.I * Ω : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have h2 : (1 + Complex.I * Ω : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have h3 : (1 + Ω ^ 2 : ℂ) ≠ 0 := by
    have : (1 + Ω ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have h4 : (D₀ / (1 + Complex.I * Ω) + D₀ / (1 - Complex.I * Ω) : ℂ) = 2 * ((D₀ / (1 + Ω ^ 2) : ℝ) : ℂ) := by
    push_cast
    field_simp
    linear_combination 2 * (D₀ : ℂ) * Ω ^ 2 * Complex.I_sq
  refine Prod.ext (funext fun m => funext fun n => ?_) (funext fun m => funext fun n => ?_)
  · change L.lyapunov C₀ m n - ((1 : ℝ) : ℂ) * couple (fun m n => D₀ / (1 - Complex.I * Ω) * drive C₀ m n) m n = L.source m n
    rw [← h m n]
    have h5 : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    have h6 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    simp only [couple, drive, map_mul, map_div₀, map_sub, map_one, map_pow, map_neg, Complex.conj_ofReal, Complex.conj_I, hreal,
      hsymm m n, neg_mul, sub_neg_eq_add, Complex.ofReal_one, one_mul]
    linear_combination (C₀ m n - (-1) ^ m * C₀ m n * (-1) ^ n) * h4 + D₀ / (1 + Complex.I * Ω) * C₀ m n * h5 +
      D₀ / (1 - Complex.I * Ω) * C₀ m n * h6
  · change ((0 : ℝ) : ℂ) * L.lyapunov _ m n + (1 - Complex.I * Ω) * (D₀ / (1 - Complex.I * Ω) * drive C₀ m n) - D₀ * drive C₀ m n = 0
    rw [Complex.ofReal_zero, zero_mul, zero_add, ← mul_assoc, mul_div_cancel₀ _ h1, sub_self]

/-- for `τ > 0` the pair `(C, γ₁ K)` solves the perturbed system -/
lemma pairMap_perturbed {D₀ Ω τ : ℝ} (hD : 0 ≤ D₀) (hτ : 0 < τ) {C K : ℕ → ℕ → ℂ}
    (h : L.ShapiroLoginov √(D₀ / τ) (1 / τ) (Ω / τ) C K) :
    L.pairMap 0 (1 - Complex.I * Ω) 1 D₀ (C, √(D₀ / τ) • K) + τ • L.pairLyapunov (C, √(D₀ / τ) • K) = (L.source, 0) := by
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have hγ : (√(D₀ / τ) : ℂ) * √(D₀ / τ) = D₀ / τ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have hl : L.lyapunov (√(D₀ / τ) • K) = √(D₀ / τ) • L.lyapunov K := map_smul L.lyapunovMap _ K
  refine Prod.ext (funext fun m => funext fun n => ?_) (funext fun m => funext fun n => ?_)
  · change L.lyapunov C m n - ((1 : ℝ) : ℂ) * couple (√(D₀ / τ) • K) m n + τ • (0 : ℂ) = L.source m n
    rw [← h.1 m n]
    simp only [couple, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    push_cast; ring
  · change ((0 : ℝ) : ℂ) * L.lyapunov _ m n + (1 - Complex.I * Ω) * (√(D₀ / τ) • K) m n - D₀ * drive C m n +
      τ • L.lyapunov (√(D₀ / τ) • K) m n = 0
    have h1 := h.2 m n
    rw [hl]
    simp only [Pi.smul_apply, Complex.real_smul]
    change _ = (√(D₀ / τ) : ℂ) * drive C m n at h1
    push_cast at h1 ⊢
    have h2 : (τ : ℂ) * (1 / τ - Complex.I * (Ω / τ)) = 1 - Complex.I * Ω := by field_simp
    have h3 : (τ : ℂ) * (D₀ / τ) = D₀ := by field_simp
    linear_combination (τ : ℂ) * √(D₀ / τ) * h1 - √(D₀ / τ) * K m n * h2 + τ * drive C m n * hγ + drive C m n * h3

/-- the limit `τ → 0` -/
lemma tendsto_white (hL : L.Admissible) (hM : L.M ≠ ⊤) {D₀ Ω : ℝ} (hD : 0 ≤ D₀) {C K : ℝ → ℕ → ℕ → ℂ} {C₀ : ℕ → ℕ → ℂ}
    (hC : ∀ᶠ τ in 𝓝[>] 0, L.Inside (C τ) ∧ L.Inside (K τ) ∧ L.ShapiroLoginov √(D₀ / τ) (1 / τ) (Ω / τ) (C τ) (K τ))
    (hC₀ : L.Inside C₀) (h₀ : L.Kraichnan (D₀ / (1 + Ω ^ 2)) C₀) (m n : ℕ) :
    Tendsto (fun τ => C τ m n) (𝓝[>] 0) (𝓝 (C₀ m n)) := by
  have := finite_insidePair hM
  have hD' : 0 ≤ D₀ / (1 + Ω ^ 2) := by positivity
  have hreal : ∀ m n, conj (C₀ m n) = C₀ m n := fun m n =>
    congrFun (congrFun (kraichnan_unique hL hM hD' hC₀ (inside_conj hC₀) h₀ h₀.conj) m) n
  have hsymm : ∀ m n, C₀ n m = C₀ m n := fun m n =>
    congrFun (congrFun (kraichnan_unique hL hM hD' hC₀ (inside_transpose hC₀) h₀ h₀.transpose) m) n
  have hz : 0 < (1 - Complex.I * Ω : ℂ).re := by simp
  refine tendsto_of_perturbed (U := L.insideSub.prod L.insideSub) (F := L.pairMap 0 (1 - Complex.I * Ω) 1 D₀) (G := L.pairLyapunov)
    (x := fun τ => (C τ, √(D₀ / τ) • K τ)) (x₀ := (C₀, fun m n => D₀ / (1 - Complex.I * Ω) * drive C₀ m n)) pairMap_mem
    (fun X hX => Submodule.mem_prod.2 ⟨L.insideSub.zero_mem, lyapunov_inside (Submodule.mem_prod.1 hX).2⟩)
    (pairMap_injective hL hM le_rfl hz (b := D₀) hD (mul_one _).symm) ?_ ?_
    ((LinearMap.proj n ∘ₗ LinearMap.proj (φ := fun _ : ℕ => ℕ → ℂ) m) ∘ₗ LinearMap.fst ℝ _ _)
  · exact Submodule.mem_prod.2 ⟨hC₀, fun m n h => by simp only [drive_inside hC₀ m n h, mul_zero]⟩
  · filter_upwards [hC, self_mem_nhdsWithin] with τ h (hτ : 0 < τ)
    exact ⟨Submodule.mem_prod.2 ⟨h.1, L.insideSub.smul_mem _ h.2.1⟩, by
      rw [pairMap_perturbed hD hτ h.2.2, pairMap_white h₀ hreal hsymm]⟩

end Truncated

end Ladder

end PlasmaEchoes
