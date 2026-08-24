import Mathlib.Analysis.PSeries
import MeyerProblem.Atomic.Data
import MeyerProblem.Atomic.ShiftedRoots
import MeyerProblem.FourierNormalization

/-!
# Tempered distributions attached to shifted atomic data

Polynomially growing coefficients can be paired with a Schwartz function along the two shifted
square-root branches.  This file proves absolute summability first, gives an explicit bound by a
finite supremum of Schwartz seminorms, and then packages the pairing as a tempered distribution.

The coefficient space currently carries the topology inherited from the product `ℕ → ℂ`.  The
coefficient-to-distribution operation is linear, but is intentionally not declared continuous for
that topology: moving finite-support spikes show that such a continuity statement would be false.
Each resulting functional on Schwartz space is continuous, as required by the definition of a
tempered distribution.
-/

namespace MeyerProblem

noncomputable section

open scoped SchwartzMap

/-- Decay order used to dominate coefficients of degree `N` by a fixed square-summable sequence. -/
def atomicDecayOrder (N : ℕ) : ℕ :=
  2 * (N + 2)

/-- The finite supremum of Schwartz seminorms used in the atomic-series estimate. -/
def atomicSchwartzSeminorm (N : ℕ) : Seminorm ℂ (SchwartzMap ℝ ℂ) :=
  (Finset.Iic (atomicDecayOrder N, 0)).sup
    (fun m => SchwartzMap.seminorm ℂ m.1 m.2)

theorem summable_one_div_nat_add_one_sq :
    Summable (fun n : ℕ => 1 / (((n : ℝ) + 1) ^ 2)) := by
  have h : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.2 (by norm_num)
  have hshift := (summable_nat_add_iff 1).2 h
  simpa [Nat.cast_add, Nat.cast_one] using hshift

/-- The square-root parametrisation turns `(n + 1)^(N+2)` into a weight controlled by the
`atomicDecayOrder N` Schwartz seminorm. -/
theorem shiftedEval_decay_bound {θ : ℝ} (hθ : 0 ≤ θ) (N : ℕ)
    (s : RootSign) (φ : SchwartzMap ℝ ℂ) (n : ℕ) :
    ((n : ℝ) + 1) ^ (N + 2) * ‖φ (signedShiftedRadius θ s n)‖ ≤
      2 ^ atomicDecayOrder N * atomicSchwartzSeminorm N φ := by
  have hr0 := shiftedRadius_nonneg θ n
  have hrsq := shiftedRadius_sq hθ n
  have hbase : 0 ≤ (n : ℝ) + 1 := by positivity
  have hsq : (n : ℝ) + 1 ≤ (1 + shiftedRadius θ n) ^ 2 := by
    nlinarith [sq_nonneg (shiftedRadius θ n)]
  have hpow :
      ((n : ℝ) + 1) ^ (N + 2) ≤
        (1 + shiftedRadius θ n) ^ atomicDecayOrder N := by
    have := pow_le_pow_left₀ hbase hsq (N + 2)
    simpa [atomicDecayOrder, pow_mul] using this
  have hseminorm := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℂ) (m := (atomicDecayOrder N, 0)) (k := atomicDecayOrder N) (n := 0)
    le_rfl le_rfl φ (signedShiftedRadius θ s n)
  have hseminorm' :
      (1 + shiftedRadius θ n) ^ atomicDecayOrder N *
          ‖φ (signedShiftedRadius θ s n)‖ ≤
        2 ^ atomicDecayOrder N * atomicSchwartzSeminorm N φ := by
    simpa [atomicSchwartzSeminorm, Real.norm_eq_abs] using hseminorm
  exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans hseminorm'

/-- Pointwise majorisation of a polynomially weighted atom by the fixed shifted `p`-series. -/
theorem norm_mul_shiftedEval_le {θ C : ℝ} {N : ℕ} (hθ : 0 ≤ θ) (hC : 0 ≤ C)
    {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ N)
    (s : RootSign) (φ : SchwartzMap ℝ ℂ) (n : ℕ) :
    ‖a n * φ (signedShiftedRadius θ s n)‖ ≤
      (C * (2 ^ atomicDecayOrder N * atomicSchwartzSeminorm N φ)) *
        (1 / (((n : ℝ) + 1) ^ 2)) := by
  have hbase : 0 < (n : ℝ) + 1 := by positivity
  have hdecay := shiftedEval_decay_bound hθ N s φ n
  have hphi :
      ((n : ℝ) + 1) ^ N * ‖φ (signedShiftedRadius θ s n)‖ ≤
        (2 ^ atomicDecayOrder N * atomicSchwartzSeminorm N φ) /
          (((n : ℝ) + 1) ^ 2) := by
    rw [le_div_iff₀ (pow_pos hbase 2)]
    calc
      (((n : ℝ) + 1) ^ N * ‖φ (signedShiftedRadius θ s n)‖) *
          ((n : ℝ) + 1) ^ 2 =
          ((n : ℝ) + 1) ^ (N + 2) * ‖φ (signedShiftedRadius θ s n)‖ := by
            rw [pow_add]
            ring
      _ ≤ 2 ^ atomicDecayOrder N * atomicSchwartzSeminorm N φ := hdecay
  calc
    ‖a n * φ (signedShiftedRadius θ s n)‖ =
        ‖a n‖ * ‖φ (signedShiftedRadius θ s n)‖ := norm_mul _ _
    _ ≤ (C * ((n : ℝ) + 1) ^ N) *
        ‖φ (signedShiftedRadius θ s n)‖ :=
      mul_le_mul_of_nonneg_right (ha n) (norm_nonneg _)
    _ = C * (((n : ℝ) + 1) ^ N * ‖φ (signedShiftedRadius θ s n)‖) := by ring
    _ ≤ C * ((2 ^ atomicDecayOrder N * atomicSchwartzSeminorm N φ) /
        (((n : ℝ) + 1) ^ 2)) := mul_le_mul_of_nonneg_left hphi hC
    _ = (C * (2 ^ atomicDecayOrder N * atomicSchwartzSeminorm N φ)) *
        (1 / (((n : ℝ) + 1) ^ 2)) := by ring

/-- Polynomial coefficient growth is dominated by arbitrary Schwartz decay along either signed
shifted-root branch. -/
theorem summable_poly_mul_schwartz_eval {θ : ℝ} (hθ : 0 ≤ θ)
    {a : ℕ → ℂ} (ha : PolynomialGrowth a) (s : RootSign) (φ : SchwartzMap ℝ ℂ) :
    Summable (fun n => a n * φ (signedShiftedRadius θ s n)) := by
  rcases ha with ⟨C, hC, N, ha⟩
  apply Summable.of_norm_bounded
    (summable_one_div_nat_add_one_sq.mul_left
      (C * (2 ^ atomicDecayOrder N * atomicSchwartzSeminorm N φ)))
  exact norm_mul_shiftedEval_le hθ hC ha s φ

/-- The fixed numerical sum appearing in all atomic Schwartz bounds. -/
def atomicPSeriesSum : ℝ :=
  ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 2)

theorem atomicPSeriesSum_nonneg : 0 ≤ atomicPSeriesSum := by
  exact tsum_nonneg fun _ => by positivity

/-- A single signed branch of the atomic pairing. -/
def signedAtomicPairing (θ : ℝ) (s : RootSign) (a : ℕ → ℂ)
    (φ : SchwartzMap ℝ ℂ) : ℂ :=
  ∑' n, a n * φ (signedShiftedRadius θ s n)

theorem signedAtomicPairing_norm_le_of_bound {θ C : ℝ} {N : ℕ}
    (hθ : 0 ≤ θ) (hC : 0 ≤ C) {a : ℕ → ℂ}
    (ha : ∀ n, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ N)
    (s : RootSign) (φ : SchwartzMap ℝ ℂ) :
    ‖signedAtomicPairing θ s a φ‖ ≤
      (C * 2 ^ atomicDecayOrder N * atomicPSeriesSum) * atomicSchwartzSeminorm N φ := by
  let D : ℝ := C * (2 ^ atomicDecayOrder N * atomicSchwartzSeminorm N φ)
  have hmajor : Summable (fun n : ℕ => D * (1 / (((n : ℝ) + 1) ^ 2))) :=
    summable_one_div_nat_add_one_sq.mul_left D
  have hpoint (n : ℕ) :
      ‖a n * φ (signedShiftedRadius θ s n)‖ ≤
        D * (1 / (((n : ℝ) + 1) ^ 2)) := by
    exact norm_mul_shiftedEval_le hθ hC ha s φ n
  have hnorm : Summable (fun n => ‖a n * φ (signedShiftedRadius θ s n)‖) := by
    apply Summable.of_norm_bounded hmajor
    intro n
    simpa only [Real.norm_eq_abs, abs_norm] using hpoint n
  calc
    ‖signedAtomicPairing θ s a φ‖ ≤
        ∑' n, ‖a n * φ (signedShiftedRadius θ s n)‖ :=
      norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, D * (1 / (((n : ℝ) + 1) ^ 2)) :=
      hnorm.tsum_le_tsum hpoint hmajor
    _ = D * atomicPSeriesSum := by
      rw [tsum_mul_left]
      rfl
    _ = (C * 2 ^ atomicDecayOrder N * atomicPSeriesSum) *
        atomicSchwartzSeminorm N φ := by
      simp only [D]
      ring

theorem signedAtomicPairing_add {θ : ℝ} (hθ : 0 ≤ θ) (s : RootSign)
    (a : PolynomialGrowthSequence) (φ ψ : SchwartzMap ℝ ℂ) :
    signedAtomicPairing θ s a (φ + ψ) =
      signedAtomicPairing θ s a φ + signedAtomicPairing θ s a ψ := by
  have hφ := summable_poly_mul_schwartz_eval hθ a.growth s φ
  have hψ := summable_poly_mul_schwartz_eval hθ a.growth s ψ
  simpa only [signedAtomicPairing, add_apply, mul_add] using hφ.tsum_add hψ

theorem signedAtomicPairing_smul {θ : ℝ} (s : RootSign)
    (a : PolynomialGrowthSequence) (c : ℂ) (φ : SchwartzMap ℝ ℂ) :
    signedAtomicPairing θ s a (c • φ) = c • signedAtomicPairing θ s a φ := by
  simp only [signedAtomicPairing, smul_apply, smul_eq_mul]
  rw [← tsum_mul_left]
  congr 1
  funext n
  ring

theorem signedAtomicPairing_coeff_add {θ : ℝ} (hθ : 0 ≤ θ) (s : RootSign)
    (a b : PolynomialGrowthSequence) (φ : SchwartzMap ℝ ℂ) :
    signedAtomicPairing θ s (a + b) φ =
      signedAtomicPairing θ s a φ + signedAtomicPairing θ s b φ := by
  have ha := summable_poly_mul_schwartz_eval hθ a.growth s φ
  have hb := summable_poly_mul_schwartz_eval hθ b.growth s φ
  unfold signedAtomicPairing
  rw [← ha.tsum_add hb]
  apply tsum_congr
  intro n
  change (a.val n + b.val n) * φ (signedShiftedRadius θ s n) =
    a.val n * φ (signedShiftedRadius θ s n) +
      b.val n * φ (signedShiftedRadius θ s n)
  ring

theorem signedAtomicPairing_coeff_smul {θ : ℝ} (s : RootSign)
    (c : ℂ) (a : PolynomialGrowthSequence) (φ : SchwartzMap ℝ ℂ) :
    signedAtomicPairing θ s (c • a) φ = c • signedAtomicPairing θ s a φ := by
  unfold signedAtomicPairing
  change (∑' n, (c * a.val n) * φ (signedShiftedRadius θ s n)) =
    c * ∑' n, a.val n * φ (signedShiftedRadius θ s n)
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  change (c * a.val n) * φ (signedShiftedRadius θ s n) =
    c * (a.val n * φ (signedShiftedRadius θ s n))
  ring

/-- A polynomially growing signed branch, bundled as a continuous functional on Schwartz space. -/
def signedAtomicPairingCLM {θ : ℝ} (hθ : 0 ≤ θ) (s : RootSign)
    (a : PolynomialGrowthSequence) : SchwartzMap ℝ ℂ →L[ℂ] ℂ := by
  apply SchwartzMap.mkCLMtoNormedSpace (fun φ => signedAtomicPairing θ s a φ)
  · exact signedAtomicPairing_add hθ s a
  · exact signedAtomicPairing_smul s a
  · rcases a.growth with ⟨C, hC, N, ha⟩
    refine ⟨Finset.Iic (atomicDecayOrder N, 0),
      C * 2 ^ atomicDecayOrder N * atomicPSeriesSum, ?_, ?_⟩
    · exact mul_nonneg (mul_nonneg hC (by positivity)) atomicPSeriesSum_nonneg
    · intro φ
      change ‖signedAtomicPairing θ s a φ‖ ≤
        (C * 2 ^ atomicDecayOrder N * atomicPSeriesSum) * atomicSchwartzSeminorm N φ
      exact signedAtomicPairing_norm_le_of_bound hθ hC ha s φ

@[simp]
theorem signedAtomicPairingCLM_apply {θ : ℝ} (hθ : 0 ≤ θ) (s : RootSign)
    (a : PolynomialGrowthSequence) (φ : SchwartzMap ℝ ℂ) :
    signedAtomicPairingCLM hθ s a φ = signedAtomicPairing θ s a φ :=
  rfl

/-- A single signed branch, regarded as a tempered distribution. -/
def signedAtomicTemperedDistribution {θ : ℝ} (hθ : 0 ≤ θ) (s : RootSign)
    (a : PolynomialGrowthSequence) : TemperedDistribution ℝ ℂ :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) (SchwartzMap ℝ ℂ) ℂ
    (signedAtomicPairingCLM hθ s a)

@[simp]
theorem signedAtomicTemperedDistribution_apply {θ : ℝ} (hθ : 0 ≤ θ) (s : RootSign)
    (a : PolynomialGrowthSequence) (φ : SchwartzMap ℝ ℂ) :
    signedAtomicTemperedDistribution hθ s a φ = signedAtomicPairing θ s a φ :=
  rfl

/-- A signed branch depends complex-linearly on its coefficient sequence. -/
def signedAtomicTemperedDistributionLM {θ : ℝ} (hθ : 0 ≤ θ) (s : RootSign) :
    PolynomialGrowthSequence →ₗ[ℂ] TemperedDistribution ℝ ℂ where
  toFun := signedAtomicTemperedDistribution hθ s
  map_add' a b := by
    ext φ
    simp only [signedAtomicTemperedDistribution_apply, add_apply]
    exact signedAtomicPairing_coeff_add hθ s a b φ
  map_smul' c a := by
    ext φ
    simp only [signedAtomicTemperedDistribution_apply, smul_apply]
    exact signedAtomicPairing_coeff_smul s c a φ

namespace ShiftedAtomicData

variable {θ : ℝ}

/-- The value of shifted atomic data on a Schwartz test function. -/
def pairing (a : ShiftedAtomicData θ) (φ : SchwartzMap ℝ ℂ) : ℂ :=
  signedAtomicPairing θ .positive a.1 φ + signedAtomicPairing θ .negative a.2 φ

theorem summable_pos_pairing (hθ : 0 ≤ θ) (a : ShiftedAtomicData θ)
    (φ : SchwartzMap ℝ ℂ) :
    Summable (fun n => a.1.val n * φ (shiftedRadius θ n)) :=
  summable_poly_mul_schwartz_eval hθ a.1.growth .positive φ

theorem summable_neg_pairing (hθ : 0 ≤ θ) (a : ShiftedAtomicData θ)
    (φ : SchwartzMap ℝ ℂ) :
    Summable (fun n => a.2.val n * φ (-shiftedRadius θ n)) :=
  summable_poly_mul_schwartz_eval hθ a.2.growth .negative φ

theorem pairing_add (hθ : 0 ≤ θ) (a b : ShiftedAtomicData θ)
    (φ : SchwartzMap ℝ ℂ) :
    pairing (a + b) φ = pairing a φ + pairing b φ := by
  unfold pairing
  change signedAtomicPairing θ .positive (a.1 + b.1) φ +
      signedAtomicPairing θ .negative (a.2 + b.2) φ = _
  rw [signedAtomicPairing_coeff_add hθ, signedAtomicPairing_coeff_add hθ]
  ring

theorem pairing_smul (c : ℂ) (a : ShiftedAtomicData θ) (φ : SchwartzMap ℝ ℂ) :
    pairing (c • a) φ = c • pairing a φ := by
  unfold pairing
  change signedAtomicPairing θ .positive (c • a.1) φ +
      signedAtomicPairing θ .negative (c • a.2) φ = _
  rw [signedAtomicPairing_coeff_smul, signedAtomicPairing_coeff_smul]
  exact (smul_add c _ _).symm

/-- An explicit common Schwartz-seminorm bound for both signed branches. -/
theorem exists_pairing_schwartz_bound (hθ : 0 ≤ θ) (a : ShiftedAtomicData θ) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ φ : SchwartzMap ℝ ℂ,
      ‖pairing a φ‖ ≤
        (C * 2 ^ atomicDecayOrder N * atomicPSeriesSum) * atomicSchwartzSeminorm N φ := by
  rcases a.1.growth with ⟨Cp, hCp, Np, hp⟩
  rcases a.2.growth with ⟨Cn, hCn, Nn, hn⟩
  let N := max Np Nn
  have hp' : ∀ n, ‖a.1.val n‖ ≤ Cp * ((n : ℝ) + 1) ^ N :=
    PolynomialGrowth.bound_mono_exponent hCp hp (Nat.le_max_left _ _)
  have hn' : ∀ n, ‖a.2.val n‖ ≤ Cn * ((n : ℝ) + 1) ^ N :=
    PolynomialGrowth.bound_mono_exponent hCn hn (Nat.le_max_right _ _)
  refine ⟨Cp + Cn, N, add_nonneg hCp hCn, ?_⟩
  intro φ
  have hpBound := signedAtomicPairing_norm_le_of_bound hθ hCp hp' .positive φ
  have hnBound := signedAtomicPairing_norm_le_of_bound hθ hCn hn' .negative φ
  calc
    ‖pairing a φ‖ ≤
        ‖signedAtomicPairing θ .positive a.1 φ‖ +
          ‖signedAtomicPairing θ .negative a.2 φ‖ := norm_add_le _ _
    _ ≤ (Cp * 2 ^ atomicDecayOrder N * atomicPSeriesSum) * atomicSchwartzSeminorm N φ +
        (Cn * 2 ^ atomicDecayOrder N * atomicPSeriesSum) * atomicSchwartzSeminorm N φ :=
      add_le_add hpBound hnBound
    _ = ((Cp + Cn) * 2 ^ atomicDecayOrder N * atomicPSeriesSum) *
        atomicSchwartzSeminorm N φ := by ring

/-- The atomic pairing as a continuous complex-linear functional on Schwartz space. -/
def continuousPairing (hθ : 0 ≤ θ) (a : ShiftedAtomicData θ) :
    SchwartzMap ℝ ℂ →L[ℂ] ℂ :=
  signedAtomicPairingCLM hθ .positive a.1 + signedAtomicPairingCLM hθ .negative a.2

@[simp]
theorem continuousPairing_apply (hθ : 0 ≤ θ) (a : ShiftedAtomicData θ)
    (φ : SchwartzMap ℝ ℂ) :
    continuousPairing hθ a φ = pairing a φ :=
  rfl

/-- Canonical complex-linear map from polynomial-growth shifted atomic data to tempered
distributions.  Continuity here is the continuity of every output functional on Schwartz space;
the coefficient dependence is linear for the product topology caveat explained in the module doc. -/
def toTemperedDistribution (hθ : 0 ≤ θ) :
    ShiftedAtomicData θ →ₗ[ℂ] TemperedDistribution ℝ ℂ where
  toFun a :=
    ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) (SchwartzMap ℝ ℂ) ℂ
      (continuousPairing hθ a)
  map_add' a b := by
    ext φ
    change pairing (a + b) φ = pairing a φ + pairing b φ
    exact pairing_add hθ a b φ
  map_smul' c a := by
    ext φ
    change pairing (c • a) φ = c • pairing a φ
    exact pairing_smul c a φ

@[simp]
theorem toTemperedDistribution_apply (hθ : 0 ≤ θ) (a : ShiftedAtomicData θ)
    (φ : SchwartzMap ℝ ℂ) :
    toTemperedDistribution hθ a φ =
      (∑' n, a.1.val n * φ (shiftedRadius θ n)) +
        ∑' n, a.2.val n * φ (-shiftedRadius θ n) :=
  rfl

@[simp]
theorem toTemperedDistribution_add (hθ : 0 ≤ θ) (a b : ShiftedAtomicData θ) :
    toTemperedDistribution hθ (a + b) =
      toTemperedDistribution hθ a + toTemperedDistribution hθ b :=
  map_add (toTemperedDistribution hθ) a b

@[simp]
theorem toTemperedDistribution_smul (hθ : 0 ≤ θ) (c : ℂ) (a : ShiftedAtomicData θ) :
    toTemperedDistribution hθ (c • a) = c • toTemperedDistribution hθ a :=
  map_smul (toTemperedDistribution hθ) c a

theorem pairing_schwartzReflection (a : ShiftedAtomicData θ) (φ : SchwartzMap ℝ ℂ) :
    pairing a (schwartzReflectionCLM φ) = pairing (reflect a) φ := by
  unfold pairing signedAtomicPairing
  simp only [schwartzReflectionCLM_apply, signedShiftedRadius_positive,
    signedShiftedRadius_negative, reflect_pos, reflect_neg, neg_neg]
  exact add_comm _ _

/-- Reflecting the atomic distribution swaps its positive and negative coefficient sequences. -/
theorem temperedReflection_toTemperedDistribution (hθ : 0 ≤ θ)
    (a : ShiftedAtomicData θ) :
    temperedReflectionCLM (toTemperedDistribution hθ a) =
      toTemperedDistribution hθ (reflect a) := by
  ext φ
  change pairing a (schwartzReflectionCLM φ) = pairing (reflect a) φ
  exact pairing_schwartzReflection a φ

end ShiftedAtomicData

namespace EvenAtomicData

variable {θ : ℝ}

/-- The even atomic constructor `a ↦ Σ aₙ (δ_{rₙ} + δ_{-rₙ})`. -/
def toTemperedDistribution (hθ : 0 ≤ θ) :
    EvenAtomicData θ →ₗ[ℂ] TemperedDistribution ℝ ℂ :=
  (ShiftedAtomicData.toTemperedDistribution hθ).comp ShiftedAtomicData.ofEven

@[simp]
theorem toTemperedDistribution_apply (hθ : 0 ≤ θ) (a : EvenAtomicData θ)
    (φ : SchwartzMap ℝ ℂ) :
    toTemperedDistribution hθ a φ =
      ∑' n, a.val n * (φ (shiftedRadius θ n) + φ (-shiftedRadius θ n)) := by
  change (∑' n, a.val n * φ (shiftedRadius θ n)) +
      (∑' n, a.val n * φ (-shiftedRadius θ n)) = _
  have hp := summable_poly_mul_schwartz_eval hθ a.growth .positive φ
  have hn := summable_poly_mul_schwartz_eval hθ a.growth .negative φ
  have hp' : Summable (fun n => a.val n * φ (shiftedRadius θ n)) := by
    simpa only [signedShiftedRadius_positive] using hp
  have hn' : Summable (fun n => a.val n * φ (-shiftedRadius θ n)) := by
    simpa only [signedShiftedRadius_negative] using hn
  rw [← hp'.tsum_add hn']
  apply tsum_congr
  intro n
  ring

@[simp]
theorem temperedReflection_toTemperedDistribution (hθ : 0 ≤ θ) (a : EvenAtomicData θ) :
    temperedReflectionCLM (toTemperedDistribution hθ a) =
      toTemperedDistribution hθ a := by
  change temperedReflectionCLM
      (ShiftedAtomicData.toTemperedDistribution hθ (ShiftedAtomicData.ofEven a)) = _
  rw [ShiftedAtomicData.temperedReflection_toTemperedDistribution,
    ShiftedAtomicData.reflect_ofEven]
  rfl

end EvenAtomicData

namespace OddAtomicData

variable {θ : ℝ}

/-- The odd atomic constructor `a ↦ Σ aₙ (δ_{rₙ} - δ_{-rₙ})`. -/
def toTemperedDistribution (hθ : 0 ≤ θ) :
    OddAtomicData θ →ₗ[ℂ] TemperedDistribution ℝ ℂ :=
  (ShiftedAtomicData.toTemperedDistribution hθ).comp ShiftedAtomicData.ofOdd

@[simp]
theorem toTemperedDistribution_apply (hθ : 0 ≤ θ) (a : OddAtomicData θ)
    (φ : SchwartzMap ℝ ℂ) :
    toTemperedDistribution hθ a φ =
      ∑' n, a.val n * (φ (shiftedRadius θ n) - φ (-shiftedRadius θ n)) := by
  change (∑' n, a.val n * φ (shiftedRadius θ n)) +
      (∑' n, (-a.val n) * φ (-shiftedRadius θ n)) = _
  have hp := summable_poly_mul_schwartz_eval hθ a.growth .positive φ
  have hn := summable_poly_mul_schwartz_eval hθ a.growth .negative φ
  have hp' : Summable (fun n => a.val n * φ (shiftedRadius θ n)) := by
    simpa only [signedShiftedRadius_positive] using hp
  have hn' : Summable (fun n => a.val n * φ (-shiftedRadius θ n)) := by
    simpa only [signedShiftedRadius_negative] using hn
  rw [show (∑' n, (-a.val n) * φ (-shiftedRadius θ n)) =
      -(∑' n, a.val n * φ (-shiftedRadius θ n)) by
        rw [← tsum_neg]
        apply tsum_congr
        intro n
        ring]
  rw [← tsum_neg]
  rw [← hp'.tsum_add hn'.neg]
  apply tsum_congr
  intro n
  ring

@[simp]
theorem temperedReflection_toTemperedDistribution (hθ : 0 ≤ θ) (a : OddAtomicData θ) :
    temperedReflectionCLM (toTemperedDistribution hθ a) =
      -(toTemperedDistribution hθ a) := by
  change temperedReflectionCLM
      (ShiftedAtomicData.toTemperedDistribution hθ (ShiftedAtomicData.ofOdd a)) = _
  rw [ShiftedAtomicData.temperedReflection_toTemperedDistribution,
    ShiftedAtomicData.reflect_ofOdd, map_neg]
  rfl

end OddAtomicData

end

end MeyerProblem
