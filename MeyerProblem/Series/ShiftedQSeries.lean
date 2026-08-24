import MeyerProblem.PolynomialGrowth
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Shifted q-series with polynomial coefficients

This file develops the analytic series

`sum n, a n * exp (2 * pi * I * (n + theta) * z)`

on the complex upper half-plane.  Polynomial coefficient growth is dominated uniformly on every
closed sub-half-plane `y < im z`, which gives absolute convergence and holomorphy.
-/

namespace MeyerProblem

noncomputable section

open Complex Filter Set
open scoped Manifold

namespace ShiftedQSeries

/-- The `n`th term of a shifted q-series. -/
def term (a : ℕ → ℂ) (theta : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  a n * Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) + theta) * z)

/-- A shifted q-series, defined by its convergent sum on the upper half-plane. -/
def sum (a : ℕ → ℂ) (theta : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, term a theta n z

@[simp]
theorem norm_term (a : ℕ → ℂ) (theta : ℝ) (n : ℕ) (z : ℂ) :
    ‖term a theta n z‖ =
      ‖a n‖ * Real.exp (-2 * Real.pi * ((n : ℝ) + theta) * z.im) := by
  rw [term, norm_mul, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

/-- The standard polynomial-times-exponential majorant after shifting the natural index by one. -/
theorem summable_nat_add_one_pow_mul_exp_neg_nat_mul (N : ℕ) {r : ℝ} (hr : 0 < r) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ N * Real.exp (-r * n)) := by
  have hbase := Real.summable_pow_mul_exp_neg_nat_mul N hr
  have htail : Summable
      (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ N) * Real.exp (-r * (n + 1 : ℕ))) :=
    hbase.comp_injective Nat.succ_injective
  have hscaled := htail.mul_left (Real.exp r)
  refine hscaled.congr ?_
  intro n
  rw [Nat.cast_add, Nat.cast_one]
  rw [show -r * (n : ℝ) = r + (-r * ((n : ℝ) + 1)) by ring, Real.exp_add]
  ring

/-- Absolute convergence at every point of the upper half-plane. -/
theorem summable_term {a : ℕ → ℂ} (ha : PolynomialGrowth a)
    {theta : ℝ} (htheta : 0 ≤ theta) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun n : ℕ ↦ term a theta n z) := by
  rcases ha with ⟨C, hC, N, ha⟩
  let r : ℝ := 2 * Real.pi * z.im
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hmajor : Summable
      (fun n : ℕ ↦ C * (((n : ℝ) + 1) ^ N * Real.exp (-r * n))) :=
    (summable_nat_add_one_pow_mul_exp_neg_nat_mul N hr).mul_left C
  apply Summable.of_norm_bounded hmajor
  intro n
  rw [norm_term]
  have hshift :
      Real.exp (-2 * Real.pi * ((n : ℝ) + theta) * z.im) ≤
        Real.exp (-r * n) := by
    apply Real.exp_le_exp.mpr
    have hprod : (n : ℝ) * z.im ≤ ((n : ℝ) + theta) * z.im :=
      mul_le_mul_of_nonneg_right (by linarith) hz.le
    calc
      -2 * Real.pi * ((n : ℝ) + theta) * z.im =
          (-2 * Real.pi) * (((n : ℝ) + theta) * z.im) := by ring
      _ ≤ (-2 * Real.pi) * ((n : ℝ) * z.im) :=
        mul_le_mul_of_nonpos_left hprod (by nlinarith [Real.pi_pos])
      _ = -r * n := by simp only [r]; ring
  calc
    ‖a n‖ * Real.exp (-2 * Real.pi * ((n : ℝ) + theta) * z.im) ≤
        (C * ((n : ℝ) + 1) ^ N) *
          Real.exp (-2 * Real.pi * ((n : ℝ) + theta) * z.im) := by
      exact mul_le_mul_of_nonneg_right (ha n) (Real.exp_nonneg _)
    _ ≤ (C * ((n : ℝ) + 1) ^ N) * Real.exp (-r * n) := by
      gcongr
    _ = C * (((n : ℝ) + 1) ^ N * Real.exp (-r * n)) := by ring

/-- The defining sum has the expected `HasSum` statement on the upper half-plane. -/
theorem hasSum_term {a : ℕ → ℂ} (ha : PolynomialGrowth a)
    {theta : ℝ} (htheta : 0 ≤ theta) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n : ℕ ↦ term a theta n z) (sum a theta z) :=
  (summable_term ha htheta hz).hasSum

/-- A uniform summable majorant on the sub-half-plane `y < im z`. -/
theorem exists_uniform_majorant {a : ℕ → ℂ} (ha : PolynomialGrowth a)
    {theta y : ℝ} (htheta : 0 ≤ theta) (hy : 0 < y) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ (n : ℕ) (z : ℂ), y < z.im → ‖term a theta n z‖ ≤ u n := by
  rcases ha with ⟨C, hC, N, ha⟩
  let r : ℝ := 2 * Real.pi * y
  let u : ℕ → ℝ := fun n ↦
    C * (((n : ℝ) + 1) ^ N * Real.exp (-r * n))
  have hr : 0 < r := by
    dsimp [r]
    positivity
  refine ⟨u, (summable_nat_add_one_pow_mul_exp_neg_nat_mul N hr).mul_left C, ?_⟩
  intro n z hz
  rw [norm_term]
  have hnonneg : 0 ≤ (n : ℝ) + theta := add_nonneg (Nat.cast_nonneg n) htheta
  have hexp :
      Real.exp (-2 * Real.pi * ((n : ℝ) + theta) * z.im) ≤
        Real.exp (-r * n) := by
    apply Real.exp_le_exp.mpr
    have hprod : (n : ℝ) * y ≤ ((n : ℝ) + theta) * z.im := by
      calc
        (n : ℝ) * y ≤ ((n : ℝ) + theta) * y :=
          mul_le_mul_of_nonneg_right (by linarith) hy.le
        _ ≤ ((n : ℝ) + theta) * z.im :=
          mul_le_mul_of_nonneg_left hz.le hnonneg
    calc
      -2 * Real.pi * ((n : ℝ) + theta) * z.im =
          (-2 * Real.pi) * (((n : ℝ) + theta) * z.im) := by ring
      _ ≤ (-2 * Real.pi) * ((n : ℝ) * y) :=
        mul_le_mul_of_nonpos_left hprod (by nlinarith [Real.pi_pos])
      _ = -r * n := by simp only [r]; ring
  calc
    ‖a n‖ * Real.exp (-2 * Real.pi * ((n : ℝ) + theta) * z.im) ≤
        (C * ((n : ℝ) + 1) ^ N) *
          Real.exp (-2 * Real.pi * ((n : ℝ) + theta) * z.im) := by
      exact mul_le_mul_of_nonneg_right (ha n) (Real.exp_nonneg _)
    _ ≤ (C * ((n : ℝ) + 1) ^ N) * Real.exp (-r * n) := by
      gcongr
    _ = u n := by simp only [u]; ring

/-- Every compact subset of the upper half-plane admits one summable majorant for all shifted
q-series terms.  This packages the closed-sub-half-plane estimate into the compact form used by
normal convergence arguments. -/
theorem exists_uniform_majorant_on_compact {a : ℕ → ℂ} (ha : PolynomialGrowth a)
    {theta : ℝ} (htheta : 0 ≤ theta) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ UpperHalfPlane.upperHalfPlaneSet) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ (n : ℕ) (z : ℂ), z ∈ K → ‖term a theta n z‖ ≤ u n := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, summable_zero, by simp⟩
  · obtain ⟨z₀, hz₀K, hz₀min⟩ :=
      hK.exists_isMinOn hKne continuous_im.continuousOn
    have hz₀pos : 0 < z₀.im := hKU hz₀K
    obtain ⟨u, hu, hbound⟩ :=
      exists_uniform_majorant ha htheta (half_pos hz₀pos)
    refine ⟨u, hu, fun n z hzK ↦ hbound n z ?_⟩
    exact (half_lt_self hz₀pos).trans_le (hz₀min hzK)

/-- Roadmap gate S01: the finite partial sums converge uniformly on every compact subset of the
upper half-plane.  Together with the termwise holomorphy below, this is the normal convergence of
the shifted q-series. -/
theorem shiftedQSeries_normalConvergence {a : ℕ → ℂ} (ha : PolynomialGrowth a)
    {theta : ℝ} (htheta : 0 ≤ theta) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ UpperHalfPlane.upperHalfPlaneSet) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, term a theta n z)
      (sum a theta) atTop K := by
  obtain ⟨u, hu, hbound⟩ := exists_uniform_majorant_on_compact ha htheta hK hKU
  exact tendstoUniformlyOn_tsum_nat hu hbound

/-- Every individual shifted q-term is entire in the parameter. -/
theorem term_differentiable (a : ℕ → ℂ) (theta : ℝ) (n : ℕ) :
    Differentiable ℂ (term a theta n) := by
  intro z
  unfold term
  fun_prop

/-- Multiplication by the exponent appearing when a shifted q-term is differentiated. -/
def derivativeCoefficients (a : ℕ → ℂ) (theta : ℝ) (n : ℕ) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) + theta) * a n

/-- The affine sequence `n + theta` has polynomial growth. -/
theorem polynomialGrowth_nat_add_const (theta : ℝ) :
    PolynomialGrowth (fun n : ℕ ↦ (((n : ℝ) + theta : ℝ) : ℂ)) := by
  refine PolynomialGrowth.of_bound (C := 1 + |theta|) (N := 1) (by positivity) ?_
  intro n
  rw [Complex.norm_real, Real.norm_eq_abs, pow_one]
  calc
    |(n : ℝ) + theta| ≤ |(n : ℝ)| + |theta| := abs_add_le _ _
    _ = (n : ℝ) + |theta| := by rw [abs_of_nonneg (Nat.cast_nonneg n)]
    _ ≤ (n : ℝ) + |theta| + ((n : ℝ) * |theta| + 1) :=
      le_add_of_nonneg_right
        (add_nonneg (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg theta)) zero_le_one)
    _ = (1 + |theta|) * ((n : ℝ) + 1) := by ring

/-- Differentiating the q-series coefficients preserves polynomial growth. -/
theorem polynomialGrowth_derivativeCoefficients {a : ℕ → ℂ}
    (ha : PolynomialGrowth a) (theta : ℝ) :
    PolynomialGrowth (derivativeCoefficients a theta) := by
  rcases ha with ⟨C, hC, N, ha⟩
  let K : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let D : ℝ := ‖K‖ * (1 + |theta|) * C
  refine ⟨D, mul_nonneg (mul_nonneg (norm_nonneg K) (by positivity)) hC, N + 1, ?_⟩
  intro n
  have hlin : ‖((n : ℂ) + (theta : ℂ))‖ ≤
      (1 + |theta|) * ((n : ℝ) + 1) := by
    rw [← ofReal_natCast, ← ofReal_add, Complex.norm_real, Real.norm_eq_abs]
    calc
      |(n : ℝ) + theta| ≤ |(n : ℝ)| + |theta| := abs_add_le _ _
      _ = (n : ℝ) + |theta| := by rw [abs_of_nonneg (Nat.cast_nonneg n)]
      _ ≤ (n : ℝ) + |theta| + ((n : ℝ) * |theta| + 1) :=
        le_add_of_nonneg_right
          (add_nonneg (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg theta)) zero_le_one)
      _ = (1 + |theta|) * ((n : ℝ) + 1) := by ring
  calc
    ‖derivativeCoefficients a theta n‖ =
        ‖K‖ * ‖((n : ℂ) + (theta : ℂ))‖ * ‖a n‖ := by
      simp only [derivativeCoefficients, K, norm_mul, ofReal_natCast]
    _ ≤ (‖K‖ * ((1 + |theta|) * ((n : ℝ) + 1))) * ‖a n‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlin (norm_nonneg K)) (norm_nonneg _)
    _ ≤ (‖K‖ * ((1 + |theta|) * ((n : ℝ) + 1))) *
        (C * ((n : ℝ) + 1) ^ N) := by
      exact mul_le_mul_of_nonneg_left (ha n)
        (mul_nonneg (norm_nonneg K)
          (mul_nonneg (by positivity) (by positivity)))
    _ = D * ((n : ℝ) + 1) ^ (N + 1) := by
      simp only [D, pow_succ]
      ring

/-- Exact complex derivative of an individual shifted q-term. -/
theorem term_hasDerivAt (a : ℕ → ℂ) (theta : ℝ) (n : ℕ) (z : ℂ) :
    HasDerivAt (term a theta n) (term (derivativeCoefficients a theta) theta n z) z := by
  let K : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) + theta)
  have h := (((hasDerivAt_id z).const_mul K).cexp).const_mul (a n)
  have h' : HasDerivAt (fun y : ℂ ↦ a n * Complex.exp (K * y))
      (a n * (Complex.exp (K * z) * K)) z := by
    simpa only [Function.id_def, mul_one] using h
  change HasDerivAt (fun y : ℂ ↦ a n * Complex.exp (K * y))
    ((K * a n) * Complex.exp (K * z)) z
  convert h' using 1
  ring

@[simp]
theorem deriv_term (a : ℕ → ℂ) (theta : ℝ) (n : ℕ) (z : ℂ) :
    deriv (term a theta n) z = term (derivativeCoefficients a theta) theta n z :=
  (term_hasDerivAt a theta n z).deriv

/-- A shifted q-series with polynomial coefficients is holomorphic on the upper half-plane. -/
theorem differentiableOn_sum {a : ℕ → ℂ} (ha : PolynomialGrowth a)
    {theta : ℝ} (htheta : 0 ≤ theta) :
    DifferentiableOn ℂ (sum a theta) UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  change 0 < z.im at hz
  obtain ⟨y, hy0, hyz⟩ : ∃ y : ℝ, 0 < y ∧ y < z.im := by
    exact ⟨z.im / 2, by linarith, by linarith⟩
  let U : Set ℂ := {w | y < w.im}
  have hUopen : IsOpen U := isOpen_lt continuous_const continuous_im
  have hzU : z ∈ U := hyz
  obtain ⟨u, hu, hbound⟩ := exists_uniform_majorant ha htheta hy0
  have hdiff : DifferentiableOn ℂ (sum a theta) U := by
    exact differentiableOn_tsum_of_summable_norm hu
      (fun n ↦ (term_differentiable a theta n).differentiableOn) hUopen
      (fun n w hw ↦ hbound n w hw)
  exact (hdiff.differentiableAt (hUopen.mem_nhds hzU)).differentiableWithinAt

/-- Termwise differentiation of a shifted q-series. -/
theorem hasDerivAt_sum {a : ℕ → ℂ} (ha : PolynomialGrowth a)
    {theta : ℝ} (htheta : 0 ≤ theta) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (sum a theta) (sum (derivativeCoefficients a theta) theta z) z := by
  obtain ⟨y, hy0, hyz⟩ : ∃ y : ℝ, 0 < y ∧ y < z.im :=
    ⟨z.im / 2, by linarith, by linarith⟩
  let U : Set ℂ := {w | y < w.im}
  have hUopen : IsOpen U := isOpen_lt continuous_const continuous_im
  have hzU : z ∈ U := hyz
  obtain ⟨u, hu, hbound⟩ := exists_uniform_majorant ha htheta hy0
  have hderivSum := hasSum_deriv_of_summable_norm hu
    (fun n ↦ (term_differentiable a theta n).differentiableOn) hUopen
    (fun n w hw ↦ hbound n w hw) hzU
  simp only [deriv_term] at hderivSum
  have hdiff : DifferentiableAt ℂ (sum a theta) z :=
    (differentiableOn_sum ha htheta).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)
  have heq : sum (derivativeCoefficients a theta) theta z = deriv (sum a theta) z := by
    have heq' := hderivSum.tsum_eq
    change sum (derivativeCoefficients a theta) theta z = deriv (sum a theta) z at heq'
    exact heq'
  rw [heq]
  exact hdiff.hasDerivAt

/-- Formula for the derivative of a shifted q-series. -/
@[simp]
theorem deriv_sum {a : ℕ → ℂ} (ha : PolynomialGrowth a)
    {theta : ℝ} (htheta : 0 ≤ theta) {z : ℂ} (hz : 0 < z.im) :
    deriv (sum a theta) z = sum (derivativeCoefficients a theta) theta z :=
  (hasDerivAt_sum ha htheta hz).deriv

/-- Addition of polynomially growing coefficient sequences is evaluated termwise. -/
theorem sum_coeff_add (a b : PolynomialGrowthSequence) {theta : ℝ}
    (htheta : 0 ≤ theta) {z : ℂ} (hz : 0 < z.im) :
    sum (a + b) theta z = sum a theta z + sum b theta z := by
  have ha := summable_term a.growth htheta hz
  have hb := summable_term b.growth htheta hz
  rw [sum, sum, sum, ← ha.tsum_add hb]
  apply tsum_congr
  intro n
  change term (fun m ↦ a.val m + b.val m) theta n z = _
  simp only [term]
  ring

/-- Scalar multiplication of a polynomially growing coefficient sequence is evaluated
termwise. -/
theorem sum_coeff_smul (c : ℂ) (a : PolynomialGrowthSequence) (theta : ℝ) (z : ℂ) :
    sum (c • a) theta z = c • sum a theta z := by
  simp only [sum, term, smul_eq_mul, Pi.smul_apply]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  ring

@[simp]
theorem sum_zero (theta : ℝ) (z : ℂ) :
    sum (0 : ℕ → ℂ) theta z = 0 := by
  simp [sum, term]

/-- Upper-half-plane wrapper for the shifted q-series. -/
def onUpperHalfPlane (a : PolynomialGrowthSequence) (theta : ℝ) :
    UpperHalfPlane → ℂ :=
  fun z ↦ sum a theta (z : ℂ)

/-- Internal function bundle used to specialize mathlib's generic coefficient-uniqueness theorem. -/
private structure BundledUpperHalfPlaneFunction where
  toFun : UpperHalfPlane → ℂ

private instance : FunLike BundledUpperHalfPlaneFunction UpperHalfPlane ℂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    simp_all

@[simp]
private theorem coe_bundledUpperHalfPlaneFunction (f : BundledUpperHalfPlaneFunction) :
    (f : UpperHalfPlane → ℂ) = f.toFun :=
  rfl

@[simp]
private theorem bundledUpperHalfPlaneFunction_apply
    (f : BundledUpperHalfPlaneFunction) (z : UpperHalfPlane) :
    f z = f.toFun z :=
  rfl

@[simp]
theorem onUpperHalfPlane_apply (a : PolynomialGrowthSequence) (theta : ℝ)
    (z : UpperHalfPlane) :
    onUpperHalfPlane a theta z = sum a theta (z : ℂ) :=
  rfl

/-- Translation by one multiplies a shifted q-series by its prescribed phase. -/
theorem sum_add_one (a : ℕ → ℂ) (theta : ℝ) (z : ℂ) :
    sum a theta (z + 1) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta) * sum a theta z := by
  rw [sum, sum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold term
  have hexp :
      Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) + theta) * (z + 1)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta) *
          Complex.exp
            (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) + theta) * z) := by
    rw [show
      2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) + theta) * (z + 1) =
        2 * (Real.pi : ℂ) * Complex.I * theta +
          (n : ℂ) * (2 * Real.pi * Complex.I) +
            2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) + theta) * z by
          push_cast
          ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [hexp]
  ring

/-- A shifted series is its unshifted series multiplied by the nowhere-vanishing shift factor. -/
theorem sum_eq_shift_factor_mul (a : ℕ → ℂ) (theta : ℝ) (z : ℂ) :
    sum a theta z =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta * z) * sum a 0 z := by
  rw [sum, sum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold term
  have hexp :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) + theta) * z) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta * z) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) + 0) * z) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    a n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) + theta) * z) =
        a n *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta * z) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) + 0) * z)) := by
      rw [hexp]
    _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta * z) *
        (a n * Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) + 0) * z)) := by ring

/-- The unshifted series, extended through `UpperHalfPlane.ofComplex`, has period one. -/
theorem periodic_comp_ofComplex_zero (a : PolynomialGrowthSequence) :
    Function.Periodic
      (onUpperHalfPlane a 0 ∘ UpperHalfPlane.ofComplex) 1 := by
  intro z
  by_cases hz : 0 < z.im
  · have hz' : 0 < (z + (1 : ℂ)).im := by simpa using hz
    simp only [Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz',
      onUpperHalfPlane_apply]
    simpa using sum_add_one (a : ℕ → ℂ) 0 z
  · have hzle : z.im ≤ 0 := le_of_not_gt hz
    have hzle' : (z + (1 : ℂ)).im ≤ 0 := by simpa using hzle
    rw [Function.comp_apply, Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos hzle' hzle]

/-- The unshifted upper-half-plane series is holomorphic as a manifold-valued function. -/
theorem mdifferentiable_zero (a : PolynomialGrowthSequence) :
    MDiff (onUpperHalfPlane a 0) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have hdiff : DifferentiableAt ℂ (sum a 0) z :=
    ((differentiableOn_sum a.growth (by positivity)) z hz).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)
  have heq :
      (onUpperHalfPlane a 0 ∘ UpperHalfPlane.ofComplex) =ᶠ[nhds z] sum a 0 := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    simp only [Function.comp_apply, onUpperHalfPlane,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  exact (hdiff.congr_of_eventuallyEq heq).differentiableWithinAt

/-- Polynomial growth gives a uniform bound for the unshifted series high in the half-plane. -/
theorem isBoundedAtImInfty_zero (a : PolynomialGrowthSequence) :
    UpperHalfPlane.IsBoundedAtImInfty (onUpperHalfPlane a 0) := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  obtain ⟨u, hu, hubound⟩ :=
    exists_uniform_majorant a.growth (theta := 0) (y := (1 : ℝ) / 2) (by positivity) (by positivity)
  refine ⟨∑' n, u n, 1, ?_⟩
  intro z hz
  have hzcomplex : 1 ≤ (z : ℂ).im := by simpa using hz
  change ‖sum a 0 (z : ℂ)‖ ≤ ∑' n, u n
  calc
    ‖sum a 0 (z : ℂ)‖ ≤ ∑' n, ‖term a 0 n (z : ℂ)‖ :=
      norm_tsum_le_tsum_norm (summable_term a.growth (by positivity) z.im_pos).norm
    _ ≤ ∑' n, u n :=
      (summable_term a.growth (by positivity) z.im_pos).norm.tsum_le_tsum
        (fun n ↦ hubound n (z : ℂ) (by linarith [hzcomplex])) hu

/-- The cusp function of an unshifted polynomial-growth series is analytic at `q = 0`. -/
theorem analyticAt_cuspFunction_zero (a : PolynomialGrowthSequence) :
    AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 1 (onUpperHalfPlane a 0)) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (periodic_comp_ofComplex_zero a) (mdifferentiable_zero a)
    (isBoundedAtImInfty_zero a)

/-- The defining unshifted sum is the ordinary period-one `q`-expansion. -/
theorem hasSum_unshifted_qExpansion (a : PolynomialGrowthSequence) (z : UpperHalfPlane) :
    HasSum
      (fun n : ℕ ↦ (a : ℕ → ℂ) n • Function.Periodic.qParam 1 (z : ℂ) ^ n)
      (onUpperHalfPlane a 0 z) := by
  have hterm :
      (fun n : ℕ ↦ term a 0 n (z : ℂ)) =
        (fun n : ℕ ↦ (a : ℕ → ℂ) n •
          Function.Periodic.qParam 1 (z : ℂ) ^ n) := by
    funext n
    simp only [term, Function.Periodic.qParam, smul_eq_mul]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring_nf
  rw [← hterm]
  exact hasSum_term a.growth (by positivity) z.im_pos

/-- The `n`th coefficient of an unshifted series is recovered by mathlib's `q`-expansion. -/
theorem qExpansion_coeff_unshifted (a : PolynomialGrowthSequence) (n : ℕ) :
    (a : ℕ → ℂ) n =
      (UpperHalfPlane.qExpansion 1 (onUpperHalfPlane a 0)).coeff n := by
  let f : BundledUpperHalfPlaneFunction := ⟨onUpperHalfPlane a 0⟩
  have hfanalytic :
      AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (f : UpperHalfPlane → ℂ)) 0 := by
    simpa only [f, coe_bundledUpperHalfPlaneFunction] using
      analyticAt_cuspFunction_zero a
  have hfseries : ∀ z : UpperHalfPlane,
      HasSum
        (fun m : ℕ ↦ (a : ℕ → ℂ) m • Function.Periodic.qParam 1 (z : ℂ) ^ m)
        (f z) := by
    intro z
    simpa only [f, bundledUpperHalfPlaneFunction_apply] using
      hasSum_unshifted_qExpansion a z
  have hunique := UpperHalfPlane.qExpansion_coeff_unique
    (F := BundledUpperHalfPlaneFunction) (h := 1) (c := (a : ℕ → ℂ))
    f one_pos hfanalytic hfseries n
  simpa only [f, coe_bundledUpperHalfPlaneFunction] using hunique

/-- Polynomial-growth coefficients are uniquely determined by their unshifted series. -/
theorem onUpperHalfPlane_zero_injective :
    Function.Injective (fun a : PolynomialGrowthSequence ↦ onUpperHalfPlane a 0) := by
  intro a b hab
  ext n
  rw [qExpansion_coeff_unshifted a n, qExpansion_coeff_unshifted b n]
  exact congrArg
    (fun f : UpperHalfPlane → ℂ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) hab

/-- Polynomial-growth coefficients are uniquely determined by a shifted series for every shift. -/
theorem onUpperHalfPlane_injective (theta : ℝ) :
    Function.Injective (fun a : PolynomialGrowthSequence ↦ onUpperHalfPlane a theta) := by
  intro a b hab
  apply onUpperHalfPlane_zero_injective
  funext z
  have hz := congrFun hab z
  change sum a theta (z : ℂ) = sum b theta (z : ℂ) at hz
  have hfa := sum_eq_shift_factor_mul (a : ℕ → ℂ) theta (z : ℂ)
  have hfb := sum_eq_shift_factor_mul (b : ℕ → ℂ) theta (z : ℂ)
  have hfactor :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta * (z : ℂ)) *
          sum a 0 (z : ℂ) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta * (z : ℂ)) *
          sum b 0 (z : ℂ) :=
    hfa.symm.trans (hz.trans hfb)
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hfactor

end ShiftedQSeries

end

end MeyerProblem
