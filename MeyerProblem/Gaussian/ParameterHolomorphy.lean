import MeyerProblem.Gaussian.Schwartz
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Holomorphic dependence of Gaussian test functions

This file records the locally uniform Schwartz estimates needed to vary the Gaussian parameter
inside the upper half-plane, and applies them to scalar pairings with tempered distributions.
-/

namespace MeyerProblem

noncomputable section

open Filter Function Set
open scoped ContDiff Topology Manifold

namespace Gaussian

private theorem derivativePolynomial_natDegree_le (P : Polynomial ℂ) (b : ℂ) (n : ℕ) :
    (derivativePolynomial b n P).natDegree ≤ P.natDegree + n := by
  induction n with
  | zero => simp [derivativePolynomial]
  | succ n ih =>
      rw [derivativePolynomial]
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      apply max_le
      · exact (Polynomial.natDegree_derivative_le _).trans (by omega)
      · rw [mul_assoc]
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine Polynomial.natDegree_mul_le.trans ?_
        exact (add_le_add Polynomial.natDegree_X_le ih).trans (by omega)

private theorem continuous_derivativePolynomial_coeff (P : Polynomial ℂ) (n j : ℕ) :
    Continuous fun b : ℂ ↦ (derivativePolynomial b n P).coeff j := by
  induction n generalizing j with
  | zero => exact continuous_const
  | succ n ih =>
      simp only [derivativePolynomial, Polynomial.coeff_sub,
        Polynomial.coeff_derivative]
      simp_rw [mul_assoc]
      simp only [Polynomial.coeff_C_mul]
      cases j with
      | zero => simpa using ih 1
      | succ j =>
          simp only [Polynomial.coeff_X_mul, Nat.cast_add, Nat.cast_one]
          exact ((ih (j + 1 + 1)).mul continuous_const).sub
            ((continuous_const.mul continuous_id).mul (ih j))

private theorem continuous_upperHalfPlaneCoefficient :
    Continuous upperHalfPlaneCoefficient := by
  unfold upperHalfPlaneCoefficient
  fun_prop

private theorem exists_nonneg_pow_mul_exp_neg_sq_bound (δ : ℝ) (hδ : 0 < δ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ^ m * Real.exp (-δ * x ^ 2) ≤ C := by
  obtain ⟨C, hC⟩ :=
    exists_polynomial_mul_cexp_neg_quadratic_bound (1 : Polynomial ℂ)
      (b := (δ : ℂ)) (by simpa using hδ) m
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  calc
    |x| ^ m * Real.exp (-δ * x ^ 2) =
        |x| ^ m * ‖(1 : Polynomial ℂ).eval (x : ℂ) *
          Complex.exp (-(δ : ℂ) * (x : ℂ) ^ 2)‖ := by
            simp only [Polynomial.eval_one, one_mul]
            rw [norm_cexp_neg_mul_sq]
            simp
    _ ≤ C := hC x
    _ ≤ max C 0 := le_max_left _ _

private theorem exists_compact_coefficient_bound (P : Polynomial ℂ) (n j : ℕ)
    {K : Set UpperHalfPlane} (hK : IsCompact K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ K,
      ‖(derivativePolynomial (upperHalfPlaneCoefficient z) n P).coeff j‖ ≤ A := by
  let f : UpperHalfPlane → ℝ := fun z ↦
    ‖(derivativePolynomial (upperHalfPlaneCoefficient z) n P).coeff j‖
  have hf : Continuous f :=
    (continuous_derivativePolynomial_coeff P n j).comp
      continuous_upperHalfPlaneCoefficient |>.norm
  obtain ⟨A, hA⟩ := hK.bddAbove_image hf.continuousOn
  refine ⟨max A 0, le_max_right _ _, fun z hz ↦ ?_⟩
  exact (hA ⟨z, hz, rfl⟩).trans (le_max_left _ _)

private theorem exists_compact_coefficient_real_lower_bound
    {K : Set UpperHalfPlane} (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, δ ≤ (upperHalfPlaneCoefficient z).re := by
  apply hK.exists_forall_le' (f := fun z ↦ (upperHalfPlaneCoefficient z).re)
  · exact (Complex.continuous_re.comp continuous_upperHalfPlaneCoefficient).continuousOn
  · intro z _
    exact upperHalfPlaneCoefficient_re_pos z

private theorem weighted_iteratedDeriv_polynomialGaussian_le
    (P : Polynomial ℂ) (b : ℂ) (hb : 0 < b.re) (k n : ℕ)
    (δ : ℝ) (hδ : δ ≤ b.re) (A M : ℕ → ℝ)
    (hA0 : ∀ j, 0 ≤ A j)
    (hA : ∀ j < P.natDegree + n + 1,
      ‖(derivativePolynomial b n P).coeff j‖ ≤ A j)
    (hM : ∀ j < P.natDegree + n + 1, ∀ x : ℝ,
      |x| ^ (k + j) * Real.exp (-δ * x ^ 2) ≤ M j) (x : ℝ) :
    |x| ^ k * ‖iteratedDeriv n (polynomialGaussian P b hb) x‖ ≤
      ∑ j ∈ Finset.range (P.natDegree + n + 1), A j * M j := by
  rw [iteratedDeriv_polynomialGaussian]
  let Q := derivativePolynomial b n P
  have hQ : Q.natDegree < P.natDegree + n + 1 :=
    Nat.lt_succ_iff.mpr (derivativePolynomial_natDegree_le P b n)
  rw [Polynomial.eval_eq_sum_range' hQ]
  simp_rw [Finset.sum_mul]
  calc
    |x| ^ k * ‖∑ j ∈ Finset.range (P.natDegree + n + 1),
        Q.coeff j * (x : ℂ) ^ j * Complex.exp (-b * (x : ℂ) ^ 2)‖
        ≤ |x| ^ k * ∑ j ∈ Finset.range (P.natDegree + n + 1),
            ‖Q.coeff j * (x : ℂ) ^ j * Complex.exp (-b * (x : ℂ) ^ 2)‖ := by
          gcongr
          exact norm_sum_le _ _
    _ = ∑ j ∈ Finset.range (P.natDegree + n + 1),
        |x| ^ k * ‖Q.coeff j * (x : ℂ) ^ j *
          Complex.exp (-b * (x : ℂ) ^ 2)‖ := by
            rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range (P.natDegree + n + 1), A j * M j := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j < P.natDegree + n + 1 := Finset.mem_range.mp hj
      have hexp : Real.exp (-b.re * x ^ 2) ≤ Real.exp (-δ * x ^ 2) := by
        rw [Real.exp_le_exp]
        nlinarith [sq_nonneg x]
      calc
        |x| ^ k * ‖Q.coeff j * (x : ℂ) ^ j *
            Complex.exp (-b * (x : ℂ) ^ 2)‖ =
            ‖Q.coeff j‖ *
              (|x| ^ (k + j) * Real.exp (-b.re * x ^ 2)) := by
                simp only [norm_mul, norm_pow, norm_cexp_neg_mul_sq,
                  Complex.norm_real, Real.norm_eq_abs, pow_add]
                ring
        _ ≤ A j * (|x| ^ (k + j) * Real.exp (-b.re * x ^ 2)) :=
          mul_le_mul_of_nonneg_right (hA j hj') (by positivity)
        _ ≤ A j * (|x| ^ (k + j) * Real.exp (-δ * x ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (hA0 j)
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ A j * M j := by
          exact mul_le_mul_of_nonneg_left (hM j hj' x) (hA0 j)

/-- On a compact set of upper-half-plane parameters, every fixed Schwartz seminorm of a
polynomially weighted Gaussian is uniformly bounded.  The proof uses a positive lower bound for
the imaginary part and uniform bounds for the finitely many polynomial coefficients occurring in
the requested real derivative. -/
theorem exists_compact_polynomialGaussian_seminorm_bound
    (P : Polynomial ℂ) {K : Set UpperHalfPlane} (hK : IsCompact K) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K,
      SchwartzMap.seminorm ℂ k n
        (polynomialGaussian P (upperHalfPlaneCoefficient z)
          (upperHalfPlaneCoefficient_re_pos z)) ≤ C := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_compact_coefficient_real_lower_bound hK
  have hAs : ∀ j : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ K,
      ‖(derivativePolynomial (upperHalfPlaneCoefficient z) n P).coeff j‖ ≤ A :=
    fun j ↦ exists_compact_coefficient_bound P n j hK
  choose A hA0 hA using hAs
  have hMs : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ,
      |x| ^ (k + j) * Real.exp (-δ * x ^ 2) ≤ M :=
    fun j ↦ exists_nonneg_pow_mul_exp_neg_sq_bound δ hδ0 (k + j)
  choose M hM0 hM using hMs
  let C := ∑ j ∈ Finset.range (P.natDegree + n + 1), A j * M j
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA0 j) (hM0 j)
  refine ⟨C, hC0, fun z hz ↦ ?_⟩
  apply SchwartzMap.seminorm_le_bound' ℂ k n _ hC0
  intro x
  apply weighted_iteratedDeriv_polynomialGaussian_le P
    (upperHalfPlaneCoefficient z) (upperHalfPlaneCoefficient_re_pos z) k n δ
    (hδ z hz) A M hA0
  · intro j _
    exact hA j z hz
  · intro j _ x
    exact hM j x

/-- Compact-local uniform Schwartz bounds for the even Gaussian kernel. -/
theorem exists_compact_gaussian_seminorm_bound
    {K : Set UpperHalfPlane} (hK : IsCompact K) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K,
      SchwartzMap.seminorm ℂ k n (gaussian z) ≤ C := by
  simpa only [gaussian] using
    exists_compact_polynomialGaussian_seminorm_bound (1 : Polynomial ℂ) hK k n

/-- Compact-local uniform Schwartz bounds for the odd Gaussian kernel. -/
theorem exists_compact_oddGaussian_seminorm_bound
    {K : Set UpperHalfPlane} (hK : IsCompact K) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K,
      SchwartzMap.seminorm ℂ k n (oddGaussian z) ≤ C := by
  simpa only [oddGaussian] using
    exists_compact_polynomialGaussian_seminorm_bound Polynomial.X hK k n

/-! ### Parameter derivatives in Schwartz topology -/

/-- Coefficientwise derivative, with respect to `b`, of `derivativePolynomial b n P`. -/
private def parameterDerivativePolynomial (b : ℂ) : ℕ → Polynomial ℂ → Polynomial ℂ
  | 0, _ => 0
  | n + 1, P =>
      (parameterDerivativePolynomial b n P).derivative -
        Polynomial.C 2 * Polynomial.X * derivativePolynomial b n P -
        Polynomial.C (2 * b) * Polynomial.X * parameterDerivativePolynomial b n P

private theorem parameterDerivativePolynomial_sub_X_sq (b : ℂ) (n : ℕ)
    (P : Polynomial ℂ) :
    parameterDerivativePolynomial b n P - Polynomial.X ^ 2 * derivativePolynomial b n P =
      derivativePolynomial b n (-Polynomial.X ^ 2 * P) := by
  induction n with
  | zero => simp [parameterDerivativePolynomial, derivativePolynomial]
  | succ n ih =>
      simp only [parameterDerivativePolynomial, derivativePolynomial]
      rw [← ih]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_pow, Polynomial.derivative_X]
      ring_nf

private theorem hasDerivAt_derivativePolynomial_coeff (b : ℂ) (n : ℕ)
    (P : Polynomial ℂ) (j : ℕ) :
    HasDerivAt (fun c : ℂ ↦ (derivativePolynomial c n P).coeff j)
      ((parameterDerivativePolynomial b n P).coeff j) b := by
  induction n generalizing j with
  | zero => simpa [derivativePolynomial, parameterDerivativePolynomial] using
      hasDerivAt_const b (P.coeff j)
  | succ n ih =>
      cases j with
      | zero =>
          simpa [derivativePolynomial, parameterDerivativePolynomial, mul_assoc,
            Polynomial.coeff_derivative] using ih 1
      | succ j =>
          have hcalc :=
            ((ih (j + 1 + 1)).mul_const ((j + 1 + 1 : ℕ) : ℂ)).sub
              (((hasDerivAt_id b).mul (ih j)).const_mul 2)
          refine (hcalc.congr_of_eventuallyEq ?_).congr_deriv ?_
          · filter_upwards with c
            simp [derivativePolynomial, mul_assoc, Polynomial.coeff_derivative,
              Nat.cast_add, Nat.cast_one]
          · simp [parameterDerivativePolynomial, mul_assoc, Polynomial.coeff_derivative,
            Nat.cast_add, Nat.cast_one]
            ring

private theorem parameterDerivativePolynomial_natDegree_le (b : ℂ) (n : ℕ)
    (P : Polynomial ℂ) :
    (parameterDerivativePolynomial b n P).natDegree ≤ P.natDegree + n + 2 := by
  have heq : parameterDerivativePolynomial b n P =
      derivativePolynomial b n (-Polynomial.X ^ 2 * P) +
        Polynomial.X ^ 2 * derivativePolynomial b n P := by
    have h := parameterDerivativePolynomial_sub_X_sq b n P
    linear_combination h
  have hX2 : ((Polynomial.X : Polynomial ℂ) ^ 2).natDegree ≤ 2 :=
    Polynomial.natDegree_pow_le.trans (by simp)
  have hnegX2 : (-(Polynomial.X : Polynomial ℂ) ^ 2).natDegree ≤ 2 := by
    rw [Polynomial.natDegree_neg]
    exact hX2
  have hneg : (-Polynomial.X ^ 2 * P).natDegree ≤ P.natDegree + 2 := by
    exact Polynomial.natDegree_mul_le.trans <|
      (add_le_add hnegX2 le_rfl).trans (by omega)
  rw [heq]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · calc
      (derivativePolynomial b n (-Polynomial.X ^ 2 * P)).natDegree ≤
          (-Polynomial.X ^ 2 * P).natDegree + n :=
        derivativePolynomial_natDegree_le _ _ _
      _ ≤ (P.natDegree + 2) + n := add_le_add hneg le_rfl
      _ = P.natDegree + n + 2 := by omega
  · calc
      (Polynomial.X ^ 2 * derivativePolynomial b n P).natDegree ≤
          (Polynomial.X ^ 2 : Polynomial ℂ).natDegree +
            (derivativePolynomial b n P).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 2 + (P.natDegree + n) :=
        add_le_add hX2 (derivativePolynomial_natDegree_le P b n)
      _ = P.natDegree + n + 2 := by omega

private theorem hasDerivAt_derivativePolynomial_eval (b : ℂ) (n : ℕ)
    (P : Polynomial ℂ) (x : ℂ) :
    HasDerivAt (fun c : ℂ ↦ (derivativePolynomial c n P).eval x)
      ((parameterDerivativePolynomial b n P).eval x) b := by
  let N := P.natDegree + n + 3
  have hQ (c : ℂ) : (derivativePolynomial c n P).natDegree < N := by
    dsimp [N]
    exact (derivativePolynomial_natDegree_le P c n).trans_lt (by omega)
  have hD : (parameterDerivativePolynomial b n P).natDegree < N := by
    dsimp [N]
    exact (parameterDerivativePolynomial_natDegree_le b n P).trans_lt (by omega)
  have hsum : HasDerivAt
      (fun c : ℂ ↦ ∑ j ∈ Finset.range N,
        (derivativePolynomial c n P).coeff j * x ^ j)
      (∑ j ∈ Finset.range N, (parameterDerivativePolynomial b n P).coeff j * x ^ j) b := by
    apply HasDerivAt.fun_sum
    intro j _
    exact (hasDerivAt_derivativePolynomial_coeff b n P j).mul_const (x ^ j)
  refine (hsum.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with c
    exact Polynomial.eval_eq_sum_range' (hQ c) x
  · exact Polynomial.eval_eq_sum_range' hD x |>.symm

private theorem hasDerivAt_iteratedDeriv_polynomialGaussian_coefficient
    (b : ℂ) (n : ℕ) (P : Polynomial ℂ) (x : ℝ) :
    HasDerivAt
      (fun c : ℂ ↦ (derivativePolynomial c n P).eval (x : ℂ) *
        Complex.exp (-c * (x : ℂ) ^ 2))
      ((derivativePolynomial b n (-Polynomial.X ^ 2 * P)).eval (x : ℂ) *
        Complex.exp (-b * (x : ℂ) ^ 2)) b := by
  have hexp : HasDerivAt (fun c : ℂ ↦ Complex.exp (-c * (x : ℂ) ^ 2))
      (Complex.exp (-b * (x : ℂ) ^ 2) * (-(x : ℂ) ^ 2)) b := by
    simpa [Pi.neg_apply] using
      ((hasDerivAt_id b).neg.mul_const ((x : ℂ) ^ 2)).cexp
  have hmul := (hasDerivAt_derivativePolynomial_eval b n P (x : ℂ)).mul hexp
  refine hmul.congr_deriv ?_
  rw [← parameterDerivativePolynomial_sub_X_sq b n P]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]
  ring

/-- The affine coefficient `b = -2πiz`, defined on all of `ℂ` for local calculations. -/
def complexGaussianCoefficient (z : ℂ) : ℂ :=
  (-(2 * (Real.pi : ℂ) * Complex.I)) * z

@[simp]
theorem complexGaussianCoefficient_coe (z : UpperHalfPlane) :
    complexGaussianCoefficient (z : ℂ) = upperHalfPlaneCoefficient z := by
  simp [complexGaussianCoefficient, upperHalfPlaneCoefficient]

theorem hasDerivAt_complexGaussianCoefficient (z : ℂ) :
    HasDerivAt complexGaussianCoefficient (-(2 * (Real.pi : ℂ) * Complex.I)) z := by
  change HasDerivAt (fun y : ℂ ↦ (-(2 * (Real.pi : ℂ) * Complex.I)) * y)
    (-(2 * (Real.pi : ℂ) * Complex.I)) z
  simpa only [id_eq, mul_one] using
    (hasDerivAt_id z).const_mul (-(2 * (Real.pi : ℂ) * Complex.I))

/-- The `n`-th real derivative of a polynomial Gaussian, written as an everywhere-defined
function of the complex parameter. -/
private def parameterIteratedDeriv (P : Polynomial ℂ) (n : ℕ) (x : ℝ) (z : ℂ) : ℂ :=
  (derivativePolynomial (complexGaussianCoefficient z) n P).eval (x : ℂ) *
    Complex.exp (-complexGaussianCoefficient z * (x : ℂ) ^ 2)

private theorem parameterIteratedDeriv_coe (P : Polynomial ℂ) (n : ℕ) (x : ℝ)
    (z : UpperHalfPlane) :
    parameterIteratedDeriv P n x z = iteratedDeriv n
      (polynomialGaussian P (upperHalfPlaneCoefficient z)
        (upperHalfPlaneCoefficient_re_pos z)) x := by
  rw [iteratedDeriv_polynomialGaussian]
  simp only [parameterIteratedDeriv, complexGaussianCoefficient_coe]

private theorem hasDerivAt_parameterIteratedDeriv (P : Polynomial ℂ) (n : ℕ)
    (x : ℝ) (z : ℂ) :
    HasDerivAt (parameterIteratedDeriv P n x)
      ((-(2 * (Real.pi : ℂ) * Complex.I)) *
        parameterIteratedDeriv (-Polynomial.X ^ 2 * P) n x z) z := by
  have h :=
    (hasDerivAt_iteratedDeriv_polynomialGaussian_coefficient
      (complexGaussianCoefficient z) n P x).comp z
        (hasDerivAt_complexGaussianCoefficient z)
  refine h.congr_deriv ?_
  simp only [parameterIteratedDeriv]
  ring

private theorem closedBall_half_im_subset_upperHalfPlane (z : UpperHalfPlane) :
    Metric.closedBall (z : ℂ) (z.im / 2) ⊆ UpperHalfPlane.upperHalfPlaneSet := by
  intro w hw
  change 0 < w.im
  have hdiff : |w.im - z.im| ≤ z.im / 2 := by
    calc
      |w.im - z.im| = |(w - (z : ℂ)).im| := by simp
      _ ≤ ‖w - (z : ℂ)‖ := Complex.abs_im_le_norm _
      _ ≤ z.im / 2 := by simpa [Complex.dist_eq] using hw
  have hlower : -(z.im / 2) ≤ w.im - z.im := (abs_le.mp hdiff).1
  have hhalf : 0 < z.im / 2 := by positivity
  linarith

private theorem exists_closedBall_parameterIteratedDeriv_bound
    (P : Polynomial ℂ) (z : UpperHalfPlane) (k n : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ w ∈ Metric.closedBall (z : ℂ) r, ∀ x : ℝ,
        |x| ^ k * ‖parameterIteratedDeriv P n x w‖ ≤ C := by
  let r := z.im / 2
  let B := Metric.closedBall (z : ℂ) r
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hBpos : ∀ w ∈ B, 0 < w.im := by
    intro w hw
    exact closedBall_half_im_subset_upperHalfPlane z hw
  have hcont : ContinuousOn UpperHalfPlane.ofComplex B := by
    intro w hw
    exact (UpperHalfPlane.mdifferentiableAt_ofComplex (hBpos w hw)).continuousAt.continuousWithinAt
  have hK : IsCompact (UpperHalfPlane.ofComplex '' B) :=
    (isCompact_closedBall (z : ℂ) r).image_of_continuousOn hcont
  obtain ⟨C, hC0, hC⟩ :=
    exists_compact_polynomialGaussian_seminorm_bound P hK k n
  refine ⟨r, C, hr, hC0, fun w hw x ↦ ?_⟩
  let u := UpperHalfPlane.ofComplex w
  have hu : u ∈ UpperHalfPlane.ofComplex '' B := ⟨w, hw, rfl⟩
  have hcoe : (u : ℂ) = w := by
    simp [u, UpperHalfPlane.ofComplex_apply_of_im_pos (hBpos w hw)]
  calc
    |x| ^ k * ‖parameterIteratedDeriv P n x w‖ =
        |x| ^ k * ‖iteratedDeriv n
          (polynomialGaussian P (upperHalfPlaneCoefficient u)
            (upperHalfPlaneCoefficient_re_pos u)) x‖ := by
              rw [← parameterIteratedDeriv_coe P n x u, hcoe]
    _ ≤ SchwartzMap.seminorm ℂ k n
        (polynomialGaussian P (upperHalfPlaneCoefficient u)
          (upperHalfPlaneCoefficient_re_pos u)) :=
      SchwartzMap.le_seminorm' ℂ k n _ x
    _ ≤ C := hC u hu

private theorem exists_parameterIteratedDeriv_slope_seminorm_bound
    (P : Polynomial ℂ) (z : UpperHalfPlane) (k n : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ h : ℂ, h ≠ 0 → ‖h‖ ≤ r → ∀ x : ℝ,
        |x| ^ k * ‖h⁻¹ *
            (parameterIteratedDeriv P n x ((z : ℂ) + h) -
              parameterIteratedDeriv P n x z) -
            (-(2 * (Real.pi : ℂ) * Complex.I)) *
              parameterIteratedDeriv (-Polynomial.X ^ 2 * P) n x z‖ ≤
          C * ‖h‖ := by
  let a : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)
  let P₁ : Polynomial ℂ := -Polynomial.X ^ 2 * P
  let P₂ : Polynomial ℂ := -Polynomial.X ^ 2 * P₁
  obtain ⟨r, C₀, hr, hC₀, hbound⟩ :=
    exists_closedBall_parameterIteratedDeriv_bound P₂ z k n
  let C : ℝ := ‖a‖ ^ 2 * C₀
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) hC₀
  refine ⟨r, C, hr, hC, fun h hh hhr x ↦ ?_⟩
  let q : ℂ := (|x| ^ k : ℝ)
  let F : ℂ → ℂ := fun w ↦ q * parameterIteratedDeriv P n x w
  let D : ℂ → ℂ := fun w ↦ (q * a) * parameterIteratedDeriv P₁ n x w
  let E : ℂ → ℂ := fun w ↦ ((q * a) * a) * parameterIteratedDeriv P₂ n x w
  have hF (w : ℂ) : HasDerivAt F (D w) w := by
    simpa [F, D, a, P₁, mul_assoc] using
      (hasDerivAt_parameterIteratedDeriv P n x w).const_mul q
  have hD (w : ℂ) : HasDerivAt D (E w) w := by
    simpa [D, E, a, P₁, P₂, mul_assoc] using
      (hasDerivAt_parameterIteratedDeriv P₁ n x w).const_mul (q * a)
  have hEbound (w : ℂ) (hw : w ∈ Metric.closedBall (z : ℂ) r) : ‖E w‖ ≤ C := by
    calc
      ‖E w‖ = ‖a‖ ^ 2 * (|x| ^ k * ‖parameterIteratedDeriv P₂ n x w‖) := by
        simp only [E, q, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ |x| ^ k)]
        ring
      _ ≤ ‖a‖ ^ 2 * C₀ :=
        mul_le_mul_of_nonneg_left (hbound w hw x) (sq_nonneg _)
      _ = C := rfl
  have hzmem : (z : ℂ) ∈ Metric.closedBall (z : ℂ) r :=
    Metric.mem_closedBall_self hr.le
  have hDdiff (w : ℂ) (hw : w ∈ Metric.closedBall (z : ℂ) r) :
      ‖D w - D z‖ ≤ C * ‖w - (z : ℂ)‖ := by
    have hmv := (convex_closedBall (z : ℂ) r).norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℂ) (f := D) (C := C)
      (fun y _ ↦ (hD y).differentiableAt)
      (fun y hy ↦ by simpa [(hD y).deriv] using hEbound y hy)
      hzmem hw
    simpa [Complex.dist_eq] using hmv
  let S := Metric.closedBall (z : ℂ) ‖h‖
  have hSsub : S ⊆ Metric.closedBall (z : ℂ) r :=
    Metric.closedBall_subset_closedBall hhr
  have hzS : (z : ℂ) ∈ S := Metric.mem_closedBall_self (norm_nonneg h)
  have hzhS : (z : ℂ) + h ∈ S := by
    simp [S]
  let R : ℂ → ℂ := fun w ↦ F w - D z * w
  have hR (w : ℂ) : HasDerivAt R (D w - D z) w := by
    change HasDerivAt (fun y : ℂ ↦ F y - D z * y) (D w - D z) w
    have hlin : HasDerivAt (fun y : ℂ ↦ D z * y) (D z) w := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id w).const_mul (D z)
    exact (hF w).sub hlin
  have hRderiv (w : ℂ) (hw : w ∈ S) : ‖deriv R w‖ ≤ C * ‖h‖ := by
    rw [(hR w).deriv]
    exact (hDdiff w (hSsub hw)).trans <|
      mul_le_mul_of_nonneg_left (by simpa [S, Complex.dist_eq] using hw) hC
  have hrem := (convex_closedBall (z : ℂ) ‖h‖).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℂ) (f := R) (C := C * ‖h‖)
    (fun w _ ↦ (hR w).differentiableAt) hRderiv hzS hzhS
  have hscaled :
      |x| ^ k * ‖parameterIteratedDeriv P n x ((z : ℂ) + h) -
          parameterIteratedDeriv P n x z -
          h * (a * parameterIteratedDeriv P₁ n x z)‖ ≤
        C * ‖h‖ ^ 2 := by
    calc
      |x| ^ k * ‖parameterIteratedDeriv P n x ((z : ℂ) + h) -
          parameterIteratedDeriv P n x z -
          h * (a * parameterIteratedDeriv P₁ n x z)‖ =
          ‖R ((z : ℂ) + h) - R z‖ := by
            rw [show R ((z : ℂ) + h) - R z = q *
              (parameterIteratedDeriv P n x ((z : ℂ) + h) -
                parameterIteratedDeriv P n x z -
                h * (a * parameterIteratedDeriv P₁ n x z)) by
                  dsimp [R, F, D]
                  ring]
            simp [q]
      _ ≤ (C * ‖h‖) * ‖((z : ℂ) + h) - z‖ := by
        simpa [Complex.dist_eq] using hrem
      _ = C * ‖h‖ ^ 2 := by
        rw [add_sub_cancel_left, pow_two]
        ring
  change |x| ^ k * ‖h⁻¹ *
      (parameterIteratedDeriv P n x ((z : ℂ) + h) -
        parameterIteratedDeriv P n x z) -
      a * parameterIteratedDeriv P₁ n x z‖ ≤ C * ‖h‖
  have hnorm : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
  calc
    |x| ^ k * ‖h⁻¹ *
        (parameterIteratedDeriv P n x ((z : ℂ) + h) -
          parameterIteratedDeriv P n x z) -
        a * parameterIteratedDeriv P₁ n x z‖ =
        ‖h‖⁻¹ *
          (|x| ^ k * ‖parameterIteratedDeriv P n x ((z : ℂ) + h) -
            parameterIteratedDeriv P n x z -
            h * (a * parameterIteratedDeriv P₁ n x z)‖) := by
              rw [show h⁻¹ *
                (parameterIteratedDeriv P n x ((z : ℂ) + h) -
                  parameterIteratedDeriv P n x z) -
                  a * parameterIteratedDeriv P₁ n x z = h⁻¹ *
                    (parameterIteratedDeriv P n x ((z : ℂ) + h) -
                      parameterIteratedDeriv P n x z -
                      h * (a * parameterIteratedDeriv P₁ n x z)) by
                        field_simp]
              rw [norm_mul, norm_inv]
              ring
    _ ≤ ‖h‖⁻¹ * (C * ‖h‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = C * ‖h‖ := by
      field_simp

/-- The parameter derivative of a polynomial Gaussian.  The presentation as a scalar multiple is
convenient for iterated real derivatives; `polynomialGaussianParameterDerivative_eq` below rewrites
it as the expected quadratic polynomial Gaussian. -/
def polynomialGaussianParameterDerivative (P : Polynomial ℂ) (z : UpperHalfPlane) :
    SchwartzMap ℝ ℂ :=
  (-(2 * (Real.pi : ℂ) * Complex.I)) •
    polynomialGaussian (-Polynomial.X ^ 2 * P) (upperHalfPlaneCoefficient z)
      (upperHalfPlaneCoefficient_re_pos z)

/-- The derivative is exactly multiplication of the kernel by `2π i x²`. -/
theorem polynomialGaussianParameterDerivative_eq (P : Polynomial ℂ) (z : UpperHalfPlane) :
    polynomialGaussianParameterDerivative P z =
      polynomialGaussian
        (Polynomial.C (2 * (Real.pi : ℂ) * Complex.I) * Polynomial.X ^ 2 * P)
        (upperHalfPlaneCoefficient z) (upperHalfPlaneCoefficient_re_pos z) := by
  ext x
  simp [polynomialGaussianParameterDerivative, polynomialGaussian_apply,
    Polynomial.eval_mul, Polynomial.eval_pow]
  ring

@[simp]
theorem polynomialGaussianParameterDerivative_apply (P : Polynomial ℂ)
    (z : UpperHalfPlane) (x : ℝ) :
    polynomialGaussianParameterDerivative P z x =
      (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ) ^ 2 * P.eval (x : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * (x : ℂ) ^ 2) := by
  rw [polynomialGaussianParameterDerivative_eq, polynomialGaussian_apply]
  simp [Polynomial.eval_mul, Polynomial.eval_pow, upperHalfPlaneCoefficient]

private theorem iteratedDeriv_polynomialGaussianParameterDerivative
    (P : Polynomial ℂ) (z : UpperHalfPlane) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (polynomialGaussianParameterDerivative P z) x =
      (-(2 * (Real.pi : ℂ) * Complex.I)) *
        parameterIteratedDeriv (-Polynomial.X ^ 2 * P) n x z := by
  change iteratedDeriv n (fun y : ℝ ↦
    (-(2 * (Real.pi : ℂ) * Complex.I)) *
      polynomialGaussian (-Polynomial.X ^ 2 * P) (upperHalfPlaneCoefficient z)
        (upperHalfPlaneCoefficient_re_pos z) y) x = _
  calc
    _ = (-(2 * (Real.pi : ℂ) * Complex.I)) *
        iteratedDeriv n (polynomialGaussian (-Polynomial.X ^ 2 * P)
          (upperHalfPlaneCoefficient z) (upperHalfPlaneCoefficient_re_pos z)) x := by
      simpa only [smul_eq_mul] using
        (iteratedDeriv_fun_const_smul_field
          (x := x) (-(2 * (Real.pi : ℂ) * Complex.I))
          (fun y : ℝ ↦ polynomialGaussian (-Polynomial.X ^ 2 * P)
            (upperHalfPlaneCoefficient z) (upperHalfPlaneCoefficient_re_pos z) y))
    _ = _ := by rw [parameterIteratedDeriv_coe]

/-- An everywhere-defined extension of the upper-half-plane polynomial Gaussian.  Its values
outside the upper half-plane are irrelevant; they let us use mathlib's ordinary complex derivative
at an interior point. -/
def polynomialGaussianExtension (P : Polynomial ℂ) (w : ℂ) : SchwartzMap ℝ ℂ :=
  polynomialGaussian P (upperHalfPlaneCoefficient (UpperHalfPlane.ofComplex w))
    (upperHalfPlaneCoefficient_re_pos (UpperHalfPlane.ofComplex w))

@[simp]
theorem polynomialGaussianExtension_coe (P : Polynomial ℂ) (z : UpperHalfPlane) :
    polynomialGaussianExtension P z =
      polynomialGaussian P (upperHalfPlaneCoefficient z)
        (upperHalfPlaneCoefficient_re_pos z) := by
  simp [polynomialGaussianExtension, UpperHalfPlane.ofComplex_apply]

private theorem iteratedDeriv_polynomialGaussianExtension_of_im_pos
    (P : Polynomial ℂ) (n : ℕ) (x : ℝ) {w : ℂ} (hw : 0 < w.im) :
    iteratedDeriv n (polynomialGaussianExtension P w) x =
      parameterIteratedDeriv P n x w := by
  let u := UpperHalfPlane.ofComplex w
  have hcoe : (u : ℂ) = w := by
    simp [u, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  change iteratedDeriv n
    (polynomialGaussian P (upperHalfPlaneCoefficient u)
      (upperHalfPlaneCoefficient_re_pos u)) x = _
  rw [← parameterIteratedDeriv_coe P n x u, hcoe]

private theorem iteratedDeriv_polynomialGaussian_slope_error
    (P : Polynomial ℂ) (z : UpperHalfPlane) (h : ℂ) (n : ℕ) (x : ℝ)
    (hpos : 0 < ((z : ℂ) + h).im) :
    iteratedDeriv n
        (h⁻¹ •
          (polynomialGaussianExtension P ((z : ℂ) + h) -
            polynomialGaussianExtension P z) -
          polynomialGaussianParameterDerivative P z) x =
      h⁻¹ *
          (parameterIteratedDeriv P n x ((z : ℂ) + h) -
            parameterIteratedDeriv P n x z) -
        (-(2 * (Real.pi : ℂ) * Complex.I)) *
          parameterIteratedDeriv (-Polynomial.X ^ 2 * P) n x z := by
  let A := polynomialGaussianExtension P ((z : ℂ) + h)
  let B := polynomialGaussianExtension P z
  let D := polynomialGaussianParameterDerivative P z
  have hA : ContDiffAt ℝ n A x := (A.smooth n).contDiffAt
  have hB : ContDiffAt ℝ n B x := (B.smooth n).contDiffAt
  have hD : ContDiffAt ℝ n D x := (D.smooth n).contDiffAt
  change iteratedDeriv n (fun y : ℝ ↦ h⁻¹ * (A y - B y) - D y) x = _
  have hsub := iteratedDeriv_fun_sub
    (ContDiffAt.const_smul h⁻¹ (hA.sub hB)) hD
  have hsmul := iteratedDeriv_fun_const_smul_field
    (n := n) (x := x) h⁻¹ (fun y : ℝ ↦ A y - B y)
  have hAB := iteratedDeriv_fun_sub hA hB
  calc
    _ = iteratedDeriv n (fun y : ℝ ↦ h⁻¹ • (A y - B y)) x -
        iteratedDeriv n D x := by simpa only [smul_eq_mul] using hsub
    _ = h⁻¹ * iteratedDeriv n (fun y : ℝ ↦ A y - B y) x -
        iteratedDeriv n D x := by rw [hsmul]; rfl
    _ = h⁻¹ * (iteratedDeriv n A x - iteratedDeriv n B x) -
        iteratedDeriv n D x := by rw [hAB]
    _ = _ := by
      rw [iteratedDeriv_polynomialGaussianExtension_of_im_pos P n x hpos,
        iteratedDeriv_polynomialGaussianExtension_of_im_pos P n x z.im_pos,
        iteratedDeriv_polynomialGaussianParameterDerivative]

/-- The difference quotient of a polynomial Gaussian converges in the genuine Schwartz topology.
This is stronger than pointwise convergence: each weighted real-derivative seminorm of the error
is `O(‖h‖)` locally uniformly in the parameter. -/
theorem tendsto_polynomialGaussian_slope (P : Polynomial ℂ) (z : UpperHalfPlane) :
    Tendsto
      (fun h : ℂ ↦ h⁻¹ •
        (polynomialGaussianExtension P ((z : ℂ) + h) -
          polynomialGaussianExtension P z))
      (nhdsWithin 0 {0}ᶜ) (nhds (polynomialGaussianParameterDerivative P z)) := by
  rw [(schwartz_withSeminorms ℂ ℝ ℂ).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  obtain ⟨r, C, hr, hC, hbound⟩ :=
    exists_parameterIteratedDeriv_slope_seminorm_bound P z k n
  let ρ := min r (min (z.im / 2) (ε / (C + 1)))
  have hC1 : 0 < C + 1 := by linarith
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have heventuallyBall : ∀ᶠ h : ℂ in nhdsWithin (0 : ℂ) {0}ᶜ, h ∈ Metric.ball 0 ρ :=
    Filter.Eventually.filter_mono inf_le_left (Metric.ball_mem_nhds (0 : ℂ) hρ)
  filter_upwards [heventuallyBall, self_mem_nhdsWithin] with h hhball hhne
  have hh : h ≠ 0 := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hhne
  have hhnorm : ‖h‖ < ρ := by simpa [Metric.mem_ball] using hhball
  have hhr : ‖h‖ ≤ r := (le_of_lt (hhnorm.trans_le (min_le_left _ _)))
  have hhhalf : ‖h‖ ≤ z.im / 2 :=
    le_of_lt (hhnorm.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hpos : 0 < ((z : ℂ) + h).im :=
    closedBall_half_im_subset_upperHalfPlane z (by
      simpa [Complex.dist_eq] using hhhalf)
  have hseminorm :
      SchwartzMap.seminorm ℂ k n
          (h⁻¹ •
              (polynomialGaussianExtension P ((z : ℂ) + h) -
                polynomialGaussianExtension P z) -
            polynomialGaussianParameterDerivative P z) ≤ C * ‖h‖ := by
    apply SchwartzMap.seminorm_le_bound' ℂ k n _ (mul_nonneg hC (norm_nonneg h))
    intro x
    rw [iteratedDeriv_polynomialGaussian_slope_error P z h n x hpos]
    exact hbound h hh hhr x
  change SchwartzMap.seminorm ℂ k n
      (h⁻¹ •
          (polynomialGaussianExtension P ((z : ℂ) + h) -
            polynomialGaussianExtension P z) -
        polynomialGaussianParameterDerivative P z) < ε
  refine hseminorm.trans_lt ?_
  have hhε : ‖h‖ < ε / (C + 1) :=
    hhnorm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hprod : (C + 1) * ‖h‖ < ε := by
    simpa only [mul_comm] using (lt_div_iff₀ hC1).mp hhε
  nlinarith [norm_nonneg h]

/-- Pairing a polynomial Gaussian with a tempered distribution is complex differentiable.  The
proof applies continuity only after establishing convergence in every Schwartz seminorm. -/
theorem hasDerivAt_temperedDistribution_polynomialGaussian
    (T : TemperedDistribution ℝ ℂ) (P : Polynomial ℂ) (z : UpperHalfPlane) :
    HasDerivAt
      (fun w : ℂ ↦ T (polynomialGaussianExtension P w))
      (T (polynomialGaussianParameterDerivative P z)) (z : ℂ) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim := T.continuous.continuousAt.tendsto.comp
    (tendsto_polynomialGaussian_slope P z)
  refine hlim.congr' ?_
  filter_upwards [] with h
  simp only [Function.comp_apply, T.map_smul, T.map_sub]
  rfl

/-- The same scalar derivative, with the derivative kernel written as the explicit quadratic
polynomial multiple of the original Gaussian. -/
theorem hasDerivAt_temperedDistribution_polynomialGaussian_explicit
    (T : TemperedDistribution ℝ ℂ) (P : Polynomial ℂ) (z : UpperHalfPlane) :
    HasDerivAt
      (fun w : ℂ ↦ T (polynomialGaussianExtension P w))
      (T (polynomialGaussian
        (Polynomial.C (2 * (Real.pi : ℂ) * Complex.I) * Polynomial.X ^ 2 * P)
        (upperHalfPlaneCoefficient z) (upperHalfPlaneCoefficient_re_pos z))) (z : ℂ) := by
  rw [← polynomialGaussianParameterDerivative_eq]
  exact hasDerivAt_temperedDistribution_polynomialGaussian T P z

/-- Ordinary differentiability of the everywhere-defined extension on the open upper half-plane. -/
theorem differentiableOn_temperedDistribution_polynomialGaussian
    (T : TemperedDistribution ℝ ℂ) (P : Polynomial ℂ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ T (polynomialGaussianExtension P w))
      UpperHalfPlane.upperHalfPlaneSet := by
  intro w hw
  let z : UpperHalfPlane := ⟨w, hw⟩
  exact (hasDerivAt_temperedDistribution_polynomialGaussian T P z).differentiableAt
    |>.differentiableWithinAt

/-- The scalar pairing on `UpperHalfPlane` is holomorphic in mathlib's manifold sense. -/
theorem mdifferentiable_temperedDistribution_polynomialGaussian
    (T : TemperedDistribution ℝ ℂ) (P : Polynomial ℂ) :
    MDiff (fun z : UpperHalfPlane ↦
      T (polynomialGaussian P (upperHalfPlaneCoefficient z)
        (upperHalfPlaneCoefficient_re_pos z))) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  change DifferentiableOn ℂ
    (fun w : ℂ ↦ T (polynomialGaussianExtension P w))
    UpperHalfPlane.upperHalfPlaneSet
  exact differentiableOn_temperedDistribution_polynomialGaussian T P

/-! ### Even and odd Gaussian specializations -/

/-- Everywhere-defined extension of the even Gaussian.  Only its restriction to the upper
half-plane is mathematically relevant. -/
def gaussianExtension (w : ℂ) : SchwartzMap ℝ ℂ :=
  polynomialGaussianExtension 1 w

/-- Everywhere-defined extension of the odd Gaussian. -/
def oddGaussianExtension (w : ℂ) : SchwartzMap ℝ ℂ :=
  polynomialGaussianExtension Polynomial.X w

@[simp]
theorem gaussianExtension_coe (z : UpperHalfPlane) :
    gaussianExtension z = gaussian z := by
  simp only [gaussianExtension, polynomialGaussianExtension_coe, gaussian]

@[simp]
theorem oddGaussianExtension_coe (z : UpperHalfPlane) :
    oddGaussianExtension z = oddGaussian z := by
  simp only [oddGaussianExtension, polynomialGaussianExtension_coe, oddGaussian]

/-- Schwartz-valued parameter derivative of the even Gaussian. -/
def gaussianParameterDerivative (z : UpperHalfPlane) : SchwartzMap ℝ ℂ :=
  polynomialGaussianParameterDerivative 1 z

/-- Schwartz-valued parameter derivative of the odd Gaussian. -/
def oddGaussianParameterDerivative (z : UpperHalfPlane) : SchwartzMap ℝ ℂ :=
  polynomialGaussianParameterDerivative Polynomial.X z

/-- The even derivative is the quadratic polynomial Gaussian `2π i x² exp(2π i z x²)`. -/
theorem gaussianParameterDerivative_eq (z : UpperHalfPlane) :
    gaussianParameterDerivative z =
      polynomialGaussian
        (Polynomial.C (2 * (Real.pi : ℂ) * Complex.I) * Polynomial.X ^ 2)
        (upperHalfPlaneCoefficient z) (upperHalfPlaneCoefficient_re_pos z) := by
  simpa only [gaussianParameterDerivative, mul_one] using
    polynomialGaussianParameterDerivative_eq (1 : Polynomial ℂ) z

/-- The odd derivative is the cubic polynomial Gaussian `2π i x³ exp(2π i z x²)`. -/
theorem oddGaussianParameterDerivative_eq (z : UpperHalfPlane) :
    oddGaussianParameterDerivative z =
      polynomialGaussian
        (Polynomial.C (2 * (Real.pi : ℂ) * Complex.I) * Polynomial.X ^ 3)
        (upperHalfPlaneCoefficient z) (upperHalfPlaneCoefficient_re_pos z) := by
  rw [oddGaussianParameterDerivative, polynomialGaussianParameterDerivative_eq]
  congr 1
  ring

@[simp]
theorem gaussianParameterDerivative_apply (z : UpperHalfPlane) (x : ℝ) :
    gaussianParameterDerivative z x =
      (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ) ^ 2 *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * (x : ℂ) ^ 2) := by
  rw [gaussianParameterDerivative, polynomialGaussianParameterDerivative_apply]
  simp only [Polynomial.eval_one, mul_one]

@[simp]
theorem oddGaussianParameterDerivative_apply (z : UpperHalfPlane) (x : ℝ) :
    oddGaussianParameterDerivative z x =
      (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ) ^ 3 *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * (x : ℂ) ^ 2) := by
  rw [oddGaussianParameterDerivative,
    polynomialGaussianParameterDerivative_apply]
  simp only [Polynomial.eval_X]
  ring

/-- Exact scalar derivative for the even Gaussian pairing. -/
theorem hasDerivAt_temperedDistribution_gaussian
    (T : TemperedDistribution ℝ ℂ) (z : UpperHalfPlane) :
    HasDerivAt (fun w : ℂ ↦ T (gaussianExtension w))
      (T (gaussianParameterDerivative z)) (z : ℂ) := by
  exact hasDerivAt_temperedDistribution_polynomialGaussian T 1 z

/-- Exact scalar derivative for the odd Gaussian pairing. -/
theorem hasDerivAt_temperedDistribution_oddGaussian
    (T : TemperedDistribution ℝ ℂ) (z : UpperHalfPlane) :
    HasDerivAt (fun w : ℂ ↦ T (oddGaussianExtension w))
      (T (oddGaussianParameterDerivative z)) (z : ℂ) := by
  exact hasDerivAt_temperedDistribution_polynomialGaussian T Polynomial.X z

/-- The even Gaussian pairing is holomorphic on the upper half-plane. -/
theorem mdifferentiable_temperedDistribution_gaussian
    (T : TemperedDistribution ℝ ℂ) :
    MDiff (fun z : UpperHalfPlane ↦ T (gaussian z)) := by
  simpa only [gaussian] using
    mdifferentiable_temperedDistribution_polynomialGaussian T (1 : Polynomial ℂ)

/-- The odd Gaussian pairing is holomorphic on the upper half-plane. -/
theorem mdifferentiable_temperedDistribution_oddGaussian
    (T : TemperedDistribution ℝ ℂ) :
    MDiff (fun z : UpperHalfPlane ↦ T (oddGaussian z)) := by
  simpa only [oddGaussian] using
    mdifferentiable_temperedDistribution_polynomialGaussian T Polynomial.X

end Gaussian

end

end MeyerProblem
