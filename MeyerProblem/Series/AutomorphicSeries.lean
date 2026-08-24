import MeyerProblem.Gaussian.Fourier
import MeyerProblem.Series.ShiftedQSeries

/-!
# Polynomial-growth shifted automorphic series

This file implements the paper's space `A^ε_{κ,θ}` directly at coefficient level.  Its
elements are polynomial-growth shifted q-series satisfying the weight-`κ` Fricke law.  The
translation law and holomorphy are consequences of the shifted-series construction rather than
additional fields.
-/

namespace MeyerProblem

noncomputable section

open Complex Set

/-- The level-four Fricke involution `z ↦ -1 / (4z)` on the upper half-plane. -/
def W4 (z : UpperHalfPlane) : UpperHalfPlane :=
  Gaussian.fourierParameter z

@[simp]
theorem W4_coe (z : UpperHalfPlane) :
    (W4 z : ℂ) = (-z : ℂ)⁻¹ / 4 :=
  rfl

@[simp]
theorem W4_involutive (z : UpperHalfPlane) : W4 (W4 z) = z :=
  Gaussian.fourierParameter_involutive z

@[simp]
theorem upperToRightHalfPlane_W4 (z : UpperHalfPlane) :
    upperToRightHalfPlane (W4 z) = (upperToRightHalfPlane z)⁻¹ := by
  simp only [W4, upperToRightHalfPlane, Gaussian.fourierParameter_coe]
  field_simp [z.ne_zero]
  rw [Complex.I_sq]
  norm_num

/-- On the right half-plane, the selected real power of the inverse is the inverse selected
power. -/
theorem rightHalfPower_inv_mul {w : ℂ} (hw : w ∈ rightHalfPlaneSet) (kappa : ℝ) :
    rightHalfPower w⁻¹ kappa * rightHalfPower w kappa = 1 := by
  have hw0 : w ≠ 0 := rightHalfPlane_ne_zero hw
  have hwinv : w⁻¹ ∈ rightHalfPlaneSet := by
    rw [mem_rightHalfPlaneSet_iff, Complex.inv_re]
    exact div_pos hw (Complex.normSq_pos.mpr hw0)
  rw [rightHalfPower_eq_cpow hwinv, rightHalfPower_eq_cpow hw,
    Complex.inv_cpow]
  exact inv_mul_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hw0))
  rw [Ne, Complex.arg_eq_pi_iff, not_and_or, not_lt]
  exact Or.inl hw.le

/-- The two branch factors introduced by applying `W4` twice cancel exactly. -/
@[simp]
theorem rightHalfPower_W4_mul (z : UpperHalfPlane) (kappa : ℝ) :
    rightHalfPower (upperToRightHalfPlane (W4 z)) kappa *
      rightHalfPower (upperToRightHalfPlane z) kappa = 1 := by
  rw [upperToRightHalfPlane_W4]
  exact rightHalfPower_inv_mul (upperToRightHalfPlane_mem z) kappa

namespace ShiftedQSeries

/-- Absolute convergence of a polynomial-growth shifted q-series for an arbitrary real shift.
The nonnegative-shift theorem suffices after extracting the shift as a constant exponential. -/
theorem summable_term_real {a : ℕ → ℂ} (ha : PolynomialGrowth a)
    (theta : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun n : ℕ ↦ term a theta n z) := by
  have hzero := summable_term ha (theta := 0) (by positivity) hz
  have hfun : (fun n : ℕ ↦ term a theta n z) =
      fun n : ℕ ↦
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta * z) * term a 0 n z := by
    funext n
    unfold term
    rw [show
      2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) + theta) * z =
        2 * (Real.pi : ℂ) * Complex.I * theta * z +
          2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) + 0) * z by
        push_cast
        ring,
      Complex.exp_add]
    simp only [ofReal_zero, add_zero]
    ring
  rw [hfun]
  exact hzero.mul_left _

/-- A real shift can be extracted from the series as a nonvanishing exponential factor. -/
theorem sum_eq_exp_mul_sum_zero (a : ℕ → ℂ) (theta : ℝ) (z : ℂ) :
    sum a theta z =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta * z) * sum a 0 z := by
  rw [sum, sum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold term
  rw [show
    2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) + theta) * z =
      2 * (Real.pi : ℂ) * Complex.I * theta * z +
        2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) + 0) * z by
      push_cast
      ring,
    Complex.exp_add]
  simp only [ofReal_zero, add_zero]
  ring

/-- Holomorphy of a polynomial-growth shifted series for an arbitrary real shift. -/
theorem differentiableOn_sum_real (a : PolynomialGrowthSequence) (theta : ℝ) :
    DifferentiableOn ℂ (sum a theta) UpperHalfPlane.upperHalfPlaneSet := by
  have hfun : sum a theta = fun z : ℂ ↦
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta * z) * sum a 0 z := by
    funext z
    exact sum_eq_exp_mul_sum_zero a theta z
  rw [hfun]
  have hexp : DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta * z))
      UpperHalfPlane.upperHalfPlaneSet := by
    fun_prop
  exact hexp.mul (differentiableOn_sum a.growth (by positivity))

/-- Addition of polynomial-growth coefficient sequences is evaluated termwise for every real
shift. -/
theorem sum_coeff_add_real (a b : PolynomialGrowthSequence) (theta : ℝ)
    {z : ℂ} (hz : 0 < z.im) :
    sum (a + b) theta z = sum a theta z + sum b theta z := by
  have ha := summable_term_real a.growth theta hz
  have hb := summable_term_real b.growth theta hz
  rw [sum, sum, sum, ← ha.tsum_add hb]
  apply tsum_congr
  intro n
  change term (fun m ↦ a.val m + b.val m) theta n z = _
  simp only [term]
  ring

end ShiftedQSeries

/-- The Fricke equation imposed on one polynomial-growth coefficient sequence. -/
def AutomorphicSeriesFrickeCondition (kappa theta : ℝ) (epsilon : ℂ)
    (a : PolynomialGrowthSequence) : Prop :=
  ∀ z : UpperHalfPlane,
    ShiftedQSeries.onUpperHalfPlane a theta (W4 z) =
      epsilon * rightHalfPower (upperToRightHalfPlane z) kappa *
        ShiftedQSeries.onUpperHalfPlane a theta z

/-- Polynomial-growth shifted q-series satisfying the weight-`kappa`, sign-`epsilon` Fricke
equation, represented as a coefficient submodule. -/
def automorphicSeriesSubmodule (kappa theta : ℝ) (epsilon : ℂ) :
    Submodule ℂ PolynomialGrowthSequence where
  carrier := {a | AutomorphicSeriesFrickeCondition kappa theta epsilon a}
  zero_mem' := by
    intro z
    simp [ShiftedQSeries.onUpperHalfPlane]
  add_mem' := by
    intro a b ha hb z
    have ha_z := ha z
    have hb_z := hb z
    change ShiftedQSeries.sum a theta (W4 z : ℂ) =
      epsilon * rightHalfPower (upperToRightHalfPlane z) kappa *
        ShiftedQSeries.sum a theta (z : ℂ) at ha_z
    change ShiftedQSeries.sum b theta (W4 z : ℂ) =
      epsilon * rightHalfPower (upperToRightHalfPlane z) kappa *
        ShiftedQSeries.sum b theta (z : ℂ) at hb_z
    change ShiftedQSeries.sum (a + b) theta (W4 z : ℂ) =
      epsilon * rightHalfPower (upperToRightHalfPlane z) kappa *
        ShiftedQSeries.sum (a + b) theta (z : ℂ)
    rw [ShiftedQSeries.sum_coeff_add_real a b theta (W4 z).im_pos,
      ShiftedQSeries.sum_coeff_add_real a b theta z.im_pos, ha_z, hb_z]
    ring
  smul_mem' := by
    intro c a ha z
    have ha_z := ha z
    change ShiftedQSeries.sum a theta (W4 z : ℂ) =
      epsilon * rightHalfPower (upperToRightHalfPlane z) kappa *
        ShiftedQSeries.sum a theta (z : ℂ) at ha_z
    change ShiftedQSeries.sum (c • a) theta (W4 z : ℂ) =
      epsilon * rightHalfPower (upperToRightHalfPlane z) kappa *
        ShiftedQSeries.sum (c • a) theta (z : ℂ)
    rw [ShiftedQSeries.sum_coeff_smul c a theta,
      ShiftedQSeries.sum_coeff_smul c a theta, ha_z]
    simp only [smul_eq_mul]
    ring

@[simp]
theorem mem_automorphicSeriesSubmodule {kappa theta : ℝ} {epsilon : ℂ}
    {a : PolynomialGrowthSequence} :
    a ∈ automorphicSeriesSubmodule kappa theta epsilon ↔
      AutomorphicSeriesFrickeCondition kappa theta epsilon a :=
  Iff.rfl

/-- The paper's space `A^ε_{κ,θ}`.  The underlying data is only the coefficient sequence;
its function, holomorphy, and translation law are derived. -/
abbrev AutomorphicSeries (kappa theta : ℝ) (epsilon : ℂ) :=
  ↑(automorphicSeriesSubmodule kappa theta epsilon)

namespace AutomorphicSeries

variable {kappa theta : ℝ} {epsilon : ℂ}

/-- The polynomial-growth coefficients of an automorphic series. -/
def coeff (f : AutomorphicSeries kappa theta epsilon) : ℕ → ℂ :=
  f.1

@[simp]
theorem coeff_apply (f : AutomorphicSeries kappa theta epsilon) (n : ℕ) :
    coeff f n = f.1.val n :=
  rfl

/-- Polynomial growth is carried by the coefficient-level representation. -/
theorem coeff_polynomialGrowth (f : AutomorphicSeries kappa theta epsilon) :
    PolynomialGrowth (coeff f) :=
  f.1.property

/-- The associated holomorphic function on the upper half-plane. -/
def toFun (f : AutomorphicSeries kappa theta epsilon) : UpperHalfPlane → ℂ :=
  ShiftedQSeries.onUpperHalfPlane f.1 theta

@[simp]
theorem toFun_apply (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    toFun f z = ShiftedQSeries.sum (coeff f) theta (z : ℂ) :=
  rfl

/-- The complex function whose restriction to the upper half-plane is `toFun`. -/
def toComplexFun (f : AutomorphicSeries kappa theta epsilon) : ℂ → ℂ :=
  ShiftedQSeries.sum (coeff f) theta

@[simp]
theorem toComplexFun_coe (f : AutomorphicSeries kappa theta epsilon)
    (z : UpperHalfPlane) :
    toComplexFun f (z : ℂ) = toFun f z :=
  rfl

/-- The defining Fricke transformation law. -/
@[simp]
theorem fricke (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    toFun f (W4 z) =
      epsilon * rightHalfPower (upperToRightHalfPlane z) kappa * toFun f z :=
  f.2 z

/-- Translation by one has the phase prescribed by the shift `theta`. -/
@[simp]
theorem translate_one (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    toFun f ((1 : ℝ) +ᵥ z) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta) * toFun f z := by
  change ShiftedQSeries.sum (coeff f) theta ((1 : ℂ) + (z : ℂ)) =
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta) *
      ShiftedQSeries.sum (coeff f) theta (z : ℂ)
  rw [add_comm, ShiftedQSeries.sum_add_one]

/-- Holomorphy of the associated shifted q-series on the upper half-plane. -/
theorem differentiableOn_toComplexFun (f : AutomorphicSeries kappa theta epsilon) :
    DifferentiableOn ℂ (toComplexFun f) UpperHalfPlane.upperHalfPlaneSet :=
  ShiftedQSeries.differentiableOn_sum_real f.1 theta

/-- Equality of automorphic series is coefficientwise. -/
@[ext]
theorem ext {f g : AutomorphicSeries kappa theta epsilon}
    (h : ∀ n : ℕ, coeff f n = coeff g n) : f = g := by
  apply Subtype.ext
  apply Subtype.ext
  funext n
  exact h n

/-- The coefficient map is injective by construction. -/
theorem coeff_injective :
    Function.Injective (coeff : AutomorphicSeries kappa theta epsilon → ℕ → ℂ) := by
  intro f g h
  apply ext
  exact congrFun h

@[simp]
theorem coeff_zero (n : ℕ) :
    coeff (0 : AutomorphicSeries kappa theta epsilon) n = 0 :=
  rfl

@[simp]
theorem coeff_add (f g : AutomorphicSeries kappa theta epsilon) (n : ℕ) :
    coeff (f + g) n = coeff f n + coeff g n :=
  rfl

@[simp]
theorem coeff_smul (c : ℂ) (f : AutomorphicSeries kappa theta epsilon) (n : ℕ) :
    coeff (c • f) n = c * coeff f n :=
  rfl

@[simp]
theorem toFun_zero (z : UpperHalfPlane) :
    toFun (0 : AutomorphicSeries kappa theta epsilon) z = 0 := by
  simp [toFun, ShiftedQSeries.onUpperHalfPlane]

@[simp]
theorem toFun_add (f g : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    toFun (f + g) z = toFun f z + toFun g z := by
  change ShiftedQSeries.sum (f.1 + g.1) theta (z : ℂ) =
    ShiftedQSeries.sum f.1 theta (z : ℂ) +
      ShiftedQSeries.sum g.1 theta (z : ℂ)
  exact ShiftedQSeries.sum_coeff_add_real f.1 g.1 theta z.im_pos

@[simp]
theorem toFun_smul (c : ℂ) (f : AutomorphicSeries kappa theta epsilon)
    (z : UpperHalfPlane) :
    toFun (c • f) z = c * toFun f z := by
  change ShiftedQSeries.sum (c • f.1) theta (z : ℂ) =
    c * ShiftedQSeries.sum f.1 theta (z : ℂ)
  simpa only [smul_eq_mul] using
    ShiftedQSeries.sum_coeff_smul c f.1 theta (z : ℂ)

/-- The coefficient representation as an injective linear map. -/
def coeffLinearMap :
    AutomorphicSeries kappa theta epsilon →ₗ[ℂ] (ℕ → ℂ) where
  toFun := coeff
  map_add' f g := by
    funext n
    exact coeff_add f g n
  map_smul' c f := by
    funext n
    exact coeff_smul c f n

@[simp]
theorem coeffLinearMap_apply (f : AutomorphicSeries kappa theta epsilon) :
    coeffLinearMap f = coeff f :=
  rfl

theorem coeffLinearMap_injective :
    Function.Injective (coeffLinearMap :
      AutomorphicSeries kappa theta epsilon → ℕ → ℂ) :=
  coeff_injective

/-- Taking the associated upper-half-plane function is complex-linear. -/
def toFunLinearMap :
    AutomorphicSeries kappa theta epsilon →ₗ[ℂ] (UpperHalfPlane → ℂ) where
  toFun := toFun
  map_add' f g := by
    funext z
    exact toFun_add f g z
  map_smul' c f := by
    funext z
    exact toFun_smul c f z

@[simp]
theorem toFunLinearMap_apply (f : AutomorphicSeries kappa theta epsilon)
    (z : UpperHalfPlane) :
    toFunLinearMap f z = toFun f z :=
  rfl

/-- Shifted q-series coefficient uniqueness makes the associated-function map injective. -/
theorem toFun_injective :
    Function.Injective (toFun :
      AutomorphicSeries kappa theta epsilon → UpperHalfPlane → ℂ) := by
  intro f g h
  apply Subtype.ext
  apply ShiftedQSeries.onUpperHalfPlane_injective theta
  exact h

theorem toFunLinearMap_injective :
    Function.Injective (toFunLinearMap :
      AutomorphicSeries kappa theta epsilon → UpperHalfPlane → ℂ) :=
  toFun_injective

/-- Applying the Fricke equation twice forces the expected scalar consistency at every point. -/
theorem fricke_twice (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    toFun f z = epsilon ^ 2 * toFun f z := by
  calc
    toFun f z = toFun f (W4 (W4 z)) := by rw [W4_involutive]
    _ = epsilon * rightHalfPower (upperToRightHalfPlane (W4 z)) kappa *
        toFun f (W4 z) := fricke f (W4 z)
    _ = epsilon * rightHalfPower (upperToRightHalfPlane (W4 z)) kappa *
        (epsilon * rightHalfPower (upperToRightHalfPlane z) kappa * toFun f z) := by
      rw [fricke]
    _ = epsilon ^ 2 *
        (rightHalfPower (upperToRightHalfPlane (W4 z)) kappa *
          rightHalfPower (upperToRightHalfPlane z) kappa) * toFun f z := by ring
    _ = epsilon ^ 2 * toFun f z := by rw [rightHalfPower_W4_mul]; ring

/-- Pointwise form of the required `epsilon ^ 2 = 1` consistency.  It remains meaningful for the
zero series even when `epsilon` is not restricted to a sign. -/
theorem epsilon_square_consistency (f : AutomorphicSeries kappa theta epsilon)
    (z : UpperHalfPlane) :
    (epsilon ^ 2 - 1) * toFun f z = 0 := by
  calc
    (epsilon ^ 2 - 1) * toFun f z =
        epsilon ^ 2 * toFun f z - toFun f z := by ring
    _ = 0 := sub_eq_zero.mpr (fricke_twice f z).symm

/-- A series nonzero at one point can only belong to a space with `epsilon ^ 2 = 1`. -/
theorem epsilon_sq_eq_one_of_toFun_ne_zero
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane)
    (hz : toFun f z ≠ 0) :
    epsilon ^ 2 = 1 := by
  rcases mul_eq_zero.mp (epsilon_square_consistency f z) with h | h
  · exact sub_eq_zero.mp h
  · exact (hz h).elim

/-- Every nonzero series forces the unrestricted complex parameter `epsilon` to be a sign. -/
theorem epsilon_sq_eq_one_of_ne_zero
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    epsilon ^ 2 = 1 := by
  by_contra hsign
  have hfactor : epsilon ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hsign
  apply hf
  apply toFun_injective
  funext z
  have hz : toFun f z = 0 :=
    (mul_eq_zero.mp (epsilon_square_consistency f z)).resolve_left hfactor
  rw [hz, toFun_zero]

end AutomorphicSeries

end

end MeyerProblem
