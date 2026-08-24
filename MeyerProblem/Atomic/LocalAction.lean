import MeyerProblem.Atomic.Data
import MeyerProblem.Atomic.ShiftedRoots
import Mathlib.Analysis.Distribution.TestFunction

/-!
# The local action of unrestricted shifted atomic data

Arbitrary coefficient sequences need not define a sum on Schwartz space.  They do, however, act
on compactly supported test functions: only finitely many shifted roots meet the test support.
This file makes that finite interpretation explicit with `finsum`.  No infinite-series or
temperedness assertion is made here.
-/

namespace MeyerProblem

noncomputable section

open Function Set TopologicalSpace
open scoped BigOperators ContDiff Distributions

/-- Smooth compactly supported complex-valued functions on the real line. -/
abbrev ShiftedAtomicTestFunction := TestFunction (⊤ : Opens ℝ) ℂ ⊤

namespace RawShiftedAtomicData

variable {theta : ℝ}

/-- Coefficients on the positive branch. -/
def pos (a : RawShiftedAtomicData theta) : ℕ → ℂ :=
  a.1

/-- Coefficients on the negative branch. -/
def neg (a : RawShiftedAtomicData theta) : ℕ → ℂ :=
  a.2

/-- Select the coefficient belonging to a signed root. -/
def signedCoeff (a : RawShiftedAtomicData theta) (s : RootSign) (n : ℕ) : ℂ :=
  match s with
  | .positive => a.1 n
  | .negative => a.2 n

@[simp]
theorem signedCoeff_positive (a : RawShiftedAtomicData theta) (n : ℕ) :
    signedCoeff a .positive n = a.1 n :=
  rfl

@[simp]
theorem signedCoeff_negative (a : RawShiftedAtomicData theta) (n : ℕ) :
    signedCoeff a .negative n = a.2 n :=
  rfl

@[simp]
theorem signedCoeff_zero (s : RootSign) (n : ℕ) :
    signedCoeff (0 : RawShiftedAtomicData theta) s n = 0 := by
  cases s <;> rfl

@[simp]
theorem signedCoeff_add (a b : RawShiftedAtomicData theta) (s : RootSign) (n : ℕ) :
    signedCoeff (a + b) s n = signedCoeff a s n + signedCoeff b s n := by
  cases s <;> rfl

@[simp]
theorem signedCoeff_smul (c : ℂ) (a : RawShiftedAtomicData theta)
    (s : RootSign) (n : ℕ) :
    signedCoeff (c • a) s n = c * signedCoeff a s n := by
  cases s <;> rfl

/-- Reflection swaps the two unrestricted coefficient sequences. -/
def reflect : RawShiftedAtomicData theta →ₗ[ℂ] RawShiftedAtomicData theta where
  toFun a := (a.2, a.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Package an unrestricted sequence as even raw data. -/
def ofEven : (ℕ → ℂ) →ₗ[ℂ] RawShiftedAtomicData theta where
  toFun u := (u, u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Package an unrestricted sequence as odd raw data. -/
def ofOdd : (ℕ → ℂ) →ₗ[ℂ] RawShiftedAtomicData theta where
  toFun u := (u, -u)
  map_add' := by
    intro u v
    ext <;> simp [add_comm]
  map_smul' := by
    intro c u
    ext <;> simp

@[simp]
theorem ofEven_apply (u : ℕ → ℂ) : (ofEven u : RawShiftedAtomicData theta) = (u, u) :=
  rfl

@[simp]
theorem ofOdd_apply (u : ℕ → ℂ) : (ofOdd u : RawShiftedAtomicData theta) = (u, -u) :=
  rfl

@[simp]
theorem reflect_apply (a : RawShiftedAtomicData theta) : reflect a = (a.2, a.1) :=
  rfl

@[simp]
theorem signedCoeff_reflect (a : RawShiftedAtomicData theta) (s : RootSign) (n : ℕ) :
    signedCoeff (reflect a) s n = signedCoeff a s.negate n := by
  cases s <;> rfl

@[simp]
theorem reflect_involutive (a : RawShiftedAtomicData theta) : reflect (reflect a) = a := by
  ext <;> rfl

@[simp]
theorem reflect_ofEven (u : ℕ → ℂ) : reflect (ofEven u : RawShiftedAtomicData theta) = ofEven u :=
  rfl

@[simp]
theorem reflect_ofOdd (u : ℕ → ℂ) :
    reflect (ofOdd u : RawShiftedAtomicData theta) = -ofOdd u := by
  ext <;> simp [ofOdd, reflect]

end RawShiftedAtomicData

namespace ShiftedAtomicTestFunction

/-- Regard a compactly supported smooth test as a Schwartz function. -/
def toSchwartzMap (phi : ShiftedAtomicTestFunction) : SchwartzMap ℝ ℂ :=
  phi.hasCompactSupport.toSchwartzMap phi.contDiff

@[simp]
theorem toSchwartzMap_apply (phi : ShiftedAtomicTestFunction) (x : ℝ) :
    toSchwartzMap phi x = phi x :=
  rfl

theorem toSchwartzMap_injective : Function.Injective toSchwartzMap := by
  intro phi psi h
  apply TestFunction.ext
  intro x
  exact congrArg (fun f : SchwartzMap ℝ ℂ => f x) h

/-- Reflect a test function through the origin. -/
def reflect (phi : ShiftedAtomicTestFunction) : ShiftedAtomicTestFunction where
  toFun := fun x => phi (-x)
  contDiff' := phi.contDiff.comp (by fun_prop)
  hasCompactSupport' := by
    simpa only [neg_one_smul] using
      phi.hasCompactSupport.comp_smul (c := (-1 : ℝ)) (by norm_num)
  tsupport_subset' := subset_univ _

@[simp]
theorem reflect_apply (phi : ShiftedAtomicTestFunction) (x : ℝ) : reflect phi x = phi (-x) :=
  rfl

@[simp]
theorem reflect_reflect (phi : ShiftedAtomicTestFunction) : reflect (reflect phi) = phi := by
  ext x
  simp

@[simp]
theorem reflect_zero : reflect (0 : ShiftedAtomicTestFunction) = 0 := by
  ext x
  simp

@[simp]
theorem reflect_add (phi psi : ShiftedAtomicTestFunction) :
    reflect (phi + psi) = reflect phi + reflect psi := by
  ext x
  rfl

@[simp]
theorem reflect_smul (c : ℂ) (phi : ShiftedAtomicTestFunction) :
    reflect (c • phi) = c • reflect phi := by
  ext x
  rfl

end ShiftedAtomicTestFunction

/-- Values of a test function along one signed branch. -/
def signedTestEvaluation (theta : ℝ) (s : RootSign) (phi : ShiftedAtomicTestFunction) : ℕ → ℂ :=
  fun n => phi (signedShiftedRadius theta s n)

@[simp]
theorem signedTestEvaluation_apply (theta : ℝ) (s : RootSign)
    (phi : ShiftedAtomicTestFunction) (n : ℕ) :
    signedTestEvaluation theta s phi n = phi (signedShiftedRadius theta s n) :=
  rfl

/-- Compact support makes the evaluations along each signed branch finitely supported. -/
theorem signedTestEvaluation_support_finite {theta : ℝ} (htheta : 0 ≤ theta)
    (s : RootSign) (phi : ShiftedAtomicTestFunction) :
    (Function.support (signedTestEvaluation theta s phi)).Finite := by
  have hvalues :
      (shiftedRootSet theta ∩ tsupport (phi : ℝ → ℂ)).Finite :=
    shiftedRootSet_inter_compact_finite htheta phi.hasCompactSupport
  have hpreimage :
      ((signedShiftedRadius theta s) ⁻¹'
        (shiftedRootSet theta ∩ tsupport (phi : ℝ → ℂ))).Finite :=
    hvalues.preimage (signedShiftedRadius_injective_fixedSign htheta s).injOn
  apply hpreimage.subset
  intro n hn
  exact ⟨signedShiftedRadius_mem_shiftedRootSet theta s n,
    subset_tsupport (phi : ℝ → ℂ) hn⟩

theorem coefficient_mul_signedTestEvaluation_support_finite {theta : ℝ}
    (htheta : 0 ≤ theta) (u : ℕ → ℂ) (s : RootSign)
    (phi : ShiftedAtomicTestFunction) :
    (Function.support fun n => u n * phi (signedShiftedRadius theta s n)).Finite := by
  apply (signedTestEvaluation_support_finite htheta s phi).subset
  intro n hn heval
  have heval' : phi (signedShiftedRadius theta s n) = 0 := heval
  apply hn
  simp [heval']

/-- A coefficient-weighted signed test evaluation. -/
def rawSignedLocalSummand {theta : ℝ} (a : RawShiftedAtomicData theta)
    (s : RootSign) (phi : ShiftedAtomicTestFunction) : ℕ → ℂ :=
  fun n => RawShiftedAtomicData.signedCoeff a s n * signedTestEvaluation theta s phi n

@[simp]
theorem rawSignedLocalSummand_apply {theta : ℝ} (a : RawShiftedAtomicData theta)
    (s : RootSign) (phi : ShiftedAtomicTestFunction) (n : ℕ) :
    rawSignedLocalSummand a s phi n =
      RawShiftedAtomicData.signedCoeff a s n * phi (signedShiftedRadius theta s n) :=
  rfl

/-- Multiplication by arbitrary coefficients cannot enlarge the finite evaluation support. -/
theorem rawSignedLocalSummand_support_finite {theta : ℝ} (htheta : 0 ≤ theta)
    (a : RawShiftedAtomicData theta) (s : RootSign) (phi : ShiftedAtomicTestFunction) :
    (Function.support (rawSignedLocalSummand a s phi)).Finite := by
  apply (signedTestEvaluation_support_finite htheta s phi).subset
  intro n hn heval
  have heval' : phi (signedShiftedRadius theta s n) = 0 := heval
  apply hn
  simp [rawSignedLocalSummand, heval']

/-- The finite local pairing over one signed branch. -/
def rawSignedLocalPairing {theta : ℝ} (a : RawShiftedAtomicData theta)
    (s : RootSign) (phi : ShiftedAtomicTestFunction) : ℂ :=
  ∑ᶠ n, rawSignedLocalSummand a s phi n

/-- Explicit evaluation formula for one signed branch. -/
theorem rawSignedLocalPairing_evaluation {theta : ℝ} (a : RawShiftedAtomicData theta)
    (s : RootSign) (phi : ShiftedAtomicTestFunction) :
    rawSignedLocalPairing a s phi =
      ∑ᶠ n, RawShiftedAtomicData.signedCoeff a s n *
        phi (signedShiftedRadius theta s n) :=
  rfl

/-- The finite local action of unrestricted data on a compactly supported smooth test. -/
def rawLocalPairing {theta : ℝ} (a : RawShiftedAtomicData theta)
    (phi : ShiftedAtomicTestFunction) : ℂ :=
  rawSignedLocalPairing a .positive phi + rawSignedLocalPairing a .negative phi

@[simp]
theorem rawSignedLocalPairing_zero_data {theta : ℝ} (s : RootSign)
    (phi : ShiftedAtomicTestFunction) :
    rawSignedLocalPairing (0 : RawShiftedAtomicData theta) s phi = 0 := by
  simp [rawSignedLocalPairing, rawSignedLocalSummand]

@[simp]
theorem rawLocalPairing_zero_data {theta : ℝ} (phi : ShiftedAtomicTestFunction) :
    rawLocalPairing (0 : RawShiftedAtomicData theta) phi = 0 := by
  simp [rawLocalPairing]

/-- Explicit positive/negative-branch evaluation formula. -/
theorem rawLocalPairing_evaluation {theta : ℝ} (a : RawShiftedAtomicData theta)
    (phi : ShiftedAtomicTestFunction) :
    rawLocalPairing a phi =
      (∑ᶠ n, a.1 n * phi (shiftedRadius theta n)) +
        ∑ᶠ n, a.2 n * phi (-shiftedRadius theta n) :=
  rfl

/-- The signed `finsum` is literally a finite sum over its coefficient-weighted support. -/
theorem rawSignedLocalPairing_eq_sum {theta : ℝ} (htheta : 0 ≤ theta)
    (a : RawShiftedAtomicData theta) (s : RootSign) (phi : ShiftedAtomicTestFunction) :
    rawSignedLocalPairing a s phi =
      ∑ n ∈ (rawSignedLocalSummand_support_finite htheta a s phi).toFinset,
        RawShiftedAtomicData.signedCoeff a s n * phi (signedShiftedRadius theta s n) := by
  exact finsum_eq_sum _ (rawSignedLocalSummand_support_finite htheta a s phi)

theorem rawSignedLocalPairing_add_data {theta : ℝ} (htheta : 0 ≤ theta)
    (a b : RawShiftedAtomicData theta) (s : RootSign) (phi : ShiftedAtomicTestFunction) :
    rawSignedLocalPairing (a + b) s phi =
      rawSignedLocalPairing a s phi + rawSignedLocalPairing b s phi := by
  calc
    rawSignedLocalPairing (a + b) s phi =
        ∑ᶠ n, (rawSignedLocalSummand a s phi n + rawSignedLocalSummand b s phi n) := by
      apply finsum_congr
      intro n
      simp [rawSignedLocalSummand, add_mul]
    _ = rawSignedLocalPairing a s phi + rawSignedLocalPairing b s phi :=
      finsum_add_distrib (rawSignedLocalSummand_support_finite htheta a s phi)
        (rawSignedLocalSummand_support_finite htheta b s phi)

theorem rawSignedLocalPairing_smul_data {theta : ℝ} (c : ℂ)
    (a : RawShiftedAtomicData theta) (s : RootSign) (phi : ShiftedAtomicTestFunction) :
    rawSignedLocalPairing (c • a) s phi = c • rawSignedLocalPairing a s phi := by
  calc
    rawSignedLocalPairing (c • a) s phi =
        ∑ᶠ n, c • rawSignedLocalSummand a s phi n := by
      apply finsum_congr
      intro n
      simp [rawSignedLocalSummand, mul_assoc]
    _ = c • rawSignedLocalPairing a s phi :=
      (smul_finsum c (rawSignedLocalSummand a s phi)).symm

theorem rawLocalPairing_add_data {theta : ℝ} (htheta : 0 ≤ theta)
    (a b : RawShiftedAtomicData theta) (phi : ShiftedAtomicTestFunction) :
    rawLocalPairing (a + b) phi = rawLocalPairing a phi + rawLocalPairing b phi := by
  simp only [rawLocalPairing, rawSignedLocalPairing_add_data htheta]
  abel

theorem rawLocalPairing_smul_data {theta : ℝ} (c : ℂ)
    (a : RawShiftedAtomicData theta) (phi : ShiftedAtomicTestFunction) :
    rawLocalPairing (c • a) phi = c • rawLocalPairing a phi := by
  simp only [rawLocalPairing, rawSignedLocalPairing_smul_data, smul_add]

/-- For a fixed compactly supported test, local pairing is complex-linear in arbitrary raw data. -/
def rawLocalAction (theta : ℝ) (htheta : 0 ≤ theta) (phi : ShiftedAtomicTestFunction) :
    RawShiftedAtomicData theta →ₗ[ℂ] ℂ where
  toFun := fun a => rawLocalPairing a phi
  map_add' := fun a b => rawLocalPairing_add_data htheta a b phi
  map_smul' := fun c a => rawLocalPairing_smul_data c a phi

@[simp]
theorem rawLocalAction_apply (theta : ℝ) (htheta : 0 ≤ theta)
    (phi : ShiftedAtomicTestFunction) (a : RawShiftedAtomicData theta) :
    rawLocalAction theta htheta phi a = rawLocalPairing a phi :=
  rfl

theorem rawSignedLocalPairing_add_test {theta : ℝ} (htheta : 0 ≤ theta)
    (a : RawShiftedAtomicData theta) (s : RootSign)
    (phi psi : ShiftedAtomicTestFunction) :
    rawSignedLocalPairing a s (phi + psi) =
      rawSignedLocalPairing a s phi + rawSignedLocalPairing a s psi := by
  calc
    rawSignedLocalPairing a s (phi + psi) =
        ∑ᶠ n, (rawSignedLocalSummand a s phi n + rawSignedLocalSummand a s psi n) := by
      apply finsum_congr
      intro n
      simp [rawSignedLocalSummand, mul_add]
    _ = rawSignedLocalPairing a s phi + rawSignedLocalPairing a s psi :=
      finsum_add_distrib (rawSignedLocalSummand_support_finite htheta a s phi)
        (rawSignedLocalSummand_support_finite htheta a s psi)

theorem rawSignedLocalPairing_smul_test {theta : ℝ} (c : ℂ)
    (a : RawShiftedAtomicData theta) (s : RootSign) (phi : ShiftedAtomicTestFunction) :
    rawSignedLocalPairing a s (c • phi) = c • rawSignedLocalPairing a s phi := by
  calc
    rawSignedLocalPairing a s (c • phi) =
        ∑ᶠ n, c • rawSignedLocalSummand a s phi n := by
      apply finsum_congr
      intro n
      simp [rawSignedLocalSummand, mul_left_comm]
    _ = c • rawSignedLocalPairing a s phi :=
      (smul_finsum c (rawSignedLocalSummand a s phi)).symm

theorem rawLocalPairing_add_test {theta : ℝ} (htheta : 0 ≤ theta)
    (a : RawShiftedAtomicData theta) (phi psi : ShiftedAtomicTestFunction) :
    rawLocalPairing a (phi + psi) = rawLocalPairing a phi + rawLocalPairing a psi := by
  simp only [rawLocalPairing, rawSignedLocalPairing_add_test htheta]
  abel

theorem rawLocalPairing_smul_test {theta : ℝ} (c : ℂ)
    (a : RawShiftedAtomicData theta) (phi : ShiftedAtomicTestFunction) :
    rawLocalPairing a (c • phi) = c • rawLocalPairing a phi := by
  simp only [rawLocalPairing, rawSignedLocalPairing_smul_test, smul_add]

/-- For fixed raw data, its compact-support action is a complex-linear functional on tests. -/
def rawLocalTestLinearMap (theta : ℝ) (htheta : 0 ≤ theta)
    (a : RawShiftedAtomicData theta) : ShiftedAtomicTestFunction →ₗ[ℂ] ℂ where
  toFun := rawLocalPairing a
  map_add' := rawLocalPairing_add_test htheta a
  map_smul' := fun c phi => rawLocalPairing_smul_test c a phi

@[simp]
theorem rawLocalTestLinearMap_apply (theta : ℝ) (htheta : 0 ≤ theta)
    (a : RawShiftedAtomicData theta) (phi : ShiftedAtomicTestFunction) :
    rawLocalTestLinearMap theta htheta a phi = rawLocalPairing a phi :=
  rfl

/-- Reflection swaps the two signed local sums while reflecting the test function. -/
theorem rawSignedLocalPairing_reflect_data {theta : ℝ} (a : RawShiftedAtomicData theta)
    (s : RootSign) (phi : ShiftedAtomicTestFunction) :
    rawSignedLocalPairing (RawShiftedAtomicData.reflect a) s phi =
      rawSignedLocalPairing a s.negate (ShiftedAtomicTestFunction.reflect phi) := by
  cases s
  · apply finsum_congr
    intro n
    simp [rawSignedLocalSummand, signedTestEvaluation, RawShiftedAtomicData.reflect,
      RawShiftedAtomicData.signedCoeff, signedShiftedRadius]
  · apply finsum_congr
    intro n
    simp [rawSignedLocalSummand, signedTestEvaluation, RawShiftedAtomicData.reflect,
      RawShiftedAtomicData.signedCoeff, signedShiftedRadius]

/-- Coefficient reflection is adjoint to reflection of the compactly supported test. -/
theorem rawLocalPairing_reflect_data {theta : ℝ} (a : RawShiftedAtomicData theta)
    (phi : ShiftedAtomicTestFunction) :
    rawLocalPairing (RawShiftedAtomicData.reflect a) phi =
      rawLocalPairing a (ShiftedAtomicTestFunction.reflect phi) := by
  rw [rawLocalPairing, rawSignedLocalPairing_reflect_data,
    rawSignedLocalPairing_reflect_data]
  simp only [RootSign.negate_positive, RootSign.negate_negative, rawLocalPairing]
  ac_rfl

/-- Even raw data are invariant under reflecting the test function. -/
@[simp]
theorem rawLocalPairing_ofEven_reflect {theta : ℝ} (u : ℕ → ℂ)
    (phi : ShiftedAtomicTestFunction) :
    rawLocalPairing (RawShiftedAtomicData.ofEven u : RawShiftedAtomicData theta)
        (ShiftedAtomicTestFunction.reflect phi) =
      rawLocalPairing (RawShiftedAtomicData.ofEven u : RawShiftedAtomicData theta) phi := by
  calc
    rawLocalPairing (RawShiftedAtomicData.ofEven u : RawShiftedAtomicData theta)
        (ShiftedAtomicTestFunction.reflect phi) =
        rawLocalPairing
          (RawShiftedAtomicData.reflect
            (RawShiftedAtomicData.ofEven u : RawShiftedAtomicData theta)) phi :=
      (rawLocalPairing_reflect_data
        (RawShiftedAtomicData.ofEven u : RawShiftedAtomicData theta) phi).symm
    _ = rawLocalPairing (RawShiftedAtomicData.ofEven u : RawShiftedAtomicData theta) phi := by
      rw [RawShiftedAtomicData.reflect_ofEven]

/-- Odd raw data change sign under reflection of the test function. -/
@[simp]
theorem rawLocalPairing_ofOdd_reflect {theta : ℝ} (htheta : 0 ≤ theta)
    (u : ℕ → ℂ) (phi : ShiftedAtomicTestFunction) :
    rawLocalPairing (RawShiftedAtomicData.ofOdd u : RawShiftedAtomicData theta)
        (ShiftedAtomicTestFunction.reflect phi) =
      -rawLocalPairing (RawShiftedAtomicData.ofOdd u : RawShiftedAtomicData theta) phi := by
  calc
    rawLocalPairing (RawShiftedAtomicData.ofOdd u : RawShiftedAtomicData theta)
        (ShiftedAtomicTestFunction.reflect phi) =
        rawLocalPairing
          (RawShiftedAtomicData.reflect
            (RawShiftedAtomicData.ofOdd u : RawShiftedAtomicData theta)) phi :=
      (rawLocalPairing_reflect_data
        (RawShiftedAtomicData.ofOdd u : RawShiftedAtomicData theta) phi).symm
    _ = rawLocalPairing
        (-(RawShiftedAtomicData.ofOdd u : RawShiftedAtomicData theta)) phi := by
      rw [RawShiftedAtomicData.reflect_ofOdd]
    _ = -rawLocalPairing (RawShiftedAtomicData.ofOdd u : RawShiftedAtomicData theta) phi := by
      exact (rawLocalAction theta htheta phi).map_neg
        (RawShiftedAtomicData.ofOdd u : RawShiftedAtomicData theta)

/-- Fold the two branches of an even action into one finite sum. -/
theorem rawLocalPairing_ofEven {theta : ℝ} (htheta : 0 ≤ theta)
    (u : ℕ → ℂ) (phi : ShiftedAtomicTestFunction) :
    rawLocalPairing (RawShiftedAtomicData.ofEven u : RawShiftedAtomicData theta) phi =
      ∑ᶠ n, u n *
        (phi (shiftedRadius theta n) + phi (-shiftedRadius theta n)) := by
  let f : ℕ → ℂ := fun n => u n * phi (shiftedRadius theta n)
  let g : ℕ → ℂ := fun n => u n * phi (-shiftedRadius theta n)
  have hf : HasFiniteSupport f := by
    change (Function.support f).Finite
    simpa only [f, signedShiftedRadius_positive] using
      coefficient_mul_signedTestEvaluation_support_finite htheta u .positive phi
  have hg : HasFiniteSupport g := by
    change (Function.support g).Finite
    simpa only [g, signedShiftedRadius_negative] using
      coefficient_mul_signedTestEvaluation_support_finite htheta u .negative phi
  rw [rawLocalPairing_evaluation]
  calc
    (∑ᶠ n, u n * phi (shiftedRadius theta n)) +
          ∑ᶠ n, u n * phi (-shiftedRadius theta n) =
        ∑ᶠ n, (f n + g n) := (finsum_add_distrib hf hg).symm
    _ = ∑ᶠ n, u n *
          (phi (shiftedRadius theta n) + phi (-shiftedRadius theta n)) := by
      apply finsum_congr
      intro n
      simp [f, g, mul_add]

/-- Fold the two branches of an odd action into one finite sum. -/
theorem rawLocalPairing_ofOdd {theta : ℝ} (htheta : 0 ≤ theta)
    (u : ℕ → ℂ) (phi : ShiftedAtomicTestFunction) :
    rawLocalPairing (RawShiftedAtomicData.ofOdd u : RawShiftedAtomicData theta) phi =
      ∑ᶠ n, u n *
        (phi (shiftedRadius theta n) - phi (-shiftedRadius theta n)) := by
  let f : ℕ → ℂ := fun n => u n * phi (shiftedRadius theta n)
  let g : ℕ → ℂ := fun n => u n * phi (-shiftedRadius theta n)
  have hf : HasFiniteSupport f := by
    change (Function.support f).Finite
    simpa only [f, signedShiftedRadius_positive] using
      coefficient_mul_signedTestEvaluation_support_finite htheta u .positive phi
  have hg : HasFiniteSupport g := by
    change (Function.support g).Finite
    simpa only [g, signedShiftedRadius_negative] using
      coefficient_mul_signedTestEvaluation_support_finite htheta u .negative phi
  rw [rawLocalPairing_evaluation]
  calc
    (∑ᶠ n, u n * phi (shiftedRadius theta n)) +
          ∑ᶠ n, (-u n) * phi (-shiftedRadius theta n) =
        (∑ᶠ n, f n) - ∑ᶠ n, g n := by
      rw [show (∑ᶠ n, (-u n) * phi (-shiftedRadius theta n)) =
          ∑ᶠ n, -g n by
        apply finsum_congr
        intro n
        simp [g]]
      rw [finsum_neg_distrib]
      rfl
    _ = ∑ᶠ n, (f n - g n) := (finsum_sub_distrib hf hg).symm
    _ = ∑ᶠ n, u n *
          (phi (shiftedRadius theta n) - phi (-shiftedRadius theta n)) := by
      apply finsum_congr
      intro n
      simp [f, g, mul_sub]

/-- Coefficient agreement on the test's nonzero root evaluations suffices for signed agreement. -/
theorem rawSignedLocalPairing_congr_coeff {theta : ℝ}
    (a b : RawShiftedAtomicData theta) (s : RootSign) (phi : ShiftedAtomicTestFunction)
    (h : ∀ n, phi (signedShiftedRadius theta s n) ≠ 0 →
      RawShiftedAtomicData.signedCoeff a s n = RawShiftedAtomicData.signedCoeff b s n) :
    rawSignedLocalPairing a s phi = rawSignedLocalPairing b s phi := by
  apply finsum_congr
  intro n
  by_cases hn : phi (signedShiftedRadius theta s n) = 0
  · simp [rawSignedLocalSummand, hn]
  · rw [rawSignedLocalSummand_apply, rawSignedLocalSummand_apply, h n hn]

/-- Coefficient agreement at all root evaluations seen by a test gives equal local pairings. -/
theorem rawLocalPairing_congr_coeff {theta : ℝ}
    (a b : RawShiftedAtomicData theta) (phi : ShiftedAtomicTestFunction)
    (h : ∀ s n, phi (signedShiftedRadius theta s n) ≠ 0 →
      RawShiftedAtomicData.signedCoeff a s n = RawShiftedAtomicData.signedCoeff b s n) :
    rawLocalPairing a phi = rawLocalPairing b phi := by
  rw [rawLocalPairing, rawLocalPairing]
  congr 1
  · exact rawSignedLocalPairing_congr_coeff a b .positive phi (h .positive)
  · exact rawSignedLocalPairing_congr_coeff a b .negative phi (h .negative)

/-- Tests agreeing on the shifted-root container give the same signed local action. -/
theorem rawSignedLocalPairing_congr_test {theta : ℝ} (a : RawShiftedAtomicData theta)
    (s : RootSign) (phi psi : ShiftedAtomicTestFunction)
    (h : Set.EqOn phi psi (shiftedRootSet theta)) :
    rawSignedLocalPairing a s phi = rawSignedLocalPairing a s psi := by
  apply finsum_congr
  intro n
  rw [rawSignedLocalSummand_apply, rawSignedLocalSummand_apply,
    h (signedShiftedRadius_mem_shiftedRootSet theta s n)]

/-- The unrestricted local action depends on a test only through its values on shifted roots. -/
theorem rawLocalPairing_congr_test {theta : ℝ} (a : RawShiftedAtomicData theta)
    (phi psi : ShiftedAtomicTestFunction) (h : Set.EqOn phi psi (shiftedRootSet theta)) :
    rawLocalPairing a phi = rawLocalPairing a psi := by
  rw [rawLocalPairing, rawLocalPairing,
    rawSignedLocalPairing_congr_test a .positive phi psi h,
    rawSignedLocalPairing_congr_test a .negative phi psi h]

/-- Extensionality for local coefficient functionals under rootwise equality of tests. -/
theorem rawLocalAction_eq_of_test_eqOn {theta : ℝ} (htheta : 0 ≤ theta)
    (phi psi : ShiftedAtomicTestFunction) (h : Set.EqOn phi psi (shiftedRootSet theta)) :
    rawLocalAction theta htheta phi = rawLocalAction theta htheta psi := by
  apply LinearMap.ext
  intro a
  exact rawLocalPairing_congr_test a phi psi h

/-- Extensionality for local test functionals under equality of both coefficient branches. -/
theorem rawLocalTestLinearMap_eq_of_coeff_eq {theta : ℝ} (htheta : 0 ≤ theta)
    {a b : RawShiftedAtomicData theta} (hpos : a.1 = b.1) (hneg : a.2 = b.2) :
    rawLocalTestLinearMap theta htheta a = rawLocalTestLinearMap theta htheta b := by
  have hab : a = b := Prod.ext hpos hneg
  subst b
  rfl

end

end MeyerProblem
