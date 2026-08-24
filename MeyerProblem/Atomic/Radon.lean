import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.ContinuousMap.CompactlySupported
import MeyerProblem.Atomic.Support
import MeyerProblem.Atomic.TemperedGrowth

/-!
# Locally finite shifted atomic complex Radon data

Mathlib's `ComplexMeasure` is a globally finite vector measure, so it is not the correct type for
an infinite Dirac comb whose total variation on `ℝ` may be infinite.  This module therefore uses a
shifted-root-specific atomic object.  Its complex singleton masses are explicit, its total
variation is an honest positive `Measure ℝ`, and integration against compactly supported
continuous functions is the corresponding finite atomic sum.
-/

namespace MeyerProblem

noncomputable section

open Function MeasureTheory Set
open scoped CompactlySupported ENNReal NNReal SchwartzMap

/-- A locally finite complex atomic object indexed by the two shifted-root branches.  Local
finiteness follows from the geometry of `shiftedRootSet`; no global summability is imposed. -/
structure ShiftedAtomicRadonMeasure (theta : ℝ) where
  /-- Masses on the positive shifted-root branch. -/
  pos : ℕ → ℂ
  /-- Masses on the negative shifted-root branch. -/
  neg : ℕ → ℂ

namespace ShiftedAtomicRadonMeasure

variable {theta : ℝ}

@[ext]
theorem ext {μ ν : ShiftedAtomicRadonMeasure theta}
    (hpos : μ.pos = ν.pos) (hneg : μ.neg = ν.neg) : μ = ν := by
  cases μ
  cases ν
  simp_all

/-- Select the mass on one signed branch. -/
def coefficient (μ : ShiftedAtomicRadonMeasure theta) (s : RootSign) (n : ℕ) : ℂ :=
  match s with
  | .positive => μ.pos n
  | .negative => μ.neg n

@[simp]
theorem coefficient_positive (μ : ShiftedAtomicRadonMeasure theta) (n : ℕ) :
    μ.coefficient .positive n = μ.pos n :=
  rfl

@[simp]
theorem coefficient_negative (μ : ShiftedAtomicRadonMeasure theta) (n : ℕ) :
    μ.coefficient .negative n = μ.neg n :=
  rfl

/-- Forget the Radon-facing wrapper and retain the unrestricted coefficient pair. -/
def toRaw (μ : ShiftedAtomicRadonMeasure theta) : RawShiftedAtomicData theta :=
  (μ.pos, μ.neg)

/-- Package unrestricted shifted coefficients as locally finite atomic Radon data. -/
def ofRaw (a : RawShiftedAtomicData theta) : ShiftedAtomicRadonMeasure theta :=
  ⟨a.1, a.2⟩

@[simp]
theorem toRaw_ofRaw (a : RawShiftedAtomicData theta) : (ofRaw a).toRaw = a :=
  rfl

@[simp]
theorem ofRaw_toRaw (μ : ShiftedAtomicRadonMeasure theta) : ofRaw μ.toRaw = μ := by
  cases μ
  rfl

/-- A locally finite shifted atomic Radon object is tempered when its compact-test action extends
continuously to the Schwartz space. -/
def HasTemperedExtension (htheta : 0 ≤ theta)
    (μ : ShiftedAtomicRadonMeasure theta) : Prop :=
  RawShiftedAtomicData.HasTemperedExtension htheta μ.toRaw

/-- Measure-facing form of the reverse growth theorem: a shifted atomic Radon object is tempered
exactly when both signed coefficient branches have polynomial growth. -/
theorem hasTemperedExtension_iff_polynomialGrowth (htheta : 0 < theta)
    (μ : ShiftedAtomicRadonMeasure theta) :
    μ.HasTemperedExtension htheta.le ↔
      PolynomialGrowth μ.pos ∧ PolynomialGrowth μ.neg := by
  exact RawShiftedAtomicData.hasTemperedExtension_iff_polynomialGrowth htheta μ.toRaw

/-- Reflection through the origin swaps the two signed coefficient branches. -/
def reflect (μ : ShiftedAtomicRadonMeasure theta) : ShiftedAtomicRadonMeasure theta :=
  ⟨μ.neg, μ.pos⟩

@[simp]
theorem reflect_pos (μ : ShiftedAtomicRadonMeasure theta) : μ.reflect.pos = μ.neg :=
  rfl

@[simp]
theorem reflect_neg (μ : ShiftedAtomicRadonMeasure theta) : μ.reflect.neg = μ.pos :=
  rfl

@[simp]
theorem coefficient_reflect (μ : ShiftedAtomicRadonMeasure theta)
    (s : RootSign) (n : ℕ) :
    μ.reflect.coefficient s n = μ.coefficient s.negate n := by
  cases s <;> rfl

@[simp]
theorem reflect_reflect (μ : ShiftedAtomicRadonMeasure theta) : μ.reflect.reflect = μ := by
  cases μ
  rfl

/-- The complex mass of a singleton, written as a finite sum over all indices mapping to it.
For positive `theta` there is at most one such index. -/
def singletonMass (μ : ShiftedAtomicRadonMeasure theta) (x : ℝ) : ℂ :=
  ∑ᶠ p : RootSign × ℕ,
    if signedShiftedRadius theta p.1 p.2 = x then μ.coefficient p.1 p.2 else 0

/-- The singleton mass at a signed shifted root is its indexed coefficient. -/
@[simp]
theorem singletonMass_signedShiftedRadius (htheta : 0 < theta)
    (μ : ShiftedAtomicRadonMeasure theta) (s : RootSign) (n : ℕ) :
    μ.singletonMass (signedShiftedRadius theta s n) = μ.coefficient s n := by
  rw [singletonMass, finsum_eq_single _ (s, n)]
  · simp
  · rintro ⟨t, m⟩ hne
    simp only
    rw [ite_eq_right]
    intro hpoints
    exact hne (signedShiftedRadius_injective htheta hpoints)

/-- The indexed singleton masses recover all coefficient data. -/
theorem eq_of_singletonMass_eq (htheta : 0 < theta)
    {μ ν : ShiftedAtomicRadonMeasure theta} (h : μ.singletonMass = ν.singletonMass) :
    μ = ν := by
  apply ext <;> funext n
  · have hn := congrFun h (signedShiftedRadius theta .positive n)
    rw [singletonMass_signedShiftedRadius htheta,
      singletonMass_signedShiftedRadius htheta] at hn
    exact hn
  · have hn := congrFun h (signedShiftedRadius theta .negative n)
    rw [singletonMass_signedShiftedRadius htheta,
      singletonMass_signedShiftedRadius htheta] at hn
    exact hn

/-- A locally finite shifted atomic comb is determined by its singleton masses. -/
theorem singletonMass_injective (htheta : 0 < theta) :
    Function.Injective (singletonMass : ShiftedAtomicRadonMeasure theta → ℝ → ℂ) :=
  fun _μ _ν h => eq_of_singletonMass_eq htheta h

/-- Reflection sends the mass at an indexed root to the mass at the opposite root. -/
theorem singletonMass_reflect_signedShiftedRadius (htheta : 0 < theta)
    (μ : ShiftedAtomicRadonMeasure theta) (s : RootSign) (n : ℕ) :
    μ.reflect.singletonMass (signedShiftedRadius theta s n) =
      μ.singletonMass (-signedShiftedRadius theta s n) := by
  rw [singletonMass_signedShiftedRadius htheta,
    ← signedShiftedRadius_negate, singletonMass_signedShiftedRadius htheta]
  exact coefficient_reflect μ s n

/-- The exact nonzero singleton-mass locus. -/
def support (μ : ShiftedAtomicRadonMeasure theta) : Set ℝ :=
  Function.support μ.singletonMass

theorem singletonMass_eq_zero_of_not_mem_shiftedRootSet
    (μ : ShiftedAtomicRadonMeasure theta) {x : ℝ} (hx : x ∉ shiftedRootSet theta) :
    μ.singletonMass x = 0 := by
  rw [singletonMass, finsum_eq_zero_of_forall_eq_zero]
  rintro ⟨s, n⟩
  rw [ite_eq_right]
  intro hroot
  exact hx ⟨s, n, hroot.symm⟩

/-- Atomic support is contained in the shifted-root container. -/
theorem support_subset_shiftedRootSet (μ : ShiftedAtomicRadonMeasure theta) :
    μ.support ⊆ shiftedRootSet theta := by
  intro x hx
  by_contra hroot
  exact hx (singletonMass_eq_zero_of_not_mem_shiftedRootSet μ hroot)

/-- Membership of an indexed atom in the exact support is equivalent to a nonzero coefficient. -/
theorem signedShiftedRadius_mem_support_iff (htheta : 0 < theta)
    (μ : ShiftedAtomicRadonMeasure theta) (s : RootSign) (n : ℕ) :
    signedShiftedRadius theta s n ∈ μ.support ↔ μ.coefficient s n ≠ 0 := by
  change μ.singletonMass (signedShiftedRadius theta s n) ≠ 0 ↔ _
  rw [singletonMass_signedShiftedRadius htheta]

/-- Exact support characterization by the nonzero indexed atoms; zero coefficients add no support
noise. -/
theorem support_eq_nonzero_atoms (htheta : 0 < theta)
    (μ : ShiftedAtomicRadonMeasure theta) :
    μ.support =
      {x | ∃ s n, x = signedShiftedRadius theta s n ∧ μ.coefficient s n ≠ 0} := by
  ext x
  constructor
  · intro hx
    rcases μ.support_subset_shiftedRootSet hx with ⟨s, n, hroot⟩
    refine ⟨s, n, hroot, ?_⟩
    subst x
    exact (signedShiftedRadius_mem_support_iff htheta μ s n).1 hx
  · rintro ⟨s, n, rfl, hcoeff⟩
    exact (signedShiftedRadius_mem_support_iff htheta μ s n).2 hcoeff

/-- Atomic support meets every compact set in only finitely many points. -/
theorem support_inter_compact_finite (htheta : 0 ≤ theta)
    (μ : ShiftedAtomicRadonMeasure theta) {K : Set ℝ} (hK : IsCompact K) :
    (μ.support ∩ K).Finite :=
  (shiftedRootSet_inter_compact_finite htheta hK).subset
    (inter_subset_inter_left K μ.support_subset_shiftedRootSet)

/-- Positive atomic variation on one signed branch. -/
def signedVariation (s : RootSign) (u : ℕ → ℂ) : Measure ℝ :=
  Measure.sum fun n => ‖u n‖₊ • Measure.dirac (signedShiftedRadius theta s n)

/-- The total variation measure `Σ ‖aₙ‖ δ_{rₙ} + Σ ‖bₙ‖ δ_{-rₙ}`.  This is a genuine
mathlib measure and is allowed to have infinite mass on all of `ℝ`. -/
def totalVariation (μ : ShiftedAtomicRadonMeasure theta) : Measure ℝ :=
  signedVariation (theta := theta) .positive μ.pos +
    signedVariation (theta := theta) .negative μ.neg

/-- One signed variation branch assigns the coefficient norm to its indexed singleton and zero to
singletons on the opposite branch. -/
theorem signedVariation_singleton (htheta : 0 < theta) (s t : RootSign)
    (u : ℕ → ℂ) (n : ℕ) :
    signedVariation (theta := theta) s u {signedShiftedRadius theta t n} =
      if s = t then (‖u n‖₊ : ℝ≥0∞) else 0 := by
  rw [signedVariation, Measure.sum_apply _ (MeasurableSet.singleton _)]
  by_cases hst : s = t
  · subst t
    rw [ite_eq_left rfl, tsum_eq_single n]
    · simp [Measure.smul_apply]
    · intro m hmn
      have hpoints : signedShiftedRadius theta s m ≠ signedShiftedRadius theta s n := by
        intro h
        exact hmn (signedShiftedRadius_injective_fixedSign htheta.le s h)
      simp [Measure.smul_apply, hpoints]
  · rw [ite_eq_right hst]
    rw [ENNReal.tsum_eq_zero]
    intro m
    have hpoints : signedShiftedRadius theta s m ≠ signedShiftedRadius theta t n := by
      intro h
      have hpairs : (s, m) = (t, n) :=
        signedShiftedRadius_injective htheta (by simpa using h)
      exact hst (congrArg Prod.fst hpairs)
    simp [Measure.smul_apply, hpoints]

/-- The positive total variation of an indexed singleton is the norm of its complex mass. -/
@[simp]
theorem totalVariation_singleton_signedShiftedRadius (htheta : 0 < theta)
    (μ : ShiftedAtomicRadonMeasure theta) (s : RootSign) (n : ℕ) :
    μ.totalVariation {signedShiftedRadius theta s n} =
      (‖μ.coefficient s n‖₊ : ℝ≥0∞) := by
  rw [totalVariation, Measure.add_apply]
  cases s
  · rw [signedVariation_singleton htheta .positive .positive,
      signedVariation_singleton htheta .negative .positive]
    simp
  · rw [signedVariation_singleton htheta .positive .negative,
      signedVariation_singleton htheta .negative .negative]
    simp

/-- On a compact set, only finitely many summands of one variation branch are nonzero. -/
theorem signedVariation_compact_summand_support_finite (htheta : 0 ≤ theta)
    (s : RootSign) (u : ℕ → ℂ) {K : Set ℝ} (hK : IsCompact K) :
    (Function.support fun n =>
      (‖u n‖₊ • Measure.dirac (signedShiftedRadius theta s n)) K).Finite := by
  have hroots : (shiftedRootSet theta ∩ K).Finite :=
    shiftedRootSet_inter_compact_finite htheta hK
  have hpreimage :
      ((signedShiftedRadius theta s) ⁻¹' (shiftedRootSet theta ∩ K)).Finite :=
    hroots.preimage (signedShiftedRadius_injective_fixedSign htheta s).injOn
  apply hpreimage.subset
  intro n hn
  refine ⟨signedShiftedRadius_mem_shiftedRootSet theta s n, ?_⟩
  by_contra hnotmem
  apply hn
  simp [Measure.smul_apply, hK.isClosed.measurableSet, hnotmem]

/-- Each signed variation branch is finite on compact sets. -/
theorem signedVariation_lt_top_of_isCompact (htheta : 0 ≤ theta)
    (s : RootSign) (u : ℕ → ℂ) {K : Set ℝ} (hK : IsCompact K) :
    signedVariation (theta := theta) s u K < ∞ := by
  let hfin := signedVariation_compact_summand_support_finite htheta s u hK
  rw [signedVariation, Measure.sum_apply _ hK.isClosed.measurableSet,
    tsum_eq_finsum hfin, finsum_eq_sum _ hfin]
  exact ENNReal.sum_lt_top.mpr fun n _ => by
    by_cases hnK : signedShiftedRadius theta s n ∈ K <;>
      simp [Measure.smul_apply, hK.isClosed.measurableSet, hnK]

/-- The total variation of shifted atomic data is finite on every compact set. -/
theorem totalVariation_lt_top_of_isCompact (htheta : 0 ≤ theta)
    (μ : ShiftedAtomicRadonMeasure theta) {K : Set ℝ} (hK : IsCompact K) :
    μ.totalVariation K < ∞ := by
  rw [totalVariation, Measure.add_apply]
  exact ENNReal.add_lt_top.mpr
    ⟨signedVariation_lt_top_of_isCompact htheta .positive μ.pos hK,
      signedVariation_lt_top_of_isCompact htheta .negative μ.neg hK⟩

/-- The total variation is a Radon-style measure in the sense that it is finite on compact sets. -/
theorem totalVariation_isFiniteMeasureOnCompacts (htheta : 0 ≤ theta)
    (μ : ShiftedAtomicRadonMeasure theta) : IsFiniteMeasureOnCompacts μ.totalVariation :=
  ⟨fun _K hK => totalVariation_lt_top_of_isCompact htheta μ hK⟩

/-- In particular, the total variation is locally finite. -/
theorem totalVariation_isLocallyFiniteMeasure (htheta : 0 ≤ theta)
    (μ : ShiftedAtomicRadonMeasure theta) : IsLocallyFiniteMeasure μ.totalVariation := by
  let _ := totalVariation_isFiniteMeasureOnCompacts htheta μ
  exact inferInstance

/-- On the real line, local finiteness upgrades the total variation to a regular (Radon) measure. -/
theorem totalVariation_regular (htheta : 0 ≤ theta)
    (μ : ShiftedAtomicRadonMeasure theta) : Measure.Regular μ.totalVariation := by
  let _ := totalVariation_isLocallyFiniteMeasure htheta μ
  exact inferInstance

/-- Reflection of a compactly supported continuous test through the origin. -/
def reflectCompactTest (f : C_c(ℝ, ℂ)) : C_c(ℝ, ℂ) where
  toFun := fun x => f (-x)
  continuous_toFun := f.continuous.comp continuous_neg
  hasCompactSupport' := by
    simpa only [neg_one_smul] using
      f.hasCompactSupport.comp_smul (c := (-1 : ℝ)) (by norm_num)

@[simp]
theorem reflectCompactTest_apply (f : C_c(ℝ, ℂ)) (x : ℝ) :
    reflectCompactTest f x = f (-x) :=
  rfl

@[simp]
theorem reflectCompactTest_reflectCompactTest (f : C_c(ℝ, ℂ)) :
    reflectCompactTest (reflectCompactTest f) = f := by
  ext x
  simp

/-- Compact support makes the evaluations on each signed shifted-root branch finitely supported. -/
theorem compactTestEvaluation_support_finite (htheta : 0 ≤ theta)
    (s : RootSign) (f : C_c(ℝ, ℂ)) :
    (Function.support fun n => f (signedShiftedRadius theta s n)).Finite := by
  have hvalues :
      (shiftedRootSet theta ∩ tsupport (f : ℝ → ℂ)).Finite :=
    shiftedRootSet_inter_compact_finite htheta f.hasCompactSupport
  have hpreimage :
      ((signedShiftedRadius theta s) ⁻¹'
        (shiftedRootSet theta ∩ tsupport (f : ℝ → ℂ))).Finite :=
    hvalues.preimage (signedShiftedRadius_injective_fixedSign htheta s).injOn
  apply hpreimage.subset
  intro n hn
  exact ⟨signedShiftedRadius_mem_shiftedRootSet theta s n,
    subset_tsupport (f : ℝ → ℂ) hn⟩

/-- Multiplying compact-test evaluations by arbitrary coefficients preserves finite support. -/
theorem coefficient_mul_compactTestEvaluation_support_finite (htheta : 0 ≤ theta)
    (μ : ShiftedAtomicRadonMeasure theta) (s : RootSign) (f : C_c(ℝ, ℂ)) :
    (Function.support fun n =>
      μ.coefficient s n * f (signedShiftedRadius theta s n)).Finite := by
  apply (compactTestEvaluation_support_finite htheta s f).subset
  intro n hn heval
  apply hn
  simp [heval]

/-- Integral of a compactly supported continuous test against one signed atomic branch. -/
def signedIntegralCompact (μ : ShiftedAtomicRadonMeasure theta) (s : RootSign)
    (f : C_c(ℝ, ℂ)) : ℂ :=
  ∑ᶠ n, μ.coefficient s n * f (signedShiftedRadius theta s n)

/-- Integral of a compactly supported continuous test against the locally finite complex comb. -/
def integralCompact (μ : ShiftedAtomicRadonMeasure theta) (f : C_c(ℝ, ℂ)) : ℂ :=
  μ.signedIntegralCompact .positive f + μ.signedIntegralCompact .negative f

/-- Every compactly supported continuous test is Bochner integrable against total variation. -/
theorem compactTest_integrable_totalVariation (htheta : 0 ≤ theta)
    (μ : ShiftedAtomicRadonMeasure theta) (f : C_c(ℝ, ℂ)) :
    Integrable f μ.totalVariation := by
  let _ := totalVariation_isFiniteMeasureOnCompacts htheta μ
  exact f.integrable

/-- Explicit positive/negative branch formula for compact-test integration. -/
theorem integralCompact_evaluation (μ : ShiftedAtomicRadonMeasure theta) (f : C_c(ℝ, ℂ)) :
    μ.integralCompact f =
      (∑ᶠ n, μ.pos n * f (shiftedRadius theta n)) +
        ∑ᶠ n, μ.neg n * f (-shiftedRadius theta n) :=
  rfl

/-- A signed compact integral is an ordinary finite sum over its nonzero summands. -/
theorem signedIntegralCompact_eq_sum (htheta : 0 ≤ theta)
    (μ : ShiftedAtomicRadonMeasure theta) (s : RootSign) (f : C_c(ℝ, ℂ)) :
    μ.signedIntegralCompact s f =
      ∑ n ∈ (coefficient_mul_compactTestEvaluation_support_finite htheta μ s f).toFinset,
        μ.coefficient s n * f (signedShiftedRadius theta s n) := by
  exact finsum_eq_sum _
    (coefficient_mul_compactTestEvaluation_support_finite htheta μ s f)

/-- Compact-test integration is additive in the test. -/
theorem signedIntegralCompact_add (htheta : 0 ≤ theta)
    (μ : ShiftedAtomicRadonMeasure theta) (s : RootSign) (f g : C_c(ℝ, ℂ)) :
    μ.signedIntegralCompact s (f + g) =
      μ.signedIntegralCompact s f + μ.signedIntegralCompact s g := by
  calc
    μ.signedIntegralCompact s (f + g) =
        ∑ᶠ n, (μ.coefficient s n * f (signedShiftedRadius theta s n) +
          μ.coefficient s n * g (signedShiftedRadius theta s n)) := by
      apply finsum_congr
      intro n
      simp [mul_add]
    _ = μ.signedIntegralCompact s f + μ.signedIntegralCompact s g :=
      finsum_add_distrib
        (coefficient_mul_compactTestEvaluation_support_finite htheta μ s f)
        (coefficient_mul_compactTestEvaluation_support_finite htheta μ s g)

/-- Compact-test integration commutes with complex scalar multiplication of the test. -/
theorem signedIntegralCompact_smul (μ : ShiftedAtomicRadonMeasure theta)
    (s : RootSign) (c : ℂ) (f : C_c(ℝ, ℂ)) :
    μ.signedIntegralCompact s (c • f) = c * μ.signedIntegralCompact s f := by
  calc
    μ.signedIntegralCompact s (c • f) =
        ∑ᶠ n, c * (μ.coefficient s n * f (signedShiftedRadius theta s n)) := by
      apply finsum_congr
      intro n
      simp [mul_left_comm]
    _ = c * μ.signedIntegralCompact s f := by
      change (∑ᶠ n, c * (μ.coefficient s n * f (signedShiftedRadius theta s n))) =
        c * ∑ᶠ n, μ.coefficient s n * f (signedShiftedRadius theta s n)
      simpa only [smul_eq_mul] using
        (smul_finsum c
          (fun n => μ.coefficient s n * f (signedShiftedRadius theta s n))).symm

theorem integralCompact_add (htheta : 0 ≤ theta)
    (μ : ShiftedAtomicRadonMeasure theta) (f g : C_c(ℝ, ℂ)) :
    μ.integralCompact (f + g) = μ.integralCompact f + μ.integralCompact g := by
  simp only [integralCompact, signedIntegralCompact_add htheta]
  abel

theorem integralCompact_smul (μ : ShiftedAtomicRadonMeasure theta)
    (c : ℂ) (f : C_c(ℝ, ℂ)) :
    μ.integralCompact (c • f) = c * μ.integralCompact f := by
  simp [integralCompact, signedIntegralCompact_smul, mul_add]

/-- Reflecting the coefficient data is adjoint to reflecting the compact test. -/
theorem signedIntegralCompact_reflect_data (μ : ShiftedAtomicRadonMeasure theta)
    (s : RootSign) (f : C_c(ℝ, ℂ)) :
    μ.reflect.signedIntegralCompact s f =
      μ.signedIntegralCompact s.negate (reflectCompactTest f) := by
  cases s <;>
    apply finsum_congr <;>
    intro n <;>
    simp [coefficient, reflect, signedShiftedRadius]

/-- Reflection of atomic data agrees with reflection of compactly supported tests. -/
theorem integralCompact_reflect_data (μ : ShiftedAtomicRadonMeasure theta)
    (f : C_c(ℝ, ℂ)) :
    μ.reflect.integralCompact f = μ.integralCompact (reflectCompactTest f) := by
  rw [integralCompact, signedIntegralCompact_reflect_data,
    signedIntegralCompact_reflect_data]
  simp only [RootSign.negate_positive, RootSign.negate_negative, integralCompact]
  ac_rfl

/-- Package an arbitrary coefficient sequence as an even locally finite complex comb. -/
def ofEven (u : ℕ → ℂ) : ShiftedAtomicRadonMeasure theta :=
  ⟨u, u⟩

/-- Package an arbitrary coefficient sequence as an odd locally finite complex comb. -/
def ofOdd (u : ℕ → ℂ) : ShiftedAtomicRadonMeasure theta :=
  ⟨u, -u⟩

@[simp]
theorem reflect_ofEven (u : ℕ → ℂ) :
    (ofEven u : ShiftedAtomicRadonMeasure theta).reflect = ofEven u :=
  rfl

/-- Even atomic data give an even compact-test functional. -/
@[simp]
theorem integralCompact_ofEven_reflect (u : ℕ → ℂ) (f : C_c(ℝ, ℂ)) :
    (ofEven u : ShiftedAtomicRadonMeasure theta).integralCompact (reflectCompactTest f) =
      (ofEven u : ShiftedAtomicRadonMeasure theta).integralCompact f := by
  rw [← integralCompact_reflect_data, reflect_ofEven]

/-- Odd atomic data give an odd compact-test functional. -/
@[simp]
theorem integralCompact_ofOdd_reflect (u : ℕ → ℂ) (f : C_c(ℝ, ℂ)) :
    (ofOdd u : ShiftedAtomicRadonMeasure theta).integralCompact (reflectCompactTest f) =
      -(ofOdd u : ShiftedAtomicRadonMeasure theta).integralCompact f := by
  rw [integralCompact_evaluation, integralCompact_evaluation]
  let p : ℕ → ℂ := fun n => u n * f (shiftedRadius theta n)
  let q : ℕ → ℂ := fun n => u n * f (-shiftedRadius theta n)
  simp only [ofOdd, reflectCompactTest_apply, neg_neg, Pi.neg_apply]
  rw [show (∑ᶠ n, (-u n) * f (shiftedRadius theta n)) = -∑ᶠ n, p n by
      rw [← finsum_neg_distrib]
      apply finsum_congr
      intro n
      simp [p],
    show (∑ᶠ n, (-u n) * f (-shiftedRadius theta n)) = -∑ᶠ n, q n by
      rw [← finsum_neg_distrib]
      apply finsum_congr
      intro n
      simp [q]]
  change (∑ᶠ n, q n) - ∑ᶠ n, p n = -((∑ᶠ n, p n) - ∑ᶠ n, q n)
  ring

/-- A compactly supported Schwartz function, regarded as a compactly supported continuous test. -/
def compactTestOfSchwartz (φ : SchwartzMap ℝ ℂ) (hφ : HasCompactSupport φ) : C_c(ℝ, ℂ) where
  toFun := φ
  continuous_toFun := φ.continuous
  hasCompactSupport' := hφ

@[simp]
theorem compactTestOfSchwartz_apply (φ : SchwartzMap ℝ ℂ) (hφ : HasCompactSupport φ)
    (x : ℝ) : compactTestOfSchwartz φ hφ x = φ x :=
  rfl

end ShiftedAtomicRadonMeasure

namespace ShiftedAtomicData

variable {theta : ℝ}

/-- Polynomial-growth shifted coefficients, regarded as locally finite complex atomic Radon data. -/
def toRadonMeasure (a : ShiftedAtomicData theta) : ShiftedAtomicRadonMeasure theta :=
  ⟨a.1.val, a.2.val⟩

@[simp]
theorem toRadonMeasure_pos (a : ShiftedAtomicData theta) : a.toRadonMeasure.pos = a.1.val :=
  rfl

@[simp]
theorem toRadonMeasure_neg (a : ShiftedAtomicData theta) : a.toRadonMeasure.neg = a.2.val :=
  rfl

@[simp]
theorem toRadonMeasure_coefficient (a : ShiftedAtomicData theta) (s : RootSign) (n : ℕ) :
    a.toRadonMeasure.coefficient s n = ShiftedAtomicData.coefficient a s n := by
  cases s <;> rfl

@[simp]
theorem toRadonMeasure_reflect (a : ShiftedAtomicData theta) :
    (reflect a).toRadonMeasure = a.toRadonMeasure.reflect :=
  rfl

/-- Singleton masses of the Radon object recover the original polynomial-growth coefficients. -/
@[simp]
theorem toRadonMeasure_singletonMass (htheta : 0 < theta)
    (a : ShiftedAtomicData theta) (s : RootSign) (n : ℕ) :
    a.toRadonMeasure.singletonMass (signedShiftedRadius theta s n) =
      ShiftedAtomicData.coefficient a s n := by
  rw [ShiftedAtomicRadonMeasure.singletonMass_signedShiftedRadius htheta]
  exact toRadonMeasure_coefficient a s n

/-- Polynomial-growth shifted data embed faithfully in the locally finite atomic object. -/
theorem toRadonMeasure_injective :
    Function.Injective (toRadonMeasure : ShiftedAtomicData theta →
      ShiftedAtomicRadonMeasure theta) := by
  rintro ⟨ap, an⟩ ⟨bp, bn⟩ h
  have hp : ap.val = bp.val := congrArg ShiftedAtomicRadonMeasure.pos h
  have hn : an.val = bn.val := congrArg ShiftedAtomicRadonMeasure.neg h
  exact Prod.ext (Subtype.ext hp) (Subtype.ext hn)

/-- Equality of singleton masses recovers polynomial-growth shifted data. -/
theorem eq_of_toRadonMeasure_singletonMass_eq (htheta : 0 < theta)
    {a b : ShiftedAtomicData theta}
    (h : a.toRadonMeasure.singletonMass = b.toRadonMeasure.singletonMass) : a = b := by
  apply toRadonMeasure_injective
  exact ShiftedAtomicRadonMeasure.eq_of_singletonMass_eq htheta h

/-- On compactly supported Schwartz functions, integration against the locally finite complex
comb agrees exactly with the canonical tempered distribution. -/
theorem toTemperedDistribution_apply_eq_integralCompact (htheta : 0 ≤ theta)
    (a : ShiftedAtomicData theta) (φ : SchwartzMap ℝ ℂ) (hφ : HasCompactSupport φ) :
    toTemperedDistribution htheta a φ =
      a.toRadonMeasure.integralCompact
        (ShiftedAtomicRadonMeasure.compactTestOfSchwartz φ hφ) := by
  rw [ShiftedAtomicData.toTemperedDistribution_apply]
  change
    (∑' n, a.1.val n * φ (shiftedRadius theta n)) +
        (∑' n, a.2.val n * φ (-shiftedRadius theta n)) =
      (∑ᶠ n, a.1.val n * φ (shiftedRadius theta n)) +
        ∑ᶠ n, a.2.val n * φ (-shiftedRadius theta n)
  congr 1
  · exact tsum_eq_finsum
      (ShiftedAtomicRadonMeasure.coefficient_mul_compactTestEvaluation_support_finite
        htheta a.toRadonMeasure .positive
          (ShiftedAtomicRadonMeasure.compactTestOfSchwartz φ hφ))
  · exact tsum_eq_finsum
      (ShiftedAtomicRadonMeasure.coefficient_mul_compactTestEvaluation_support_finite
        htheta a.toRadonMeasure .negative
          (ShiftedAtomicRadonMeasure.compactTestOfSchwartz φ hφ))

/-- The same compatibility, oriented as atomic integration equals distributional evaluation. -/
theorem integralCompact_eq_toTemperedDistribution_apply (htheta : 0 ≤ theta)
    (a : ShiftedAtomicData theta) (φ : SchwartzMap ℝ ℂ) (hφ : HasCompactSupport φ) :
    a.toRadonMeasure.integralCompact
        (ShiftedAtomicRadonMeasure.compactTestOfSchwartz φ hφ) =
      toTemperedDistribution htheta a φ :=
  (toTemperedDistribution_apply_eq_integralCompact htheta a φ hφ).symm

/-- The even polynomial-growth constructor has equal positive and negative Radon branches. -/
@[simp]
theorem toRadonMeasure_ofEven (a : EvenAtomicData theta) :
    (ofEven a).toRadonMeasure =
      ShiftedAtomicRadonMeasure.ofEven a.val :=
  rfl

/-- The odd polynomial-growth constructor has opposite positive and negative Radon branches. -/
@[simp]
theorem toRadonMeasure_ofOdd (a : OddAtomicData theta) :
    (ofOdd a).toRadonMeasure =
      ShiftedAtomicRadonMeasure.ofOdd a.val :=
  rfl

end ShiftedAtomicData

namespace ShiftedAtomicRadonMeasure

variable {theta : ℝ}

/-- Tempered shifted atomic Radon objects are exactly those arising from polynomial-growth
`ShiftedAtomicData`.  Equality here also identifies all singleton masses and compact-test
integrals. -/
theorem hasTemperedExtension_iff_exists_toRadonMeasure_eq (htheta : 0 < theta)
    (μ : ShiftedAtomicRadonMeasure theta) :
    μ.HasTemperedExtension htheta.le ↔
      ∃ a : ShiftedAtomicData theta, a.toRadonMeasure = μ := by
  rw [HasTemperedExtension,
    RawShiftedAtomicData.hasTemperedExtension_iff_exists_shiftedAtomicData htheta]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ext ?_ ?_⟩
    · exact congrArg Prod.fst ha
    · exact congrArg Prod.snd ha
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    apply Prod.ext
    · exact congrArg ShiftedAtomicRadonMeasure.pos ha
    · exact congrArg ShiftedAtomicRadonMeasure.neg ha

/-- The polynomial-growth coefficient package representing a tempered shifted atomic Radon object
is unique. -/
theorem existsUnique_shiftedAtomicData_of_hasTemperedExtension (htheta : 0 < theta)
    (μ : ShiftedAtomicRadonMeasure theta) (hμ : μ.HasTemperedExtension htheta.le) :
    ∃! a : ShiftedAtomicData theta, a.toRadonMeasure = μ := by
  obtain ⟨a, ha⟩ :=
    (hasTemperedExtension_iff_exists_toRadonMeasure_eq htheta μ).1 hμ
  refine ⟨a, ha, ?_⟩
  intro b hb
  exact ShiftedAtomicData.toRadonMeasure_injective (hb.trans ha.symm)

end ShiftedAtomicRadonMeasure

end


end MeyerProblem
