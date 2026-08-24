import Mathlib.Algebra.Module.TransferInstance
import MeyerProblem.Atomic.Radon
import MeyerProblem.Atomic.Sectors

/-!
# Tempered shifted atomic Radon pairs

This module packages the polynomial-growth part of `ShiftedAtomicRadonMeasure` as a complex
vector space.  Its elements retain the locally finite Radon-facing singleton masses, support,
and total-variation measure, while also carrying a canonical action on every Schwartz function.

The final section imposes the Fourier relation directly on a physical/spectral pair of these
objects and identifies the resulting space linearly with `MeyerSpace`.
-/

namespace MeyerProblem

noncomputable section

open Function MeasureTheory Set
open scoped CompactlySupported FourierTransform SchwartzMap

namespace ShiftedAtomicRadonMeasure

variable {theta : ℝ}

/-- The coefficient-pair equivalence used to transport the complex vector-space operations to
the Radon-facing wrapper. -/
def coefficientPairEquiv :
    ShiftedAtomicRadonMeasure theta ≃ RawShiftedAtomicData theta where
  toFun := toRaw
  invFun := ofRaw
  left_inv := ofRaw_toRaw
  right_inv := toRaw_ofRaw

instance : AddCommGroup (ShiftedAtomicRadonMeasure theta) :=
  (coefficientPairEquiv (theta := theta)).addCommGroup

instance : Module ℂ (ShiftedAtomicRadonMeasure theta) :=
  (Equiv.addEquiv (coefficientPairEquiv (theta := theta))).module ℂ

@[simp]
theorem zero_pos : (0 : ShiftedAtomicRadonMeasure theta).pos = 0 :=
  rfl

@[simp]
theorem zero_neg : (0 : ShiftedAtomicRadonMeasure theta).neg = 0 :=
  rfl

@[simp]
theorem add_pos (mu nu : ShiftedAtomicRadonMeasure theta) :
    (mu + nu).pos = mu.pos + nu.pos :=
  rfl

@[simp]
theorem add_neg (mu nu : ShiftedAtomicRadonMeasure theta) :
    (mu + nu).neg = mu.neg + nu.neg :=
  rfl

@[simp]
theorem smul_pos (c : ℂ) (mu : ShiftedAtomicRadonMeasure theta) :
    (c • mu).pos = c • mu.pos :=
  rfl

@[simp]
theorem smul_neg (c : ℂ) (mu : ShiftedAtomicRadonMeasure theta) :
    (c • mu).neg = c • mu.neg :=
  rfl

/-- The polynomial-growth shifted atomic Radon objects, as a submodule of all locally finite
shifted atomic Radon objects. -/
def temperedSubmodule (theta : ℝ) :
    Submodule ℂ (ShiftedAtomicRadonMeasure theta) where
  carrier := {mu | PolynomialGrowth mu.pos ∧ PolynomialGrowth mu.neg}
  zero_mem' := ⟨PolynomialGrowth.zero, PolynomialGrowth.zero⟩
  add_mem' := by
    intro mu nu hmu hnu
    exact ⟨hmu.1.add hnu.1, hmu.2.add hnu.2⟩
  smul_mem' := by
    intro c mu hmu
    exact ⟨hmu.1.smul c, hmu.2.smul c⟩

end ShiftedAtomicRadonMeasure

/-- A locally finite shifted atomic Radon object whose two coefficient branches have polynomial
growth.  This is the measure-facing domain on which arbitrary-Schwartz evaluation is canonical. -/
abbrev TemperedShiftedAtomicRadonMeasure (theta : ℝ) :=
  ShiftedAtomicRadonMeasure.temperedSubmodule theta

namespace TemperedShiftedAtomicRadonMeasure

variable {theta : ℝ}

/-- Forget temperedness while retaining the locally finite Radon-facing object. -/
def toRadonMeasure (mu : TemperedShiftedAtomicRadonMeasure theta) :
    ShiftedAtomicRadonMeasure theta :=
  mu.1

@[simp]
theorem toRadonMeasure_pos (mu : TemperedShiftedAtomicRadonMeasure theta) :
    (toRadonMeasure mu).pos = mu.1.pos :=
  rfl

@[simp]
theorem toRadonMeasure_neg (mu : TemperedShiftedAtomicRadonMeasure theta) :
    (toRadonMeasure mu).neg = mu.1.neg :=
  rfl

/-- Recover the bundled polynomial-growth coefficient data. -/
def toShiftedAtomicData :
    TemperedShiftedAtomicRadonMeasure theta →ₗ[ℂ] ShiftedAtomicData theta where
  toFun mu :=
    (⟨mu.1.pos, mu.property.1⟩, ⟨mu.1.neg, mu.property.2⟩)
  map_add' _ _ := by
    rfl
  map_smul' _ _ := by
    rfl

/-- Regard polynomial-growth shifted coefficients as a tempered Radon-facing object. -/
def ofShiftedAtomicData :
    ShiftedAtomicData theta →ₗ[ℂ] TemperedShiftedAtomicRadonMeasure theta where
  toFun a := ⟨a.toRadonMeasure, ⟨a.1.property, a.2.property⟩⟩
  map_add' _ _ := by
    apply Subtype.ext
    rfl
  map_smul' _ _ := by
    apply Subtype.ext
    rfl

@[simp]
theorem toRadonMeasure_ofShiftedAtomicData (a : ShiftedAtomicData theta) :
    toRadonMeasure (ofShiftedAtomicData a) = a.toRadonMeasure :=
  rfl

@[simp]
theorem shiftedAtomicData_toRadonMeasure
    (mu : TemperedShiftedAtomicRadonMeasure theta) :
    (toShiftedAtomicData mu).toRadonMeasure = toRadonMeasure mu := by
  apply ShiftedAtomicRadonMeasure.ext <;> rfl

/-- Polynomial-growth coefficients and tempered shifted atomic Radon objects are linearly
equivalent. -/
def linearEquivShiftedAtomicData :
    TemperedShiftedAtomicRadonMeasure theta ≃ₗ[ℂ] ShiftedAtomicData theta where
  toLinearMap := toShiftedAtomicData
  invFun := ofShiftedAtomicData
  left_inv mu := by
    apply Subtype.ext
    apply ShiftedAtomicRadonMeasure.ext <;> rfl
  right_inv a := by
    apply Prod.ext <;> apply Subtype.ext <;> rfl

@[simp]
theorem linearEquivShiftedAtomicData_apply
    (mu : TemperedShiftedAtomicRadonMeasure theta) :
    linearEquivShiftedAtomicData mu = toShiftedAtomicData mu :=
  rfl

@[simp]
theorem linearEquivShiftedAtomicData_symm_apply (a : ShiftedAtomicData theta) :
    (linearEquivShiftedAtomicData (theta := theta)).symm a = ofShiftedAtomicData a :=
  rfl

/-- The canonical tempered distribution associated to a polynomial-growth Radon-facing object. -/
def toTemperedDistribution (htheta : 0 ≤ theta) :
    TemperedShiftedAtomicRadonMeasure theta →ₗ[ℂ] TemperedDistribution ℝ ℂ :=
  (ShiftedAtomicData.toTemperedDistribution htheta).comp toShiftedAtomicData

/-- The associated distribution is definitionally the existing canonical distribution of the
recovered `ShiftedAtomicData`. -/
@[simp]
theorem toTemperedDistribution_eq_shiftedAtomicData (htheta : 0 ≤ theta)
    (mu : TemperedShiftedAtomicRadonMeasure theta) :
    toTemperedDistribution htheta mu =
      ShiftedAtomicData.toTemperedDistribution htheta (toShiftedAtomicData mu) :=
  rfl

/-- Canonical evaluation of a tempered shifted atomic Radon object on an arbitrary Schwartz
function. -/
def schwartzAction (htheta : 0 ≤ theta)
    (mu : TemperedShiftedAtomicRadonMeasure theta) (phi : SchwartzMap ℝ ℂ) : ℂ :=
  toTemperedDistribution htheta mu phi

/-- Integration of an arbitrary Schwartz function against a tempered shifted atomic Radon
object.  Unlike `integralCompact`, this is defined by the convergent infinite atomic series. -/
def integralSchwartz (htheta : 0 ≤ theta)
    (mu : TemperedShiftedAtomicRadonMeasure theta) (phi : SchwartzMap ℝ ℂ) : ℂ :=
  schwartzAction htheta mu phi

@[simp]
theorem schwartzAction_eq (htheta : 0 ≤ theta)
    (mu : TemperedShiftedAtomicRadonMeasure theta) (phi : SchwartzMap ℝ ℂ) :
    schwartzAction htheta mu phi = toTemperedDistribution htheta mu phi :=
  rfl

@[simp]
theorem integralSchwartz_eq (htheta : 0 ≤ theta)
    (mu : TemperedShiftedAtomicRadonMeasure theta) (phi : SchwartzMap ℝ ℂ) :
    integralSchwartz htheta mu phi = toTemperedDistribution htheta mu phi :=
  rfl

/-- Explicit arbitrary-Schwartz action of a tempered Radon-facing object. -/
@[simp]
theorem toTemperedDistribution_apply (htheta : 0 ≤ theta)
    (mu : TemperedShiftedAtomicRadonMeasure theta) (phi : SchwartzMap ℝ ℂ) :
    toTemperedDistribution htheta mu phi =
      (∑' n, (toRadonMeasure mu).pos n * phi (shiftedRadius theta n)) +
        ∑' n, (toRadonMeasure mu).neg n * phi (-shiftedRadius theta n) :=
  rfl

/-- Explicit infinite-series formula for arbitrary-Schwartz integration. -/
@[simp]
theorem integralSchwartz_evaluation (htheta : 0 ≤ theta)
    (mu : TemperedShiftedAtomicRadonMeasure theta) (phi : SchwartzMap ℝ ℂ) :
    integralSchwartz htheta mu phi =
      (∑' n, (toRadonMeasure mu).pos n * phi (shiftedRadius theta n)) +
        ∑' n, (toRadonMeasure mu).neg n * phi (-shiftedRadius theta n) :=
  toTemperedDistribution_apply htheta mu phi

/-- The Radon-facing construction gives exactly the pre-existing atomic tempered distribution. -/
@[simp]
theorem toTemperedDistribution_ofShiftedAtomicData (htheta : 0 ≤ theta)
    (a : ShiftedAtomicData theta) :
    toTemperedDistribution htheta (ofShiftedAtomicData a) =
      ShiftedAtomicData.toTemperedDistribution htheta a :=
  rfl

/-- The underlying locally finite Radon object has a tempered extension for every positive shift. -/
theorem hasTemperedExtension (htheta : 0 < theta)
    (mu : TemperedShiftedAtomicRadonMeasure theta) :
    (toRadonMeasure mu).HasTemperedExtension htheta.le :=
  (ShiftedAtomicRadonMeasure.hasTemperedExtension_iff_polynomialGrowth
    htheta (toRadonMeasure mu)).2 mu.property

/-- The canonical tempered distribution extends the finite local action of the underlying raw
coefficient pair. -/
theorem toTemperedDistribution_isTemperedExtension (htheta : 0 ≤ theta)
    (mu : TemperedShiftedAtomicRadonMeasure theta) :
    RawShiftedAtomicData.IsTemperedExtension htheta (toRadonMeasure mu).toRaw
      (toTemperedDistribution htheta mu) := by
  exact ShiftedAtomicData.toTemperedDistribution_isTemperedExtension htheta
    (toShiftedAtomicData mu)

/-- On compactly supported Schwartz functions the canonical arbitrary-Schwartz action agrees
with the locally finite Radon compact-test integral. -/
theorem toTemperedDistribution_apply_eq_integralCompact (htheta : 0 ≤ theta)
    (mu : TemperedShiftedAtomicRadonMeasure theta) (phi : SchwartzMap ℝ ℂ)
    (hphi : HasCompactSupport phi) :
    toTemperedDistribution htheta mu phi =
      (toRadonMeasure mu).integralCompact
        (ShiftedAtomicRadonMeasure.compactTestOfSchwartz phi hphi) := by
  exact ShiftedAtomicData.toTemperedDistribution_apply_eq_integralCompact htheta
    (toShiftedAtomicData mu) phi hphi

/-- Arbitrary-Schwartz integration specializes to the locally finite compact-test integral on
compactly supported Schwartz functions. -/
theorem integralSchwartz_eq_integralCompact (htheta : 0 ≤ theta)
    (mu : TemperedShiftedAtomicRadonMeasure theta) (phi : SchwartzMap ℝ ℂ)
    (hphi : HasCompactSupport phi) :
    integralSchwartz htheta mu phi =
      (toRadonMeasure mu).integralCompact
        (ShiftedAtomicRadonMeasure.compactTestOfSchwartz phi hphi) :=
  toTemperedDistribution_apply_eq_integralCompact htheta mu phi hphi

/-- The exact singleton-mass support of every tempered Radon-facing object remains in the
prescribed shifted-root set. -/
theorem support_subset_shiftedRootSet (mu : TemperedShiftedAtomicRadonMeasure theta) :
    (toRadonMeasure mu).support ⊆ shiftedRootSet theta :=
  ShiftedAtomicRadonMeasure.support_subset_shiftedRootSet _

/-- The total variation of every tempered shifted atomic Radon object is locally finite. -/
theorem totalVariation_isLocallyFiniteMeasure (htheta : 0 ≤ theta)
    (mu : TemperedShiftedAtomicRadonMeasure theta) :
    IsLocallyFiniteMeasure (toRadonMeasure mu).totalVariation :=
  ShiftedAtomicRadonMeasure.totalVariation_isLocallyFiniteMeasure htheta _

end TemperedShiftedAtomicRadonMeasure

/-! ## Measure-facing admissible physical/spectral pairs -/

/-- Apply the canonical Radon-facing tempered distribution to the physical component. -/
def radonMeyerPhysicalDistributionLM (htheta : 0 ≤ theta) :
    TemperedShiftedAtomicRadonMeasure theta × TemperedShiftedAtomicRadonMeasure theta →ₗ[ℂ]
      TemperedDistribution ℝ ℂ :=
  (TemperedShiftedAtomicRadonMeasure.toTemperedDistribution htheta).comp
    (LinearMap.fst ℂ (TemperedShiftedAtomicRadonMeasure theta)
      (TemperedShiftedAtomicRadonMeasure theta))

/-- Apply the canonical Radon-facing tempered distribution to the spectral component. -/
def radonMeyerSpectralDistributionLM (htheta : 0 ≤ theta) :
    TemperedShiftedAtomicRadonMeasure theta × TemperedShiftedAtomicRadonMeasure theta →ₗ[ℂ]
      TemperedDistribution ℝ ℂ :=
  (TemperedShiftedAtomicRadonMeasure.toTemperedDistribution htheta).comp
    (LinearMap.snd ℂ (TemperedShiftedAtomicRadonMeasure theta)
      (TemperedShiftedAtomicRadonMeasure theta))

/-- The Fourier-relation constraint for a physical/spectral pair of tempered Radon-facing
objects. -/
def radonMeyerConstraintLM (htheta : 0 ≤ theta) :
    TemperedShiftedAtomicRadonMeasure theta × TemperedShiftedAtomicRadonMeasure theta →ₗ[ℂ]
      TemperedDistribution ℝ ℂ :=
  (FourierTransform.fourierCLM ℂ (TemperedDistribution ℝ ℂ)).toLinearMap.comp
      (radonMeyerPhysicalDistributionLM htheta) -
    radonMeyerSpectralDistributionLM htheta

/-- Measure-facing admissible pairs: locally finite physical and spectral shifted atomic Radon
objects of polynomial growth whose canonical tempered distributions are Fourier transforms. -/
def RadonMeyerSpace (theta : ℝ) (htheta : 0 ≤ theta) :
    Submodule ℂ
      (TemperedShiftedAtomicRadonMeasure theta × TemperedShiftedAtomicRadonMeasure theta) :=
  LinearMap.ker (radonMeyerConstraintLM htheta)

@[simp]
theorem mem_radonMeyerSpace_iff (htheta : 0 ≤ theta)
    {p : TemperedShiftedAtomicRadonMeasure theta ×
      TemperedShiftedAtomicRadonMeasure theta} :
    p ∈ RadonMeyerSpace theta htheta ↔
      FourierTransform.fourier
          (TemperedShiftedAtomicRadonMeasure.toTemperedDistribution htheta p.1) =
        TemperedShiftedAtomicRadonMeasure.toTemperedDistribution htheta p.2 := by
  rw [RadonMeyerSpace, LinearMap.mem_ker]
  change
    FourierTransform.fourier
          (TemperedShiftedAtomicRadonMeasure.toTemperedDistribution htheta p.1) -
        TemperedShiftedAtomicRadonMeasure.toTemperedDistribution htheta p.2 = 0 ↔ _
  exact sub_eq_zero

namespace RadonMeyerSpace

variable {theta : ℝ}

/-- The physical tempered Radon-facing component. -/
def physical (htheta : 0 ≤ theta) :
    RadonMeyerSpace theta htheta →ₗ[ℂ] TemperedShiftedAtomicRadonMeasure theta :=
  (LinearMap.fst ℂ (TemperedShiftedAtomicRadonMeasure theta)
    (TemperedShiftedAtomicRadonMeasure theta)).comp (RadonMeyerSpace theta htheta).subtype

/-- The spectral tempered Radon-facing component. -/
def spectral (htheta : 0 ≤ theta) :
    RadonMeyerSpace theta htheta →ₗ[ℂ] TemperedShiftedAtomicRadonMeasure theta :=
  (LinearMap.snd ℂ (TemperedShiftedAtomicRadonMeasure theta)
    (TemperedShiftedAtomicRadonMeasure theta)).comp (RadonMeyerSpace theta htheta).subtype

@[simp]
theorem physical_apply (htheta : 0 ≤ theta) (x : RadonMeyerSpace theta htheta) :
    physical htheta x = x.1.1 :=
  rfl

@[simp]
theorem spectral_apply (htheta : 0 ≤ theta) (x : RadonMeyerSpace theta htheta) :
    spectral htheta x = x.1.2 :=
  rfl

/-- The locally finite physical Radon object. -/
def physicalMeasure (htheta : 0 ≤ theta) (x : RadonMeyerSpace theta htheta) :
    ShiftedAtomicRadonMeasure theta :=
  TemperedShiftedAtomicRadonMeasure.toRadonMeasure (physical htheta x)

/-- The locally finite spectral Radon object. -/
def spectralMeasure (htheta : 0 ≤ theta) (x : RadonMeyerSpace theta htheta) :
    ShiftedAtomicRadonMeasure theta :=
  TemperedShiftedAtomicRadonMeasure.toRadonMeasure (spectral htheta x)

/-- The defining measure-facing Fourier relation. -/
theorem fourier_physical_eq_spectral (htheta : 0 ≤ theta)
    (x : RadonMeyerSpace theta htheta) :
    FourierTransform.fourier
        (TemperedShiftedAtomicRadonMeasure.toTemperedDistribution htheta
          (physical htheta x)) =
      TemperedShiftedAtomicRadonMeasure.toTemperedDistribution htheta
        (spectral htheta x) :=
  (mem_radonMeyerSpace_iff htheta).mp x.property

/-- The coefficient-level admissible pair associated to a measure-facing admissible pair. -/
def linearEquivMeyerSpace (htheta : 0 ≤ theta) :
    RadonMeyerSpace theta htheta ≃ₗ[ℂ] MeyerSpace theta htheta where
  toFun x :=
    ⟨(TemperedShiftedAtomicRadonMeasure.toShiftedAtomicData x.1.1,
      TemperedShiftedAtomicRadonMeasure.toShiftedAtomicData x.1.2),
      (mem_meyerSpace_iff htheta).2 ((mem_radonMeyerSpace_iff htheta).1 x.property)⟩
  invFun x :=
    ⟨(TemperedShiftedAtomicRadonMeasure.ofShiftedAtomicData x.1.1,
      TemperedShiftedAtomicRadonMeasure.ofShiftedAtomicData x.1.2), by
        rw [mem_radonMeyerSpace_iff]
        simpa only [TemperedShiftedAtomicRadonMeasure.toTemperedDistribution_ofShiftedAtomicData]
          using (mem_meyerSpace_iff htheta).1 x.property⟩
  map_add' _ _ := by
    apply Subtype.ext
    rfl
  map_smul' _ _ := by
    apply Subtype.ext
    rfl
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;>
      apply ShiftedAtomicRadonMeasure.ext <;> rfl
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext <;> apply Prod.ext <;> apply Subtype.ext <;> rfl

@[simp]
theorem linearEquivMeyerSpace_physical (htheta : 0 ≤ theta)
    (x : RadonMeyerSpace theta htheta) :
    MeyerSpace.physical htheta (linearEquivMeyerSpace htheta x) =
      TemperedShiftedAtomicRadonMeasure.toShiftedAtomicData (physical htheta x) :=
  rfl

@[simp]
theorem linearEquivMeyerSpace_spectral (htheta : 0 ≤ theta)
    (x : RadonMeyerSpace theta htheta) :
    MeyerSpace.spectral htheta (linearEquivMeyerSpace htheta x) =
      TemperedShiftedAtomicRadonMeasure.toShiftedAtomicData (spectral htheta x) :=
  rfl

end RadonMeyerSpace

end

end MeyerProblem
