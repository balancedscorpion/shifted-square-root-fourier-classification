import MeyerProblem.Atomic.Support
import MeyerProblem.LinearAlgebra.FourierOrderFour

/-!
# The admissible Fourier space and its four sectors

An admissible element is a physical/spectral pair of shifted atomic data related by the Fourier
transform.  Keeping both components makes Fourier a canonical endomorphism rather than a choice of
a witness.  It acts by `(physical, spectral) ↦ (spectral, reflect physical)`.
-/

namespace MeyerProblem

noncomputable section

open scoped FourierTransform

variable {theta : ℝ}

/-- Apply the atomic-distribution map to the first component of a pair. -/
def meyerPhysicalDistributionLM (htheta : 0 ≤ theta) :
    ShiftedAtomicData theta × ShiftedAtomicData theta →ₗ[ℂ]
      TemperedDistribution ℝ ℂ :=
  (ShiftedAtomicData.toTemperedDistribution htheta).comp
    (LinearMap.fst ℂ (ShiftedAtomicData theta) (ShiftedAtomicData theta))

/-- Apply the atomic-distribution map to the second component of a pair. -/
def meyerSpectralDistributionLM (htheta : 0 ≤ theta) :
    ShiftedAtomicData theta × ShiftedAtomicData theta →ₗ[ℂ]
      TemperedDistribution ℝ ℂ :=
  (ShiftedAtomicData.toTemperedDistribution htheta).comp
    (LinearMap.snd ℂ (ShiftedAtomicData theta) (ShiftedAtomicData theta))

/-- The linear Fourier-relation constraint on physical/spectral pairs. -/
def meyerConstraintLM (htheta : 0 ≤ theta) :
    ShiftedAtomicData theta × ShiftedAtomicData theta →ₗ[ℂ]
      TemperedDistribution ℝ ℂ :=
  (FourierTransform.fourierCLM ℂ (TemperedDistribution ℝ ℂ)).toLinearMap.comp
      (meyerPhysicalDistributionLM htheta) -
    meyerSpectralDistributionLM htheta

/-- Atomic data whose physical distribution has the displayed spectral distribution as Fourier
transform. -/
def MeyerSpace (theta : ℝ) (htheta : 0 ≤ theta) :
    Submodule ℂ (ShiftedAtomicData theta × ShiftedAtomicData theta) :=
  LinearMap.ker (meyerConstraintLM htheta)

@[simp]
theorem mem_meyerSpace_iff (htheta : 0 ≤ theta)
    {p : ShiftedAtomicData theta × ShiftedAtomicData theta} :
    p ∈ MeyerSpace theta htheta ↔
      𝓕 (ShiftedAtomicData.toTemperedDistribution htheta p.1) =
        ShiftedAtomicData.toTemperedDistribution htheta p.2 := by
  rw [MeyerSpace, LinearMap.mem_ker]
  change
    FourierTransform.fourier
          (ShiftedAtomicData.toTemperedDistribution htheta p.1) -
        ShiftedAtomicData.toTemperedDistribution htheta p.2 = 0 ↔ _
  exact sub_eq_zero

namespace MeyerSpace

/-- The physical atomic coefficients. -/
def physical (htheta : 0 ≤ theta) :
    MeyerSpace theta htheta →ₗ[ℂ] ShiftedAtomicData theta :=
  (LinearMap.fst ℂ (ShiftedAtomicData theta) (ShiftedAtomicData theta)).comp
    (MeyerSpace theta htheta).subtype

/-- The spectral atomic coefficients. -/
def spectral (htheta : 0 ≤ theta) :
    MeyerSpace theta htheta →ₗ[ℂ] ShiftedAtomicData theta :=
  (LinearMap.snd ℂ (ShiftedAtomicData theta) (ShiftedAtomicData theta)).comp
    (MeyerSpace theta htheta).subtype

@[simp]
theorem physical_apply (htheta : 0 ≤ theta) (x : MeyerSpace theta htheta) :
    physical htheta x = x.1.1 :=
  rfl

@[simp]
theorem spectral_apply (htheta : 0 ≤ theta) (x : MeyerSpace theta htheta) :
    spectral htheta x = x.1.2 :=
  rfl

theorem fourier_physical_eq_spectral (htheta : 0 ≤ theta)
    (x : MeyerSpace theta htheta) :
    𝓕 (ShiftedAtomicData.toTemperedDistribution htheta (physical htheta x)) =
      ShiftedAtomicData.toTemperedDistribution htheta (spectral htheta x) :=
  (mem_meyerSpace_iff htheta).mp x.property

/-- The physical projection is injective as soon as the atomic representation is injective. -/
theorem physical_injective_of_atomic_injective (htheta : 0 ≤ theta)
    (hatomic : Function.Injective (ShiftedAtomicData.toTemperedDistribution htheta)) :
    Function.Injective (physical htheta) := by
  intro x y hxy
  apply Subtype.ext
  apply Prod.ext
  · exact hxy
  · apply hatomic
    calc
      ShiftedAtomicData.toTemperedDistribution htheta x.1.2 =
          𝓕 (ShiftedAtomicData.toTemperedDistribution htheta x.1.1) :=
        (fourier_physical_eq_spectral htheta x).symm
      _ = 𝓕 (ShiftedAtomicData.toTemperedDistribution htheta y.1.1) := by
        rw [show x.1.1 = y.1.1 from hxy]
      _ = ShiftedAtomicData.toTemperedDistribution htheta y.1.2 :=
        fourier_physical_eq_spectral htheta y

/-- For a positive shift, the physical coefficients determine the whole admissible pair. -/
theorem physical_injective (htheta : 0 < theta) :
    Function.Injective (physical htheta.le) :=
  physical_injective_of_atomic_injective htheta.le
    (ShiftedAtomicData.toTemperedDistribution_injective htheta)

end MeyerSpace

/-- The algebraic action `(physical, spectral) ↦ (spectral, reflect physical)`. -/
def meyerPairFourierLM :
    ShiftedAtomicData theta × ShiftedAtomicData theta →ₗ[ℂ]
      ShiftedAtomicData theta × ShiftedAtomicData theta where
  toFun p := (p.2, ShiftedAtomicData.reflect p.1)
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl

@[simp]
theorem meyerPairFourierLM_apply
    (p : ShiftedAtomicData theta × ShiftedAtomicData theta) :
    meyerPairFourierLM p = (p.2, ShiftedAtomicData.reflect p.1) :=
  rfl

theorem meyerPairFourierLM_mem (htheta : 0 ≤ theta)
    {p : ShiftedAtomicData theta × ShiftedAtomicData theta}
    (hp : p ∈ MeyerSpace theta htheta) :
    meyerPairFourierLM p ∈ MeyerSpace theta htheta := by
  rw [mem_meyerSpace_iff] at hp ⊢
  calc
    𝓕 (ShiftedAtomicData.toTemperedDistribution htheta p.2) =
        𝓕 (𝓕 (ShiftedAtomicData.toTemperedDistribution htheta p.1)) :=
      congrArg FourierTransform.fourier hp.symm
    _ = temperedReflectionCLM
        (ShiftedAtomicData.toTemperedDistribution htheta p.1) :=
      fourier_sq_eq_reflection _
    _ = ShiftedAtomicData.toTemperedDistribution htheta
        (ShiftedAtomicData.reflect p.1) :=
      ShiftedAtomicData.temperedReflection_toTemperedDistribution htheta p.1

/-- Fourier transform as a canonical endomorphism of the admissible pair space. -/
def meyerFourier (htheta : 0 ≤ theta) : Module.End ℂ (MeyerSpace theta htheta) :=
  (meyerPairFourierLM.domRestrict (MeyerSpace theta htheta)).codRestrict
    (MeyerSpace theta htheta) (fun x => meyerPairFourierLM_mem htheta x.property)

@[simp]
theorem meyerFourier_apply_coe (htheta : 0 ≤ theta)
    (x : MeyerSpace theta htheta) :
    ((meyerFourier htheta x : MeyerSpace theta htheta) :
        ShiftedAtomicData theta × ShiftedAtomicData theta) =
      (x.1.2, ShiftedAtomicData.reflect x.1.1) :=
  rfl

@[simp]
theorem meyerFourier_sq_apply_coe (htheta : 0 ≤ theta)
    (x : MeyerSpace theta htheta) :
    ((meyerFourier htheta (meyerFourier htheta x) : MeyerSpace theta htheta) :
        ShiftedAtomicData theta × ShiftedAtomicData theta) =
      (ShiftedAtomicData.reflect x.1.1, ShiftedAtomicData.reflect x.1.2) := by
  rfl

@[simp]
theorem meyerFourier_four_apply (htheta : 0 ≤ theta)
    (x : MeyerSpace theta htheta) :
    meyerFourier htheta (meyerFourier htheta (meyerFourier htheta (meyerFourier htheta x))) = x := by
  apply Subtype.ext
  ext <;> simp

/-- The canonical Fourier endomorphism has order dividing four. -/
theorem meyerFourier_pow_four (htheta : 0 ≤ theta) :
    meyerFourier htheta ^ 4 = 1 := by
  apply LinearMap.ext
  intro x
  change
    meyerFourier htheta
        (meyerFourier htheta (meyerFourier htheta (meyerFourier htheta x))) = x
  exact meyerFourier_four_apply htheta x

/-- The four Fourier sectors inside the admissible pair space. -/
def MeyerSector (htheta : 0 ≤ theta) (w : FourierEigenvalue) :
    Submodule ℂ (MeyerSpace theta htheta) :=
  FourierSector (V := MeyerSpace theta htheta) (meyerFourier htheta) w

@[simp]
theorem mem_meyerSector_iff (htheta : 0 ≤ theta) {w : FourierEigenvalue}
    {x : MeyerSpace theta htheta} :
    x ∈ MeyerSector htheta w ↔ meyerFourier htheta x = w.value • x :=
  mem_fourierSector_iff (V := MeyerSpace theta htheta)

/-- The explicit character projector on the admissible space. -/
def meyerProjector (htheta : 0 ≤ theta) (w : FourierEigenvalue) :
    Module.End ℂ (MeyerSpace theta htheta) :=
  fourierProjector (V := MeyerSpace theta htheta) (meyerFourier htheta) w

/- The generic order-four API takes an explicit additive-group instance.  This compatible copy
uses exactly the additive-monoid structure already carried by the canonical module instance,
avoiding an otherwise expensive instance diamond for this deeply nested subtype. -/
@[instance_reducible]
private def meyerSpaceCompatibleAddCommGroup (htheta : 0 ≤ theta) :
    AddCommGroup (MeyerSpace theta htheta) :=
  { (inferInstance : AddCommGroup (MeyerSpace theta htheta)) with
    toAddCommMonoid := inferInstance }

/-- The range of the explicit character projector is its corresponding Meyer sector. -/
theorem meyerProjector_range (htheta : 0 ≤ theta) (w : FourierEigenvalue) :
    LinearMap.range (meyerProjector htheta w) = MeyerSector htheta w := by
  let moduleInst : Module ℂ (MeyerSpace theta htheta) := inferInstance
  rw [meyerProjector, MeyerSector]
  exact @range_fourierProjector (MeyerSpace theta htheta)
    (meyerSpaceCompatibleAddCommGroup htheta) moduleInst
    (meyerFourier htheta) (meyerFourier_pow_four htheta) w

/-- Direct decomposition of the admissible space into its four Fourier sectors. -/
def meyerFourierDecomposition (htheta : 0 ≤ theta) :
    MeyerSpace theta htheta ≃ₗ[ℂ]
      ((w : FourierEigenvalue) → MeyerSector htheta w) :=
  let moduleInst : Module ℂ (MeyerSpace theta htheta) := inferInstance
  @fourierDecompositionEquiv (MeyerSpace theta htheta)
    (meyerSpaceCompatibleAddCommGroup htheta) moduleInst
    (meyerFourier htheta) (meyerFourier_pow_four htheta)

/-- Parity of the physical coefficients is determined by the square of the sector eigenvalue. -/
theorem reflect_physical_of_mem_meyerSector (htheta : 0 ≤ theta)
    (w : FourierEigenvalue) {x : MeyerSpace theta htheta}
    (hx : x ∈ MeyerSector htheta w) :
    ShiftedAtomicData.reflect x.1.1 = w.value ^ 2 • x.1.1 := by
  rw [mem_meyerSector_iff] at hx
  have hsq : meyerFourier htheta (meyerFourier htheta x) = w.value ^ 2 • x := by
    rw [hx, map_smul, hx, smul_smul, pow_two]
  simpa using congrArg (fun y : MeyerSpace theta htheta => y.1.1) hsq

/-- The `1` and `-1` sectors have even physical coefficients. -/
theorem reflect_physical_eq_self_of_real_sector (htheta : 0 ≤ theta)
    {w : FourierEigenvalue} (hw : w = .one ∨ w = .negOne)
    {x : MeyerSpace theta htheta} (hx : x ∈ MeyerSector htheta w) :
    ShiftedAtomicData.reflect x.1.1 = x.1.1 := by
  rw [reflect_physical_of_mem_meyerSector htheta w hx]
  rcases hw with rfl | rfl <;> simp

/-- The `i` and `-i` sectors have odd physical coefficients. -/
theorem reflect_physical_eq_neg_of_imaginary_sector (htheta : 0 ≤ theta)
    {w : FourierEigenvalue} (hw : w = .I ∨ w = .negI)
    {x : MeyerSpace theta htheta} (hx : x ∈ MeyerSector htheta w) :
    ShiftedAtomicData.reflect x.1.1 = -x.1.1 := by
  rw [reflect_physical_of_mem_meyerSector htheta w hx]
  rcases hw with rfl | rfl <;> simp [Complex.I_sq]
  all_goals exact neg_one_smul ℂ x.1.1

end

end MeyerProblem
