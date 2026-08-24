import MeyerProblem.Atomic.Sectors

/-!
# Parity-specific coefficient models for Meyer sectors

For a positive shift, an admissible pair is determined by its physical coefficients.  On the
real Fourier sectors those coefficients are even, and on the imaginary sectors they are odd.
This file turns those facts into explicit linear equivalences with coefficient submodules.
-/

namespace MeyerProblem

noncomputable section

variable {theta : ℝ}

/-- Physical coefficients of an element of a fixed Fourier sector. -/
def meyerSectorPhysical (htheta : 0 ≤ theta) (w : FourierEigenvalue) :
    MeyerSector htheta w →ₗ[ℂ] ShiftedAtomicData theta :=
  (MeyerSpace.physical htheta).comp (MeyerSector htheta w).subtype

@[simp]
theorem meyerSectorPhysical_apply (htheta : 0 ≤ theta) (w : FourierEigenvalue)
    (x : MeyerSector htheta w) :
    meyerSectorPhysical htheta w x = x.1.1.1 :=
  rfl

/-- The positive-root sequence of the physical coefficients in a real Fourier sector. -/
def realSectorCoefficientLM (htheta : 0 ≤ theta) (w : FourierEigenvalue) :
    MeyerSector htheta w →ₗ[ℂ] EvenAtomicData theta :=
  (LinearMap.fst ℂ PolynomialGrowthSequence PolynomialGrowthSequence).comp
    (meyerSectorPhysical htheta w)

@[simp]
theorem realSectorCoefficientLM_apply (htheta : 0 ≤ theta) (w : FourierEigenvalue)
    (x : MeyerSector htheta w) :
    realSectorCoefficientLM htheta w x = x.1.1.1.1 :=
  rfl

/-- In a real Fourier sector, the positive-root sequence determines the admissible pair. -/
theorem realSectorCoefficientLM_injective (htheta : 0 < theta) (w : FourierEigenvalue)
    (hw : w = .one ∨ w = .negOne) :
    Function.Injective (realSectorCoefficientLM htheta.le w) := by
  intro x y hxy
  apply Subtype.ext
  apply MeyerSpace.physical_injective htheta
  change x.1.1.1 = y.1.1.1
  apply Prod.ext
  · exact hxy
  · have hxParity : ShiftedAtomicData.reflect x.1.1.1 = x.1.1.1 :=
      reflect_physical_eq_self_of_real_sector htheta.le hw x.property
    have hyParity : ShiftedAtomicData.reflect y.1.1.1 = y.1.1.1 :=
      reflect_physical_eq_self_of_real_sector htheta.le hw y.property
    have hxSides : x.1.1.1.1 = x.1.1.1.2 :=
      (ShiftedAtomicData.reflect_eq_self_iff x.1.1.1).mp hxParity
    have hySides : y.1.1.1.1 = y.1.1.1.2 :=
      (ShiftedAtomicData.reflect_eq_self_iff y.1.1.1).mp hyParity
    exact hxSides.symm.trans (hxy.trans hySides)

/-- Even coefficient sequences which actually occur in a fixed real Meyer sector. -/
def RealSectorCoefficients (htheta : 0 ≤ theta) (w : FourierEigenvalue) :
    Submodule ℂ (EvenAtomicData theta) :=
  LinearMap.range (realSectorCoefficientLM htheta w)

/-- A real Fourier sector is linearly equivalent to its occurring even coefficient sequences. -/
def realSectorCoefficientEquiv (htheta : 0 < theta) (w : FourierEigenvalue)
    (hw : w = .one ∨ w = .negOne) :
    MeyerSector htheta.le w ≃ₗ[ℂ] RealSectorCoefficients htheta.le w :=
  LinearEquiv.ofInjective (realSectorCoefficientLM htheta.le w)
    (realSectorCoefficientLM_injective htheta w hw)

@[simp]
theorem realSectorCoefficientEquiv_apply_coe (htheta : 0 < theta)
    (w : FourierEigenvalue) (hw : w = .one ∨ w = .negOne)
    (x : MeyerSector htheta.le w) :
    (realSectorCoefficientEquiv htheta w hw x : EvenAtomicData theta) =
      x.1.1.1.1 :=
  rfl

/-- The positive-root sequence of the physical coefficients in an imaginary Fourier sector. -/
def imaginarySectorCoefficientLM (htheta : 0 ≤ theta) (w : FourierEigenvalue) :
    MeyerSector htheta w →ₗ[ℂ] OddAtomicData theta :=
  (LinearMap.fst ℂ PolynomialGrowthSequence PolynomialGrowthSequence).comp
    (meyerSectorPhysical htheta w)

@[simp]
theorem imaginarySectorCoefficientLM_apply (htheta : 0 ≤ theta)
    (w : FourierEigenvalue) (x : MeyerSector htheta w) :
    imaginarySectorCoefficientLM htheta w x = x.1.1.1.1 :=
  rfl

/-- In an imaginary Fourier sector, the positive-root sequence determines the admissible pair. -/
theorem imaginarySectorCoefficientLM_injective (htheta : 0 < theta)
    (w : FourierEigenvalue) (hw : w = .I ∨ w = .negI) :
    Function.Injective (imaginarySectorCoefficientLM htheta.le w) := by
  intro x y hxy
  apply Subtype.ext
  apply MeyerSpace.physical_injective htheta
  change x.1.1.1 = y.1.1.1
  apply Prod.ext
  · exact hxy
  · have hxParity : ShiftedAtomicData.reflect x.1.1.1 = -x.1.1.1 :=
      reflect_physical_eq_neg_of_imaginary_sector htheta.le hw x.property
    have hyParity : ShiftedAtomicData.reflect y.1.1.1 = -y.1.1.1 :=
      reflect_physical_eq_neg_of_imaginary_sector htheta.le hw y.property
    have hxSides : x.1.1.1.2 = -x.1.1.1.1 :=
      (ShiftedAtomicData.reflect_eq_neg_iff x.1.1.1).mp hxParity
    have hySides : y.1.1.1.2 = -y.1.1.1.1 :=
      (ShiftedAtomicData.reflect_eq_neg_iff y.1.1.1).mp hyParity
    have hpos : x.1.1.1.1 = y.1.1.1.1 := hxy
    rw [hxSides, hySides, hpos]

/-- Odd coefficient sequences which actually occur in a fixed imaginary Meyer sector. -/
def ImaginarySectorCoefficients (htheta : 0 ≤ theta) (w : FourierEigenvalue) :
    Submodule ℂ (OddAtomicData theta) :=
  LinearMap.range (imaginarySectorCoefficientLM htheta w)

/-- An imaginary Fourier sector is linearly equivalent to its occurring odd coefficient
sequences. -/
def imaginarySectorCoefficientEquiv (htheta : 0 < theta) (w : FourierEigenvalue)
    (hw : w = .I ∨ w = .negI) :
    MeyerSector htheta.le w ≃ₗ[ℂ] ImaginarySectorCoefficients htheta.le w :=
  LinearEquiv.ofInjective (imaginarySectorCoefficientLM htheta.le w)
    (imaginarySectorCoefficientLM_injective htheta w hw)

@[simp]
theorem imaginarySectorCoefficientEquiv_apply_coe (htheta : 0 < theta)
    (w : FourierEigenvalue) (hw : w = .I ∨ w = .negI)
    (x : MeyerSector htheta.le w) :
    (imaginarySectorCoefficientEquiv htheta w hw x : OddAtomicData theta) =
      x.1.1.1.1 :=
  rfl

end

end MeyerProblem
