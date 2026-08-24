import MeyerProblem.Classification.Main

/-!
# Palomar proof: shifted square-root Fourier eigenmeasures

The public definitions and theorem types in this file exactly mirror `Challenge.lean`.  The proof
below bridges the direct coefficient/Schwartz-pairing language to the project's internal
`MeyerSpace` and `MeyerSector` development.
-/

namespace MeyerProblem.Palomar

noncomputable section

open Complex
open scoped FourierTransform

abbrev AtomicCoefficients := (ℕ → ℂ) × (ℕ → ℂ)

def polynomialGrowth (a : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ,
    ∀ n : ℕ, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ N

def shiftedRadius (theta : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) + theta)

def atomicPairing (theta : ℝ) (a : AtomicCoefficients)
    (phi : SchwartzMap ℝ ℂ) : ℂ :=
  (∑' n : ℕ, a.1 n * phi (shiftedRadius theta n)) +
    ∑' n : ℕ, a.2 n * phi (-shiftedRadius theta n)

def isFourierEigenmeasure (theta : ℝ) (omega : ℂ)
    (a : AtomicCoefficients) : Prop :=
  polynomialGrowth a.1 ∧ polynomialGrowth a.2 ∧
    ∀ phi : SchwartzMap ℝ ℂ,
      atomicPairing theta a (𝓕 phi) = omega * atomicPairing theta a phi

def isAdmissibleMeasure (theta : ℝ) (a : AtomicCoefficients) : Prop :=
  polynomialGrowth a.1 ∧ polynomialGrowth a.2 ∧
    ∃ b : AtomicCoefficients,
      polynomialGrowth b.1 ∧ polynomialGrowth b.2 ∧
        ∀ phi : SchwartzMap ℝ ℂ,
          atomicPairing theta a (𝓕 phi) = atomicPairing theta b phi

def etaLogProduct (z : ℂ) : ℂ :=
  ∑' n : ℕ, Complex.log (1 - ModularForm.eta_q n z)

def etaExponentA (kappa theta : ℝ) : ℝ :=
  24 * theta - 4 * kappa

def etaExponentB (kappa theta : ℝ) : ℝ :=
  10 * kappa - 48 * theta

def generalizedEtaTail (kappa theta : ℝ) (z : UpperHalfPlane) : ℂ :=
  Complex.exp
    ((etaExponentA kappa theta : ℂ) * etaLogProduct (z : ℂ) +
      (etaExponentB kappa theta : ℂ) * etaLogProduct (2 * (z : ℂ)) +
      (etaExponentA kappa theta : ℂ) * etaLogProduct (4 * (z : ℂ)))

def generalizedEtaCoefficient (kappa theta : ℝ) (n : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 (generalizedEtaTail kappa theta)).coeff n

def evenGeneratorCoefficients (theta : ℝ) : AtomicCoefficients :=
  (generalizedEtaCoefficient (1 / 2) theta,
    generalizedEtaCoefficient (1 / 2) theta)

def oddGeneratorCoefficients (theta : ℝ) : AtomicCoefficients :=
  (fun n => generalizedEtaCoefficient (3 / 2) theta n /
      (shiftedRadius theta n : ℂ),
    fun n => -(generalizedEtaCoefficient (3 / 2) theta n /
      (shiftedRadius theta n : ℂ)))

def fourierEigenmeasureSpace (theta : ℝ) (omega : ℂ) :
    Submodule ℂ AtomicCoefficients :=
  Submodule.span ℂ {a | isFourierEigenmeasure theta omega a}

def admissibleMeasureSpace (theta : ℝ) : Submodule ℂ AtomicCoefficients :=
  Submodule.span ℂ {a | isAdmissibleMeasure theta a}

/-! ## Bridge to the implementation -/

private def bundleCoefficients {theta : ℝ} (a : AtomicCoefficients)
    (ha : polynomialGrowth a.1 ∧ polynomialGrowth a.2) : ShiftedAtomicData theta :=
  (⟨a.1, by simpa [polynomialGrowth, MeyerProblem.PolynomialGrowth] using ha.1⟩,
    ⟨a.2, by simpa [polynomialGrowth, MeyerProblem.PolynomialGrowth] using ha.2⟩)

private def coefficientsLinearMap (theta : ℝ) :
    ShiftedAtomicData theta →ₗ[ℂ] AtomicCoefficients where
  toFun a := (a.1, a.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coefficientsLinearMap_injective (theta : ℝ) :
    Function.Injective (coefficientsLinearMap theta) := by
  intro a b hab
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg Prod.fst hab
  · exact congrArg Prod.snd hab

private theorem coefficients_polynomialGrowth {theta : ℝ} (a : ShiftedAtomicData theta) :
    polynomialGrowth ((coefficientsLinearMap theta a).1) ∧
      polynomialGrowth ((coefficientsLinearMap theta a).2) := by
  constructor
  · change MeyerProblem.PolynomialGrowth (a.1 : ℕ → ℂ)
    exact a.1.property
  · change MeyerProblem.PolynomialGrowth (a.2 : ℕ → ℂ)
    exact a.2.property

@[simp]
private theorem coefficients_bundle {theta : ℝ} (a : AtomicCoefficients)
    (ha : polynomialGrowth a.1 ∧ polynomialGrowth a.2) :
    coefficientsLinearMap theta (bundleCoefficients a ha) = a := by
  rfl

private theorem pairing_coefficients {theta : ℝ} (htheta : 0 ≤ theta)
    (a : ShiftedAtomicData theta) (phi : SchwartzMap ℝ ℂ) :
    atomicPairing theta (coefficientsLinearMap theta a) phi =
      ShiftedAtomicData.toTemperedDistribution htheta a phi := by
  rfl

private theorem eigenmeasure_coefficients_iff {theta : ℝ} (htheta : 0 ≤ theta)
    (omega : ℂ) (a : ShiftedAtomicData theta) :
    isFourierEigenmeasure theta omega (coefficientsLinearMap theta a) ↔
      𝓕 (ShiftedAtomicData.toTemperedDistribution htheta a) =
        omega • ShiftedAtomicData.toTemperedDistribution htheta a := by
  constructor
  · intro ha
    ext phi
    rw [TemperedDistribution.fourier_apply]
    change atomicPairing theta (coefficientsLinearMap theta a) (𝓕 phi) =
      omega * atomicPairing theta (coefficientsLinearMap theta a) phi
    exact ha.2.2 phi
  · intro ha
    refine ⟨(coefficients_polynomialGrowth a).1,
      (coefficients_polynomialGrowth a).2, ?_⟩
    intro phi
    have hphi := congrArg (fun T : TemperedDistribution ℝ ℂ => T phi) ha
    rw [TemperedDistribution.fourier_apply] at hphi
    rw [pairing_coefficients htheta, pairing_coefficients htheta]
    change ShiftedAtomicData.toTemperedDistribution htheta a (𝓕 phi) =
      omega * ShiftedAtomicData.toTemperedDistribution htheta a phi at hphi
    exact hphi

private def meyerElementOfEigenmeasure {theta : ℝ} (htheta : 0 ≤ theta)
    (omega : ℂ) (a : ShiftedAtomicData theta)
    (ha : 𝓕 (ShiftedAtomicData.toTemperedDistribution htheta a) =
      omega • ShiftedAtomicData.toTemperedDistribution htheta a) :
    MeyerSpace theta htheta :=
  ⟨(a, omega • a), by
    rw [mem_meyerSpace_iff, ShiftedAtomicData.toTemperedDistribution_smul]
    exact ha⟩

private def sectorElementOfEigenmeasure {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) (a : ShiftedAtomicData theta)
    (ha : 𝓕 (ShiftedAtomicData.toTemperedDistribution htheta.le a) =
      w.value • ShiftedAtomicData.toTemperedDistribution htheta.le a) :
    MeyerSector htheta.le w := by
  let x := meyerElementOfEigenmeasure htheta.le w.value a ha
  have hrefDistribution :
      ShiftedAtomicData.toTemperedDistribution htheta.le
          (ShiftedAtomicData.reflect a) =
        ShiftedAtomicData.toTemperedDistribution htheta.le (w.value ^ 2 • a) := by
    calc
      ShiftedAtomicData.toTemperedDistribution htheta.le (ShiftedAtomicData.reflect a) =
          temperedReflectionCLM
            (ShiftedAtomicData.toTemperedDistribution htheta.le a) :=
        (ShiftedAtomicData.temperedReflection_toTemperedDistribution htheta.le a).symm
      _ = 𝓕 (𝓕 (ShiftedAtomicData.toTemperedDistribution htheta.le a)) :=
        (fourier_sq_eq_reflection _).symm
      _ = 𝓕 (w.value • ShiftedAtomicData.toTemperedDistribution htheta.le a) := by
        rw [ha]
      _ = w.value • 𝓕 (ShiftedAtomicData.toTemperedDistribution htheta.le a) := by
        exact map_smul (FourierTransform.fourierCLM ℂ (TemperedDistribution ℝ ℂ)) _ _
      _ = w.value • (w.value •
          ShiftedAtomicData.toTemperedDistribution htheta.le a) := by rw [ha]
      _ = ShiftedAtomicData.toTemperedDistribution htheta.le (w.value ^ 2 • a) := by
        rw [ShiftedAtomicData.toTemperedDistribution_smul, pow_two, smul_smul]
  have href : ShiftedAtomicData.reflect a = w.value ^ 2 • a :=
    ShiftedAtomicData.toTemperedDistribution_injective htheta hrefDistribution
  refine ⟨x, ?_⟩
  rw [mem_meyerSector_iff]
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · simpa [x, meyerElementOfEigenmeasure, pow_two, smul_smul] using href

private def physicalCoefficientsLinearMap {theta : ℝ} (htheta : 0 ≤ theta) :
    MeyerSpace theta htheta →ₗ[ℂ] AtomicCoefficients :=
  (coefficientsLinearMap theta).comp (MeyerSpace.physical htheta)

private theorem physicalCoefficientsLinearMap_injective {theta : ℝ} (htheta : 0 < theta) :
    Function.Injective (physicalCoefficientsLinearMap htheta.le) := by
  intro x y hxy
  apply MeyerSpace.physical_injective htheta
  exact coefficientsLinearMap_injective theta hxy

private def sectorCoefficientsLinearMap {theta : ℝ} (htheta : 0 ≤ theta)
    (w : FourierEigenvalue) : MeyerSector htheta w →ₗ[ℂ] AtomicCoefficients :=
  (physicalCoefficientsLinearMap htheta).comp (MeyerSector htheta w).subtype

private theorem sectorCoefficientsLinearMap_injective {theta : ℝ} (htheta : 0 < theta)
    (w : FourierEigenvalue) :
    Function.Injective (sectorCoefficientsLinearMap htheta.le w) := by
  intro x y hxy
  apply Subtype.ext
  exact physicalCoefficientsLinearMap_injective htheta hxy

private theorem generalizedEtaCoefficient_eq_internal (kappa theta : ℝ) (n : ℕ) :
    generalizedEtaCoefficient kappa theta n = Eta.generalizedEtaCoeff kappa theta n := by
  rfl

private theorem evenGenerator_coefficients (theta : ℝ) (htheta : 0 < theta)
    (htheta8 : theta ≤ 1 / 8) :
    coefficientsLinearMap theta
        (Classification.evenGenerator theta htheta htheta8).1.1.1 =
      evenGeneratorCoefficients theta := by
  apply Prod.ext <;> funext n
  · change (Classification.evenGenerator theta htheta htheta8).1.1.1.1.val n =
      Eta.generalizedEtaCoeff (1 / 2) theta n
    exact Classification.evenGenerator_positiveCoefficient theta htheta htheta8 n
  · change (Classification.evenGenerator theta htheta htheta8).1.1.1.2.val n =
      Eta.generalizedEtaCoeff (1 / 2) theta n
    exact Classification.evenGenerator_negativeCoefficient htheta htheta8 n

private theorem oddGenerator_coefficients (theta : ℝ) (htheta : 0 < theta)
    (htheta38 : theta ≤ 3 / 8) :
    coefficientsLinearMap theta
        (Classification.oddGenerator theta htheta htheta38).1.1.1 =
      oddGeneratorCoefficients theta := by
  apply Prod.ext <;> funext n
  · change (Classification.oddGenerator theta htheta htheta38).1.1.1.1.val n =
      Eta.generalizedEtaCoeff (3 / 2) theta n /
        (MeyerProblem.shiftedRadius theta n : ℂ)
    exact Classification.oddGenerator_positiveCoefficient theta htheta htheta38 n
  · change (Classification.oddGenerator theta htheta htheta38).1.1.1.2.val n =
      -(Eta.generalizedEtaCoeff (3 / 2) theta n /
        (MeyerProblem.shiftedRadius theta n : ℂ))
    exact Classification.oddGenerator_negativeCoefficient htheta htheta38 n

private theorem zero_polynomialGrowth : polynomialGrowth (0 : ℕ → ℂ) := by
  exact ⟨0, le_rfl, 0, by simp⟩

private theorem zero_isFourierEigenmeasure (theta : ℝ) (omega : ℂ) :
    isFourierEigenmeasure theta omega 0 := by
  refine ⟨zero_polynomialGrowth, zero_polynomialGrowth, ?_⟩
  intro phi
  simp [atomicPairing]

private theorem isFourierEigenmeasure_smul {theta : ℝ} (htheta : 0 < theta)
    {omega : ℂ} {a : AtomicCoefficients}
    (ha : isFourierEigenmeasure theta omega a) (c : ℂ) :
    isFourierEigenmeasure theta omega (c • a) := by
  let p : ShiftedAtomicData theta :=
    bundleCoefficients (theta := theta) a ⟨ha.1, ha.2.1⟩
  have hpCoefficients : coefficientsLinearMap theta p = a := coefficients_bundle a _
  have hpEigen :
      𝓕 (ShiftedAtomicData.toTemperedDistribution htheta.le p) =
        omega • ShiftedAtomicData.toTemperedDistribution htheta.le p :=
    (eigenmeasure_coefficients_iff htheta.le omega p).1 (by simpa [hpCoefficients] using ha)
  have hcEigen :
      𝓕 (ShiftedAtomicData.toTemperedDistribution htheta.le (c • p)) =
        omega • ShiftedAtomicData.toTemperedDistribution htheta.le (c • p) := by
    calc
      𝓕 (ShiftedAtomicData.toTemperedDistribution htheta.le (c • p)) =
          𝓕 (c • ShiftedAtomicData.toTemperedDistribution htheta.le p) := by
        rw [ShiftedAtomicData.toTemperedDistribution_smul]
      _ = c • 𝓕 (ShiftedAtomicData.toTemperedDistribution htheta.le p) :=
        map_smul (FourierTransform.fourierCLM ℂ (TemperedDistribution ℝ ℂ)) c _
      _ = c • (omega • ShiftedAtomicData.toTemperedDistribution htheta.le p) := by
        rw [hpEigen]
      _ = omega • (c • ShiftedAtomicData.toTemperedDistribution htheta.le p) := by
        simp only [smul_smul, mul_comm]
      _ = omega • ShiftedAtomicData.toTemperedDistribution htheta.le (c • p) := by
        rw [ShiftedAtomicData.toTemperedDistribution_smul]
  have hc := (eigenmeasure_coefficients_iff htheta.le omega (c • p)).2 hcEigen
  simpa [map_smul, hpCoefficients] using hc

private theorem evenGenerator_isFourierEigenmeasure (theta : ℝ) (htheta : 0 < theta)
    (htheta8 : theta ≤ 1 / 8) :
    isFourierEigenmeasure theta 1 (evenGeneratorCoefficients theta) := by
  rw [← evenGenerator_coefficients theta htheta htheta8]
  apply (eigenmeasure_coefficients_iff htheta.le 1 _).2
  simpa using Classification.evenGenerator_fourier theta htheta htheta8

private theorem oddGenerator_isFourierEigenmeasure (theta : ℝ) (htheta : 0 < theta)
    (htheta38 : theta ≤ 3 / 8) :
    isFourierEigenmeasure theta (-Complex.I) (oddGeneratorCoefficients theta) := by
  rw [← oddGenerator_coefficients theta htheta htheta38]
  apply (eigenmeasure_coefficients_iff htheta.le (-Complex.I) _).2
  exact Classification.oddGenerator_fourier theta htheta htheta38

private theorem evenGeneratorCoefficients_ne_zero (theta : ℝ) :
    evenGeneratorCoefficients theta ≠ 0 := by
  intro hzero
  have h := congrFun (congrArg Prod.fst hzero) 0
  change Eta.generalizedEtaCoeff (1 / 2) theta 0 = 0 at h
  rw [Eta.generalizedEtaCoeff_zero] at h
  exact one_ne_zero h

private theorem oddGeneratorCoefficients_ne_zero (theta : ℝ) (htheta : 0 < theta) :
    oddGeneratorCoefficients theta ≠ 0 := by
  intro hzero
  have h := congrFun (congrArg Prod.fst hzero) 0
  change Eta.generalizedEtaCoeff (3 / 2) theta 0 /
      (MeyerProblem.shiftedRadius theta 0 : ℂ) = 0 at h
  rw [Eta.generalizedEtaCoeff_zero, one_div] at h
  exact (inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (MeyerProblem.shiftedRadius_ne_zero htheta 0))) h

private theorem scalar_unique {g : AtomicCoefficients} (hg : g ≠ 0)
    {c d : ℂ} (h : c • g = d • g) : c = d := by
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_right hg
  rw [sub_smul, h, sub_self]

private theorem eigenmeasure_eq_zero_of_sector_eq_bot {theta : ℝ}
    (htheta : 0 < theta) (w : FourierEigenvalue) (a : AtomicCoefficients)
    (ha : isFourierEigenmeasure theta w.value a)
    (hbot : MeyerSector htheta.le w = ⊥) : a = 0 := by
  let p : ShiftedAtomicData theta :=
    bundleCoefficients (theta := theta) a ⟨ha.1, ha.2.1⟩
  have hp : coefficientsLinearMap theta p = a := coefficients_bundle a _
  have hpEigen := (eigenmeasure_coefficients_iff htheta.le w.value p).1
    (by simpa [hp] using ha)
  let x := sectorElementOfEigenmeasure htheta w p hpEigen
  have hxbot : (x.1 : MeyerSpace theta htheta.le) ∈
      (⊥ : Submodule ℂ (MeyerSpace theta htheta.le)) := by
    rw [← hbot]
    exact x.property
  have hxzero : (x.1 : MeyerSpace theta htheta.le) = 0 :=
    by simpa only [Submodule.mem_bot] using hxbot
  have hpzero : p = 0 := by
    have hphysical := congrArg (MeyerSpace.physical htheta.le) hxzero
    exact hphysical
  rw [← hp, hpzero, map_zero]

private theorem eigenmeasure_eq_smul_of_sector_eq_span {theta : ℝ}
    (htheta : 0 < theta) (w : FourierEigenvalue) (a : AtomicCoefficients)
    (ha : isFourierEigenmeasure theta w.value a)
    (g : MeyerSector htheta.le w) (b : AtomicCoefficients)
    (hgb : coefficientsLinearMap theta g.1.1.1 = b)
    (hspan : MeyerSector htheta.le w =
      Submodule.span ℂ {((g : MeyerSector htheta.le w) : MeyerSpace theta htheta.le)}) :
    ∃ c : ℂ, a = c • b := by
  let p : ShiftedAtomicData theta :=
    bundleCoefficients (theta := theta) a ⟨ha.1, ha.2.1⟩
  have hp : coefficientsLinearMap theta p = a := coefficients_bundle a _
  have hpEigen := (eigenmeasure_coefficients_iff htheta.le w.value p).1
    (by simpa [hp] using ha)
  let x := sectorElementOfEigenmeasure htheta w p hpEigen
  have hxspan : (x.1 : MeyerSpace theta htheta.le) ∈
      Submodule.span ℂ {((g : MeyerSector htheta.le w) : MeyerSpace theta htheta.le)} := by
    rw [← hspan]
    exact x.property
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxspan
  have hc' := congrArg (physicalCoefficientsLinearMap htheta.le) hc
  change c • coefficientsLinearMap theta g.1.1.1 =
    coefficientsLinearMap theta p at hc'
  rw [hgb, hp] at hc'
  exact ⟨c, hc'.symm⟩

/-! ## Direct classification -/

theorem shiftedSquareRootClassification (theta : ℝ)
    (htheta : 0 < theta) (_htheta1 : theta < 1) :
    (∀ a : AtomicCoefficients,
      isFourierEigenmeasure theta 1 a ↔
        if theta ≤ 1 / 8 then
          ∃! c : ℂ, a = c • evenGeneratorCoefficients theta
        else a = 0) ∧
    (∀ a : AtomicCoefficients,
      isFourierEigenmeasure theta (-1) a ↔ a = 0) ∧
    (∀ a : AtomicCoefficients,
      isFourierEigenmeasure theta Complex.I a ↔ a = 0) ∧
    (∀ a : AtomicCoefficients,
      isFourierEigenmeasure theta (-Complex.I) a ↔
        if theta ≤ 3 / 8 then
          ∃! c : ℂ, a = c • oddGeneratorCoefficients theta
        else a = 0) := by
  constructor
  · intro a
    by_cases htheta8 : theta ≤ 1 / 8
    · rw [ite_eq_left htheta8]
      constructor
      · intro ha
        have ha' : isFourierEigenmeasure theta FourierEigenvalue.one.value a := by
          simpa [FourierEigenvalue.value] using ha
        obtain ⟨c, hc⟩ := eigenmeasure_eq_smul_of_sector_eq_span
          htheta .one a ha'
          (Classification.evenGenerator theta htheta htheta8)
          (evenGeneratorCoefficients theta)
          (evenGenerator_coefficients theta htheta htheta8)
          (Classification.evenSector_eq_span htheta htheta8)
        refine ⟨c, hc, ?_⟩
        intro d hd
        exact scalar_unique (evenGeneratorCoefficients_ne_zero theta)
          (hd.symm.trans hc)
      · rintro ⟨c, hc, _⟩
        rw [hc]
        exact isFourierEigenmeasure_smul htheta
          (evenGenerator_isFourierEigenmeasure theta htheta htheta8) c
    · rw [ite_eq_right htheta8]
      constructor
      · intro ha
        have ha' : isFourierEigenmeasure theta FourierEigenvalue.one.value a := by
          simpa [FourierEigenvalue.value] using ha
        exact eigenmeasure_eq_zero_of_sector_eq_bot htheta .one a ha'
          (Classification.evenSector_eq_bot htheta (lt_of_not_ge htheta8))
      · rintro rfl
        exact zero_isFourierEigenmeasure theta 1
  constructor
  · intro a
    constructor
    · intro ha
      have ha' : isFourierEigenmeasure theta FourierEigenvalue.negOne.value a := by
        simpa [FourierEigenvalue.value] using ha
      exact eigenmeasure_eq_zero_of_sector_eq_bot htheta .negOne a ha'
        (Classification.negOneSector_eq_bot htheta)
    · rintro rfl
      exact zero_isFourierEigenmeasure theta (-1)
  constructor
  · intro a
    constructor
    · intro ha
      have ha' : isFourierEigenmeasure theta FourierEigenvalue.I.value a := by
        simpa [FourierEigenvalue.value] using ha
      exact eigenmeasure_eq_zero_of_sector_eq_bot htheta .I a ha'
        (Classification.iSector_eq_bot htheta)
    · rintro rfl
      exact zero_isFourierEigenmeasure theta Complex.I
  · intro a
    by_cases htheta38 : theta ≤ 3 / 8
    · rw [ite_eq_left htheta38]
      constructor
      · intro ha
        have ha' : isFourierEigenmeasure theta FourierEigenvalue.negI.value a := by
          simpa [FourierEigenvalue.value] using ha
        obtain ⟨c, hc⟩ := eigenmeasure_eq_smul_of_sector_eq_span
          htheta .negI a ha'
          (Classification.oddGenerator theta htheta htheta38)
          (oddGeneratorCoefficients theta)
          (oddGenerator_coefficients theta htheta htheta38)
          (Classification.oddSector_eq_span htheta htheta38)
        refine ⟨c, hc, ?_⟩
        intro d hd
        exact scalar_unique (oddGeneratorCoefficients_ne_zero theta htheta)
          (hd.symm.trans hc)
      · rintro ⟨c, hc, _⟩
        rw [hc]
        exact isFourierEigenmeasure_smul htheta
          (oddGenerator_isFourierEigenmeasure theta htheta htheta38) c
    · rw [ite_eq_right htheta38]
      constructor
      · intro ha
        have ha' : isFourierEigenmeasure theta FourierEigenvalue.negI.value a := by
          simpa [FourierEigenvalue.value] using ha
        exact eigenmeasure_eq_zero_of_sector_eq_bot htheta .negI a ha'
          (Classification.oddSector_eq_bot htheta (lt_of_not_ge htheta38))
      · rintro rfl
        exact zero_isFourierEigenmeasure theta (-Complex.I)

/-! ## Dimension transport -/

private theorem sector_range_eq_fourierEigenmeasureSpace (theta : ℝ)
    (htheta : 0 < theta) (w : FourierEigenvalue) :
    LinearMap.range (sectorCoefficientsLinearMap htheta.le w) =
      fourierEigenmeasureSpace theta w.value := by
  apply le_antisymm
  · rintro a ⟨x, rfl⟩
    apply Submodule.subset_span
    apply (eigenmeasure_coefficients_iff htheta.le w.value x.1.1.1).2
    exact meyerSector_fourier_physical htheta.le w x
  · rw [fourierEigenmeasureSpace, Submodule.span_le]
    intro a ha
    let p : ShiftedAtomicData theta :=
      bundleCoefficients (theta := theta) a ⟨ha.1, ha.2.1⟩
    have hp : coefficientsLinearMap theta p = a := coefficients_bundle a _
    have hpEigen := (eigenmeasure_coefficients_iff htheta.le w.value p).1
      (by simpa [hp] using ha)
    let x := sectorElementOfEigenmeasure htheta w p hpEigen
    refine ⟨x, ?_⟩
    exact hp

private theorem physical_range_eq_admissibleMeasureSpace (theta : ℝ)
    (htheta : 0 < theta) :
    LinearMap.range (physicalCoefficientsLinearMap htheta.le) =
      admissibleMeasureSpace theta := by
  apply le_antisymm
  · rintro a ⟨x, rfl⟩
    apply Submodule.subset_span
    refine ⟨(coefficients_polynomialGrowth x.1.1).1,
      (coefficients_polynomialGrowth x.1.1).2,
      coefficientsLinearMap theta x.1.2,
      (coefficients_polynomialGrowth x.1.2).1,
      (coefficients_polynomialGrowth x.1.2).2, ?_⟩
    intro phi
    have hx := MeyerSpace.fourier_physical_eq_spectral htheta.le x
    have hphi := congrArg (fun T : TemperedDistribution ℝ ℂ => T phi) hx
    rw [TemperedDistribution.fourier_apply] at hphi
    exact hphi
  · rw [admissibleMeasureSpace, Submodule.span_le]
    intro a ha
    rcases ha with ⟨hapos, haneg, b, hbpos, hbneg, hab⟩
    let p : ShiftedAtomicData theta :=
      bundleCoefficients (theta := theta) a ⟨hapos, haneg⟩
    let q : ShiftedAtomicData theta :=
      bundleCoefficients (theta := theta) b ⟨hbpos, hbneg⟩
    have hp : coefficientsLinearMap theta p = a := coefficients_bundle a _
    have hq : coefficientsLinearMap theta q = b := coefficients_bundle b _
    have hfourier :
        𝓕 (ShiftedAtomicData.toTemperedDistribution htheta.le p) =
          ShiftedAtomicData.toTemperedDistribution htheta.le q := by
      ext phi
      rw [TemperedDistribution.fourier_apply]
      change atomicPairing theta a (𝓕 phi) = atomicPairing theta b phi
      exact hab phi
    let x : MeyerSpace theta htheta.le :=
      ⟨(p, q), (mem_meyerSpace_iff htheta.le).2 hfourier⟩
    refine ⟨x, ?_⟩
    exact hp

private theorem admissibleMeasureSpace_moduleFinite (theta : ℝ) (htheta : 0 < theta) :
    Module.Finite ℂ (admissibleMeasureSpace theta) := by
  rw [← physical_range_eq_admissibleMeasureSpace theta htheta]
  let _ : Module.Finite ℂ (MeyerSpace theta htheta.le) :=
    Classification.meyerSpace_moduleFinite htheta
  exact Module.Finite.range (physicalCoefficientsLinearMap htheta.le)

private theorem sector_finrank_eq_internal (theta : ℝ) (htheta : 0 < theta)
    (w : FourierEigenvalue) :
    Module.finrank ℂ (fourierEigenmeasureSpace theta w.value) =
      Module.finrank ℂ (MeyerSector htheta.le w) := by
  rw [← sector_range_eq_fourierEigenmeasureSpace theta htheta w]
  exact (LinearEquiv.finrank_eq
    (LinearEquiv.ofInjective (sectorCoefficientsLinearMap htheta.le w)
      (sectorCoefficientsLinearMap_injective htheta w))).symm

private theorem admissible_finrank_eq_internal (theta : ℝ) (htheta : 0 < theta) :
    Module.finrank ℂ (admissibleMeasureSpace theta) =
      Module.finrank ℂ (MeyerSpace theta htheta.le) := by
  rw [← physical_range_eq_admissibleMeasureSpace theta htheta]
  exact (LinearEquiv.finrank_eq
    (LinearEquiv.ofInjective (physicalCoefficientsLinearMap htheta.le)
      (physicalCoefficientsLinearMap_injective htheta))).symm

theorem shiftedSquareRootDimensionFormula (theta : ℝ)
    (htheta : 0 < theta) (_htheta1 : theta < 1) :
    Module.Finite ℂ (admissibleMeasureSpace theta) ∧
    Module.finrank ℂ (fourierEigenmeasureSpace theta 1) =
        (if theta ≤ 1 / 8 then 1 else 0) ∧
    Module.finrank ℂ (fourierEigenmeasureSpace theta (-1)) = 0 ∧
    Module.finrank ℂ (fourierEigenmeasureSpace theta Complex.I) = 0 ∧
    Module.finrank ℂ (fourierEigenmeasureSpace theta (-Complex.I)) =
        (if theta ≤ 3 / 8 then 1 else 0) ∧
    Module.finrank ℂ (admissibleMeasureSpace theta) =
      if theta ≤ 1 / 8 then 2 else if theta ≤ 3 / 8 then 1 else 0 := by
  constructor
  · exact admissibleMeasureSpace_moduleFinite theta htheta
  constructor
  · change Module.finrank ℂ
      (fourierEigenmeasureSpace theta FourierEigenvalue.one.value) = _
    rw [sector_finrank_eq_internal theta htheta .one]
    exact Classification.evenSector_finrank htheta
  constructor
  · change Module.finrank ℂ
      (fourierEigenmeasureSpace theta FourierEigenvalue.negOne.value) = 0
    rw [sector_finrank_eq_internal theta htheta .negOne]
    exact Classification.negOneSector_finrank_eq_zero htheta
  constructor
  · change Module.finrank ℂ
      (fourierEigenmeasureSpace theta FourierEigenvalue.I.value) = 0
    rw [sector_finrank_eq_internal theta htheta .I]
    exact Classification.iSector_finrank_eq_zero htheta
  constructor
  · change Module.finrank ℂ
      (fourierEigenmeasureSpace theta FourierEigenvalue.negI.value) = _
    rw [sector_finrank_eq_internal theta htheta .negI]
    exact Classification.oddSector_finrank htheta
  · rw [admissible_finrank_eq_internal theta htheta,
      Classification.meyerSpace_finrank htheta]
    split_ifs <;> norm_num
    all_goals linarith

end

end MeyerProblem.Palomar
