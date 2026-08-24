import MeyerProblem.Classification.Main
import Mathlib.Util.AssertNoSorry

/-!
# Complete classification regression checks

These checks pin the four sector classifications, both inclusive endpoints, the three total-space
dimensions, unique generator decompositions, and the locally finite Radon-facing conclusions.
-/

namespace MeyerProblem.Checks

noncomputable section

open MeyerProblem.Classification

example {theta : ℝ} (htheta : 0 < theta) (htheta8 : theta ≤ 1 / 8) :
    MeyerSector htheta.le .one =
      Submodule.span ℂ {((evenGenerator theta htheta htheta8 :
        MeyerSector htheta.le .one) : MeyerSpace theta htheta.le)} :=
  evenSector_eq_span htheta htheta8

example {theta : ℝ} (htheta : 0 < theta) (htheta8 : 1 / 8 < theta) :
    MeyerSector htheta.le .one = ⊥ :=
  evenSector_eq_bot htheta htheta8

example {theta : ℝ} (htheta : 0 < theta) :
    MeyerSector htheta.le .negOne = ⊥ ∧ MeyerSector htheta.le .I = ⊥ :=
  ⟨minusOneSector_eq_bot htheta, plusISector_eq_bot htheta⟩

example {theta : ℝ} (htheta : 0 < theta) (htheta38 : theta ≤ 3 / 8) :
    MeyerSector htheta.le .negI =
      Submodule.span ℂ {((oddGenerator theta htheta htheta38 :
        MeyerSector htheta.le .negI) : MeyerSpace theta htheta.le)} :=
  oddSector_eq_span htheta htheta38

example {theta : ℝ} (htheta : 0 < theta) (htheta38 : 3 / 8 < theta) :
    MeyerSector htheta.le .negI = ⊥ :=
  oddSector_eq_bot htheta htheta38

example {theta : ℝ} (htheta : 0 < theta) :=
  evenSector_eq_span_or_bot htheta

example {theta : ℝ} (htheta : 0 < theta) :=
  oddSector_eq_span_or_bot htheta

example {theta : ℝ} (htheta : 0 < theta) :
    MeyerSector htheta.le .negOne = ⊥ ∧ MeyerSector htheta.le .I = ⊥ :=
  remainingSectors_eq_bot htheta

example : Module.finrank ℂ (MeyerSpace (1 / 8 : ℝ) (by norm_num)) = 2 :=
  meyerSpace_finrank_eq_two (theta := (1 / 8 : ℝ)) (by norm_num) (by norm_num)

example : Module.finrank ℂ (MeyerSpace (1 / 4 : ℝ) (by norm_num)) = 1 :=
  meyerSpace_finrank_eq_one (theta := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)

example : Module.finrank ℂ (MeyerSpace (3 / 8 : ℝ) (by norm_num)) = 1 :=
  meyerSpace_finrank_eq_one (theta := (3 / 8 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)

example : Module.finrank ℂ (MeyerSpace (1 / 2 : ℝ) (by norm_num)) = 0 :=
  meyerSpace_finrank_eq_zero (theta := (1 / 2 : ℝ)) (by norm_num) (by norm_num)

example {theta : ℝ} (htheta : 0 < theta) (htheta1 : theta < 1) :
    Module.finrank ℂ (MeyerSpace theta htheta.le) =
      (if theta ≤ 1 / 8 then 1 else 0) +
        (if theta ≤ 3 / 8 then 1 else 0) :=
  shiftedSquareRootDimensionFormula htheta htheta1

example {theta : ℝ} (htheta : 0 < theta) (htheta8 : theta ≤ 1 / 8)
    (x : MeyerSpace theta htheta.le) :
    ∃! p : ℂ × ℂ,
      p.1 • (evenGenerator theta htheta htheta8).1 +
          p.2 • (oddGenerator theta htheta (by linarith)).1 = x :=
  existsUnique_even_odd_decomposition htheta htheta8 x

example {theta : ℝ} (htheta : 0 < theta)
    (htheta8 : 1 / 8 < theta) (htheta38 : theta ≤ 3 / 8)
    (x : MeyerSpace theta htheta.le) :
    ∃! d : ℂ, d • (oddGenerator theta htheta htheta38).1 = x :=
  existsUnique_odd_decomposition htheta htheta8 htheta38 x

example {theta : ℝ} (htheta : 0 < theta) (htheta38 : 3 / 8 < theta) :
    MeyerSpace theta htheta.le = ⊥ :=
  meyerSpace_eq_bot htheta htheta38

example {theta : ℝ} (htheta : 0 < theta) (htheta1 : theta < 1) :=
  shiftedSquareRootClassification htheta htheta1

example {theta : ℝ} (htheta : 0 < theta) (htheta8 : theta ≤ 1 / 8)
    (x : MeyerSpace theta htheta.le) :
    ∃ c d : ℂ, ∀ s n,
      (physicalRadonMeasure htheta.le x).singletonMass
          (signedShiftedRadius theta s n) =
        c * Eta.generalizedEtaCoeff (1 / 2) theta n +
          match s with
          | .positive => d * (Eta.generalizedEtaCoeff (3 / 2) theta n /
              (shiftedRadius theta n : ℂ))
          | .negative => -(d * (Eta.generalizedEtaCoeff (3 / 2) theta n /
              (shiftedRadius theta n : ℂ))) :=
  exists_physicalRadon_singletonMass_even_odd htheta htheta8 x

example {theta : ℝ} (htheta : 0 ≤ theta) (x : MeyerSpace theta htheta) :
    (physicalRadonMeasure htheta x).support ⊆ shiftedRootSet theta :=
  physicalRadon_support_subset_shiftedRootSet htheta x

example {theta : ℝ} (htheta : 0 ≤ theta) (x : MeyerSpace theta htheta) :
    MeasureTheory.IsLocallyFiniteMeasure
      (physicalRadonMeasure htheta x).totalVariation :=
  physicalRadon_totalVariation_isLocallyFiniteMeasure htheta x

example {theta : ℝ} (htheta : 0 < theta) (htheta1 : theta < 1)
    (x : MeyerSpace theta htheta.le) :=
  atomicRadonClassification htheta htheta1 x

assert_no_sorry MeyerProblem.Classification.evenSector_eq_span
assert_no_sorry MeyerProblem.Classification.evenSector_eq_bot
assert_no_sorry MeyerProblem.Classification.negOneSector_eq_bot
assert_no_sorry MeyerProblem.Classification.minusOneSector_eq_bot
assert_no_sorry MeyerProblem.Classification.oddSector_eq_span
assert_no_sorry MeyerProblem.Classification.oddSector_eq_bot
assert_no_sorry MeyerProblem.Classification.iSector_eq_bot
assert_no_sorry MeyerProblem.Classification.plusISector_eq_bot
assert_no_sorry MeyerProblem.Classification.evenSector_eq_span_or_bot
assert_no_sorry MeyerProblem.Classification.oddSector_eq_span_or_bot
assert_no_sorry MeyerProblem.Classification.remainingSectors_eq_bot
assert_no_sorry MeyerProblem.Classification.evenSector_finrank
assert_no_sorry MeyerProblem.Classification.oddSector_finrank
assert_no_sorry MeyerProblem.Classification.meyerSpace_finrank
assert_no_sorry MeyerProblem.Classification.meyerSpace_moduleFinite
assert_no_sorry MeyerProblem.Classification.meyerSpace_finrank_eq_two
assert_no_sorry MeyerProblem.Classification.meyerSpace_finrank_eq_one
assert_no_sorry MeyerProblem.Classification.meyerSpace_finrank_eq_zero
assert_no_sorry MeyerProblem.Classification.shiftedSquareRootDimensionFormula
assert_no_sorry MeyerProblem.Classification.existsUnique_even_odd_decomposition
assert_no_sorry MeyerProblem.Classification.existsUnique_odd_decomposition
assert_no_sorry MeyerProblem.Classification.meyerSpace_eq_bot
assert_no_sorry MeyerProblem.Classification.shiftedSquareRootClassification
assert_no_sorry MeyerProblem.Classification.exists_physicalRadon_singletonMass_even_odd
assert_no_sorry MeyerProblem.Classification.exists_physicalRadon_singletonMass_odd
assert_no_sorry MeyerProblem.Classification.physicalRadon_support_subset_shiftedRootSet
assert_no_sorry MeyerProblem.Classification.physicalRadon_totalVariation_isLocallyFiniteMeasure
assert_no_sorry MeyerProblem.Classification.atomicRadonClassification

end


end MeyerProblem.Checks
