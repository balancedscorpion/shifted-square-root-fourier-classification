import MeyerProblem.Classification.Thresholds
import MeyerProblem.Series.EtaProductExistence
import MeyerProblem.Series.MeasureSeriesEquivalence

/-!
# Canonical eta-product generators of the surviving Fourier sectors

The positive-sign eta-product series of weights `1 / 2` and `3 / 2` lie in the admissible
parameter range exactly up to the even and odd cusp thresholds.  The established sector/series
equivalences therefore give canonical inverse images in the Fourier sectors `.one` and `.negI`.
-/

namespace MeyerProblem

noncomputable section

open scoped FourierTransform

namespace Classification

private theorem theta_lt_one_of_le_one_eighth {theta : ℝ}
    (htheta8 : theta ≤ 1 / 8) : theta < 1 := by
  norm_num at htheta8 ⊢
  linarith

private theorem theta_lt_one_of_le_three_eighths {theta : ℝ}
    (htheta38 : theta ≤ 3 / 8) : theta < 1 := by
  norm_num at htheta38 ⊢
  linarith

/-- The canonical positive-sign weight-one-half eta-product series at the even threshold. -/
def evenEtaSeries (theta : ℝ) (htheta : 0 < theta) (htheta8 : theta ≤ 1 / 8) :
    AutomorphicSeries (1 / 2) theta (1 : ℂ) :=
  etaProductAutomorphicSeriesInRange (1 / 2) theta
    (by norm_num) (by norm_num) htheta
    (theta_lt_one_of_le_one_eighth htheta8)
    ((even_cuspHalfOrder_nonneg_iff theta).2 htheta8)

/-- The canonical positive-sign weight-three-halves eta-product series at the odd threshold. -/
def oddEtaSeries (theta : ℝ) (htheta : 0 < theta) (htheta38 : theta ≤ 3 / 8) :
    AutomorphicSeries (3 / 2) theta (1 : ℂ) :=
  etaProductAutomorphicSeriesInRange (3 / 2) theta
    (by norm_num) (by norm_num) htheta
    (theta_lt_one_of_le_three_eighths htheta38)
    ((odd_cuspHalfOrder_nonneg_iff theta).2 htheta38)

@[simp]
theorem coeff_evenEtaSeries (theta : ℝ) (htheta : 0 < theta)
    (htheta8 : theta ≤ 1 / 8) (n : ℕ) :
    AutomorphicSeries.coeff (evenEtaSeries theta htheta htheta8) n =
      Eta.generalizedEtaCoeff (1 / 2) theta n := by
  unfold evenEtaSeries
  exact AutomorphicSeries.coeff_etaProductAutomorphicSeriesInRange
    (1 / 2) theta _ _ _ _ _ n

@[simp]
theorem coeff_oddEtaSeries (theta : ℝ) (htheta : 0 < theta)
    (htheta38 : theta ≤ 3 / 8) (n : ℕ) :
    AutomorphicSeries.coeff (oddEtaSeries theta htheta htheta38) n =
      Eta.generalizedEtaCoeff (3 / 2) theta n := by
  unfold oddEtaSeries
  exact AutomorphicSeries.coeff_etaProductAutomorphicSeriesInRange
    (3 / 2) theta _ _ _ _ _ n

@[simp]
theorem toFun_evenEtaSeries (theta : ℝ) (htheta : 0 < theta)
    (htheta8 : theta ≤ 1 / 8) (z : UpperHalfPlane) :
    AutomorphicSeries.toFun (evenEtaSeries theta htheta htheta8) z =
      Eta.generalizedEtaProduct (1 / 2) theta z := by
  unfold evenEtaSeries
  exact AutomorphicSeries.toFun_etaProductAutomorphicSeriesInRange
    (1 / 2) theta _ _ _ _ _ z

@[simp]
theorem toFun_oddEtaSeries (theta : ℝ) (htheta : 0 < theta)
    (htheta38 : theta ≤ 3 / 8) (z : UpperHalfPlane) :
    AutomorphicSeries.toFun (oddEtaSeries theta htheta htheta38) z =
      Eta.generalizedEtaProduct (3 / 2) theta z := by
  unfold oddEtaSeries
  exact AutomorphicSeries.toFun_etaProductAutomorphicSeriesInRange
    (3 / 2) theta _ _ _ _ _ z

theorem evenEtaSeries_ne_zero (theta : ℝ) (htheta : 0 < theta)
    (htheta8 : theta ≤ 1 / 8) : evenEtaSeries theta htheta htheta8 ≠ 0 := by
  unfold evenEtaSeries
  exact AutomorphicSeries.etaProductAutomorphicSeriesInRange_ne_zero
    (1 / 2) theta _ _ _ _ _

theorem oddEtaSeries_ne_zero (theta : ℝ) (htheta : 0 < theta)
    (htheta38 : theta ≤ 3 / 8) : oddEtaSeries theta htheta htheta38 ≠ 0 := by
  unfold oddEtaSeries
  exact AutomorphicSeries.etaProductAutomorphicSeriesInRange_ne_zero
    (3 / 2) theta _ _ _ _ _

/-- The explicit even eta-product generator in the Fourier eigenvalue `1` sector. -/
def evenGenerator (theta : ℝ) (htheta : 0 < theta) (htheta8 : theta ≤ 1 / 8) :
    MeyerSector htheta.le .one :=
  (oneSectorAutomorphicSeriesEquiv htheta).symm
    (evenEtaSeries theta htheta htheta8)

/-- The explicit odd eta-product generator in the Fourier eigenvalue `-i` sector. -/
def oddGenerator (theta : ℝ) (htheta : 0 < theta) (htheta38 : theta ≤ 3 / 8) :
    MeyerSector htheta.le .negI :=
  (negISectorAutomorphicSeriesEquiv htheta).symm
    (oddEtaSeries theta htheta htheta38)

/-- The even generator maps back to precisely the canonical weight-one-half eta series. -/
@[simp]
theorem oneSectorAutomorphicSeriesEquiv_evenGenerator
    (theta : ℝ) (htheta : 0 < theta) (htheta8 : theta ≤ 1 / 8) :
    oneSectorAutomorphicSeriesEquiv htheta (evenGenerator theta htheta htheta8) =
      evenEtaSeries theta htheta htheta8 :=
  (oneSectorAutomorphicSeriesEquiv htheta).apply_symm_apply _

/-- The odd generator maps back to precisely the canonical weight-three-halves eta series. -/
@[simp]
theorem negISectorAutomorphicSeriesEquiv_oddGenerator
    (theta : ℝ) (htheta : 0 < theta) (htheta38 : theta ≤ 3 / 8) :
    negISectorAutomorphicSeriesEquiv htheta (oddGenerator theta htheta htheta38) =
      oddEtaSeries theta htheta htheta38 :=
  (negISectorAutomorphicSeriesEquiv htheta).apply_symm_apply _

/-- The even eta generator is nonzero, including at `theta = 1 / 8`. -/
theorem evenGenerator_ne_zero (theta : ℝ) (htheta : 0 < theta)
    (htheta8 : theta ≤ 1 / 8) : evenGenerator theta htheta htheta8 ≠ 0 := by
  intro hzero
  apply evenEtaSeries_ne_zero theta htheta htheta8
  have himage := congrArg (oneSectorAutomorphicSeriesEquiv htheta) hzero
  simpa using himage

/-- The odd eta generator is nonzero, including at `theta = 3 / 8`. -/
theorem oddGenerator_ne_zero (theta : ℝ) (htheta : 0 < theta)
    (htheta38 : theta ≤ 3 / 8) : oddGenerator theta htheta htheta38 ≠ 0 := by
  intro hzero
  apply oddEtaSeries_ne_zero theta htheta htheta38
  have himage := congrArg (negISectorAutomorphicSeriesEquiv htheta) hzero
  simpa using himage

/-- The even generator, viewed in the admissible Meyer space, belongs to the `1` sector. -/
theorem evenGenerator_mem_oneSector (theta : ℝ) (htheta : 0 < theta)
    (htheta8 : theta ≤ 1 / 8) :
    (evenGenerator theta htheta htheta8).1 ∈ MeyerSector htheta.le .one :=
  (evenGenerator theta htheta htheta8).property

/-- The odd generator, viewed in the admissible Meyer space, belongs to the `-i` sector. -/
theorem oddGenerator_mem_negISector (theta : ℝ) (htheta : 0 < theta)
    (htheta38 : theta ≤ 3 / 8) :
    (oddGenerator theta htheta htheta38).1 ∈ MeyerSector htheta.le .negI :=
  (oddGenerator theta htheta htheta38).property

/-- The canonical Fourier endomorphism fixes the even generator. -/
@[simp]
theorem meyerFourier_evenGenerator (theta : ℝ) (htheta : 0 < theta)
    (htheta8 : theta ≤ 1 / 8) :
    meyerFourier htheta.le (evenGenerator theta htheta htheta8).1 =
      (evenGenerator theta htheta htheta8).1 := by
  have heigen := (mem_meyerSector_iff htheta.le).1
    (evenGenerator_mem_oneSector theta htheta htheta8)
  simpa using heigen

/-- The canonical Fourier endomorphism acts by `-i` on the odd generator. -/
@[simp]
theorem meyerFourier_oddGenerator (theta : ℝ) (htheta : 0 < theta)
    (htheta38 : theta ≤ 3 / 8) :
    meyerFourier htheta.le (oddGenerator theta htheta htheta38).1 =
      (-Complex.I) • (oddGenerator theta htheta htheta38).1 := by
  exact (mem_meyerSector_iff htheta.le).1
    (oddGenerator_mem_negISector theta htheta htheta38)

/-- Roadmap gate C01: the physical atomic distribution of the even generator is a `+1`
Fourier eigenvector. -/
theorem evenGenerator_fourier (theta : ℝ) (htheta : 0 < theta)
    (htheta8 : theta ≤ 1 / 8) :
    𝓕 (ShiftedAtomicData.toTemperedDistribution htheta.le
        (evenGenerator theta htheta htheta8).1.1.1) =
      ShiftedAtomicData.toTemperedDistribution htheta.le
        (evenGenerator theta htheta htheta8).1.1.1 := by
  simpa using meyerSector_fourier_physical htheta.le .one
    (evenGenerator theta htheta htheta8)

/-- Roadmap gate C02: the physical atomic distribution of the odd generator is a `-i`
Fourier eigenvector. -/
theorem oddGenerator_fourier (theta : ℝ) (htheta : 0 < theta)
    (htheta38 : theta ≤ 3 / 8) :
    𝓕 (ShiftedAtomicData.toTemperedDistribution htheta.le
        (oddGenerator theta htheta htheta38).1.1.1) =
      (-Complex.I) • ShiftedAtomicData.toTemperedDistribution htheta.le
        (oddGenerator theta htheta htheta38).1.1.1 := by
  exact meyerSector_fourier_physical htheta.le .negI
    (oddGenerator theta htheta htheta38)

/-- The physical coefficients of the even generator are the eta coefficients on both signs. -/
@[simp]
theorem evenGenerator_physical (theta : ℝ) (htheta : 0 < theta)
    (htheta8 : theta ≤ 1 / 8) :
    (evenGenerator theta htheta htheta8).1.1.1 =
      ShiftedAtomicData.ofEven (evenEtaSeries theta htheta htheta8).1 := by
  rfl

/-- The physical coefficients of the odd generator are the eta coefficients divided by their
positive shifted radii and extended oddly to the negative roots. -/
@[simp]
theorem oddGenerator_physical (theta : ℝ) (htheta : 0 < theta)
    (htheta38 : theta ≤ 3 / 8) :
    (oddGenerator theta htheta htheta38).1.1.1 =
      ShiftedAtomicData.ofOdd
        (OddAtomicData.radiusUnweighted htheta (oddEtaSeries theta htheta htheta38).1) := by
  rfl

/-- Positive-root coefficients of the even generator are the weight-one-half eta coefficients. -/
@[simp]
theorem evenGenerator_positiveCoefficient (theta : ℝ) (htheta : 0 < theta)
    (htheta8 : theta ≤ 1 / 8) (n : ℕ) :
    (evenGenerator theta htheta htheta8).1.1.1.1.val n =
      Eta.generalizedEtaCoeff (1 / 2) theta n := by
  have hphysical := congrArg (fun a : ShiftedAtomicData theta ↦ a.1.val n)
    (evenGenerator_physical theta htheta htheta8)
  calc
    (evenGenerator theta htheta htheta8).1.1.1.1.val n =
        AutomorphicSeries.coeff (evenEtaSeries theta htheta htheta8) n := by
      simpa only [ShiftedAtomicData.ofEven_apply, AutomorphicSeries.coeff_apply]
        using hphysical
    _ = Eta.generalizedEtaCoeff (1 / 2) theta n :=
      coeff_evenEtaSeries theta htheta htheta8 n

/-- Positive-root coefficients of the odd generator are the weight-three-halves eta
coefficients divided by the positive shifted radius. -/
@[simp]
theorem oddGenerator_positiveCoefficient (theta : ℝ) (htheta : 0 < theta)
    (htheta38 : theta ≤ 3 / 8) (n : ℕ) :
    (oddGenerator theta htheta htheta38).1.1.1.1.val n =
      Eta.generalizedEtaCoeff (3 / 2) theta n / (shiftedRadius theta n : ℂ) := by
  have hphysical := congrArg (fun a : ShiftedAtomicData theta ↦ a.1.val n)
    (oddGenerator_physical theta htheta htheta38)
  calc
    (oddGenerator theta htheta htheta38).1.1.1.1.val n =
        AutomorphicSeries.coeff (oddEtaSeries theta htheta htheta38) n /
          (shiftedRadius theta n : ℂ) := by
      simpa only [ShiftedAtomicData.ofOdd_apply, OddAtomicData.radiusUnweighted_apply,
        AutomorphicSeries.coeff_apply] using hphysical
    _ = Eta.generalizedEtaCoeff (3 / 2) theta n /
        (shiftedRadius theta n : ℂ) := by
      rw [coeff_oddEtaSeries]

end Classification

end

end MeyerProblem
