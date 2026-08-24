# Proof dependency map

This document maps the roadmap's mathematical dependency graph and ordered labels to the current
Lean API. A row records where a claim is represented; it does not by itself certify a clean build,
branch protection, owner approval, or a GitHub Actions result. Build evidence belongs in
[`verification-log.md`](verification-log.md), and repository governance is described separately in
[`ci-cd-flow.md`](ci-cd-flow.md).

All declarations use the `MeyerProblem` namespace. Principal declarations are reachable through
the public import `MeyerProblem.lean`; optional appendix declarations are instead reachable through
the independent `MeyerProblemAppendix.lean` root and are deliberately absent from the principal
root. The first declaration in a group is fully qualified; following short names remain in the
same namespace unless another namespace is written explicitly. The roadmap labels are
traceability identifiers, so a label may map to more than one implementation theorem.

## Main dependency graph

```mermaid
flowchart TD
  B["Pinned project and API baseline"]
  N["Fourier normalization and order-four algebra"]
  SR["Shifted roots and polynomial growth"]
  AD["Atomic data, tempered sums, support, recovery"]
  FS["Meyer space, Fourier sectors, projectors"]
  GS["Gaussian Schwartz maps and exact transforms"]
  GT["Gaussian parameter holomorphy and totality"]
  QS["Shifted q-series and boundary growth"]
  MS["Atomic/series correspondence and equivalences"]
  EL["Canonical eta logarithm and real powers"]
  EP["Generalized eta product and q-expansion"]
  GR["Gamma_0(4), cocycle witnesses, and cusps"]
  CE["Cusp estimates, coefficient growth, eta existence"]
  QR["Weight-zero quotient and rigidity"]
  CG["Explicit generators and threshold transfer"]
  CL["Four-sector classification and dimensions"]
  RA["Locally finite atomic Radon classification"]

  B --> N
  B --> SR
  B --> EL
  SR --> AD
  N --> FS
  AD --> FS
  N --> GS
  GS --> GT
  SR --> QS
  AD --> MS
  FS --> MS
  GT --> MS
  QS --> MS
  EL --> EP
  EP --> GR
  GR --> CE
  EP --> CE
  MS --> QR
  CE --> QR
  QR --> CG
  MS --> CG
  CG --> CL
  FS --> CL
  AD --> RA
  CL --> RA
```

The corresponding implementation modules are:

| Layer | Principal Lean files |
|---|---|
| Shared baseline | [`Basic.lean`](../MeyerProblem/Basic.lean), [`Analytic/RightHalfPlanePower.lean`](../MeyerProblem/Analytic/RightHalfPlanePower.lean) |
| Fourier convention | [`FourierNormalization.lean`](../MeyerProblem/FourierNormalization.lean), [`LinearAlgebra/FourierOrderFour.lean`](../MeyerProblem/LinearAlgebra/FourierOrderFour.lean) |
| Shifted atomic foundation | [`PolynomialGrowth.lean`](../MeyerProblem/PolynomialGrowth.lean), [`Atomic/ShiftedRoots.lean`](../MeyerProblem/Atomic/ShiftedRoots.lean), [`Atomic/ShiftedGrowth.lean`](../MeyerProblem/Atomic/ShiftedGrowth.lean), [`Atomic/Data.lean`](../MeyerProblem/Atomic/Data.lean) |
| Distribution and recovery | [`Atomic/LocalAction.lean`](../MeyerProblem/Atomic/LocalAction.lean), [`Atomic/TemperedDistribution.lean`](../MeyerProblem/Atomic/TemperedDistribution.lean), [`Atomic/Bump.lean`](../MeyerProblem/Atomic/Bump.lean), [`Atomic/Support.lean`](../MeyerProblem/Atomic/Support.lean), [`Atomic/TemperedGrowth.lean`](../MeyerProblem/Atomic/TemperedGrowth.lean) |
| Fourier sectors | [`Atomic/Sectors.lean`](../MeyerProblem/Atomic/Sectors.lean), [`Atomic/SectorCoefficients.lean`](../MeyerProblem/Atomic/SectorCoefficients.lean) |
| Gaussian analysis | [`Gaussian/Schwartz.lean`](../MeyerProblem/Gaussian/Schwartz.lean), [`Gaussian/Fourier.lean`](../MeyerProblem/Gaussian/Fourier.lean), [`Gaussian/ParameterHolomorphy.lean`](../MeyerProblem/Gaussian/ParameterHolomorphy.lean), [`Gaussian/Hermite.lean`](../MeyerProblem/Gaussian/Hermite.lean), [`Gaussian/Totality.lean`](../MeyerProblem/Gaussian/Totality.lean) |
| Series correspondence | [`Series/ShiftedQSeries.lean`](../MeyerProblem/Series/ShiftedQSeries.lean), [`Series/AutomorphicSeries.lean`](../MeyerProblem/Series/AutomorphicSeries.lean), [`Series/BoundaryGrowth.lean`](../MeyerProblem/Series/BoundaryGrowth.lean), [`Series/MeasureSeriesCorrespondence.lean`](../MeyerProblem/Series/MeasureSeriesCorrespondence.lean), [`Series/MeasureSeriesEquivalence.lean`](../MeyerProblem/Series/MeasureSeriesEquivalence.lean) |
| Eta and automorphy | [`Eta/CanonicalLog.lean`](../MeyerProblem/Eta/CanonicalLog.lean), [`Eta/Transformations.lean`](../MeyerProblem/Eta/Transformations.lean), [`Eta/RealPowers.lean`](../MeyerProblem/Eta/RealPowers.lean), [`Eta/GeneralizedProduct.lean`](../MeyerProblem/Eta/GeneralizedProduct.lean), [`Eta/QExpansion.lean`](../MeyerProblem/Eta/QExpansion.lean), [`Eta/CuspConstants.lean`](../MeyerProblem/Eta/CuspConstants.lean), [`Series/EtaProductSeries.lean`](../MeyerProblem/Series/EtaProductSeries.lean), [`Series/EtaProductExistence.lean`](../MeyerProblem/Series/EtaProductExistence.lean) |
| Group and cusps | [`Modular/Matrices.lean`](../MeyerProblem/Modular/Matrices.lean), [`Modular/Gamma0Four.lean`](../MeyerProblem/Modular/Gamma0Four.lean), [`Modular/RealWeightAutomorphy.lean`](../MeyerProblem/Modular/RealWeightAutomorphy.lean), [`Modular/Cusps.lean`](../MeyerProblem/Modular/Cusps.lean), [`Modular/CuspClassification.lean`](../MeyerProblem/Modular/CuspClassification.lean), [`Modular/CuspHalf.lean`](../MeyerProblem/Modular/CuspHalf.lean), [`Modular/CuspHalfExpansion.lean`](../MeyerProblem/Modular/CuspHalfExpansion.lean), [`Modular/EtaCoefficientGrowth.lean`](../MeyerProblem/Modular/EtaCoefficientGrowth.lean) |
| Quotient rigidity | [`Modular/WeightZeroQuotient.lean`](../MeyerProblem/Modular/WeightZeroQuotient.lean), [`Modular/WeightZeroCusps.lean`](../MeyerProblem/Modular/WeightZeroCusps.lean), [`Modular/WeightZeroHalfCusp.lean`](../MeyerProblem/Modular/WeightZeroHalfCusp.lean), [`Modular/Rigidity.lean`](../MeyerProblem/Modular/Rigidity.lean) |
| Classification | [`Classification/Generators.lean`](../MeyerProblem/Classification/Generators.lean), [`Classification/Thresholds.lean`](../MeyerProblem/Classification/Thresholds.lean), [`Classification/SectorTransfer.lean`](../MeyerProblem/Classification/SectorTransfer.lean), [`Classification/Main.lean`](../MeyerProblem/Classification/Main.lean), [`Classification/Coordinates.lean`](../MeyerProblem/Classification/Coordinates.lean) |
| Radon interface | [`Atomic/Radon.lean`](../MeyerProblem/Atomic/Radon.lean), [`Atomic/RadonTempered.lean`](../MeyerProblem/Atomic/RadonTempered.lean), [`Classification/Radon.lean`](../MeyerProblem/Classification/Radon.lean) |

## Atomic and Fourier labels

| Label | Roadmap name | Current Lean declaration(s) | File |
|---|---|---|---|
| A01 | `shiftedRadius_sq` | `MeyerProblem.shiftedRadius_sq` | `Atomic/ShiftedRoots.lean` |
| A02 | `shiftedRadius_strictMono` | `MeyerProblem.shiftedRadius_strictMono` | `Atomic/ShiftedRoots.lean` |
| A03 | `shiftedRootSet_symmetric` | `MeyerProblem.shiftedRootSet_symmetric` | `Atomic/ShiftedRoots.lean` |
| A04 | `shiftedRootSet_inter_compact_finite` | `MeyerProblem.shiftedRootSet_inter_compact_finite` | `Atomic/ShiftedRoots.lean` |
| A05 | `shiftedRoot_gap_lower_bound` | `MeyerProblem.shiftedRoot_gap_lower_bound` | `Atomic/ShiftedRoots.lean` |
| A06 | `polynomialGrowth_iff_bigO` | `MeyerProblem.polynomialGrowth_iff_bigO` | `PolynomialGrowth.lean` |
| A07 | `summable_atomic_pairing` | `MeyerProblem.summable_poly_mul_schwartz_eval`; `MeyerProblem.ShiftedAtomicData.summable_pos_pairing`; `summable_neg_pairing` | `Atomic/TemperedDistribution.lean` |
| A08 | `shiftedAtomicData_toTemperedDistribution` | `MeyerProblem.ShiftedAtomicData.toTemperedDistribution` | `Atomic/TemperedDistribution.lean` |
| A09 | `shiftedAtomicData_toTemperedDistribution_injective` | `MeyerProblem.ShiftedAtomicData.toTemperedDistribution_injective` | `Atomic/Support.lean` |
| A10 | `dsupport_atomic_subset_shiftedRootSet` | `MeyerProblem.ShiftedAtomicData.dsupport_toTemperedDistribution_subset` | `Atomic/Support.lean` |
| A11 | `atomic_tempered_implies_polynomialGrowth` | `MeyerProblem.RawShiftedAtomicData.IsTemperedExtension.polynomialGrowth_pos`; `polynomialGrowth_neg`; forward direction of `hasTemperedExtension_iff_polynomialGrowth` | `Atomic/TemperedGrowth.lean` |
| A12 | `polynomialGrowth_implies_atomic_tempered` | `MeyerProblem.ShiftedAtomicData.toTemperedDistribution_isTemperedExtension`; reverse direction of `MeyerProblem.RawShiftedAtomicData.hasTemperedExtension_iff_polynomialGrowth` | `Atomic/TemperedGrowth.lean` |
| A13 | `fourier_sq_temperedDistribution` | `MeyerProblem.fourier_sq_eq_reflection` | `FourierNormalization.lean` |
| A14 | `fourier_fourth_temperedDistribution` | `MeyerProblem.fourier_pow_four` | `FourierNormalization.lean` |
| A15 | `fourierSector_projector` | `MeyerProblem.fourierProjector`; `MeyerProblem.meyerProjector` | `LinearAlgebra/FourierOrderFour.lean`, `Atomic/Sectors.lean` |
| A16 | `fourierSector_directSum` | `MeyerProblem.fourierDecompositionEquiv`; `MeyerProblem.meyerFourierDecomposition` | `LinearAlgebra/FourierOrderFour.lean`, `Atomic/Sectors.lean` |
| A17 | `fourierEigenvector_parity` | `MeyerProblem.reflect_physical_eq_self_of_real_sector`; `reflect_physical_eq_neg_of_imaginary_sector` | `Atomic/Sectors.lean` |

## Gaussian labels

| Label | Roadmap name | Current Lean declaration(s) | File |
|---|---|---|---|
| G01 | `gaussian_schwartz` | `MeyerProblem.Gaussian.gaussian : UpperHalfPlane -> SchwartzMap Real Complex` | `Gaussian/Schwartz.lean` |
| G02 | `oddGaussian_schwartz` | `MeyerProblem.Gaussian.oddGaussian : UpperHalfPlane -> SchwartzMap Real Complex` | `Gaussian/Schwartz.lean` |
| G03 | `gaussian_fourier` | `MeyerProblem.Gaussian.fourier_gaussian` | `Gaussian/Fourier.lean` |
| G04 | `oddGaussian_fourier` | `MeyerProblem.Gaussian.fourier_oddGaussian` | `Gaussian/Fourier.lean` |
| G05 | `gaussian_pairing_holomorphic` | `MeyerProblem.Gaussian.mdifferentiable_temperedDistribution_gaussian` | `Gaussian/ParameterHolomorphy.lean` |
| G06 | `oddGaussian_pairing_holomorphic` | `MeyerProblem.Gaussian.mdifferentiable_temperedDistribution_oddGaussian` | `Gaussian/ParameterHolomorphy.lean` |
| G07 | `even_gaussian_total` | `MeyerProblem.Gaussian.evenGaussian_totality` | `Gaussian/Totality.lean` |
| G08 | `odd_gaussian_total` | `MeyerProblem.Gaussian.oddGaussian_totality` | `Gaussian/Totality.lean` |

## Series-correspondence labels

| Label | Roadmap name | Current Lean declaration(s) | File |
|---|---|---|---|
| S01 | `shiftedQSeries_normalConvergence` | `MeyerProblem.ShiftedQSeries.shiftedQSeries_normalConvergence` | `Series/ShiftedQSeries.lean` |
| S02 | `shiftedQSeries_holomorphic` | `MeyerProblem.ShiftedQSeries.differentiableOn_sum`; `mdifferentiable_zero` | `Series/ShiftedQSeries.lean` |
| S03 | `shiftedQSeries_boundaryGrowth` | `MeyerProblem.ShiftedQSeries.exists_norm_sum_le_inv_im_pow` | `Series/BoundaryGrowth.lean` |
| S04 | `even_pairing_eq_two_mul_series` | `MeyerProblem.evenAtomic_gaussian_pairing` | `Series/MeasureSeriesCorrespondence.lean` |
| S05 | `odd_pairing_eq_two_mul_series` | `MeyerProblem.oddAtomic_oddGaussian_pairing` | `Series/MeasureSeriesCorrespondence.lean` |
| S06 | `evenSector_equiv_A_half` | `MeyerProblem.realSectorAutomorphicSeriesEquiv`; `oneSectorAutomorphicSeriesEquiv`; `negOneSectorAutomorphicSeriesEquiv` | `Series/MeasureSeriesEquivalence.lean` |
| S07 | `oddSector_equiv_A_threeHalves` | `MeyerProblem.imaginarySectorAutomorphicSeriesEquiv`; `iSectorAutomorphicSeriesEquiv`; `negISectorAutomorphicSeriesEquiv` | `Series/MeasureSeriesEquivalence.lean` |

## Eta and automorphy labels

| Label | Roadmap name | Current Lean declaration(s) | File |
|---|---|---|---|
| E01 | `etaLog_holomorphic` | `MeyerProblem.Eta.differentiableOn_canonicalLog` | `Eta/CanonicalLog.lean` |
| E02 | `exp_etaLog_eq_eta` | `MeyerProblem.Eta.exp_logEta` | `Eta/CanonicalLog.lean` |
| E03 | `etaLog_add_one` | `MeyerProblem.Eta.logEta_add_one` | `Eta/CanonicalLog.lean` |
| E04 | `etaLog_neg_inv` | `MeyerProblem.Eta.logEta_S` | `Eta/Transformations.lean` |
| E05 | `etaRealPow_holomorphic` | `MeyerProblem.Eta.mdifferentiable_etaRealPow` | `Eta/RealPowers.lean` |
| E06 | `etaRealPow_add_one` | `MeyerProblem.Eta.etaRealPow_vadd_one` | `Eta/RealPowers.lean` |
| E07 | `etaRealPow_neg_inv` | `MeyerProblem.Eta.etaRealPow_S` | `Eta/RealPowers.lean` |
| E08 | `phi_holomorphic` | `MeyerProblem.Eta.mdifferentiable_generalizedEtaProduct` | `Eta/GeneralizedProduct.lean` |
| E09 | `phi_ne_zero` | `MeyerProblem.Eta.generalizedEtaProduct_ne_zero` | `Eta/GeneralizedProduct.lean` |
| E10 | `phi_qProduct` | `MeyerProblem.Eta.generalizedEtaProduct_eq_leading_mul_tail`; `hasSum_generalizedEtaProduct` | `Eta/GeneralizedProduct.lean`, `Eta/QExpansion.lean` |
| E11 | `phi_transform_T` | `MeyerProblem.Eta.generalizedEtaProduct_vadd_one` | `Eta/GeneralizedProduct.lean` |
| E12 | `phi_transform_W4` | `MeyerProblem.Eta.generalizedEtaProduct_frickeFour` | `Eta/GeneralizedProduct.lean` |

## Group and cusp labels

| Label | Roadmap name | Current Lean declaration(s) | File |
|---|---|---|---|
| M01 | `U_action_eq_W4_T_W4` | `MeyerProblem.Modular.U_smul_eq_W4_T_W4` | `Modular/Matrices.lean` |
| M02 | `gamma0Four_generated_projectively_by_T_U` | `MeyerProblem.Modular.Gamma0Four_eq_closure_generators` | `Modular/Gamma0Four.lean` |
| M03 | strict-cocycle obstruction and witness composition | `MeyerProblem.Modular.no_strict_gamma0Four_log_cocycle`; `MeyerProblem.Modular.RealWeightAutomorphyData.comp_logFactor`; `comp_multiplier`; `inv_logFactor`; `inv_multiplier` | `Modular/RealWeightAutomorphy.lean` |
| M04 | `phi_gamma0Four_automorphy` | `MeyerProblem.Modular.generalizedEtaProduct_Gamma0Four` | `Modular/RealWeightAutomorphy.lean` |
| M05 | `gamma0Four_cusp_representatives` | `MeyerProblem.Modular.cusp_classification`; `cusp_classification_mem_representatives` | `Modular/CuspClassification.lean` |
| M06 | `gamma0Four_cusp_widths` | `MeyerProblem.Modular.infinityCusp_exactWidth`; `zeroCusp_exactWidth`; `halfCusp_exactWidth` | `Modular/Cusps.lean` |
| M07 | `phi_at_infty` | `MeyerProblem.Modular.phi_at_infty` | `Modular/WeightZeroCusps.lean` |
| M08 | `phi_at_zero` | `MeyerProblem.Modular.phi_at_zero` | `Modular/WeightZeroCusps.lean` |
| M09 | `eta_sigma` | `MeyerProblem.Eta.canonicalLog_sigma` | `Eta/CuspConstants.lean` |
| M10 | `eta_two_sigma` | `MeyerProblem.Eta.canonicalLog_two_mul_sigma` | `Eta/CuspConstants.lean` |
| M11 | `eta_four_sigma` | `MeyerProblem.Eta.canonicalLog_four_mul_sigma` | `Eta/CuspConstants.lean` |
| M12 | `eta_four_sigma_constant_norm` | `MeyerProblem.Eta.norm_cuspConstant3` | `Eta/CuspConstants.lean` |
| M13 | `phi_at_cusp_half` | `MeyerProblem.Modular.generalizedEtaProduct_sigma_factorization` | `Modular/CuspHalf.lean` |
| M14 | `phi_cusp_half_asymptotic` | `MeyerProblem.Modular.phi_cusp_half_asymptotic` | `Modular/WeightZeroHalfCusp.lean` |
| M15 | `realWeight_coeff_polynomialGrowth` | `MeyerProblem.Modular.polynomialGrowth_generalizedEtaCoeff` | `Modular/EtaCoefficientGrowth.lean` |
| M16 | `phi_mem_positiveAutomorphicSeries` | `MeyerProblem.phi_mem_positiveAutomorphicSeries` | `Series/EtaProductExistence.lean` |

## Rigidity and classification labels

| Label | Roadmap name | Current Lean declaration(s) | File |
|---|---|---|---|
| R01 | `quotient_T_invariant` | `MeyerProblem.Modular.weightZeroQuotient_T` | `Modular/WeightZeroQuotient.lean` |
| R02 | `quotient_U_invariant` | `MeyerProblem.Modular.weightZeroQuotient_U` | `Modular/WeightZeroQuotient.lean` |
| R03 | `quotient_gamma0Four_invariant` | `MeyerProblem.Modular.weightZeroQuotient_invariant` | `Modular/WeightZeroQuotient.lean` |
| R04 | `quotient_holomorphic_at_infty` | `MeyerProblem.Modular.analyticAt_cuspFunction_weightZeroQuotient`; `weightZeroQuotient_isBoundedAt_infinity` | `Modular/WeightZeroCusps.lean` |
| R05 | `quotient_holomorphic_at_zero` | `MeyerProblem.Modular.analyticAt_cuspFunction_zeroCuspQuotientPullback`; `weightZeroQuotient_isBoundedAt_zero` | `Modular/WeightZeroCusps.lean` |
| R06 | `quotient_sigma_periodic` | `MeyerProblem.Modular.weightZeroQuotient_halfCusp_periodic`; `halfCuspQuotientPullback_periodic` | `Modular/WeightZeroQuotient.lean`, `Modular/WeightZeroHalfCusp.lean` |
| R07 | `quotient_cusp_half_growth` | `MeyerProblem.Modular.exists_halfCuspQuotient_bound_on_strip`; `weightZeroQuotient_isBoundedAt_halfCusp` | `Modular/WeightZeroHalfCusp.lean` |
| R08 | `quotient_no_negative_modes` | `MeyerProblem.Modular.halfCuspQuotientTwist_isZeroAtImInfty`; `analyticAt_cuspFunction_halfCuspQuotientPullback` | `Modular/WeightZeroHalfCusp.lean` |
| R09 | `quotient_zero_at_half_of_s_neg` | `MeyerProblem.Modular.weightZeroQuotient_isZeroAt_halfCusp_of_order_neg` | `Modular/WeightZeroHalfCusp.lean` |
| R10 | `quotient_modularForm_weight_zero` | `MeyerProblem.Modular.quotientModularForm` | `Modular/Rigidity.lean` |
| R11 | `automorphicSeries_rigidity` | `MeyerProblem.Modular.automorphicSeries_rigidity` | `Modular/Rigidity.lean` |
| C01 | `evenGenerator_fourier` | `MeyerProblem.Classification.evenGenerator_fourier` | `Classification/Generators.lean` |
| C02 | `oddGenerator_fourier` | `MeyerProblem.Classification.oddGenerator_fourier` | `Classification/Generators.lean` |
| C03 | `evenSector_eq_span_or_bot` | `MeyerProblem.Classification.evenSector_eq_span_or_bot` | `Classification/Main.lean` |
| C04 | `oddSector_eq_span_or_bot` | `MeyerProblem.Classification.oddSector_eq_span_or_bot` | `Classification/Main.lean` |
| C05 | `remainingSectors_eq_bot` | `MeyerProblem.Classification.remainingSectors_eq_bot` | `Classification/Main.lean` |
| C06 | `shiftedSquareRootClassification` | `MeyerProblem.Classification.shiftedSquareRootClassification`; `evenOddCoordinateEquiv`; `oddCoordinateEquiv` | `Classification/Main.lean`, `Classification/Coordinates.lean` |
| C07 | `shiftedSquareRootDimensionFormula` | `MeyerProblem.Classification.shiftedSquareRootDimensionFormula` | `Classification/Main.lean` |
| C08 | `atomicRadonClassification` | `MeyerProblem.Classification.atomicRadonClassification`; `temperedAtomicRadonClassification`; `RadonMeyerSpace.linearEquivMeyerSpace` | `Classification/Main.lean`, `Classification/Radon.lean`, `Atomic/RadonTempered.lean` |

The structural components behind C03--C08 include `evenSector_eq_span`, `evenSector_eq_bot`,
`oddSector_eq_span`, `oddSector_eq_bot`, `negOneSector_eq_bot`, `iSector_eq_bot`,
`meyerSpace_finrank`, the unique-decomposition theorems, and the singleton-mass theorems in
`Classification/Main.lean`, with bundled coordinates in `Classification/Coordinates.lean` and the
measure-facing transfer in `Classification/Radon.lean`. The named C03--C08 declarations are the
stable paper-facing wrappers.

## Optional appendix cross-check

The optional appendix is deliberately absent from the principal DAG and is reachable through
`MeyerProblemAppendix.lean`. `Appendix/ThetaGroup.lean` proves the concrete generated subgroup,
rescaled generator laws, cusp-one matrix identity, and region boundary facts.
`Appendix/ThetaGeometry.lean` adds finite coset normal forms, the two cusp classes, orbit coverage,
and the iterated hyperbolic-area integral. `Appendix/ThetaFundamentalDomain.lean` proves strict
projective uniqueness, disjoint noncentral translates, and invariant-volume transport.
`Appendix/ThetaOrbifold.lean` proves the literal `C₂ * ℤ` projective presentation, the `{±I}`
kernel, unique reduced words, and the order-two elliptic stabilizer with weight `1/2`.
`Appendix/AreaNormalization.lean` identifies that invariant volume exactly with `ENNReal.ofReal π`.
`Appendix/CuspOne.lean` proves cusp-one holomorphy and its nonnegative leading order.
`Appendix/GreenValence.lean` proves local divisor, Laplacian, Jensen, and truncation infrastructure.
`Appendix/GlobalValence.lean` assembles the actual infinity order, compact divisor masses, and
curvature budget. `Appendix/CuspBoundary.lean` proves the two cusp asymptotics and paired boundary
values. `Appendix/GlobalDivisor.lean` confines every strict-domain zero to one compact truncation
and proves their finiteness. `Appendix/CompactifiedThetaDivisor.lean` descends analytic order to
projective interior orbits, supplies the two cusp and elliptic compactification coefficients, and
forms the finite global nonelliptic orbit mass after deduplicating paired boundary representatives.
`Appendix/GreenStokesBridge.lean` proves local and
finite-family residues, vertical-side cancellation, and the infinity q-pullback.
`Appendix/DistributionalLaplacian.lean` constructs the logarithmic/Petersson distributions and the
finite Poincare--Lelong mass side. `Appendix/Valence.lean` proves whole-group Petersson-norm
invariance, negative-sign vanishing at `i`, and the consequences of `ThetaValenceEquality`.

The final independent chain starts with rectangle and half-disc inverse-kernel calculations in
`Appendix/RectangleArgumentPrinciple.lean` and `Appendix/ThetaArgumentPrinciple.lean`, finite
analytic factorization in `Appendix/AnalyticFactorization.lean`, and exact local cusp/arc
evaluations in `Appendix/CuspContour.lean` and `Appendix/UnitArc.lean`.
`Appendix/ThetaBoundary.lean` packages the closed six-piece contour, piecewise-C1 immersion,
upper-half-plane contraction, zero-free cusp/ceiling thresholds, and null-homology data required
by Tau Ceti. `Appendix/ThetaWinding.lean` computes the interior, exterior, unit-arc, and elliptic
generalized winding weights and constructs a half-open orbit section;
`Appendix/ThetaHalfWeights.lean` supplies the vertical-side half-weights by a slit-plane
logarithmic calculation. `Appendix/ThetaOrbitMass.lean` reindexes the finite weighted zero sum by
projective orbits. `Appendix/ThetaPVAssembly.lean` synchronizes the paired boundary excisions and
evaluates the same principal value geometrically. `Appendix/ThetaValenceFormula.lean` applies Tau
Ceti's null-homologous logarithmic-derivative argument principle and compares the two unique
principal values. Its public boundary is `thetaValenceFormula`, `hasThetaValenceEquality`,
`hasNegativeThetaValenceEquality`, `negativeAutomorphicSeries_eq_zero`,
`finrank_negativeAutomorphicSeries_eq_zero`, and `finrank_automorphicSeries_le_one`.

This chain is not mapped to a principal roadmap label and is not used by C01--C08. It imports
neither the principal classification nor `Modular.Rigidity`.
[`AppendixAgreement.lean`](../MeyerProblem/Checks/AppendixAgreement.lean)
checks agreement with the principal sector classification without adding an appendix import to
the principal production root; the appendix project-axiom audit additionally rejects either
principal declaration from its environment.

## Maintenance check

When a mapped declaration moves or changes name:

1. update this table and [`declaration-index.md`](declaration-index.md);
2. consult the principal and appendix test roots for the current focused-check inventory, and
   update the relevant check when one exists;
3. confirm the source file remains imported by its designated principal or appendix root; and
4. run `./scripts/check.sh` before recording a successful gate in `verification-log.md`.
