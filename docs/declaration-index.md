# Public declaration index

This curated navigation index is organized from two intentionally separate public surfaces as of
2026-08-20: the principal production modules imported by `MeyerProblem.lean`, and the optional
independent appendix modules imported by `MeyerProblemAppendix.lean`. Its module coverage and
stable names are checked mechanically. The exhaustive
[`generated declaration inventory`](generated-declaration-inventory.md) is regenerated from the
compiled Lean environment and compared byte-for-byte by the canonical gate. This page lists the
stable entry points and theorem-chain boundaries intended for downstream use; routine simp
lemmas, quantitative proof helpers, and private declarations are omitted. The exhaustive
paper-label mapping is in
[`proof-dependency-map.md`](proof-dependency-map.md).

The first declaration in each group is fully qualified from the Lean environment; following short
names remain in the same namespace unless another namespace is written explicitly. Import
`MeyerProblem` for the complete principal surface, import `MeyerProblemAppendix` for the independent
appendix surface, or import a named module when a narrow dependency is preferable. The appendix
root does not import the principal classification or `Modular.Rigidity`.

## Foundation, normalization, and linear algebra

| Module | Stable entry points |
|---|---|
| `MeyerProblem.Basic` | Establishes the `MeyerProblem` namespace and shared Fourier notation; no project declarations |
| `MeyerProblem.PolynomialGrowth` | `MeyerProblem.PolynomialGrowth`; `polynomialGrowth_iff_bigO`; `MeyerProblem.PolynomialGrowthSequence`; closure lemmas in namespace `MeyerProblem.PolynomialGrowth` |
| `MeyerProblem.Analytic.RightHalfPlanePower` | `MeyerProblem.rightHalfPlaneSet`; `LogR`; `rightHalfPower`; `upperToRightHalfPlane`; `rightHalfPower_add`; `rightHalfPower_neg`; `norm_rightHalfPower` |
| `MeyerProblem.FourierNormalization` | `MeyerProblem.schwartzReflectionCLM`; `temperedReflectionCLM`; `schwartz_fourier_sq_eq_reflection`; `fourier_sq_eq_reflection`; `fourier_pow_four` |
| `MeyerProblem.LinearAlgebra.FourierOrderFour` | `MeyerProblem.FourierEigenvalue`; `FourierSector`; `fourierProjector`; `fourierDecompositionEquiv`; `iSup_fourierSector_eq_top` |

## Atomic coefficient, distribution, and Radon APIs

| Module | Stable entry points |
|---|---|
| `MeyerProblem.Atomic.ShiftedRoots` | `MeyerProblem.RootSign`; `shiftedRadius`; `signedShiftedRadius`; `shiftedRootSet`; `shiftedRadius_sq`; `shiftedRadius_strictMono`; `shiftedRoot_gap_lower_bound`; `shiftedRootSet_inter_compact_finite`; `shiftedRootSet_symmetric` |
| `MeyerProblem.Atomic.Data` | `MeyerProblem.RawShiftedAtomicData`; `ShiftedAtomicData`; `EvenAtomicData`; `OddAtomicData`; `MeyerProblem.ShiftedAtomicData.reflect`; `ofEven`; `ofOdd` |
| `MeyerProblem.Atomic.ShiftedGrowth` | `MeyerProblem.polynomialGrowth_shiftedRadius`; `polynomialGrowth_inv_shiftedRadius`; `MeyerProblem.PolynomialGrowth.mul_shiftedRadius`; `div_shiftedRadius` |
| `MeyerProblem.Atomic.LocalAction` | `MeyerProblem.ShiftedAtomicTestFunction`; `MeyerProblem.RawShiftedAtomicData.signedCoeff`; `rawLocalPairing`; `MeyerProblem.rawLocalAction`; `rawLocalTestLinearMap` |
| `MeyerProblem.Atomic.Bump` | `MeyerProblem.atomicBumpProfile`; `atomicSchwartzBump`; `atomicSchwartzBump_center`; `atomicSchwartzBump_other_root`; `atomicSchwartzBump_seminorm_le_polynomial` |
| `MeyerProblem.Atomic.TemperedDistribution` | `MeyerProblem.signedAtomicPairing`; `signedAtomicTemperedDistribution`; `MeyerProblem.ShiftedAtomicData.pairing`; `continuousPairing`; `toTemperedDistribution`; parity-specific `EvenAtomicData.toTemperedDistribution` and `OddAtomicData.toTemperedDistribution` |
| `MeyerProblem.Atomic.Support` | `MeyerProblem.ShiftedAtomicData.coefficient`; `nonzeroAtomSet`; `dsupport_toTemperedDistribution_eq_nonzeroAtomSet`; `toTemperedDistribution_injective`; parity-specific injectivity and support theorems |
| `MeyerProblem.Atomic.TemperedGrowth` | `MeyerProblem.RawShiftedAtomicData.IsTemperedExtension`; `HasTemperedExtension`; `hasTemperedExtension_iff_polynomialGrowth`; `hasEvenTemperedExtension_iff_polynomialGrowth`; `hasOddTemperedExtension_iff_polynomialGrowth` |
| `MeyerProblem.Atomic.Sectors` | `MeyerProblem.MeyerSpace`; `MeyerSpace.physical`; `MeyerSpace.spectral`; `meyerFourier`; `MeyerSector`; `meyerProjector`; `meyerFourierDecomposition`; sector-parity theorems |
| `MeyerProblem.Atomic.SectorCoefficients` | `MeyerProblem.realSectorCoefficientEquiv`; `imaginarySectorCoefficientEquiv`; `RealSectorCoefficients`; `ImaginarySectorCoefficients` |
| `MeyerProblem.Atomic.Radon` | `MeyerProblem.ShiftedAtomicRadonMeasure`; `singletonMass`; `support`; `totalVariation`; `integralCompact`; `HasTemperedExtension`; `hasTemperedExtension_iff_polynomialGrowth`; `hasTemperedExtension_iff_exists_toRadonMeasure_eq`; `MeyerProblem.ShiftedAtomicData.toRadonMeasure`; `toTemperedDistribution_apply_eq_integralCompact` |
| `MeyerProblem.Atomic.RadonTempered` | `MeyerProblem.TemperedShiftedAtomicRadonMeasure`; `integralSchwartz`; `toTemperedDistribution`; `linearEquivShiftedAtomicData`; `MeyerProblem.RadonMeyerSpace`; `RadonMeyerSpace.fourier_physical_eq_spectral`; `RadonMeyerSpace.linearEquivMeyerSpace` |

## Gaussian APIs

| Module | Stable entry points |
|---|---|
| `MeyerProblem.Gaussian.Schwartz` | `MeyerProblem.Gaussian.polynomialGaussian`; `realGaussian`; `gaussian`; `oddGaussian`; exact evaluation, parity, and iterated-derivative theorems |
| `MeyerProblem.Gaussian.Fourier` | `MeyerProblem.Gaussian.fourierParameter`; `fourier_gaussian`; `fourier_oddGaussian`; `tempered_apply_fourier_gaussian`; `tempered_apply_fourier_oddGaussian` |
| `MeyerProblem.Gaussian.Hermite` | `MeyerProblem.Gaussian.monomialGaussian`; `positiveScaleParameter`; `scalePairingExtension`; `complexHermitePolynomial`; `hermiteFunction` |
| `MeyerProblem.Gaussian.ParameterHolomorphy` | `MeyerProblem.Gaussian.polynomialGaussianExtension`; `gaussianExtension`; `oddGaussianExtension`; `mdifferentiable_temperedDistribution_gaussian`; `mdifferentiable_temperedDistribution_oddGaussian` |
| `MeyerProblem.Gaussian.Totality` | `MeyerProblem.Gaussian.polynomialGaussianSpan`; `dense_polynomialGaussianSpan`; `temperedDistribution_eq_zero_of_annihilates_span`; `evenGaussian_totality`; `oddGaussian_totality` |

## Shifted-series and correspondence APIs

| Module | Stable entry points |
|---|---|
| `MeyerProblem.Series.ShiftedQSeries` | `MeyerProblem.ShiftedQSeries.term`; `sum`; `shiftedQSeries_normalConvergence`; `differentiableOn_sum`; `onUpperHalfPlane`; `onUpperHalfPlane_injective` |
| `MeyerProblem.Series.BoundaryGrowth` | `MeyerProblem.ShiftedQSeries.exists_norm_sum_le_inv_im_pow` |
| `MeyerProblem.Series.AutomorphicSeries` | `MeyerProblem.AutomorphicSeriesFrickeCondition`; `automorphicSeriesSubmodule`; `AutomorphicSeries`; `AutomorphicSeries.coeff`; `toFun`; `fricke`; `translate_one`; coefficient and function injectivity maps |
| `MeyerProblem.Series.MeasureSeriesCorrespondence` | `MeyerProblem.OddAtomicData.radiusWeightEquiv`; `evenAtomic_gaussian_pairing`; `oddAtomic_oddGaussian_pairing`; `realSectorToAutomorphicSeries`; `imaginarySectorToAutomorphicSeries` |
| `MeyerProblem.Series.MeasureSeriesEquivalence` | `MeyerProblem.realSectorAutomorphicSeriesEquiv`; `imaginarySectorAutomorphicSeriesEquiv`; `oneSectorAutomorphicSeriesEquiv`; `negOneSectorAutomorphicSeriesEquiv`; `iSectorAutomorphicSeriesEquiv`; `negISectorAutomorphicSeriesEquiv` |
| `MeyerProblem.Series.EtaProductSeries` | `MeyerProblem.etaProductCoefficientSequence`; `etaProductAutomorphicSeries`; `exists_etaProductAutomorphicSeries` |
| `MeyerProblem.Series.EtaProductExistence` | `MeyerProblem.etaProductAutomorphicSeriesInRange`; `phi_mem_positiveAutomorphicSeries` |

## Eta APIs

| Module | Stable entry points |
|---|---|
| `MeyerProblem.Eta.CanonicalLog` | `MeyerProblem.Eta.canonicalLog`; `logEta`; `differentiableOn_canonicalLog`; `exp_logEta`; `logEta_add_one`; `canonicalLog_unique` |
| `MeyerProblem.Eta.Transformations` | `MeyerProblem.Eta.eta_S`; `canonicalLog_S`; `logEta_S` |
| `MeyerProblem.Eta.RealPowers` | `MeyerProblem.Eta.etaRealPow`; `mdifferentiable_etaRealPow`; `etaRealPow_vadd_one`; `etaRealPow_S` |
| `MeyerProblem.Eta.GeneralizedProduct` | `MeyerProblem.Eta.exponentA`; `exponentB`; `generalizedEtaProduct`; `generalizedEtaProduct_ne_zero`; `generalizedEtaProduct_vadd_one`; `generalizedEtaProduct_frickeFour`; `mdifferentiable_generalizedEtaProduct` |
| `MeyerProblem.Eta.QExpansion` | `MeyerProblem.Eta.generalizedEtaTail`; `generalizedEtaCoeff`; `hasSum_generalizedEtaProduct`; `generalizedEtaCoeff_unique`; `generalizedEtaCoeff_zero` |
| `MeyerProblem.Eta.CuspConstants` | `MeyerProblem.Eta.sigma`; `cuspConstant1`; `cuspConstant2`; `cuspConstant3`; `canonicalLog_sigma`; `canonicalLog_two_mul_sigma`; `canonicalLog_four_mul_sigma`; `norm_cuspConstant3` |

## Level-four modular and cusp APIs

| Module | Stable entry points |
|---|---|
| `MeyerProblem.Modular.Matrices` | `MeyerProblem.Modular.T`; `U`; `sigma`; `W4`; `TGL`; `UGL`; `sigmaGL`; `U_smul_eq_W4_T_W4` |
| `MeyerProblem.Modular.Gamma0Four` | `MeyerProblem.Modular.Gamma0Four`; `gamma0FourGenerators`; `Gamma0Four_eq_closure_generators`; `invariant_under_Gamma0Four`; `invariant_under_Gamma0Four_iff` |
| `MeyerProblem.Modular.RealWeightAutomorphy` | `MeyerProblem.Modular.no_strict_gamma0Four_log_cocycle`; `RealWeightAutomorphyData`; its `comp` and `inv` APIs; `selectedAutomorphyLog`; `selectedAutomorphyMultiplier`; `generalizedEtaProduct_Gamma0Four` |
| `MeyerProblem.Modular.Cusps` | `MeyerProblem.Modular.infinityCusp`; `zeroCusp`; `halfCusp`; `concreteCuspRepresentatives`; three exact-width theorems; `halfCuspPullback` |
| `MeyerProblem.Modular.CuspClassification` | `MeyerProblem.Modular.cusp_classification`; `cusp_classification_mem_representatives`; `cusp_property_of_three_representatives` |
| `MeyerProblem.Modular.CuspHalf` | `MeyerProblem.Modular.cuspHalfOrder`; `cuspHalfLeadingConstant`; `norm_cuspHalfLeadingConstant`; `generalizedEtaProduct_sigma_factorization` |
| `MeyerProblem.Modular.CuspHalfExpansion` | `MeyerProblem.Modular.cuspHalfNormalizedTailOn`; `cuspHalfDiskFactor`; `cuspHalfTailCoeff`; `exists_cuspHalfNormalizedTail_twoSided` |
| `MeyerProblem.Modular.EtaCoefficientGrowth` | `MeyerProblem.Modular.etaPeterssonNorm`; `exists_etaPeterssonNorm_bound`; `polynomialGrowth_generalizedEtaCoeff` |
| `MeyerProblem.Modular.WeightZeroQuotient` | `MeyerProblem.Modular.weightZeroQuotient`; `mdifferentiable_weightZeroQuotient`; `weightZeroQuotient_T`; `weightZeroQuotient_W4`; `weightZeroQuotient_U`; `weightZeroQuotient_invariant` |
| `MeyerProblem.Modular.WeightZeroCusps` | `MeyerProblem.Modular.phi_at_infty`; `phi_at_zero`; `weightZeroQuotient_isBoundedAt_infinity`; `weightZeroQuotient_isBoundedAt_zero` |
| `MeyerProblem.Modular.WeightZeroHalfCusp` | `MeyerProblem.Modular.phi_cusp_half_asymptotic`; `exists_halfCuspQuotient_bound_on_strip`; `weightZeroQuotient_isBoundedAt_halfCusp`; `weightZeroQuotient_isZeroAt_halfCusp_of_order_neg` |
| `MeyerProblem.Modular.Rigidity` | `MeyerProblem.Modular.quotientModularForm`; `exists_weightZeroQuotient_eq_const`; `negativeAutomorphicSeries_eq_zero`; `positiveAutomorphicSeries_eq_smul_of_order_nonneg`; `automorphicSeries_rigidity` |

## Classification API

| Module | Stable entry points |
|---|---|
| `MeyerProblem.Classification.Thresholds` | `MeyerProblem.Classification.even_cuspHalfOrder_nonneg_iff`; `even_cuspHalfOrder_neg_iff`; `odd_cuspHalfOrder_nonneg_iff`; `odd_cuspHalfOrder_neg_iff`; Fourier/Fricke sign locks |
| `MeyerProblem.Classification.SectorTransfer` | Generic span, bottom, and finrank transfer theorems for a linear equivalence |
| `MeyerProblem.Classification.Generators` | `MeyerProblem.Classification.evenEtaSeries`; `oddEtaSeries`; `evenGenerator`; `oddGenerator`; nonvanishing, sector membership, explicit coefficient, and Fourier-transform theorems |
| `MeyerProblem.Classification.Coordinates` | `MeyerProblem.Classification.evenOddCoordinateLinearMap`; `evenOddCoordinateEquiv`; `oddCoordinateLinearMap`; `oddCoordinateEquiv` |
| `MeyerProblem.Classification.Main` | `MeyerProblem.Classification.evenSector_eq_span_or_bot`; `oddSector_eq_span_or_bot`; `remainingSectors_eq_bot`; `shiftedSquareRootClassification`; `shiftedSquareRootDimensionFormula`; `atomicRadonClassification` |
| `MeyerProblem.Classification.Radon` | `MeyerProblem.Classification.temperedAtomicRadonClassification`; `physicalRadonMeasure_linearEquivMeyerSpace`; `spectralRadonMeasure_linearEquivMeyerSpace` |

The lower-level structural API in `Classification.Main` also exposes exact sector finranks,
`meyerSpace_finrank`, range-specific unique decompositions, physical and spectral Radon views, and
explicit singleton-mass formulas. The six named declarations in the final row are the stable
roadmap-facing classification boundary.

## Optional theta-group appendix

The appendix is exposed through the separate `MeyerProblemAppendix` root and is not imported by
`MeyerProblem`. Its exact completion status is recorded in
[`appendix-status.md`](appendix-status.md).

| Module | Stable entry points |
|---|---|
| `MeyerProblem.Appendix.ThetaGroup` | `MeyerProblem.Appendix.ThetaGroup`; `S_sq`; `thetaHalf`; `thetaDouble`; `thetaRescaledFun_T_sq`; `thetaRescaledFun_S`; `sigmaOne_translate_one`; `thetaFundamentalDomain`; `thetaFundamentalDomain_area_integral` |
| `MeyerProblem.Appendix.ThetaGeometry` | `MeyerProblem.Appendix.exists_thetaRightCosetRepresentative`; `exists_thetaLeftCosetRepresentative`; `thetaCusp_equivalent_infty_or_one`; `not_ThetaCuspEquivalent_infty_one`; `exists_ThetaGroup_smul_mem_thetaFundamentalDomain`; `thetaFundamentalDomainHyperbolicArea_eq_pi` |
| `MeyerProblem.Appendix.ThetaFundamentalDomain` | `MeyerProblem.Appendix.eq_one_or_neg_one_of_mem_thetaFundamentalDomainOpen`; `thetaFundamentalDomainOpen_disjoint_smul`; `volume_thetaFundamentalDomain_eq_planar_lintegral`; `volume_thetaFundamentalDomain_eq_iterated_lintegral` |
| `MeyerProblem.Appendix.ThetaOrbifold` | `MeyerProblem.Appendix.thetaProjectiveLift_injective`; `thetaProjectiveFreeProductEquiv`; `thetaProjectiveReducedWordEquiv`; `thetaCentralQuotientFreeProductEquiv`; `thetaMatrix_stabilizer_I_eq_zpowers`; `thetaProjective_stabilizer_I_eq_zpowers`; `thetaElliptic_orbifold_weight_eq_half` |
| `MeyerProblem.Appendix.AreaNormalization` | `MeyerProblem.Appendix.thetaFundamentalDomainVerticalFiber_eq_Ici`; `lintegral_thetaHyperbolicDensity_verticalFiber`; `thetaFundamentalDomain_iterated_lintegral_eq_semicircle`; `lintegral_semicircle_inv_eq_ofReal_pi`; `volume_thetaFundamentalDomain_eq_ofReal_pi` |
| `MeyerProblem.Appendix.CuspOne` | `MeyerProblem.Appendix.sigmaOnePaper_smul`; `thetaCuspOneScaledFun_translate_one`; `analyticAt_cuspFunction_thetaCuspOnePeriodicPart`; `hasSum_thetaCuspOneQExpansion`; `thetaCuspOneQExpansion_order_eq`; `thetaCuspOneOrder_nonneg`; `thetaCuspOneOrder_eq` |
| `MeyerProblem.Appendix.Valence` | `MeyerProblem.Appendix.thetaPeterssonNorm_ThetaGroup`; `thetaRescaledFun_I_eq_zero_of_negative`; `ThetaValenceEquality`; `HasThetaValenceEquality`; `theta_le_one_eighth_of_valence`; `theta_le_three_eighths_of_valence`; `negativeAutomorphicSeries_eq_zero_of_valence`; `finrank_automorphicSeries_le_one_of_uniform_valence` |
| `MeyerProblem.Appendix.GreenValence` | `MeyerProblem.Appendix.analyticOnNhd_thetaComplexRescaledFun`; `thetaInteriorOrder`; `thetaEllipticOrbifoldOrder`; `laplacian_thetaLogPeterssonNormComplex`; `hyperbolicLaplacian_thetaLogPeterssonNormComplex`; `thetaJensenFormula`; `finite_zeroSet_closedTruncatedThetaDomain` |
| `MeyerProblem.Appendix.GlobalValence` | `MeyerProblem.Appendix.thetaInfinityQExpansion_order_eq_firstNonzeroIndex`; `thetaInfinityOrder`; `thetaTruncatedDivisorMass`; `thetaTruncatedInteriorDivisorMass`; `thetaValenceCurvatureMass_eq`; `thetaValenceEquality_iff_actualValenceSum_eq` |
| `MeyerProblem.Appendix.CuspBoundary` | `MeyerProblem.Appendix.tendsto_thetaInfinityLeadingNormalized`; `tendsto_thetaCuspOneLeadingNormalized`; `tendsto_thetaInfinityLogRemainder`; `tendsto_thetaCuspOneLogRemainder`; `thetaVerticalSideLogPairing_cancel`; `thetaUnitArcLogPairing_cancel` |
| `MeyerProblem.Appendix.GlobalDivisor` | `MeyerProblem.Appendix.exists_zeroFree_lower_thetaFundamentalDomainOpen`; `exists_zeroFree_upper_thetaFundamentalDomainOpen`; `exists_truncation_containing_thetaStrictInteriorZeroSet`; `finite_thetaStrictInteriorZeroSet` |
| `MeyerProblem.Appendix.CompactifiedThetaDivisor` | `MeyerProblem.Appendix.ThetaInteriorOrbit`; `thetaInteriorOrbitOrder`; `ThetaCompactifiedOrbit`; `thetaCompactifiedDivisorOrder`; `thetaGlobalInteriorZeroOrbits`; `finite_thetaGlobalInteriorZeroOrbits`; `thetaOtherInteriorZeroOrbits`; `thetaOtherInteriorOrbitMass`; `thetaOtherInteriorOrbitMass_nonneg` |
| `MeyerProblem.Appendix.GreenStokesBridge` | `MeyerProblem.Appendix.curveIntegral_logarithmicDerivative_homotopy`; `exists_normalizedCircleIntegral_logDeriv_theta_eq_interiorOrder`; `exists_radii_normalizedCircleIntegral_logDeriv_theta_sum_eq`; `curveIntegral_logarithmicDerivativeForm_theta_paired_segments_cancel`; `exists_curveIntegral_thetaInfinityCuspFunction_horizontal_eq_firstNonzeroIndex` |
| `MeyerProblem.Appendix.DistributionalLaplacian` | `MeyerProblem.Appendix.thetaLogHolomorphicDistribution`; `thetaLogPeterssonDistribution`; `thetaDistributionLaplacian`; `thetaPeterssonCurvatureDistribution`; `thetaFinitePoincareLelongMass`; `thetaFinitePeterssonLaplacianRHS` |
| `MeyerProblem.Appendix.RectangleArgumentPrinciple` | `MeyerProblem.Appendix.rectangleBoundaryIntegral`; `rectangleBoundaryIntegral_inv_sub_of_mem_interior`; `rectangleBoundaryIntegral_inv_sub_of_outside` |
| `MeyerProblem.Appendix.AnalyticFactorization` | `MeyerProblem.Appendix.extract_zeros_poles_eqOn_ball`; `exists_logDeriv_divisor_decomposition_on_ball` |
| `MeyerProblem.Appendix.UnitArc` | `MeyerProblem.Appendix.logDeriv_thetaComplexRescaledFun_inversion`; `thetaUnitArcPairedDensity`; `integral_thetaUnitArcPairedDensity` |
| `MeyerProblem.Appendix.CuspContour` | `MeyerProblem.Appendix.thetaCuspOneHolomorphicModel`; `exists_intervalIntegral_thetaPaperCuspPullback_centered_eq`; `exists_thetaCuspContour_add_unitArc_eq` |
| `MeyerProblem.Appendix.ThetaArgumentPrinciple` | `MeyerProblem.Appendix.upperHalfDiscBoundaryIntegral`; `idealThetaBoundaryIntegral`; `idealThetaBoundaryIntegral_inv_sub_of_mem`; `idealThetaBoundaryIntegral_inv_sub_of_mem_upperHalfDisc` |
| `MeyerProblem.Appendix.ThetaBoundary` | `MeyerProblem.Appendix.thetaBoundary`; `isPwC1ImmersionOn_thetaBoundary`; `thetaBoundary_mem_upperHalfPlaneSet`; `thetaBoundaryContractionSweep`; `ThetaBoundaryArgumentPrincipleData`; `exists_thetaBoundaryArgumentPrincipleData_ge` |
| `MeyerProblem.Appendix.ThetaWinding` | `MeyerProblem.Appendix.thetaHalfOpenFundamentalDomain`; `thetaInteriorOrbit_bijOn_halfOpenZeros`; `thetaGlobalInteriorOrbifoldMass`; `thetaGlobalInteriorOrbifoldMass_eq`; `windingNumber_thetaBoundary_eq_one_of_strictInterior`; `windingNumber_thetaBoundary_eq_half_of_norm_eq_one`; `windingNumber_thetaBoundary_I` |
| `MeyerProblem.Appendix.ThetaHalfWeights` | `MeyerProblem.Appendix.hasCauchyPVAt_thetaBoundary_rightVertical`; `windingNumber_thetaBoundary_rightVertical`; `hasCauchyPVAt_thetaBoundary_leftVertical`; `windingNumber_thetaBoundary_leftVertical`; `windingNumber_thetaBoundary_vertical` |
| `MeyerProblem.Appendix.ThetaOrbitMass` | `MeyerProblem.Appendix.thetaClosedCanonicalRepresentative`; `thetaClosedRepresentativeWeight`; `sum_thetaClosedRepresentativeWeight_mul_order_eq_globalOrbifoldMass`; `ThetaBoundaryArgumentPrincipleData.sum_winding_order_eq_globalOrbifoldMass`; `ThetaBoundaryArgumentPrincipleData.sum_winding_order_eq_elliptic_add_other`; `exists_thetaBoundaryArgumentPrincipleData_sum_winding_order_eq_elliptic_add_other` |
| `MeyerProblem.Appendix.ThetaPVAssembly` | `MeyerProblem.Appendix.exists_curveIntegral_thetaInfinityHorizontal_eq_infinityOrder`; `intervalIntegral_excised_thetaBoundary_verticals_cancel`; `exists_thetaBoundaryArgumentPrincipleData_hasCauchyPVWith_logDeriv_eq_orders`; `exists_thetaBoundaryArgumentPrincipleData_hasCauchyPV_logDeriv_eq_orders` |
| `MeyerProblem.Appendix.ThetaValenceFormula` | `MeyerProblem.Appendix.thetaValenceFormula`; `hasThetaValenceEquality`; `hasNegativeThetaValenceEquality`; `negativeAutomorphicSeries_eq_zero`; `finrank_negativeAutomorphicSeries_eq_zero`; `finrank_automorphicSeries_le_one` |

`ThetaValenceEquality` remains the proposition consumed by the older consequence lemmas, but the
final contour module now proves its `Has...` predicates instead of requiring them as external
certificates.

## Keeping the index current

When a public root changes, compare the imports in `MeyerProblem.lean` and
`MeyerProblemAppendix.lean` with the module columns above, update renamed entry points and the
proof-dependency map, then compile all public/test roots:

```sh
lake build MeyerProblem MeyerProblemTests MeyerProblemAppendix MeyerProblemAppendixTests
```

The canonical release check remains `./scripts/check.sh`. Its declaration-index step verifies that
the principal and appendix module rows cover their public roots and that listed stable entry points
resolve in the generated environment inventory. After an intentional public-API change, regenerate
that exhaustive artifact with
`./scripts/generate-declaration-inventory.sh --write`; build, axiom, and external-release evidence
remains in the verification log.
