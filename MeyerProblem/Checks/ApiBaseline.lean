import Mathlib.Analysis.Distribution.Support
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Pinned mathlib API baseline

These checks make the implementation plan's external API assumptions executable against the pinned
mathlib revision. They intentionally use current, nondeprecated Fourier names.
-/

#check FourierTransform.fourierCLM
#check FourierTransform.fourierCLE
#check TemperedDistribution.instFourierTransform
#check TemperedDistribution.fourier_apply
#check TemperedDistribution.delta
#check TemperedDistribution.delta_apply
#check Distribution.TemperedDistribution.dsupport_delta

#check fourierIntegral_gaussian
#check fourier_gaussian_pi

#check ModularForm.eta
#check ModularForm.eta_ne_zero
#check ModularForm.logDeriv_eta_eq_E2
#check EisensteinSeries.E2_slash_action

#check CongruenceSubgroup.Gamma0
#check UpperHalfPlane.cuspFunction
#check UpperHalfPlane.qExpansion_coeff_eq_intervalIntegral
#check ModularForm.eq_const_of_weight_zero

#check MeasureTheory.Measure.dirac
#check MeasureTheory.Measure.sum
#check MeasureTheory.IsFiniteMeasureOnCompacts
#check MeasureTheory.Measure.Regular
