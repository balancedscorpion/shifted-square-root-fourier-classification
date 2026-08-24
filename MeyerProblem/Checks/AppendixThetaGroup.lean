import Mathlib.Util.AssertNoSorry
import MeyerProblem.Appendix.ThetaGroup

/-!
# Theta-group appendix regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open Matrix Set
open scoped MatrixGroups UpperHalfPlane
open MeyerProblem.Appendix

example :
    ThetaGroup = Subgroup.closure {ModularGroup.S, MeyerProblem.Modular.T ^ 2} :=
  ThetaGroup_eq_closure_generators

example : ModularGroup.S ∈ ThetaGroup :=
  S_mem_ThetaGroup

example : MeyerProblem.Modular.T ^ 2 ∈ ThetaGroup :=
  T_sq_mem_ThetaGroup

example : ModularGroup.S ^ 2 = (-1 : SL(2, ℤ)) :=
  S_sq

example (z : UpperHalfPlane) :
    ModularGroup.S • (ModularGroup.S • z) = z :=
  S_action_sq z

example (z : UpperHalfPlane) :
    thetaInversion z = ModularGroup.S • z :=
  thetaInversion_eq_S_smul z

example (z : UpperHalfPlane) :
    thetaHalf (thetaInversion z) = MeyerProblem.W4 (thetaHalf z) :=
  thetaHalf_inversion z

example (z : UpperHalfPlane) :
    thetaHalf (thetaDouble z) = z :=
  thetaHalf_thetaDouble z

example {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    thetaRescaledFun f (MeyerProblem.Modular.T ^ 2 • z) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta) * thetaRescaledFun f z :=
  thetaRescaledFun_T_sq f z

example {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    thetaRescaledFun f (ModularGroup.S • z) =
      epsilon * rightHalfPower (thetaInversionArgument z) kappa * thetaRescaledFun f z :=
  thetaRescaledFun_S f z

example (z : UpperHalfPlane) :
    Complex.exp (thetaInversionLog z) = thetaInversionArgument z :=
  exp_thetaInversionLog z

example (z : UpperHalfPlane) (kappa : ℝ) :
    rightHalfPower (thetaInversionArgument (thetaInversion z)) kappa *
      rightHalfPower (thetaInversionArgument z) kappa = 1 :=
  thetaInversionPower_inversion_mul z kappa

example :
    (sigmaOne : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 1, 1] :=
  coe_sigmaOne

example (z : UpperHalfPlane) :
    sigmaOne • ((1 : ℝ) +ᵥ z) =
      (ModularGroup.S * MeyerProblem.Modular.T ^ (-2 : ℤ) * sigmaOne) • z :=
  sigmaOne_translate_one z

example : IsClosed thetaFundamentalDomain :=
  isClosed_thetaFundamentalDomain

example : UpperHalfPlane.I ∈ thetaFundamentalDomain :=
  I_mem_thetaFundamentalDomain

example {z : UpperHalfPlane} (hz : z.re = -1) :
    (MeyerProblem.Modular.T ^ 2 • z).re = 1 :=
  T_sq_maps_left_side hz

example :
    ∫ x : ℝ in (-1)..1, (√(1 - x ^ 2))⁻¹ = Real.pi :=
  thetaFundamentalDomain_area_integral

assert_no_sorry MeyerProblem.Appendix.ThetaGroup
assert_no_sorry MeyerProblem.Appendix.S_sq
assert_no_sorry MeyerProblem.Appendix.S_action_sq
assert_no_sorry MeyerProblem.Appendix.thetaHalf
assert_no_sorry MeyerProblem.Appendix.thetaDouble
assert_no_sorry MeyerProblem.Appendix.thetaHalf_thetaDouble
assert_no_sorry MeyerProblem.Appendix.thetaInversion
assert_no_sorry MeyerProblem.Appendix.thetaHalf_inversion
assert_no_sorry MeyerProblem.Appendix.thetaRescaledFun
assert_no_sorry MeyerProblem.Appendix.thetaRescaledFun_T_sq
assert_no_sorry MeyerProblem.Appendix.thetaRescaledFun_S
assert_no_sorry MeyerProblem.Appendix.thetaInversionLog
assert_no_sorry MeyerProblem.Appendix.thetaInversionPower_inversion_mul
assert_no_sorry MeyerProblem.Appendix.sigmaOne
assert_no_sorry MeyerProblem.Appendix.sigmaOne_mul_T_projective
assert_no_sorry MeyerProblem.Appendix.sigmaOne_translate_one
assert_no_sorry MeyerProblem.Appendix.thetaFundamentalDomain
assert_no_sorry MeyerProblem.Appendix.isClosed_thetaFundamentalDomain
assert_no_sorry MeyerProblem.Appendix.thetaInversion_unit_arc_mem
assert_no_sorry MeyerProblem.Appendix.thetaFundamentalDomain_area_integral

end

end MeyerProblem.Checks
