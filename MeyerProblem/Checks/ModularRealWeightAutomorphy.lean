import MeyerProblem.Modular.RealWeightAutomorphy
import Mathlib.Util.AssertNoSorry

/-!
# Real-weight automorphy regression checks
-/

namespace MeyerProblem.Checks

noncomputable section

open MeyerProblem.Modular
open Matrix
open scoped Manifold MatrixGroups

example (γ δ : SL(2, ℤ)) (z : UpperHalfPlane) :
    slDenom (γ * δ) z = slDenom γ (δ • z) * slDenom δ z :=
  slDenom_mul γ δ z

example (z : UpperHalfPlane) :
    Complex.exp (uBranchLog z) = 1 - 4 * (z : ℂ) :=
  exp_uBranchLog z

example :
    ¬ ∃ L : Gamma0Four → UpperHalfPlane → ℂ,
      (∀ γ z, Complex.exp (L γ z) = slDenom (γ : SL(2, ℤ)) z) ∧
      (∀ γ δ z, L (γ * δ) z = L γ ((δ : SL(2, ℤ)) • z) + L δ z) :=
  no_strict_gamma0Four_log_cocycle

example (kappa theta : ℝ) (z : UpperHalfPlane) :
    Eta.generalizedEtaProduct kappa theta (U • z) =
      translationMultiplier theta * Complex.exp ((kappa : ℂ) * uBranchLog z) *
        Eta.generalizedEtaProduct kappa theta z :=
  generalizedEtaProduct_U kappa theta z

example (kappa theta : ℝ) : RealWeightAutomorphyData kappa theta 1 :=
  RealWeightAutomorphyData.identity kappa theta

example (kappa theta : ℝ) : RealWeightAutomorphyData kappa theta T :=
  RealWeightAutomorphyData.ofT kappa theta

example (kappa theta : ℝ) : RealWeightAutomorphyData kappa theta U :=
  RealWeightAutomorphyData.ofU kappa theta

example (kappa theta : ℝ) :
    RealWeightAutomorphyData kappa theta (-1 : SL(2, ℤ)) :=
  RealWeightAutomorphyData.ofNegOne kappa theta

example {kappa theta : ℝ} {γ δ : SL(2, ℤ)}
    (A : RealWeightAutomorphyData kappa theta γ)
    (B : RealWeightAutomorphyData kappa theta δ) :
    RealWeightAutomorphyData kappa theta (γ * δ) :=
  A.comp B

example {kappa theta : ℝ} {γ δ : SL(2, ℤ)}
    (A : RealWeightAutomorphyData kappa theta γ)
    (B : RealWeightAutomorphyData kappa theta δ) (z : UpperHalfPlane) :
    (A.comp B).logFactor z = A.logFactor (δ • z) + B.logFactor z :=
  RealWeightAutomorphyData.comp_logFactor A B z

example {kappa theta : ℝ} {γ : SL(2, ℤ)}
    (A : RealWeightAutomorphyData kappa theta γ) :
    RealWeightAutomorphyData kappa theta γ⁻¹ :=
  A.inv

example (kappa theta : ℝ) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0Four) :
    Nonempty (RealWeightAutomorphyData kappa theta γ) :=
  nonempty_realWeightAutomorphyData kappa theta γ hγ

example (kappa theta : ℝ) (γ : Gamma0Four) :
    RealWeightAutomorphyData kappa theta (γ : SL(2, ℤ)) :=
  selectedRealWeightAutomorphyData kappa theta γ

example (kappa theta : ℝ) (γ : Gamma0Four) (z : UpperHalfPlane) :
    Eta.generalizedEtaProduct kappa theta ((γ : SL(2, ℤ)) • z) =
      selectedAutomorphyMultiplier kappa theta γ *
        Complex.exp ((kappa : ℂ) * selectedAutomorphyLog kappa theta γ z) *
          Eta.generalizedEtaProduct kappa theta z :=
  generalizedEtaProduct_Gamma0Four kappa theta γ z

example (kappa theta : ℝ) (γ : Gamma0Four) (z : UpperHalfPlane) :
    ‖Eta.generalizedEtaProduct kappa theta ((γ : SL(2, ℤ)) • z)‖ =
      ‖slDenom γ z‖ ^ kappa * ‖Eta.generalizedEtaProduct kappa theta z‖ :=
  norm_generalizedEtaProduct_Gamma0Four kappa theta γ z

assert_no_sorry MeyerProblem.Modular.slDenom_mul
assert_no_sorry MeyerProblem.Modular.no_strict_gamma0Four_log_cocycle
assert_no_sorry MeyerProblem.Modular.exp_uBranchLog
assert_no_sorry MeyerProblem.Modular.mdifferentiable_uBranchLog
assert_no_sorry MeyerProblem.Modular.generalizedEtaProduct_U
assert_no_sorry MeyerProblem.Modular.RealWeightAutomorphyData.identity
assert_no_sorry MeyerProblem.Modular.RealWeightAutomorphyData.ofT
assert_no_sorry MeyerProblem.Modular.RealWeightAutomorphyData.ofU
assert_no_sorry MeyerProblem.Modular.RealWeightAutomorphyData.ofNegOne
assert_no_sorry MeyerProblem.Modular.RealWeightAutomorphyData.comp
assert_no_sorry MeyerProblem.Modular.RealWeightAutomorphyData.comp_logFactor
assert_no_sorry MeyerProblem.Modular.RealWeightAutomorphyData.comp_multiplier
assert_no_sorry MeyerProblem.Modular.RealWeightAutomorphyData.inv
assert_no_sorry MeyerProblem.Modular.RealWeightAutomorphyData.inv_logFactor
assert_no_sorry MeyerProblem.Modular.RealWeightAutomorphyData.inv_multiplier
assert_no_sorry MeyerProblem.Modular.nonempty_realWeightAutomorphyData
assert_no_sorry MeyerProblem.Modular.selectedRealWeightAutomorphyData
assert_no_sorry MeyerProblem.Modular.generalizedEtaProduct_Gamma0Four
assert_no_sorry MeyerProblem.Modular.norm_generalizedEtaProduct_Gamma0Four

end

end MeyerProblem.Checks
