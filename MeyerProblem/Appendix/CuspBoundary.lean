import MeyerProblem.Appendix.GlobalValence
import Mathlib.Analysis.Analytic.Order

/-!
# Cusp and paired-boundary asymptotics for the theta domain

This module records the boundary data which can be obtained directly from the two exact
`q`-expansions.  At each cusp we isolate the first nonzero exponential, prove convergence of the
remaining holomorphic factor to its nonzero leading coefficient, and state the corresponding
logarithmic Petersson asymptotic.  We also record the exact pairings of the two vertical sides and
of the two halves of the unit-circle side.

The results here deliberately stop short of a global Green--Stokes theorem on the punctured,
truncated theta domain.  In particular, no global valence equality is postulated.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup Set
open scoped Manifold MatrixGroups Real Topology UpperHalfPlane

/-! ## The cusp at infinity -/

@[simp]
theorem thetaInfinityPeriodicPart_apply
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    thetaInfinityPeriodicPart f z =
      ShiftedQSeries.sum (AutomorphicSeries.coeff f) 0 ((z : ℂ) / 2) :=
  by rw [thetaInfinityPeriodicPart_eq_unshifted]; rfl

/-- Exact extraction of the fractional exponential at the infinite cusp. -/
theorem thetaRescaledFun_eq_infinityLeading_mul
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    thetaRescaledFun f z =
      Complex.exp ((Real.pi : ℂ) * Complex.I * theta * (z : ℂ)) *
        thetaInfinityPeriodicPart f z := by
  change ShiftedQSeries.sum (AutomorphicSeries.coeff f) theta ((z : ℂ) / 2) = _
  rw [ShiftedQSeries.sum_eq_exp_mul_sum_zero]
  have hexp :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * theta * ((z : ℂ) / 2)) =
        Complex.exp ((Real.pi : ℂ) * Complex.I * theta * (z : ℂ)) := by
    congr 1
    ring
  rw [hexp, thetaInfinityPeriodicPart_apply]

/-- Halving the theta variable preserves approach to the infinite cusp. -/
theorem tendsto_thetaHalf_atImInfty :
    Tendsto thetaHalf UpperHalfPlane.atImInfty UpperHalfPlane.atImInfty := by
  rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
  change Tendsto (fun z : UpperHalfPlane ↦ (thetaHalf z).im)
    (comap UpperHalfPlane.im atTop) atTop
  have hbase : Tendsto (fun z : UpperHalfPlane ↦ z.im)
      (comap UpperHalfPlane.im atTop) atTop := Filter.tendsto_comap
  simpa only [thetaHalf_im, div_eq_mul_inv, mul_comm] using
    hbase.const_mul_atTop (by norm_num : (0 : ℝ) < 2⁻¹)

/-- The period-two part tends to the zeroth coefficient. -/
theorem tendsto_thetaInfinityPeriodicPart_atImInfty
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) :
    Tendsto (thetaInfinityPeriodicPart f) UpperHalfPlane.atImInfty
      (nhds (AutomorphicSeries.coeff f 0)) := by
  let a : PolynomialGrowthSequence := f.1
  have hlimit : Tendsto (ShiftedQSeries.onUpperHalfPlane a 0)
      UpperHalfPlane.atImInfty (nhds ((a : ℕ → ℂ) 0)) := by
    have hcusp := (ShiftedQSeries.analyticAt_cuspFunction_zero a).continuousAt.tendsto.comp
      (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
    have hfun :
        (fun z : UpperHalfPlane ↦
          UpperHalfPlane.cuspFunction 1 (ShiftedQSeries.onUpperHalfPlane a 0)
            (Function.Periodic.qParam 1 (z : ℂ))) =
          ShiftedQSeries.onUpperHalfPlane a 0 := by
      funext z
      exact UpperHalfPlane.eq_cuspFunction z one_ne_zero
        (ShiftedQSeries.periodic_comp_ofComplex_zero a)
    change Tendsto
      (fun z : UpperHalfPlane ↦
        UpperHalfPlane.cuspFunction 1 (ShiftedQSeries.onUpperHalfPlane a 0)
          (Function.Periodic.qParam 1 (z : ℂ)))
      UpperHalfPlane.atImInfty
      (nhds (UpperHalfPlane.cuspFunction 1
        (ShiftedQSeries.onUpperHalfPlane a 0) 0)) at hcusp
    rw [hfun] at hcusp
    have hzero :
        UpperHalfPlane.cuspFunction 1 (ShiftedQSeries.onUpperHalfPlane a 0) 0 =
          (a : ℕ → ℂ) 0 := by
      have hcoeff := ShiftedQSeries.qExpansion_coeff_unshifted a 0
      simpa only [UpperHalfPlane.qExpansion_coeff, Nat.factorial_zero, Nat.cast_one,
        inv_one, one_mul, iteratedDeriv_zero] using hcoeff.symm
    simpa only [hzero] using hcusp
  have hc := hlimit.comp tendsto_thetaHalf_atImInfty
  change Tendsto
    (fun z : UpperHalfPlane ↦
      ShiftedQSeries.onUpperHalfPlane f.1 0 (thetaHalf z))
    UpperHalfPlane.atImInfty
    (nhds (AutomorphicSeries.coeff f 0)) at hc
  exact hc.congr' (Filter.Eventually.of_forall fun z ↦
    (thetaInfinityPeriodicPart_eq_unshifted f z).symm)

/-- The fractional-exponent-free function has exact period two in the theta variable. -/
theorem thetaInfinityPeriodicPart_periodic
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) :
    Function.Periodic
      (thetaInfinityPeriodicPart f ∘ UpperHalfPlane.ofComplex) 2 := by
  intro z
  by_cases hz : 0 < z.im
  · have hz' : 0 < (z + 2).im := by simpa using hz
    simp only [Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz',
      thetaInfinityPeriodicPart_apply]
    have hsum := ShiftedQSeries.sum_add_one
      (AutomorphicSeries.coeff f) 0 (z / 2)
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hsum
    rw [show (z + 2) / 2 = z / 2 + 1 by ring]
    exact hsum
  · have hzle : z.im ≤ 0 := le_of_not_gt hz
    have hzle' : (z + 2).im ≤ 0 := by simpa using hzle
    rw [Function.comp_apply, Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos hzle' hzle]

/-- The period-two part is holomorphic on the upper half-plane. -/
theorem mdifferentiable_thetaInfinityPeriodicPart
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) :
    MDiff (thetaInfinityPeriodicPart f) := by
  have hexp : MDiff (fun z : UpperHalfPlane ↦
      Complex.exp (-((Real.pi : ℂ) * Complex.I * theta * (z : ℂ)))) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hdiff : DifferentiableOn ℂ
        (fun z : ℂ ↦ Complex.exp (-((Real.pi : ℂ) * Complex.I * theta * z)))
        UpperHalfPlane.upperHalfPlaneSet := by fun_prop
    exact hdiff.congr (fun z hz ↦ by
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz])
  have heq : thetaInfinityPeriodicPart f = fun z : UpperHalfPlane ↦
      Complex.exp (-((Real.pi : ℂ) * Complex.I * theta * (z : ℂ))) *
        thetaRescaledFun f z := by
    funext z
    rw [thetaRescaledFun_eq_infinityLeading_mul]
    symm
    calc
      Complex.exp (-((Real.pi : ℂ) * Complex.I * theta * (z : ℂ))) *
            (Complex.exp ((Real.pi : ℂ) * Complex.I * theta * (z : ℂ)) *
              thetaInfinityPeriodicPart f z) =
          (Complex.exp (-((Real.pi : ℂ) * Complex.I * theta * (z : ℂ))) *
            Complex.exp ((Real.pi : ℂ) * Complex.I * theta * (z : ℂ))) *
              thetaInfinityPeriodicPart f z := by ring
      _ = thetaInfinityPeriodicPart f z := by
        rw [← Complex.exp_add]
        simp
  rw [heq]
  exact hexp.mul (mdifferentiable_thetaRescaledFun f)

/-- The period-two part is bounded at infinity. -/
theorem isBoundedAtImInfty_thetaInfinityPeriodicPart
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) :
    UpperHalfPlane.IsBoundedAtImInfty (thetaInfinityPeriodicPart f) := by
  unfold UpperHalfPlane.IsBoundedAtImInfty Filter.BoundedAtFilter
  exact (tendsto_thetaInfinityPeriodicPart_atImInfty f).isBigO_one ℝ

/-- The ordinary cusp function of the period-two part is analytic at `q = 0`. -/
theorem analyticAt_cuspFunction_thetaInfinityPeriodicPart
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) :
    AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 2 (thetaInfinityPeriodicPart f)) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero (by norm_num)
    (thetaInfinityPeriodicPart_periodic f)
    (mdifferentiable_thetaInfinityPeriodicPart f)
    (isBoundedAtImInfty_thetaInfinityPeriodicPart f)

private theorem qParam_two_eq_qParam_one_thetaHalf (z : UpperHalfPlane) :
    Function.Periodic.qParam 2 (z : ℂ) =
      Function.Periodic.qParam 1 (thetaHalf z : ℂ) := by
  simp only [Function.Periodic.qParam, thetaHalf_coe]
  congr 1
  norm_num
  ring

/-- The exact period-two Fourier expansion at infinity. -/
theorem hasSum_thetaInfinityExpansion
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (z : UpperHalfPlane) :
    HasSum (fun n : ℕ ↦
      AutomorphicSeries.coeff f n •
        Function.Periodic.qParam 2 (z : ℂ) ^ n)
      (thetaInfinityPeriodicPart f z) := by
  rw [qParam_two_eq_qParam_one_thetaHalf]
  simpa only [AutomorphicSeries.coeff_apply,
    thetaInfinityPeriodicPart_eq_unshifted] using
      ShiftedQSeries.hasSum_unshifted_qExpansion f.1 (thetaHalf z)

/-- The ordinary power series in the width-two local parameter at infinity. -/
def thetaInfinityAnalyticQExpansion
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) : PowerSeries ℂ :=
  UpperHalfPlane.qExpansion 2 (thetaInfinityPeriodicPart f)

private structure BundledThetaInfinityFunction where
  toFun : UpperHalfPlane → ℂ

private instance : FunLike BundledThetaInfinityFunction UpperHalfPlane ℂ where
  coe p := p.toFun
  coe_injective p q h := by cases p; cases q; simp_all

@[simp]
private theorem coe_bundledThetaInfinityFunction
    (p : BundledThetaInfinityFunction) :
    (p : UpperHalfPlane → ℂ) = p.toFun := rfl

/-- The coefficient-level definition and the analytic cusp expansion agree term by term. -/
theorem thetaInfinityAnalyticQExpansion_coeff
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (n : ℕ) :
    (thetaInfinityAnalyticQExpansion f).coeff n = AutomorphicSeries.coeff f n := by
  let p : BundledThetaInfinityFunction := ⟨thetaInfinityPeriodicPart f⟩
  have hpanalytic :
      AnalyticAt ℂ (UpperHalfPlane.cuspFunction 2
        (p : UpperHalfPlane → ℂ)) 0 := by
    simpa only [p, coe_bundledThetaInfinityFunction] using
      analyticAt_cuspFunction_thetaInfinityPeriodicPart f
  have hpseries : ∀ z : UpperHalfPlane,
      HasSum (fun m : ℕ ↦ AutomorphicSeries.coeff f m •
        Function.Periodic.qParam 2 (z : ℂ) ^ m) (p z) := by
    intro z
    change HasSum (fun m : ℕ ↦ AutomorphicSeries.coeff f m •
      Function.Periodic.qParam 2 (z : ℂ) ^ m)
      (thetaInfinityPeriodicPart f z)
    exact hasSum_thetaInfinityExpansion f z
  have h := UpperHalfPlane.qExpansion_coeff_unique
    (h := 2) (c := AutomorphicSeries.coeff f)
    p (by norm_num) hpanalytic hpseries n
  simpa only [thetaInfinityAnalyticQExpansion, p,
    coe_bundledThetaInfinityFunction] using h.symm

/-- All coefficients strictly before the first nonzero coefficient vanish. -/
theorem coeff_eq_zero_of_lt_firstNonzeroIndex
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    {n : ℕ} (hn : n < firstNonzeroIndex f hf) :
    AutomorphicSeries.coeff f n = 0 := by
  exact not_ne_iff.mp
    (Nat.find_min (exists_coeff_ne_zero_of_ne_zero f hf) hn)

/-- The power-series order at infinity is the first nonzero coefficient index. -/
theorem thetaInfinityAnalyticQExpansion_order_eq
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    (thetaInfinityAnalyticQExpansion f).order = firstNonzeroIndex f hf := by
  exact (PowerSeries.order_eq_nat).2 ⟨
    by simpa only [thetaInfinityAnalyticQExpansion_coeff] using
      coeff_firstNonzeroIndex_ne_zero f hf,
    fun n hn ↦ by
      rw [thetaInfinityAnalyticQExpansion_coeff]
      exact coeff_eq_zero_of_lt_firstNonzeroIndex f hf hn⟩

/-! ## Leading holomorphic factors at the two cusps -/

private theorem analyticOrderAt_cuspFunction_eq_qExpansion_order
    {p : UpperHalfPlane → ℂ} {h : ℝ} {m : ℕ}
    (hF : AnalyticAt ℂ (UpperHalfPlane.cuspFunction h p) 0)
    (horder : (UpperHalfPlane.qExpansion h p).order = m) :
    analyticOrderAt (UpperHalfPlane.cuspFunction h p) 0 = m := by
  rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hF]
  constructor
  · intro n hn
    have hcoeff : (UpperHalfPlane.qExpansion h p).coeff n = 0 := by
      apply PowerSeries.coeff_of_lt_order
      rw [horder]
      exact_mod_cast hn
    rw [UpperHalfPlane.qExpansion_coeff] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_left
      (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n))
  · intro hderiv
    have hcoeff : (UpperHalfPlane.qExpansion h p).coeff m ≠ 0 :=
      (PowerSeries.order_eq_nat.mp horder).1
    rw [UpperHalfPlane.qExpansion_coeff, hderiv, mul_zero] at hcoeff
    exact hcoeff rfl

private theorem exists_analyticLeadingFactor
    {F : ℂ → ℂ} {m : ℕ} (hF : AnalyticAt ℂ F 0)
    (horder : analyticOrderAt F 0 = m) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      F =ᶠ[nhds 0] (fun q ↦ q ^ m * g q) ∧
      g 0 = (m.factorial : ℂ)⁻¹ * iteratedDeriv m F 0 := by
  obtain ⟨g, hg, hg0, heq⟩ := (hF.analyticOrderAt_eq_natCast).mp horder
  have heq' : F =ᶠ[nhds 0] (fun q : ℂ ↦ q ^ m * g q) := by
    filter_upwards [heq] with q hq
    simpa only [sub_zero, smul_eq_mul] using hq
  refine ⟨g, hg, hg0, heq', ?_⟩
  have hd := heq'.iteratedDeriv_eq m
  have hpow : ContDiffAt ℂ m (fun q : ℂ ↦ q ^ m) 0 := by fun_prop
  have hprod : iteratedDeriv m (fun q : ℂ ↦ q ^ m * g q) 0 =
      (m.factorial : ℂ) * g 0 := by
    change iteratedDeriv m ((fun q : ℂ ↦ q ^ m) * g) 0 = _
    rw [iteratedDeriv_mul hpow hg.contDiffAt]
    simp only [iteratedDeriv_fun_pow_zero]
    rw [Finset.sum_eq_single m]
    · simp
    · intro b hb hbm
      simp [hbm]
    · simp
  rw [hd, hprod]
  have hn : (m.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero m
  field_simp [hn]

private theorem tendsto_cuspLeadingNormalized
    {p : UpperHalfPlane → ℂ} {h : ℝ} {m : ℕ}
    (hh : 0 < h)
    (hperiod : Function.Periodic (p ∘ UpperHalfPlane.ofComplex) h)
    (hF : AnalyticAt ℂ (UpperHalfPlane.cuspFunction h p) 0)
    (horder : (UpperHalfPlane.qExpansion h p).order = m) :
    Tendsto (fun z : UpperHalfPlane ↦
      p z / Function.Periodic.qParam h (z : ℂ) ^ m)
      UpperHalfPlane.atImInfty
      (nhds ((UpperHalfPlane.qExpansion h p).coeff m)) := by
  have hanalyticOrder :=
    analyticOrderAt_cuspFunction_eq_qExpansion_order hF horder
  obtain ⟨g, hg, hg0, heq, hgcoeff⟩ :=
    exists_analyticLeadingFactor hF hanalyticOrder
  have hq := UpperHalfPlane.qParam_tendsto_atImInfty hh
  have hgcomp : Tendsto
      (fun z : UpperHalfPlane ↦ g (Function.Periodic.qParam h (z : ℂ)))
      UpperHalfPlane.atImInfty (nhds (g 0)) :=
    hg.continuousAt.tendsto.comp hq
  have hevent : ∀ᶠ z in UpperHalfPlane.atImInfty,
      p z / Function.Periodic.qParam h (z : ℂ) ^ m =
        g (Function.Periodic.qParam h (z : ℂ)) := by
    filter_upwards [hq.eventually heq] with z hz
    have hcusp := UpperHalfPlane.eq_cuspFunction z hh.ne' hperiod
    rw [← hcusp, hz]
    field_simp [Function.Periodic.qParam_ne_zero]
  have hglead : g 0 = (UpperHalfPlane.qExpansion h p).coeff m :=
    hgcoeff.trans (UpperHalfPlane.qExpansion_coeff p m).symm
  rw [← hglead]
  exact hgcomp.congr' (Filter.EventuallyEq.symm hevent)

/-- The infinity expansion divided by its first nonzero integral `q`-power tends to the actual
first nonzero coefficient. -/
theorem tendsto_thetaInfinityLeadingNormalized
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    Tendsto (fun z : UpperHalfPlane ↦
      thetaInfinityPeriodicPart f z /
        Function.Periodic.qParam 2 (z : ℂ) ^ firstNonzeroIndex f hf)
      UpperHalfPlane.atImInfty
      (nhds (AutomorphicSeries.coeff f (firstNonzeroIndex f hf))) := by
  have h := tendsto_cuspLeadingNormalized (p := thetaInfinityPeriodicPart f)
    (m := firstNonzeroIndex f hf) (by norm_num)
    (thetaInfinityPeriodicPart_periodic f)
    (analyticAt_cuspFunction_thetaInfinityPeriodicPart f)
    (thetaInfinityAnalyticQExpansion_order_eq f hf)
  change Tendsto (fun z : UpperHalfPlane ↦
      thetaInfinityPeriodicPart f z /
        Function.Periodic.qParam 2 (z : ℂ) ^ firstNonzeroIndex f hf)
    UpperHalfPlane.atImInfty
    (nhds ((thetaInfinityAnalyticQExpansion f).coeff
      (firstNonzeroIndex f hf))) at h
  rw [thetaInfinityAnalyticQExpansion_coeff] at h
  exact h

/-- The cusp-one periodic part divided by its first nonzero integral `q`-power tends to its
named nonzero leading coefficient. -/
theorem tendsto_thetaCuspOneLeadingNormalized
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    Tendsto (fun z : UpperHalfPlane ↦
      thetaCuspOnePeriodicPart f delta z /
        Function.Periodic.qParam 1 (z : ℂ) ^
          thetaCuspOneLeadingIndex f delta)
      UpperHalfPlane.atImInfty
      (nhds (thetaCuspOneLeadingCoefficient f delta)) := by
  exact tendsto_cuspLeadingNormalized (p := thetaCuspOnePeriodicPart f delta)
    (m := thetaCuspOneLeadingIndex f delta) one_pos
    (thetaCuspOnePeriodicPart_periodic f delta hepsilon)
    (analyticAt_cuspFunction_thetaCuspOnePeriodicPart
      f delta hkappa htheta hepsilon)
    (thetaCuspOneQExpansion_order_eq
      f hf delta hkappa htheta hepsilon)

/-! ## Logarithmic cusp remainders and their boundary coefficients -/

/-- The bounded logarithmic remainder after removing the complete leading exponential at
infinity.  The removed real exponent is `thetaInfinityOrder f hf`. -/
def thetaInfinityLogRemainder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (z : UpperHalfPlane) : ℝ :=
  Real.log ‖thetaInfinityPeriodicPart f z /
    Function.Periodic.qParam 2 (z : ℂ) ^ firstNonzeroIndex f hf‖

/-- The infinite-cusp logarithmic remainder converges to the logarithm of the genuine leading
coefficient. -/
theorem tendsto_thetaInfinityLogRemainder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    Tendsto (thetaInfinityLogRemainder f hf)
      UpperHalfPlane.atImInfty
      (nhds (Real.log ‖AutomorphicSeries.coeff f
        (firstNonzeroIndex f hf)‖)) := by
  have hlead := tendsto_thetaInfinityLeadingNormalized f hf
  have hne := coeff_firstNonzeroIndex_ne_zero f hf
  have hcontinuous : ContinuousAt (fun w : ℂ ↦ Real.log ‖w‖)
      (AutomorphicSeries.coeff f (firstNonzeroIndex f hf)) := by
    fun_prop (disch := exact norm_ne_zero_iff.mpr hne)
  exact hcontinuous.tendsto.comp hlead

/-- The bounded logarithmic remainder after removing the fractional and integral leading
exponents in the cusp-one chart. -/
def thetaCuspOneLogRemainder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ)
    (z : UpperHalfPlane) : ℝ :=
  Real.log ‖thetaCuspOnePeriodicPart f delta z /
    Function.Periodic.qParam 1 (z : ℂ) ^
      thetaCuspOneLeadingIndex f delta‖

/-- The cusp-one logarithmic remainder converges to the logarithm of its genuine leading
coefficient. -/
theorem tendsto_thetaCuspOneLogRemainder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    Tendsto (thetaCuspOneLogRemainder f delta)
      UpperHalfPlane.atImInfty
      (nhds (Real.log ‖thetaCuspOneLeadingCoefficient f delta‖)) := by
  have hlead := tendsto_thetaCuspOneLeadingNormalized
    f hf delta hkappa htheta hepsilon
  have hne := thetaCuspOneLeadingCoefficient_ne_zero
    f hf delta hkappa htheta hepsilon
  have hcontinuous : ContinuousAt (fun w : ℂ ↦ Real.log ‖w‖)
      (thetaCuspOneLeadingCoefficient f delta) := by
    fun_prop (disch := exact norm_ne_zero_iff.mpr hne)
  exact hcontinuous.tendsto.comp hlead

/-- The oriented top-boundary coefficient contributed by the width-two cusp at infinity.  Its
factor `2 * pi` is width `2` times the decay slope `-pi * order`. -/
def thetaInfinityBoundaryContribution
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) : ℝ :=
  -2 * Real.pi * thetaInfinityOrder f hf

theorem thetaInfinityBoundaryContribution_eq_width_mul_slope
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    thetaInfinityBoundaryContribution f hf =
      2 * (-Real.pi * thetaInfinityOrder f hf) := by
  unfold thetaInfinityBoundaryContribution
  ring

/-- The oriented cusp-one coefficient; width `1` times decay slope
`-2 * pi * thetaCuspOneOrder`. -/
def thetaCuspOneBoundaryContribution
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ) : ℝ :=
  -2 * Real.pi * thetaCuspOneOrder f delta

theorem thetaCuspOneBoundaryContribution_eq_width_mul_slope
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (delta : ℝ) :
    thetaCuspOneBoundaryContribution f delta =
      1 * (-2 * Real.pi * thetaCuspOneOrder f delta) := by
  unfold thetaCuspOneBoundaryContribution
  ring

/-! ## Exact side pairings -/

/-- The logarithmic Petersson values on the left and right vertical sides agree under `T²`;
their oppositely oriented boundary defects therefore cancel exactly. -/
theorem thetaVerticalSideLogPairing_cancel
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon)
    (z : UpperHalfPlane) (hz : z.re = -1) :
    (Modular.T ^ 2 • z).re = 1 ∧
      Real.log (thetaPeterssonNorm f (Modular.T ^ 2 • z)) -
        Real.log (thetaPeterssonNorm f z) = 0 := by
  refine ⟨T_sq_maps_left_side hz, ?_⟩
  rw [thetaPeterssonNorm_T_sq]
  ring

/-- Inversion pairs the two halves of the unit semicircle, preserves the semicircle, and makes
the logarithmic Petersson pairing defect vanish. -/
theorem thetaUnitArcLogPairing_cancel
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hepsilon : ‖epsilon‖ = 1)
    (z : UpperHalfPlane) (hz : ‖(z : ℂ)‖ = 1) :
    ‖(thetaInversion z : ℂ)‖ = 1 ∧
      Real.log (thetaPeterssonNorm f (thetaInversion z)) -
        Real.log (thetaPeterssonNorm f z) = 0 := by
  refine ⟨thetaInversion_preserves_unit_norm hz, ?_⟩
  rw [thetaPeterssonNorm_inversion f hepsilon]
  ring

end

end MeyerProblem.Appendix
