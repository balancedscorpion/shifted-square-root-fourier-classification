import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.ModularForms.DedekindEta

/-!
# A canonical logarithm of the Dedekind eta function

The logarithm is fixed by the normally convergent product expansion

`pi * I * z / 12 + sum n, log (1 - exp (2 * pi * I * (n + 1) * z))`.

Using the principal logarithm term by term is unambiguous on the upper half-plane because every
`eta_q` term has norm strictly less than one.  This fixes additive transformation constants, which
cannot be recovered from a bare multiplicative eta identity when arbitrary real powers are used.
-/

namespace MeyerProblem

noncomputable section

open Complex Filter Function Set BoundedContinuousFunction
open scoped Real

namespace Eta

/-- The product-normalized logarithm of eta on its natural complex domain. -/
def canonicalLog (z : ℂ) : ℂ :=
  (Real.pi : ℂ) * Complex.I * z / 12 +
    ∑' n : ℕ, Complex.log (1 - ModularForm.eta_q n z)

/-- The canonical eta logarithm restricted to the upper half-plane. -/
def logEta (z : UpperHalfPlane) : ℂ :=
  canonicalLog (z : ℂ)

@[simp]
theorem logEta_apply (z : UpperHalfPlane) : logEta z = canonicalLog (z : ℂ) :=
  rfl

/-- The logarithmic product series converges absolutely on the upper half-plane. -/
theorem summable_log_one_sub_eta_q {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    Summable (fun n : ℕ ↦ Complex.log (1 - ModularForm.eta_q n z)) := by
  have hq : Summable (fun n : ℕ ↦ -ModularForm.eta_q n z) := by
    rw [← summable_norm_iff]
    simpa only [norm_neg] using ModularForm.summable_eta_q ⟨z, hz⟩
  simpa only [sub_eq_add_neg] using Complex.summable_log_one_add_of_summable hq

/-- The logarithmic eta-product series converges locally uniformly on the upper half-plane. -/
theorem summableLocallyUniformlyOn_log_one_sub_eta_q :
    SummableLocallyUniformlyOn
      (fun n z ↦ Complex.log (1 - ModularForm.eta_q n z))
      UpperHalfPlane.upperHalfPlaneSet := by
  refine ⟨fun z ↦ ∑' n : ℕ, Complex.log (1 - ModularForm.eta_q n z), ?_⟩
  rw [hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn,
    tendstoLocallyUniformlyOn_iff_forall_isCompact
      UpperHalfPlane.isOpen_upperHalfPlaneSet]
  intro K hK hKc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let c : ContinuousMap K ℂ :=
    ⟨fun z : K ↦ Function.Periodic.qParam 1 (z : ℂ), by fun_prop⟩
  let r : ℝ := ‖mkOfCompact c‖
  have hr : ‖r‖ < 1 := by
    simp only [norm_norm, r, norm_lt_iff_of_compact Real.zero_lt_one,
      mkOfCompact_apply, ContinuousMap.coe_mk, c]
    intro z
    exact Function.Periodic.norm_qParam_lt_one one_pos (hK z.2)
  have hgeom : Summable (fun n : ℕ ↦ r ^ n) :=
    summable_geometric_of_norm_lt_one hr
  have hu := hgeom.comp_injective Nat.succ_injective
  have hubound : ∀ n : ℕ, ∀ z ∈ K,
      ‖-ModularForm.eta_q n z‖ ≤ ((fun m : ℕ ↦ r ^ m) ∘ Nat.succ) n := by
    intro n z hz
    have hpow := pow_le_pow_left₀ (norm_nonneg _)
      (norm_coe_le_norm (mkOfCompact c) ⟨z, hz⟩) (n + 1)
    change ‖-(Function.Periodic.qParam 1 z) ^ (n + 1)‖ ≤ r ^ (n + 1)
    simpa only [norm_neg, norm_pow, r, c, mkOfCompact_apply,
      ContinuousMap.coe_mk] using hpow
  have hlog := hu.hasSumUniformlyOn_log_one_add
    (f := fun n z ↦ -ModularForm.eta_q n z)
    (K := K) (by filter_upwards using hubound)
  simpa only [sub_eq_add_neg, hasSumUniformlyOn_iff_tendstoUniformlyOn] using hlog

/-- Each logarithmic eta-product summand is holomorphic on the upper half-plane. -/
theorem differentiableAt_log_one_sub_eta_q (n : ℕ) {z : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    DifferentiableAt ℂ (fun w ↦ Complex.log (1 - ModularForm.eta_q n w)) z := by
  have hq : ‖ModularForm.eta_q n z‖ < 1 := by
    simp only [ModularForm.eta_q, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (Function.Periodic.norm_qParam_lt_one one_pos hz)
      (by positivity)
  have hslit : 1 - ModularForm.eta_q n z ∈ Complex.slitPlane := by
    have hqneg : ‖-ModularForm.eta_q n z‖ < 1 := by simpa only [norm_neg] using hq
    simpa only [sub_eq_add_neg, norm_neg] using
      Complex.mem_slitPlane_of_norm_lt_one hqneg
  have hinner :
      DifferentiableAt ℂ (fun w ↦ 1 - ModularForm.eta_q n w) z := by
    unfold ModularForm.eta_q
    fun_prop
  exact (Complex.differentiableAt_log hslit).comp z hinner

/-- The logarithmic eta-product sum is holomorphic on the upper half-plane. -/
theorem differentiableOn_logProduct :
    DifferentiableOn ℂ
      (fun z ↦ ∑' n : ℕ, Complex.log (1 - ModularForm.eta_q n z))
      UpperHalfPlane.upperHalfPlaneSet :=
  summableLocallyUniformlyOn_log_one_sub_eta_q.differentiableOn
    UpperHalfPlane.isOpen_upperHalfPlaneSet
    (fun n _ hz ↦ differentiableAt_log_one_sub_eta_q n hz)

/-- The selected eta logarithm is holomorphic on the upper half-plane. -/
theorem differentiableOn_canonicalLog :
    DifferentiableOn ℂ canonicalLog UpperHalfPlane.upperHalfPlaneSet := by
  exact (by fun_prop : Differentiable ℂ
    (fun z : ℂ ↦ (Real.pi : ℂ) * Complex.I * z / 12)).differentiableOn.add
      differentiableOn_logProduct

/-- Exponentiating the canonical logarithm recovers mathlib's Dedekind eta function. -/
theorem exp_canonicalLog {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    Complex.exp (canonicalLog z) = ModularForm.eta z := by
  have hne : ∀ n : ℕ, 1 - ModularForm.eta_q n z ≠ 0 :=
    fun n ↦ ModularForm.one_sub_eta_q_ne_zero n hz
  have hsum := summable_log_one_sub_eta_q hz
  rw [canonicalLog, Complex.exp_add,
    Complex.cexp_tsum_eq_tprod hne hsum]
  unfold ModularForm.eta
  congr 1
  simp only [Function.Periodic.qParam]
  congr 1
  norm_num [div_eq_mul_inv]
  ring

/-- The derivative of the selected logarithm is the logarithmic derivative of eta. -/
theorem hasDerivAt_canonicalLog {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    HasDerivAt canonicalLog (logDeriv ModularForm.eta z) z := by
  have hlog : DifferentiableAt ℂ canonicalLog z :=
    (differentiableOn_canonicalLog z hz).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)
  have heta : DifferentiableAt ℂ ModularForm.eta z :=
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz
  have heq :
      (fun w ↦ Complex.exp (canonicalLog w)) =ᶠ[nhds z] ModularForm.eta := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    exact exp_canonicalLog hw
  have hderiv :
      Complex.exp (canonicalLog z) * deriv canonicalLog z = deriv ModularForm.eta z := by
    rw [← (hlog.hasDerivAt.cexp).deriv]
    exact heq.deriv_eq
  have hvalue : deriv canonicalLog z = logDeriv ModularForm.eta z := by
    rw [logDeriv]
    apply (eq_div_iff (ModularForm.eta_ne_zero hz)).2
    rw [mul_comm, ← exp_canonicalLog hz]
    exact hderiv
  simpa only [hvalue] using hlog.hasDerivAt

/-- Exact derivative formula in terms of the normalized weight-two Eisenstein series. -/
theorem deriv_canonicalLog_eq_E2 (z : UpperHalfPlane) :
    deriv canonicalLog (z : ℂ) =
      ((Real.pi : ℂ) * Complex.I / 12) * EisensteinSeries.E2 z := by
  rw [(hasDerivAt_canonicalLog z.2).deriv,
    ModularForm.logDeriv_eta_eq_E2]

@[simp]
theorem exp_logEta (z : UpperHalfPlane) :
    Complex.exp (logEta z) = ModularForm.eta z :=
  exp_canonicalLog z.2

/-- Each factor in the eta product is unchanged by translation by one. -/
@[simp]
theorem eta_q_add_one (n : ℕ) (z : ℂ) :
    ModularForm.eta_q n (z + 1) = ModularForm.eta_q n z := by
  rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp]
  rw [show
    2 * (Real.pi : ℂ) * Complex.I * (n + 1) * (z + 1) =
      (n + 1 : ℂ) * (2 * Real.pi * Complex.I) +
        2 * (Real.pi : ℂ) * Complex.I * (n + 1) * z by
      ring,
    Complex.exp_add]
  have hperiod :
      Complex.exp (((n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
    Complex.exp_nat_mul_two_pi_mul_I (n + 1)
  rw [show Complex.exp (((n : ℂ) + 1) * (2 * Real.pi * Complex.I)) = 1 by
    simpa using hperiod, one_mul]

/-- The exact additive translation law for the selected eta logarithm. -/
theorem canonicalLog_add_one (z : ℂ) :
    canonicalLog (z + 1) = canonicalLog z + (Real.pi : ℂ) * Complex.I / 12 := by
  unfold canonicalLog
  have hsum :
      (∑' n : ℕ, Complex.log (1 - ModularForm.eta_q n (z + 1))) =
        ∑' n : ℕ, Complex.log (1 - ModularForm.eta_q n z) := by
    apply tsum_congr
    intro n
    rw [eta_q_add_one]
  rw [hsum]
  ring

/-- Upper-half-plane form of the exact additive translation law. -/
theorem logEta_add_one (z : UpperHalfPlane) :
    canonicalLog ((z : ℂ) + 1) = logEta z + (Real.pi : ℂ) * Complex.I / 12 := by
  simpa only [logEta] using canonicalLog_add_one (z : ℂ)

/-- The product-normalized eta logarithm is real on the positive imaginary axis. -/
theorem canonicalLog_I_mul_im (y : ℝ) (hy : 0 < y) :
    (canonicalLog (Complex.I * (y : ℂ))).im = 0 := by
  have hz : Complex.I * (y : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simpa [Complex.mul_im] using hy
  have hsum := summable_log_one_sub_eta_q hz
  unfold canonicalLog
  rw [Complex.add_im, Complex.im_tsum hsum]
  have hterm : ∀ n : ℕ,
      (Complex.log (1 - ModularForm.eta_q n (Complex.I * (y : ℂ)))).im = 0 := by
    intro n
    have hpositive : 0 < 2 * Real.pi * (n + 1) * y := by positivity
    have hq :
        ModularForm.eta_q n (Complex.I * (y : ℂ)) =
          (Real.exp (-(2 * Real.pi * (n + 1) * y)) : ℂ) := by
      rw [ModularForm.eta_q_eq_cexp]
      rw [show
          2 * (Real.pi : ℂ) * Complex.I * (n + 1) *
              (Complex.I * (y : ℂ)) =
            ((-(2 * Real.pi * (n + 1) * y) : ℝ) : ℂ) by
          push_cast
          calc
            2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1) *
                (Complex.I * (y : ℂ)) =
                2 * (Real.pi : ℂ) * ((n : ℂ) + 1) *
                  (Complex.I * Complex.I) * (y : ℂ) := by ring
            _ = -(2 * (Real.pi : ℂ) * ((n : ℂ) + 1) * (y : ℂ)) := by
              rw [Complex.I_mul_I]
              ring,
        Complex.ofReal_exp]
    have hexp : Real.exp (-(2 * Real.pi * (n + 1) * y)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpositive)
    have hone : 0 ≤ 1 - Real.exp (-(2 * Real.pi * (n + 1) * y)) := by
      linarith
    rw [hq, ← ofReal_one, ← ofReal_sub, ← Complex.ofReal_log hone]
    simp only [ofReal_im]
  rw [show ∑' n : ℕ,
      (Complex.log (1 - ModularForm.eta_q n (Complex.I * (y : ℂ)))).im = 0 by
        simp only [hterm, tsum_zero]]
  simp [Complex.mul_im]

/-- Equality with the real-axis projection, another convenient form of the normalization. -/
theorem canonicalLog_I_mul_eq_ofReal_re (y : ℝ) (hy : 0 < y) :
    canonicalLog (Complex.I * (y : ℂ)) =
      ((canonicalLog (Complex.I * (y : ℂ))).re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using canonicalLog_I_mul_im y hy

/-- Uniqueness of the selected holomorphic eta logarithm after fixing its value at `I`. -/
theorem canonicalLog_unique {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hexp : UpperHalfPlane.upperHalfPlaneSet.EqOn
      (fun z ↦ Complex.exp (f z)) ModularForm.eta)
    (hI : f Complex.I = canonicalLog Complex.I) :
    UpperHalfPlane.upperHalfPlaneSet.EqOn f canonicalLog := by
  have hderiv : UpperHalfPlane.upperHalfPlaneSet.EqOn (deriv f) (deriv canonicalLog) := by
    intro z hz
    have hfa : DifferentiableAt ℂ f z :=
      (hf z hz).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)
    have hca : DifferentiableAt ℂ canonicalLog z :=
      (differentiableOn_canonicalLog z hz).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)
    have hevent :
        (fun w ↦ Complex.exp (f w)) =ᶠ[nhds z]
          (fun w ↦ Complex.exp (canonicalLog w)) := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
      exact (hexp hw).trans (exp_canonicalLog hw).symm
    have hd := hevent.deriv_eq
    rw [(hfa.hasDerivAt.cexp).deriv, (hca.hasDerivAt.cexp).deriv] at hd
    have hpoint : Complex.exp (f z) = Complex.exp (canonicalLog z) := by
      exact (hexp hz).trans (exp_canonicalLog hz).symm
    rw [← hpoint] at hd
    exact mul_left_cancel₀ (Complex.exp_ne_zero (f z)) hd
  exact UpperHalfPlane.isOpen_upperHalfPlaneSet.eqOn_of_deriv_eq
    (Convex.isPreconnected (convex_halfSpace_im_gt 0))
    hf differentiableOn_canonicalLog hderiv (by simp) hI

end Eta

end

end MeyerProblem
