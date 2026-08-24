import MeyerProblem.Atomic.ShiftedRoots
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Quantitative isolating bumps for shifted square roots

This file fixes one compactly supported smooth profile and rescales it around each signed shifted
root.  The outer radius is the explicit isolation radius from `Atomic.ShiftedRoots`.  Besides the
interpolation properties, we retain the exact derivative scaling formula and a polynomial bound
for every Schwartz seminorm.  These estimates are the input needed to recover coefficients from
an atomic tempered distribution and prove their polynomial growth.
-/

namespace MeyerProblem

noncomputable section

open Function Metric Set
open scoped ContDiff

/-- A fixed smooth profile which is one near zero and supported in the unit ball. -/
def atomicBumpProfile : ContDiffBump (0 : Real) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

@[simp]
theorem atomicBumpProfile_rIn : atomicBumpProfile.rIn = 1 / 2 :=
  rfl

@[simp]
theorem atomicBumpProfile_rOut : atomicBumpProfile.rOut = 1 :=
  rfl

@[simp]
theorem atomicBumpProfile_zero : atomicBumpProfile 0 = 1 := by
  exact atomicBumpProfile.one_of_mem_closedBall (by simp)

theorem atomicBumpProfile_ne_zero : (atomicBumpProfile : ℝ → ℝ) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp at h0

theorem atomicBumpProfile_contDiff :
    ContDiff ℝ ∞ (atomicBumpProfile : ℝ → ℝ) :=
  atomicBumpProfile.contDiff

theorem atomicBumpProfile_hasCompactSupport : HasCompactSupport atomicBumpProfile :=
  atomicBumpProfile.hasCompactSupport

/-- The fixed real-valued profile, bundled as a Schwartz function. -/
def atomicBumpProfileSchwartz : SchwartzMap ℝ ℝ :=
  atomicBumpProfile_hasCompactSupport.toSchwartzMap atomicBumpProfile_contDiff

@[simp]
theorem atomicBumpProfileSchwartz_apply (x : Real) :
    atomicBumpProfileSchwartz x = atomicBumpProfile x :=
  rfl

/-- A fixed bound for the `q`-th derivative of the unit profile. -/
def atomicBumpDerivativeConstant (q : Nat) : Real :=
  SchwartzMap.seminorm Real 0 q atomicBumpProfileSchwartz

theorem atomicBumpDerivativeConstant_nonneg (q : Nat) :
    0 ≤ atomicBumpDerivativeConstant q :=
  apply_nonneg _ _

theorem norm_iteratedDeriv_atomicBumpProfile_le (q : Nat) (x : Real) :
    ‖iteratedDeriv q atomicBumpProfile x‖ ≤ atomicBumpDerivativeConstant q := by
  change ‖iteratedDeriv q (atomicBumpProfileSchwartz : ℝ → ℝ) x‖ ≤
    atomicBumpDerivativeConstant q
  have h := SchwartzMap.le_seminorm' Real 0 q atomicBumpProfileSchwartz x
  simpa [atomicBumpDerivativeConstant] using h

/-- The center of the bump indexed by a signed shifted root. -/
def atomicBumpCenter (theta : Real) (s : RootSign) (n : Nat) : Real :=
  signedShiftedRadius theta s n

/-- The explicit isolation radius used to scale the unit profile. -/
def atomicBumpRadius (theta : Real) (s : RootSign) (n : Nat) : Real :=
  shiftedRootIsolationRadius theta (atomicBumpCenter theta s n)

theorem atomicBumpRadius_pos {theta : Real} (htheta : 0 < theta) (s : RootSign) (n : Nat) :
    0 < atomicBumpRadius theta s n :=
  shiftedRootIsolationRadius_pos htheta _

theorem atomicBumpRadius_nonneg {theta : Real} (htheta : 0 ≤ theta)
    (s : RootSign) (n : Nat) : 0 ≤ atomicBumpRadius theta s n := by
  unfold atomicBumpRadius shiftedRootIsolationRadius
  exact div_nonneg (shiftedRootSeparationConstant_nonneg htheta)
    (by positivity)

theorem atomicBumpRadius_le_quarter {theta : Real} (htheta : 0 ≤ theta)
    (s : RootSign) (n : Nat) : atomicBumpRadius theta s n ≤ 1 / 4 := by
  unfold atomicBumpRadius shiftedRootIsolationRadius
  have hdenom : 0 < 1 + |atomicBumpCenter theta s n| := by positivity
  have hc0 := shiftedRootSeparationConstant_nonneg htheta
  have hc := shiftedRootSeparationConstant_le_quarter theta
  rw [div_le_iff₀ hdenom]
  exact hc.trans (by nlinarith [abs_nonneg (atomicBumpCenter theta s n)])

theorem atomicBumpRadius_le_one {theta : Real} (htheta : 0 ≤ theta)
    (s : RootSign) (n : Nat) : atomicBumpRadius theta s n ≤ 1 :=
  (atomicBumpRadius_le_quarter htheta s n).trans (by norm_num)

theorem atomicBumpRadius_inv {theta : Real} (htheta : 0 < theta)
    (s : RootSign) (n : Nat) :
    (atomicBumpRadius theta s n)⁻¹ =
      (shiftedRootSeparationConstant theta)⁻¹ *
        (1 + |atomicBumpCenter theta s n|) := by
  unfold atomicBumpRadius shiftedRootIsolationRadius
  have hc : shiftedRootSeparationConstant theta ≠ 0 :=
    (shiftedRootSeparationConstant_pos htheta).ne'
  have hd : 1 + |atomicBumpCenter theta s n| ≠ 0 := by positivity
  field_simp

/-- The real-valued translated and rescaled bump centered at a signed shifted root. -/
def atomicBumpReal (theta : Real) (s : RootSign) (n : Nat) (x : Real) : Real :=
  atomicBumpProfile
    ((x - atomicBumpCenter theta s n) / atomicBumpRadius theta s n)

theorem atomicBumpReal_contDiff (theta : Real) (s : RootSign) (n : Nat) :
    ContDiff ℝ ∞ (atomicBumpReal theta s n) := by
  apply atomicBumpProfile_contDiff.comp
  fun_prop

@[simp]
theorem atomicBumpReal_center (theta : Real) (s : RootSign) (n : Nat) :
    atomicBumpReal theta s n (atomicBumpCenter theta s n) = 1 := by
  simp [atomicBumpReal]

theorem atomicBumpReal_eq_zero_of_radius_le_dist {theta : Real}
    (htheta : 0 < theta) (s : RootSign) (n : Nat) {x : Real}
    (hx : atomicBumpRadius theta s n ≤ dist (atomicBumpCenter theta s n) x) :
    atomicBumpReal theta s n x = 0 := by
  apply atomicBumpProfile.zero_of_le_dist
  change (1 : Real) ≤
    dist ((x - atomicBumpCenter theta s n) / atomicBumpRadius theta s n) 0
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (atomicBumpRadius_pos htheta s n)]
  rw [Real.dist_eq] at hx
  apply (le_div_iff₀ (atomicBumpRadius_pos htheta s n)).2
  simpa [abs_sub_comm] using hx

theorem atomicBumpReal_support_subset_ball {theta : Real} (htheta : 0 < theta)
    (s : RootSign) (n : Nat) :
    Function.support (atomicBumpReal theta s n) ⊆
      Metric.ball (atomicBumpCenter theta s n) (atomicBumpRadius theta s n) := by
  intro x hx
  by_contra hxball
  have hle : atomicBumpRadius theta s n ≤ dist (atomicBumpCenter theta s n) x := by
    simpa [Metric.mem_ball, not_lt, dist_comm] using hxball
  exact hx (atomicBumpReal_eq_zero_of_radius_le_dist htheta s n hle)

theorem atomicBumpReal_hasCompactSupport {theta : Real} (htheta : 0 < theta)
    (s : RootSign) (n : Nat) : HasCompactSupport (atomicBumpReal theta s n) := by
  apply HasCompactSupport.intro
    (isCompact_closedBall (atomicBumpCenter theta s n) (atomicBumpRadius theta s n))
  intro x hx
  apply atomicBumpReal_eq_zero_of_radius_le_dist htheta s n
  have hx' : atomicBumpRadius theta s n < dist x (atomicBumpCenter theta s n) := by
    simpa [Metric.mem_closedBall, not_le] using hx
  simpa [dist_comm] using hx'.le

/-- The complex Schwartz bump used to pair with tempered distributions. -/
def atomicSchwartzBump (theta : Real) (htheta : 0 < theta)
    (s : RootSign) (n : Nat) : SchwartzMap ℝ ℂ := by
  let f := atomicBumpReal theta s n
  have hcompact : HasCompactSupport (Complex.ofRealCLM ∘ f) :=
    (atomicBumpReal_hasCompactSupport htheta s n).comp_left rfl
  exact hcompact.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (atomicBumpReal_contDiff theta s n))

@[simp]
theorem atomicSchwartzBump_apply {theta : Real} (htheta : 0 < theta)
    (s : RootSign) (n : Nat) (x : Real) :
    atomicSchwartzBump theta htheta s n x = atomicBumpReal theta s n x :=
  rfl

@[simp]
theorem atomicSchwartzBump_center {theta : Real} (htheta : 0 < theta)
    (s : RootSign) (n : Nat) :
    atomicSchwartzBump theta htheta s n (signedShiftedRadius theta s n) = 1 := by
  rw [atomicSchwartzBump_apply]
  rw [show signedShiftedRadius theta s n = atomicBumpCenter theta s n from rfl,
    atomicBumpReal_center]
  exact Complex.ofReal_one

theorem atomicSchwartzBump_ne_zero {theta : Real} (htheta : 0 < theta)
    (s : RootSign) (n : Nat) : atomicSchwartzBump theta htheta s n ≠ 0 := by
  intro h
  have hcenter := congrArg
    (fun f : SchwartzMap ℝ ℂ => f (signedShiftedRadius theta s n)) h
  simp at hcenter
  rw [show signedShiftedRadius theta s n = atomicBumpCenter theta s n from rfl,
    atomicBumpReal_center] at hcenter
  exact one_ne_zero hcenter

theorem atomicSchwartzBump_support_subset_ball {theta : Real} (htheta : 0 < theta)
    (s : RootSign) (n : Nat) :
    Function.support (atomicSchwartzBump theta htheta s n) ⊆
      Metric.ball (atomicBumpCenter theta s n) (atomicBumpRadius theta s n) := by
  intro x hx
  apply atomicBumpReal_support_subset_ball htheta s n
  intro hzero
  apply hx
  rw [atomicSchwartzBump_apply, hzero]
  exact Complex.ofReal_zero

theorem atomicSchwartzBump_tsupport_subset_closedBall {theta : Real} (htheta : 0 < theta)
    (s : RootSign) (n : Nat) :
    tsupport (atomicSchwartzBump theta htheta s n) ⊆
      Metric.closedBall (atomicBumpCenter theta s n) (atomicBumpRadius theta s n) := by
  calc
    tsupport (atomicSchwartzBump theta htheta s n) ⊆
        closure (Metric.ball (atomicBumpCenter theta s n) (atomicBumpRadius theta s n)) :=
      closure_mono (atomicSchwartzBump_support_subset_ball htheta s n)
    _ = Metric.closedBall (atomicBumpCenter theta s n) (atomicBumpRadius theta s n) :=
      closure_ball _ (atomicBumpRadius_pos htheta s n).ne'

/-- The bump support meets the prescribed root set at exactly its indexing root. -/
theorem shiftedRootSet_inter_atomicSchwartzBump_support {theta : Real} (htheta : 0 < theta)
    (s : RootSign) (n : Nat) :
    shiftedRootSet theta ∩ Function.support (atomicSchwartzBump theta htheta s n) =
      {signedShiftedRadius theta s n} := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxroot, hxsupport⟩
    have hxball := atomicSchwartzBump_support_subset_ball htheta s n hxsupport
    have hisolated := shiftedRootSet_inter_isolatingBall htheta
      (signedShiftedRadius_mem_shiftedRootSet theta s n)
    have hxmem : x ∈
        shiftedRootSet theta ∩
          Metric.ball (signedShiftedRadius theta s n)
            (shiftedRootIsolationRadius theta (signedShiftedRadius theta s n)) := by
      simpa [atomicBumpCenter, atomicBumpRadius] using And.intro hxroot hxball
    rw [hisolated] at hxmem
    exact hxmem
  · intro x hx
    have hxcenter : x = signedShiftedRadius theta s n := Set.mem_singleton_iff.1 hx
    subst x
    refine ⟨signedShiftedRadius_mem_shiftedRootSet theta s n, ?_⟩
    rw [Function.mem_support, atomicSchwartzBump_center htheta]
    exact one_ne_zero

theorem atomicBumpReal_other_root {theta : Real} (htheta : 0 < theta)
    {s t : RootSign} {n m : Nat} (hne : (s, n) ≠ (t, m)) :
    atomicBumpReal theta s n (signedShiftedRadius theta t m) = 0 := by
  apply atomicBumpReal_eq_zero_of_radius_le_dist htheta s n
  have hpoints :
      signedShiftedRadius theta s n ≠ signedShiftedRadius theta t m := by
    intro h
    exact hne (signedShiftedRadius_injective htheta h)
  simpa [atomicBumpRadius, atomicBumpCenter, shiftedRootIsolationRadius] using
    shiftedRoot_gap_lower_bound htheta hpoints

@[simp]
theorem atomicSchwartzBump_other_root {theta : Real} (htheta : 0 < theta)
    {s t : RootSign} {n m : Nat} (hne : (s, n) ≠ (t, m)) :
    atomicSchwartzBump theta htheta s n (signedShiftedRadius theta t m) = 0 := by
  rw [atomicSchwartzBump_apply, atomicBumpReal_other_root htheta hne]
  exact Complex.ofReal_zero

/-- Exact derivative scaling for the translated bump. -/
theorem iteratedDeriv_atomicBumpReal (theta : Real) (s : RootSign) (n q : Nat) (x : Real) :
    iteratedDeriv q (atomicBumpReal theta s n) x =
      (atomicBumpRadius theta s n)⁻¹ ^ q *
        iteratedDeriv q atomicBumpProfile
          ((x - atomicBumpCenter theta s n) / atomicBumpRadius theta s n) := by
  let c := atomicBumpCenter theta s n
  let r := atomicBumpRadius theta s n
  change iteratedDeriv q (fun y : ℝ => atomicBumpProfile ((y - c) / r)) x =
    r⁻¹ ^ q * iteratedDeriv q atomicBumpProfile ((x - c) / r)
  have hfun : (fun y : ℝ => atomicBumpProfile ((y - c) / r)) =
      fun y : ℝ => (fun z : ℝ => atomicBumpProfile (r⁻¹ * z)) (y - c) := by
    funext y
    simp [div_eq_mul_inv, mul_comm]
  rw [hfun]
  rw [congrFun (iteratedDeriv_comp_sub_const q
    (fun z : ℝ => atomicBumpProfile (r⁻¹ * z)) c) x]
  have hscale := congrFun
    (iteratedDeriv_comp_const_mul (n := q)
      (atomicBumpProfile_contDiff.of_le (mod_cast le_top)) r⁻¹) (x - c)
  simpa [div_eq_mul_inv, mul_comm] using hscale

theorem norm_iteratedDeriv_atomicBumpReal_le {theta : Real} (htheta : 0 < theta)
    (s : RootSign) (n q : Nat) (x : Real) :
    ‖iteratedDeriv q (atomicBumpReal theta s n) x‖ ≤
      (shiftedRootSeparationConstant theta)⁻¹ ^ q *
        (1 + |atomicBumpCenter theta s n|) ^ q * atomicBumpDerivativeConstant q := by
  rw [iteratedDeriv_atomicBumpReal, norm_mul, Real.norm_eq_abs,
    abs_pow, abs_inv, abs_of_pos (atomicBumpRadius_pos htheta s n)]
  have hprofile := norm_iteratedDeriv_atomicBumpProfile_le q
    ((x - atomicBumpCenter theta s n) / atomicBumpRadius theta s n)
  have hrnonneg : 0 ≤ (atomicBumpRadius theta s n)⁻¹ ^ q :=
    pow_nonneg (inv_nonneg.2 (atomicBumpRadius_pos htheta s n).le) q
  refine (mul_le_mul_of_nonneg_left hprofile hrnonneg).trans_eq ?_
  rw [atomicBumpRadius_inv htheta]
  simp only [mul_pow]

theorem iteratedDeriv_atomicBumpReal_eq_zero_of_radius_lt_dist {theta : Real}
    (htheta : 0 < theta) (s : RootSign) (n q : Nat) {x : Real}
    (hx : atomicBumpRadius theta s n < dist (atomicBumpCenter theta s n) x) :
    iteratedDeriv q (atomicBumpReal theta s n) x = 0 := by
  have hxcompl :
      x ∈ (Metric.closedBall (atomicBumpCenter theta s n) (atomicBumpRadius theta s n))ᶜ := by
    simpa [Metric.mem_closedBall, not_le, dist_comm] using hx
  have heventually :
      ∀ᶠ y in nhds x,
        y ∈ (Metric.closedBall (atomicBumpCenter theta s n) (atomicBumpRadius theta s n))ᶜ :=
    isClosed_closedBall.isOpen_compl.mem_nhds hxcompl
  have heq : atomicBumpReal theta s n =ᶠ[nhds x] (0 : Real → Real) := by
    filter_upwards [heventually] with y hy
    apply atomicBumpReal_eq_zero_of_radius_le_dist htheta s n
    have hy' : atomicBumpRadius theta s n < dist y (atomicBumpCenter theta s n) := by
      simpa [Metric.mem_closedBall, not_le] using hy
    simpa [dist_comm] using hy'.le
  simpa using heq.iteratedDeriv_eq q

theorem abs_le_one_add_abs_center_of_dist_le_radius {theta : Real} (htheta : 0 ≤ theta)
    (s : RootSign) (n : Nat) {x : Real}
    (hx : dist (atomicBumpCenter theta s n) x ≤ atomicBumpRadius theta s n) :
    |x| ≤ 1 + |atomicBumpCenter theta s n| := by
  have htriangle : |x| ≤ |atomicBumpCenter theta s n| +
      |x - atomicBumpCenter theta s n| := by
    calc
      |x| = |atomicBumpCenter theta s n +
          (x - atomicBumpCenter theta s n)| := by ring_nf
      _ ≤ |atomicBumpCenter theta s n| +
          |x - atomicBumpCenter theta s n| := abs_add_le _ _
  have hdist : |x - atomicBumpCenter theta s n| ≤ atomicBumpRadius theta s n := by
    simpa [Real.dist_eq, abs_sub_comm] using hx
  have hr := atomicBumpRadius_le_one htheta s n
  linarith

/-- Pointwise estimate from which the Schwartz-seminorm bound follows. -/
theorem atomicSchwartzBump_pointwise_seminorm_bound {theta : Real} (htheta : 0 < theta)
    (s : RootSign) (n k q : Nat) (x : Real) :
    |x| ^ k * ‖iteratedDeriv q (atomicSchwartzBump theta htheta s n) x‖ ≤
      (1 + |atomicBumpCenter theta s n|) ^ k *
        ((shiftedRootSeparationConstant theta)⁻¹ ^ q *
          (1 + |atomicBumpCenter theta s n|) ^ q * atomicBumpDerivativeConstant q) := by
  have hcomplex :
      ‖iteratedDeriv q (atomicSchwartzBump theta htheta s n) x‖ =
        ‖iteratedDeriv q (atomicBumpReal theta s n) x‖ := by
    change ‖iteratedDeriv q
        (fun y : Real => Complex.ofReal (atomicBumpReal theta s n y)) x‖ = _
    rw [show (fun y : Real => Complex.ofReal (atomicBumpReal theta s n y)) =
        fun y : Real => atomicBumpReal theta s n y • (1 : Complex) by
      funext y
      simp]
    rw [iteratedDeriv_smul_const
      ((atomicBumpReal_contDiff theta s n).of_le (mod_cast le_top)).contDiffAt (1 : Complex)]
    simp
  rw [hcomplex]
  have hcpos : 0 < shiftedRootSeparationConstant theta :=
    shiftedRootSeparationConstant_pos htheta
  by_cases hx : dist (atomicBumpCenter theta s n) x ≤ atomicBumpRadius theta s n
  · have habs := abs_le_one_add_abs_center_of_dist_le_radius htheta.le s n hx
    have hpow : |x| ^ k ≤ (1 + |atomicBumpCenter theta s n|) ^ k :=
      pow_le_pow_left₀ (abs_nonneg x) habs k
    exact mul_le_mul hpow (norm_iteratedDeriv_atomicBumpReal_le htheta s n q x)
      (norm_nonneg _) (by positivity)
  · have hzero := iteratedDeriv_atomicBumpReal_eq_zero_of_radius_lt_dist
      htheta s n q (lt_of_not_ge hx)
    rw [hzero, norm_zero, mul_zero]
    have hC := atomicBumpDerivativeConstant_nonneg q
    positivity

/-- Every seminorm of the isolating bump grows at most polynomially in its center. -/
theorem atomicSchwartzBump_seminorm_le {theta : Real} (htheta : 0 < theta)
    (s : RootSign) (n k q : Nat) :
    SchwartzMap.seminorm Real k q (atomicSchwartzBump theta htheta s n) ≤
      (1 + |atomicBumpCenter theta s n|) ^ k *
        ((shiftedRootSeparationConstant theta)⁻¹ ^ q *
          (1 + |atomicBumpCenter theta s n|) ^ q * atomicBumpDerivativeConstant q) := by
  apply SchwartzMap.seminorm_le_bound' Real k q
  · have hcpos : 0 < shiftedRootSeparationConstant theta :=
      shiftedRootSeparationConstant_pos htheta
    have hC := atomicBumpDerivativeConstant_nonneg q
    positivity
  · exact atomicSchwartzBump_pointwise_seminorm_bound htheta s n k q

/-- A compact polynomial form of the seminorm estimate. -/
theorem atomicSchwartzBump_seminorm_le_polynomial {theta : Real} (htheta : 0 < theta)
    (s : RootSign) (n k q : Nat) :
    SchwartzMap.seminorm Real k q (atomicSchwartzBump theta htheta s n) ≤
      (shiftedRootSeparationConstant theta)⁻¹ ^ q * atomicBumpDerivativeConstant q *
        (1 + |atomicBumpCenter theta s n|) ^ (k + q) := by
  refine (atomicSchwartzBump_seminorm_le htheta s n k q).trans_eq ?_
  rw [pow_add]
  ring

end

end MeyerProblem
