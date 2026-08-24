import MeyerProblem.Atomic.LocalAction
import MeyerProblem.Atomic.Bump
import MeyerProblem.Atomic.TemperedDistribution

/-!
# Tempered extensions force polynomial coefficient growth

Unrestricted shifted atomic coefficients always act on compactly supported smooth tests, since
only finitely many shifted roots meet a compact set.  This file characterizes exactly when that
local action extends to a tempered distribution: precisely when both coefficient sequences have
polynomial growth.

The extension property concerns one fixed coefficient pair.  In particular, it makes no
continuity assertion for the map from the product space of all raw coefficient sequences to
tempered distributions; such an assertion would be false for the pointwise product topology.
-/

namespace MeyerProblem

noncomputable section

open Function Metric Set
open scoped ContDiff SchwartzMap

/-- The compactly supported test-function version of the isolating Schwartz bump. -/
def atomicTestBump (theta : ℝ) (htheta : 0 < theta) (s : RootSign) (n : ℕ) :
    ShiftedAtomicTestFunction := by
  let f : ℝ → ℂ := Complex.ofRealCLM ∘ atomicBumpReal theta s n
  have hfSmooth : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp (atomicBumpReal_contDiff theta s n)
  have hfCompact : HasCompactSupport f :=
    (atomicBumpReal_hasCompactSupport htheta s n).comp_left rfl
  exact
    { toFun := f
      contDiff' := hfSmooth
      hasCompactSupport' := hfCompact
      tsupport_subset' := subset_univ _ }

@[simp]
theorem atomicTestBump_apply {theta : ℝ} (htheta : 0 < theta)
    (s : RootSign) (n : ℕ) (x : ℝ) :
    atomicTestBump theta htheta s n x = atomicBumpReal theta s n x :=
  rfl

@[simp]
theorem atomicTestBump_toSchwartzMap {theta : ℝ} (htheta : 0 < theta)
    (s : RootSign) (n : ℕ) :
    ShiftedAtomicTestFunction.toSchwartzMap (atomicTestBump theta htheta s n) =
      atomicSchwartzBump theta htheta s n := by
  ext x
  rfl

namespace TemperedDistribution

/-- Continuity of a tempered distribution gives control by finitely many Schwartz seminorms.
The harmless additive `1` lets us extract this estimate directly from a neighbourhood of zero;
it is sufficient, and convenient, for proving polynomial growth on a family of test functions. -/
theorem exists_finset_schwartzSeminorm_bound (T : TemperedDistribution ℝ ℂ) :
    ∃ (S : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ φ : SchwartzMap ℝ ℂ,
        ‖T φ‖ ≤ C *
          (1 + S.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ) := by
  have hone : Metric.ball (0 : ℂ) 1 ∈ nhds (T 0) := by
    simpa using Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)
  have hpreimage : T ⁻¹' Metric.ball (0 : ℂ) 1 ∈ nhds (0 : SchwartzMap ℝ ℂ) :=
    T.continuous.continuousAt hone
  obtain ⟨S, r, hr, hsubset⟩ :=
    ((schwartz_withSeminorms ℂ ℝ ℂ).mem_nhds_iff
      (0 : SchwartzMap ℝ ℂ) (T ⁻¹' Metric.ball (0 : ℂ) 1)).1 hpreimage
  refine ⟨S, 2 / r, div_pos (by norm_num) hr, ?_⟩
  intro φ
  let p : Seminorm ℂ (SchwartzMap ℝ ℂ) :=
    S.sup (schwartzSeminormFamily ℂ ℝ ℂ)
  let q : ℝ := p φ
  let cR : ℝ := r / (2 * (1 + q))
  have hq : 0 ≤ q := apply_nonneg p φ
  have hden : 0 < 2 * (1 + q) := by positivity
  have hcR : 0 < cR := div_pos hr hden
  have hscaledSeminorm : p ((cR : ℂ) • φ) < r := by
    rw [map_smul_eq_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcR]
    change cR * q < r
    change (r / (2 * (1 + q))) * q < r
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  have hscaledBall : (cR : ℂ) • φ ∈ p.ball 0 r := by
    rw [Seminorm.mem_ball_zero]
    exact hscaledSeminorm
  have hTball := hsubset hscaledBall
  have hscaledNorm : ‖T ((cR : ℂ) • φ)‖ < 1 := by
    change dist (T ((cR : ℂ) • φ)) 0 < 1 at hTball
    simpa [dist_zero] using hTball
  have hmul : cR * ‖T φ‖ < 1 := by
    rw [map_smulₛₗ] at hscaledNorm
    simpa [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcR] using hscaledNorm
  have hdiv : (r * ‖T φ‖) / (2 * (1 + q)) < 1 := by
    simpa [cR, div_mul_eq_mul_div] using hmul
  have hrnorm : r * ‖T φ‖ < 2 * (1 + q) := by
    have := (div_lt_iff₀ hden).1 hdiv
    simpa using this
  have hnorm : ‖T φ‖ < (2 * (1 + q)) / r := by
    rw [lt_div_iff₀ hr]
    simpa [mul_comm] using hrnorm
  refine hnorm.le.trans_eq ?_
  change (2 * (1 + q)) / r = (2 / r) * (1 + q)
  ring

end TemperedDistribution

namespace PolynomialGrowth

/-- A finite pointwise sum of polynomial-growth sequences has polynomial growth. -/
theorem finset_sum {ι E : Type*} [SeminormedAddCommGroup E] (S : Finset ι)
    (f : ι → ℕ → E) (hf : ∀ i ∈ S, PolynomialGrowth (f i)) :
    PolynomialGrowth (fun n => ∑ i ∈ S, f i n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨0, le_rfl, 0, ?_⟩
      intro n
      simp
  | @insert i S hi hS =>
      have hfi : PolynomialGrowth (f i) := hf i (Finset.mem_insert_self i S)
      have hfS : PolynomialGrowth (fun n => ∑ j ∈ S, f j n) :=
        hS fun j hj => hf j (Finset.mem_insert_of_mem hj)
      simpa [Finset.sum_insert hi] using hfi.add hfS

end PolynomialGrowth

/-- Every fixed Schwartz seminorm of the moving isolating bumps grows polynomially in the bump
index, uniformly in the choice of sign. -/
theorem polynomialGrowth_atomicSchwartzBump_seminorm {theta : ℝ} (htheta : 0 < theta)
    (s : RootSign) (k q : ℕ) :
    PolynomialGrowth (fun n =>
      SchwartzMap.seminorm ℂ k q (atomicSchwartzBump theta htheta s n)) := by
  let A : ℝ :=
    (shiftedRootSeparationConstant theta)⁻¹ ^ q * atomicBumpDerivativeConstant q
  let D : ℝ := theta + 2
  let e : ℕ := k + q
  have hsep : 0 < shiftedRootSeparationConstant theta :=
    shiftedRootSeparationConstant_pos htheta
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hsep.le) q)
      (atomicBumpDerivativeConstant_nonneg q)
  have hD : 0 ≤ D := by
    dsimp [D]
    linarith
  refine ⟨A * D ^ e, mul_nonneg hA (pow_nonneg hD e), e, ?_⟩
  intro n
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hx : 0 ≤ (n : ℝ) + theta := by positivity
  have hsqrt : shiftedRadius theta n ≤ (n : ℝ) + theta + 1 := by
    unfold shiftedRadius
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith [sq_nonneg ((n : ℝ) + theta)]
  have hnTheta : 0 ≤ (n : ℝ) * (theta + 1) :=
    mul_nonneg hn (by linarith [htheta.le])
  have hcenter :
      1 + |atomicBumpCenter theta s n| ≤ D * ((n : ℝ) + 1) := by
    rw [atomicBumpCenter, abs_signedShiftedRadius]
    dsimp [D]
    nlinarith
  have hpow :
      (1 + |atomicBumpCenter theta s n|) ^ e ≤
        (D * ((n : ℝ) + 1)) ^ e :=
    pow_le_pow_left₀ (by positivity) hcenter e
  have hsemi :
      SchwartzMap.seminorm ℂ k q (atomicSchwartzBump theta htheta s n) ≤
        A * (1 + |atomicBumpCenter theta s n|) ^ e := by
    change SchwartzMap.seminorm ℝ k q (atomicSchwartzBump theta htheta s n) ≤ _
    simpa only [A, e] using
      atomicSchwartzBump_seminorm_le_polynomial htheta s n k q
  calc
    ‖SchwartzMap.seminorm ℂ k q (atomicSchwartzBump theta htheta s n)‖ =
        SchwartzMap.seminorm ℂ k q (atomicSchwartzBump theta htheta s n) :=
      Real.norm_of_nonneg (apply_nonneg _ _)
    _ ≤ A * (1 + |atomicBumpCenter theta s n|) ^ e := hsemi
    _ ≤ A * (D * ((n : ℝ) + 1)) ^ e :=
      mul_le_mul_of_nonneg_left hpow hA
    _ = (A * D ^ e) * ((n : ℝ) + 1) ^ e := by
      rw [mul_pow]
      ring

/-- A finite supremum of Schwartz seminorms, evaluated on the moving isolating bumps, grows
polynomially. -/
theorem polynomialGrowth_atomicSchwartzBump_finsetSup {theta : ℝ} (htheta : 0 < theta)
    (s : RootSign) (S : Finset (ℕ × ℕ)) :
    PolynomialGrowth (fun n =>
      S.sup (schwartzSeminormFamily ℂ ℝ ℂ)
        (atomicSchwartzBump theta htheta s n)) := by
  have hsum : PolynomialGrowth (fun n =>
      ∑ m ∈ S, SchwartzMap.seminorm ℂ m.1 m.2
        (atomicSchwartzBump theta htheta s n)) := by
    apply PolynomialGrowth.finset_sum (E := ℝ) S
    intro m _hm
    exact polynomialGrowth_atomicSchwartzBump_seminorm htheta s m.1 m.2
  apply PolynomialGrowth.of_norm_le hsum
  intro n
  let φ := atomicSchwartzBump theta htheta s n
  have hsup :
      S.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ ≤
        ∑ m ∈ S, SchwartzMap.seminorm ℂ m.1 m.2 φ := by
    calc
      S.sup (schwartzSeminormFamily ℂ ℝ ℂ) φ ≤
          (∑ m ∈ S, schwartzSeminormFamily ℂ ℝ ℂ m) φ :=
        (Seminorm.finset_sup_le_sum (schwartzSeminormFamily ℂ ℝ ℂ) S) φ
      _ = ∑ m ∈ S, SchwartzMap.seminorm ℂ m.1 m.2 φ := by
        change FunLike.coeAddMonoidHom _ _ _
          (∑ m ∈ S, schwartzSeminormFamily ℂ ℝ ℂ m) φ = _
        simp_rw [map_sum, Finset.sum_apply]
        rfl
  rw [Real.norm_of_nonneg (apply_nonneg _ _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)]
  exact hsup

/-- The additive-one finite-seminorm expression occurring in the continuity bound is polynomial
on the moving isolating bumps. -/
theorem polynomialGrowth_one_add_atomicSchwartzBump_finsetSup {theta : ℝ}
    (htheta : 0 < theta) (s : RootSign) (S : Finset (ℕ × ℕ)) :
    PolynomialGrowth (fun n =>
      1 + S.sup (schwartzSeminormFamily ℂ ℝ ℂ)
        (atomicSchwartzBump theta htheta s n)) := by
  simpa using (PolynomialGrowth.const (1 : ℝ)).add
    (polynomialGrowth_atomicSchwartzBump_finsetSup htheta s S)

namespace RawShiftedAtomicData

variable {theta : ℝ}

/-- A tempered distribution agrees with raw shifted atomic data when its restriction to smooth
compactly supported tests is the already-defined finite local action. -/
def IsTemperedExtension (htheta : 0 ≤ theta) (a : RawShiftedAtomicData theta)
    (T : TemperedDistribution ℝ ℂ) : Prop :=
  ∀ phi : ShiftedAtomicTestFunction,
    T (ShiftedAtomicTestFunction.toSchwartzMap phi) =
      rawLocalAction theta htheta phi a

/-- Raw shifted atomic data have a tempered extension if their finite local action on compactly
supported smooth tests is the restriction of some tempered distribution. -/
def HasTemperedExtension (htheta : 0 ≤ theta) (a : RawShiftedAtomicData theta) : Prop :=
  ∃ T : TemperedDistribution ℝ ℂ, IsTemperedExtension htheta a T

theorem isTemperedExtension_iff (htheta : 0 ≤ theta) (a : RawShiftedAtomicData theta)
    (T : TemperedDistribution ℝ ℂ) :
    IsTemperedExtension htheta a T ↔
      ∀ phi : ShiftedAtomicTestFunction,
        T (ShiftedAtomicTestFunction.toSchwartzMap phi) =
          rawLocalAction theta htheta phi a :=
  Iff.rfl

theorem hasTemperedExtension_iff (htheta : 0 ≤ theta) (a : RawShiftedAtomicData theta) :
    HasTemperedExtension htheta a ↔
      ∃ T : TemperedDistribution ℝ ℂ,
        ∀ phi : ShiftedAtomicTestFunction,
          T (ShiftedAtomicTestFunction.toSchwartzMap phi) =
            rawLocalAction theta htheta phi a :=
  Iff.rfl

/-- The raw local action on an isolating bump recovers exactly its indexed coefficient. -/
@[simp]
theorem rawLocalAction_atomicTestBump (htheta : 0 < theta)
    (a : RawShiftedAtomicData theta) (s : RootSign) (n : ℕ) :
    rawLocalAction theta htheta.le (atomicTestBump theta htheta s n) a =
      signedCoeff a s n := by
  rw [rawLocalAction_apply, rawLocalPairing]
  cases s
  · have hpos :
        rawSignedLocalPairing a .positive (atomicTestBump theta htheta .positive n) =
          a.1 n := by
      rw [rawSignedLocalPairing, finsum_eq_single _ n]
      · rw [rawSignedLocalSummand_apply]
        change a.1 n * Complex.ofReal
          (atomicBumpReal theta .positive n (atomicBumpCenter theta .positive n)) = a.1 n
        rw [atomicBumpReal_center]
        simp
      · intro m hmn
        have hpair : (RootSign.positive, n) ≠ (RootSign.positive, m) := by
          intro h
          exact hmn (congrArg Prod.snd h).symm
        have hz := atomicBumpReal_other_root htheta hpair
        rw [rawSignedLocalSummand_apply]
        change a.1 m * Complex.ofReal
          (atomicBumpReal theta .positive n
            (signedShiftedRadius theta .positive m)) = 0
        rw [hz]
        simp
    have hneg :
        rawSignedLocalPairing a .negative (atomicTestBump theta htheta .positive n) = 0 := by
      rw [rawSignedLocalPairing, finsum_eq_zero_of_forall_eq_zero]
      intro m
      have hpair : (RootSign.positive, n) ≠ (RootSign.negative, m) := by simp
      have hz := atomicBumpReal_other_root htheta hpair
      rw [rawSignedLocalSummand_apply]
      change a.2 m * Complex.ofReal
        (atomicBumpReal theta .positive n
          (signedShiftedRadius theta .negative m)) = 0
      rw [hz]
      simp
    rw [hpos, hneg, add_zero]
    rfl
  · have hpos :
        rawSignedLocalPairing a .positive (atomicTestBump theta htheta .negative n) = 0 := by
      rw [rawSignedLocalPairing, finsum_eq_zero_of_forall_eq_zero]
      intro m
      have hpair : (RootSign.negative, n) ≠ (RootSign.positive, m) := by simp
      have hz := atomicBumpReal_other_root htheta hpair
      rw [rawSignedLocalSummand_apply]
      change a.1 m * Complex.ofReal
        (atomicBumpReal theta .negative n
          (signedShiftedRadius theta .positive m)) = 0
      rw [hz]
      simp
    have hneg :
        rawSignedLocalPairing a .negative (atomicTestBump theta htheta .negative n) =
          a.2 n := by
      rw [rawSignedLocalPairing, finsum_eq_single _ n]
      · rw [rawSignedLocalSummand_apply]
        change a.2 n * Complex.ofReal
          (atomicBumpReal theta .negative n (atomicBumpCenter theta .negative n)) = a.2 n
        rw [atomicBumpReal_center]
        simp
      · intro m hmn
        have hpair : (RootSign.negative, n) ≠ (RootSign.negative, m) := by
          intro h
          exact hmn (congrArg Prod.snd h).symm
        have hz := atomicBumpReal_other_root htheta hpair
        rw [rawSignedLocalSummand_apply]
        change a.2 m * Complex.ofReal
          (atomicBumpReal theta .negative n
            (signedShiftedRadius theta .negative m)) = 0
        rw [hz]
        simp
    rw [hpos, hneg, zero_add]
    rfl

/-- Every tempered extension recovers a raw coefficient by evaluating the corresponding
isolating Schwartz bump. -/
theorem IsTemperedExtension.apply_atomicSchwartzBump {htheta : 0 < theta}
    {a : RawShiftedAtomicData theta} {T : TemperedDistribution ℝ ℂ}
    (hT : IsTemperedExtension htheta.le a T) (s : RootSign) (n : ℕ) :
    T (atomicSchwartzBump theta htheta s n) = signedCoeff a s n := by
  rw [← atomicTestBump_toSchwartzMap htheta]
  exact (hT (atomicTestBump theta htheta s n)).trans
    (rawLocalAction_atomicTestBump htheta a s n)

/-- Continuity of an extension, tested on the moving isolating bumps, forces polynomial growth of
the coefficients on either signed branch. -/
theorem IsTemperedExtension.polynomialGrowth_signedCoeff {htheta : 0 < theta}
    {a : RawShiftedAtomicData theta} {T : TemperedDistribution ℝ ℂ}
    (hT : IsTemperedExtension htheta.le a T) (s : RootSign) :
    PolynomialGrowth (fun n => signedCoeff a s n) := by
  obtain ⟨S, C, hC, hbound⟩ :=
    TemperedDistribution.exists_finset_schwartzSeminorm_bound T
  have hbase := polynomialGrowth_one_add_atomicSchwartzBump_finsetSup htheta s S
  have hscaled : PolynomialGrowth (fun n =>
      C * (1 + S.sup (schwartzSeminormFamily ℂ ℝ ℂ)
        (atomicSchwartzBump theta htheta s n))) := by
    simpa only [smul_eq_mul] using hbase.smul C
  apply PolynomialGrowth.of_norm_le hscaled
  intro n
  have heval := hT.apply_atomicSchwartzBump (htheta := htheta) s n
  calc
    ‖signedCoeff a s n‖ =
        ‖T (atomicSchwartzBump theta htheta s n)‖ := congrArg norm heval.symm
    _ ≤ C * (1 + S.sup (schwartzSeminormFamily ℂ ℝ ℂ)
          (atomicSchwartzBump theta htheta s n)) :=
      hbound (atomicSchwartzBump theta htheta s n)
    _ = ‖C * (1 + S.sup (schwartzSeminormFamily ℂ ℝ ℂ)
          (atomicSchwartzBump theta htheta s n))‖ := by
      rw [Real.norm_of_nonneg]
      exact mul_nonneg hC.le (by positivity)

theorem IsTemperedExtension.polynomialGrowth_pos {htheta : 0 < theta}
    {a : RawShiftedAtomicData theta} {T : TemperedDistribution ℝ ℂ}
    (hT : IsTemperedExtension htheta.le a T) : PolynomialGrowth a.1 :=
  hT.polynomialGrowth_signedCoeff (htheta := htheta) .positive

theorem IsTemperedExtension.polynomialGrowth_neg {htheta : 0 < theta}
    {a : RawShiftedAtomicData theta} {T : TemperedDistribution ℝ ℂ}
    (hT : IsTemperedExtension htheta.le a T) : PolynomialGrowth a.2 :=
  hT.polynomialGrowth_signedCoeff (htheta := htheta) .negative

end RawShiftedAtomicData

namespace ShiftedAtomicData

variable {theta : ℝ}

/-- The canonical tempered distribution attached to polynomial-growth data extends its finite
raw local action. -/
theorem toTemperedDistribution_isTemperedExtension (htheta : 0 ≤ theta)
    (a : ShiftedAtomicData theta) :
    RawShiftedAtomicData.IsTemperedExtension htheta (toRaw a)
      (toTemperedDistribution htheta a) := by
  intro φ
  rw [rawLocalAction_apply, toTemperedDistribution_apply,
    rawLocalPairing_evaluation]
  change
    (∑' n, a.1.val n * φ (shiftedRadius theta n)) +
        (∑' n, a.2.val n * φ (-shiftedRadius theta n)) =
      (∑ᶠ n, a.1.val n * φ (shiftedRadius theta n)) +
        ∑ᶠ n, a.2.val n * φ (-shiftedRadius theta n)
  congr 1
  · exact tsum_eq_finsum
      (coefficient_mul_signedTestEvaluation_support_finite htheta a.1.val .positive φ)
  · exact tsum_eq_finsum
      (coefficient_mul_signedTestEvaluation_support_finite htheta a.2.val .negative φ)

end ShiftedAtomicData

namespace RawShiftedAtomicData

variable {theta : ℝ}

/-- Reverse-growth characterization in coefficient form, formalizing the growth-equivalence
proposition in the paper's section *Fourier sectors and coefficient growth*. -/
theorem hasTemperedExtension_iff_polynomialGrowth (htheta : 0 < theta)
    (a : RawShiftedAtomicData theta) :
    HasTemperedExtension htheta.le a ↔
      PolynomialGrowth a.1 ∧ PolynomialGrowth a.2 := by
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨hT.polynomialGrowth_pos (htheta := htheta),
      hT.polynomialGrowth_neg (htheta := htheta)⟩
  · rintro ⟨hpos, hneg⟩
    let bpos : PolynomialGrowthSequence := ⟨a.1, hpos⟩
    let bneg : PolynomialGrowthSequence := ⟨a.2, hneg⟩
    let b : ShiftedAtomicData theta := (bpos, bneg)
    refine ⟨ShiftedAtomicData.toTemperedDistribution htheta.le b, ?_⟩
    have hb := ShiftedAtomicData.toTemperedDistribution_isTemperedExtension htheta.le b
    simpa [b, bpos, bneg, ShiftedAtomicData.toRaw] using hb

/-- Reverse-growth characterization by existence of a polynomial-growth coefficient package with
the prescribed raw coefficients. -/
theorem hasTemperedExtension_iff_exists_shiftedAtomicData (htheta : 0 < theta)
    (a : RawShiftedAtomicData theta) :
    HasTemperedExtension htheta.le a ↔
      ∃ b : ShiftedAtomicData theta, ShiftedAtomicData.toRaw b = a := by
  rw [hasTemperedExtension_iff_polynomialGrowth htheta]
  constructor
  · rintro ⟨hpos, hneg⟩
    exact ⟨(⟨a.1, hpos⟩, ⟨a.2, hneg⟩), rfl⟩
  · rintro ⟨b, hb⟩
    have hpos : a.1 = b.1.val := by
      simpa [ShiftedAtomicData.toRaw] using congrArg Prod.fst hb.symm
    have hneg : a.2 = b.2.val := by
      simpa [ShiftedAtomicData.toRaw] using congrArg Prod.snd hb.symm
    exact ⟨hpos.symm ▸ b.1.growth, hneg.symm ▸ b.2.growth⟩

/-- Tempered extendability for an unrestricted sequence placed symmetrically on the two signed
branches. -/
def HasEvenTemperedExtension (htheta : 0 ≤ theta) (u : ℕ → ℂ) : Prop :=
  HasTemperedExtension htheta (ofEven u : RawShiftedAtomicData theta)

/-- Tempered extendability for an unrestricted sequence placed antisymmetrically on the two signed
branches. -/
def HasOddTemperedExtension (htheta : 0 ≤ theta) (u : ℕ → ℂ) : Prop :=
  HasTemperedExtension htheta (ofOdd u : RawShiftedAtomicData theta)

theorem hasEvenTemperedExtension_iff_polynomialGrowth (htheta : 0 < theta)
    (u : ℕ → ℂ) :
    HasEvenTemperedExtension htheta.le u ↔ PolynomialGrowth u := by
  change HasTemperedExtension htheta.le
    (ofEven u : RawShiftedAtomicData theta) ↔ PolynomialGrowth u
  rw [hasTemperedExtension_iff_polynomialGrowth htheta]
  simp [ofEven]

theorem hasOddTemperedExtension_iff_polynomialGrowth (htheta : 0 < theta)
    (u : ℕ → ℂ) :
    HasOddTemperedExtension htheta.le u ↔ PolynomialGrowth u := by
  change HasTemperedExtension htheta.le
    (ofOdd u : RawShiftedAtomicData theta) ↔ PolynomialGrowth u
  rw [hasTemperedExtension_iff_polynomialGrowth htheta]
  constructor
  · exact fun h => h.1
  · intro hu
    refine ⟨hu, ?_⟩
    rcases hu with ⟨C, hC, N, hN⟩
    refine ⟨C, hC, N, ?_⟩
    intro n
    simpa [ofOdd] using hN n

theorem hasEvenTemperedExtension_iff_exists_evenAtomicData (htheta : 0 < theta)
    (u : ℕ → ℂ) :
    HasEvenTemperedExtension htheta.le u ↔
      ∃ a : EvenAtomicData theta, a.val = u := by
  rw [hasEvenTemperedExtension_iff_polynomialGrowth htheta]
  constructor
  · exact fun hu => ⟨⟨u, hu⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact a.growth

theorem hasOddTemperedExtension_iff_exists_oddAtomicData (htheta : 0 < theta)
    (u : ℕ → ℂ) :
    HasOddTemperedExtension htheta.le u ↔
      ∃ a : OddAtomicData theta, a.val = u := by
  rw [hasOddTemperedExtension_iff_polynomialGrowth htheta]
  constructor
  · exact fun hu => ⟨⟨u, hu⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact a.growth

end RawShiftedAtomicData

end

end MeyerProblem
