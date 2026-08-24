import MeyerProblem.Basic

/-!
# Polynomially growing sequences

This file develops the elementary growth estimates used throughout the formalisation.  A sequence
has polynomial growth when its norm is bounded by a nonnegative constant times a natural power of
`n + 1`.  Using `n + 1` rather than `n` makes exponent zero and the first term uniform.

The definition is generic in the normed target.  The closure lemmas add the algebraic assumptions
they actually need; in particular, the predicate can also be used for real-valued norm bounds.
-/

namespace MeyerProblem

noncomputable section

open Filter

/-- A sequence `a` has polynomial growth if `‖a n‖ ≤ C * (n + 1) ^ N` for some
nonnegative real constant `C` and natural exponent `N`.

The target only needs a norm.  Algebraic structure is requested separately by the closure lemmas.
-/
def PolynomialGrowth {E : Type*} [Norm E] (a : ℕ → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n : ℕ, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ N

/-- Roadmap gate A06: the concrete all-index polynomial bound is equivalent to Landau `O`
growth at infinity.  The reverse implication absorbs the finitely many indices preceding the
eventual bound into one nonnegative constant. -/
theorem polynomialGrowth_iff_bigO {E : Type*} [SeminormedAddGroup E] (a : ℕ → E) :
    PolynomialGrowth a ↔
      ∃ N : ℕ, a =O[atTop] (fun n : ℕ ↦ ((n : ℝ) + 1) ^ N) := by
  constructor
  · rintro ⟨C, hC, N, hN⟩
    refine ⟨N, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, Filter.Eventually.of_forall fun n ↦ ?_⟩
    rw [Real.norm_of_nonneg (pow_nonneg (by positivity) N)]
    exact hN n
  · rintro ⟨N, hN⟩
    rw [Asymptotics.isBigO_iff] at hN
    rcases hN with ⟨c, hc⟩
    rw [eventually_atTop] at hc
    rcases hc with ⟨n₀, hn₀⟩
    let C : ℝ := max c (∑ n ∈ Finset.range n₀, ‖a n‖)
    have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range n₀, ‖a n‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hC : 0 ≤ C := hsum_nonneg.trans (le_max_right _ _)
    refine ⟨C, hC, N, fun n ↦ ?_⟩
    by_cases hn : n < n₀
    · have hsingle : ‖a n‖ ≤ ∑ m ∈ Finset.range n₀, ‖a m‖ :=
        Finset.single_le_sum (fun m _ ↦ norm_nonneg (a m)) (Finset.mem_range.mpr hn)
      have hnormC : ‖a n‖ ≤ C := hsingle.trans (le_max_right _ _)
      have hpow : 1 ≤ ((n : ℝ) + 1) ^ N :=
        one_le_pow₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
      calc
        ‖a n‖ ≤ C := hnormC
        _ = C * 1 := by ring
        _ ≤ C * ((n : ℝ) + 1) ^ N := mul_le_mul_of_nonneg_left hpow hC
    · have heventual := hn₀ n (Nat.le_of_not_gt hn)
      have hpow_nonneg : 0 ≤ ((n : ℝ) + 1) ^ N := pow_nonneg (by positivity) N
      calc
        ‖a n‖ ≤ c * ((n : ℝ) + 1) ^ N := by
          rw [Real.norm_of_nonneg hpow_nonneg] at heventual
          exact heventual
        _ ≤ C * ((n : ℝ) + 1) ^ N :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nonneg

namespace PolynomialGrowth

variable {E F 𝕜 : Type*}

/-- Package a concrete polynomial estimate as `PolynomialGrowth`. -/
theorem of_bound [Norm E] {a : ℕ → E} {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (h : ∀ n : ℕ, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ N) : PolynomialGrowth a :=
  ⟨C, hC, N, h⟩

/-- A polynomial bound remains valid after enlarging its exponent. -/
theorem bound_mono_exponent [Norm E] {a : ℕ → E} {C : ℝ} {N M : ℕ} (hC : 0 ≤ C)
    (h : ∀ n : ℕ, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ N) (hNM : N ≤ M) :
    ∀ n : ℕ, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ M := by
  intro n
  refine (h n).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  exact pow_le_pow_right₀ (by linarith) hNM

/-- A growth estimate can be chosen with exponent at least any prescribed natural number. -/
theorem exists_bound_exponent_ge [Norm E] {a : ℕ → E} (ha : PolynomialGrowth a) (p : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ,
      0 ≤ C ∧ p ≤ N ∧ ∀ n : ℕ, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ N := by
  rcases ha with ⟨C, hC, N, hN⟩
  refine ⟨C, max N p, hC, Nat.le_max_right N p, ?_⟩
  exact bound_mono_exponent hC hN (Nat.le_max_left N p)

/-- Norm domination transfers polynomial growth. -/
theorem of_norm_le [Norm E] [Norm F] {a : ℕ → E} {b : ℕ → F} (hb : PolynomialGrowth b)
    (h : ∀ n : ℕ, ‖a n‖ ≤ ‖b n‖) : PolynomialGrowth a := by
  rcases hb with ⟨C, hC, N, hN⟩
  exact ⟨C, hC, N, fun n => (h n).trans (hN n)⟩

/-- The zero sequence has polynomial growth. -/
theorem zero [SeminormedAddGroup E] : PolynomialGrowth (0 : ℕ → E) := by
  refine ⟨0, le_rfl, 0, ?_⟩
  intro n
  simp

/-- Every constant sequence has polynomial growth. -/
theorem const [SeminormedAddGroup E] (x : E) : PolynomialGrowth (fun _ : ℕ => x) := by
  refine ⟨‖x‖, norm_nonneg x, 0, ?_⟩
  intro n
  simp

/-- The pointwise sum of two polynomially growing sequences has polynomial growth. -/
theorem add [SeminormedAddGroup E] {a b : ℕ → E} (ha : PolynomialGrowth a)
    (hb : PolynomialGrowth b) : PolynomialGrowth (fun n => a n + b n) := by
  rcases ha with ⟨Ca, hCa, Na, haN⟩
  rcases hb with ⟨Cb, hCb, Nb, hbN⟩
  refine ⟨Ca + Cb, add_nonneg hCa hCb, max Na Nb, ?_⟩
  intro n
  have hnCast : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn : 1 ≤ (n : ℝ) + 1 := by linarith
  have haPow : ((n : ℝ) + 1) ^ Na ≤ ((n : ℝ) + 1) ^ max Na Nb :=
    pow_le_pow_right₀ hn (Nat.le_max_left Na Nb)
  have hbPow : ((n : ℝ) + 1) ^ Nb ≤ ((n : ℝ) + 1) ^ max Na Nb :=
    pow_le_pow_right₀ hn (Nat.le_max_right Na Nb)
  calc
    ‖a n + b n‖ ≤ ‖a n‖ + ‖b n‖ := norm_add_le _ _
    _ ≤ Ca * ((n : ℝ) + 1) ^ Na + Cb * ((n : ℝ) + 1) ^ Nb :=
      add_le_add (haN n) (hbN n)
    _ ≤ Ca * ((n : ℝ) + 1) ^ max Na Nb + Cb * ((n : ℝ) + 1) ^ max Na Nb :=
      add_le_add (mul_le_mul_of_nonneg_left haPow hCa) (mul_le_mul_of_nonneg_left hbPow hCb)
    _ = (Ca + Cb) * ((n : ℝ) + 1) ^ max Na Nb := by ring

/-- Pointwise negation preserves polynomial growth. -/
theorem neg [SeminormedAddGroup E] {a : ℕ → E} (ha : PolynomialGrowth a) :
    PolynomialGrowth (fun n => -a n) := by
  rcases ha with ⟨C, hC, N, hN⟩
  exact ⟨C, hC, N, fun n => by simpa only [norm_neg] using hN n⟩

/-- The pointwise difference of two polynomially growing sequences has polynomial growth. -/
theorem sub [SeminormedAddGroup E] {a b : ℕ → E} (ha : PolynomialGrowth a)
    (hb : PolynomialGrowth b) : PolynomialGrowth (fun n => a n - b n) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

/-- Pointwise scalar multiplication preserves polynomial growth whenever the scalar action
multiplies norms. -/
theorem smul [SeminormedAddGroup 𝕜] [SeminormedAddGroup E] [SMul 𝕜 E] [NormSMulClass 𝕜 E]
    {a : ℕ → E} (ha : PolynomialGrowth a) (c : 𝕜) :
    PolynomialGrowth (fun n => c • a n) := by
  rcases ha with ⟨C, hC, N, hN⟩
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, N, ?_⟩
  intro n
  calc
    ‖c • a n‖ = ‖c‖ * ‖a n‖ := norm_smul _ _
    _ ≤ ‖c‖ * (C * ((n : ℝ) + 1) ^ N) :=
      mul_le_mul_of_nonneg_left (hN n) (norm_nonneg c)
    _ = (‖c‖ * C) * ((n : ℝ) + 1) ^ N := by ring

/-- Taking pointwise norms preserves polynomial growth. -/
theorem norm [SeminormedAddCommGroup E] {a : ℕ → E} (ha : PolynomialGrowth a) :
    PolynomialGrowth (fun n => ‖a n‖) :=
  of_norm_le ha fun n => by simp only [norm_norm]; exact le_rfl

/-- The pointwise product of two polynomially growing complex sequences has polynomial growth. -/
theorem mul {a b : ℕ → ℂ} (ha : PolynomialGrowth a) (hb : PolynomialGrowth b) :
    PolynomialGrowth (fun n => a n * b n) := by
  rcases ha with ⟨Ca, hCa, Na, haN⟩
  rcases hb with ⟨Cb, hCb, Nb, hbN⟩
  refine ⟨Ca * Cb, mul_nonneg hCa hCb, Na + Nb, ?_⟩
  intro n
  have hbase : 0 ≤ (n : ℝ) + 1 := by positivity
  calc
    ‖a n * b n‖ = ‖a n‖ * ‖b n‖ := norm_mul _ _
    _ ≤ (Ca * ((n : ℝ) + 1) ^ Na) * (Cb * ((n : ℝ) + 1) ^ Nb) :=
      mul_le_mul (haN n) (hbN n) (norm_nonneg _) (mul_nonneg hCa (pow_nonneg hbase _))
    _ = (Ca * Cb) * ((n : ℝ) + 1) ^ (Na + Nb) := by rw [pow_add]; ring

/-- A sequence with finite support has polynomial growth. -/
theorem of_finite_support [SeminormedAddGroup E] {a : ℕ → E}
    (hfinite : (Function.support a).Finite) : PolynomialGrowth a := by
  let s : Finset ℕ := hfinite.toFinset
  let C : ℝ := ∑ n ∈ s, ‖a n‖
  refine ⟨C, ?_, 0, ?_⟩
  · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · intro n
    simp only [pow_zero, mul_one]
    by_cases hn : a n = 0
    · simp only [hn, norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    · have hnmem : n ∈ s := by
        change n ∈ hfinite.toFinset
        exact (Set.Finite.mem_toFinset hfinite).2 (Function.mem_support.2 hn)
      exact Finset.single_le_sum (fun i _ => norm_nonneg (a i)) hnmem

/-- Changing finitely many terms preserves polynomial growth. -/
theorem of_eq_off_finite [SeminormedAddGroup E] {a b : ℕ → E} (hb : PolynomialGrowth b)
    (hfinite : {n : ℕ | a n ≠ b n}.Finite) : PolynomialGrowth a := by
  have hdiffFinite : (Function.support (fun n => a n - b n)).Finite := by
    convert hfinite using 1
    ext n
    change (a n - b n ≠ 0) ↔ (a n ≠ b n)
    exact sub_ne_zero
  have hdiff : PolynomialGrowth (fun n => a n - b n) := of_finite_support hdiffFinite
  convert hdiff.add hb using 1
  funext n
  exact (sub_add_cancel (a n) (b n)).symm

end PolynomialGrowth

/-- The complex vector space of polynomially growing complex sequences. -/
def polynomialGrowthSubmodule : Submodule ℂ (ℕ → ℂ) where
  carrier := {a | PolynomialGrowth a}
  zero_mem' := PolynomialGrowth.zero
  add_mem' := by
    intro a b ha hb
    change PolynomialGrowth (fun n => a n + b n)
    exact ha.add hb
  smul_mem' := by
    intro c a ha
    change PolynomialGrowth (fun n => c • a n)
    exact ha.smul c

@[simp]
theorem mem_polynomialGrowthSubmodule {a : ℕ → ℂ} :
    a ∈ polynomialGrowthSubmodule ↔ PolynomialGrowth a :=
  Iff.rfl

/-- A complex sequence bundled together with a proof that it has polynomial growth. -/
abbrev PolynomialGrowthSequence := ↥polynomialGrowthSubmodule

namespace PolynomialGrowthSequence

/-- The growth property carried by a bundled polynomial-growth sequence. -/
theorem growth (a : PolynomialGrowthSequence) : PolynomialGrowth (a : ℕ → ℂ) :=
  a.property

end PolynomialGrowthSequence

end


end MeyerProblem
