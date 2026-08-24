import Mathlib.Analysis.Distribution.Support
import MeyerProblem.Atomic.Bump
import MeyerProblem.Atomic.TemperedDistribution

/-!
# Support and coefficient recovery for shifted atomic distributions

The explicit isolating bumps recover individual coefficients from the atomic tempered
distribution.  This yields injectivity and identifies distributional support with the set of
signed shifted roots carrying nonzero coefficients.
-/

namespace MeyerProblem

noncomputable section

open Distribution Metric Set
open scoped SchwartzMap

namespace ShiftedAtomicData

variable {θ : ℝ}

/-- The coefficient attached to a signed shifted root. -/
def coefficient (a : ShiftedAtomicData θ) (s : RootSign) (n : ℕ) : ℂ :=
  match s with
  | .positive => a.1.val n
  | .negative => a.2.val n

@[simp]
theorem coefficient_positive (a : ShiftedAtomicData θ) (n : ℕ) :
    coefficient a .positive n = a.1.val n :=
  rfl

@[simp]
theorem coefficient_negative (a : ShiftedAtomicData θ) (n : ℕ) :
    coefficient a .negative n = a.2.val n :=
  rfl

/-- Evaluation collapses to one coefficient whenever a test function vanishes at every other
signed shifted root. -/
theorem toTemperedDistribution_apply_eq_coefficient_mul (hθ : 0 < θ)
    (a : ShiftedAtomicData θ) (s : RootSign) (n : ℕ) (φ : SchwartzMap ℝ ℂ)
    (hφ : ∀ (t : RootSign) (m : ℕ), (s, n) ≠ (t, m) →
      φ (signedShiftedRadius θ t m) = 0) :
    toTemperedDistribution hθ.le a φ =
      coefficient a s n * φ (signedShiftedRadius θ s n) := by
  rw [toTemperedDistribution_apply]
  cases s
  · have hpos :
        (∑' m, a.1.val m * φ (shiftedRadius θ m)) =
          a.1.val n * φ (shiftedRadius θ n) := by
      rw [tsum_eq_single n]
      intro m hmn
      have hz : φ (shiftedRadius θ m) = 0 := by
        simpa using hφ .positive m (by simpa using hmn.symm)
      rw [hz]
      simp
    have hneg : (∑' m, a.2.val m * φ (-shiftedRadius θ m)) = 0 := by
      calc
        (∑' m, a.2.val m * φ (-shiftedRadius θ m)) = ∑' _m : ℕ, (0 : ℂ) := by
          apply tsum_congr
          intro m
          have hz : φ (-shiftedRadius θ m) = 0 := by
            simpa using hφ .negative m (by simp)
          rw [hz]
          simp
        _ = 0 := by simp
    rw [hpos, hneg, add_zero]
    rfl
  · have hpos : (∑' m, a.1.val m * φ (shiftedRadius θ m)) = 0 := by
      calc
        (∑' m, a.1.val m * φ (shiftedRadius θ m)) = ∑' _m : ℕ, (0 : ℂ) := by
          apply tsum_congr
          intro m
          have hz : φ (shiftedRadius θ m) = 0 := by
            simpa using hφ .positive m (by simp)
          rw [hz]
          simp
        _ = 0 := by simp
    have hneg :
        (∑' m, a.2.val m * φ (-shiftedRadius θ m)) =
          a.2.val n * φ (-shiftedRadius θ n) := by
      rw [tsum_eq_single n]
      intro m hmn
      have hz : φ (-shiftedRadius θ m) = 0 := by
        simpa using hφ .negative m (by simpa using hmn.symm)
      rw [hz]
      simp
    rw [hpos, zero_add, hneg]
    rfl

/-- Exact recovery of a general signed coefficient using its isolating bump. -/
@[simp]
theorem toTemperedDistribution_atomicSchwartzBump (hθ : 0 < θ)
    (a : ShiftedAtomicData θ) (s : RootSign) (n : ℕ) :
    toTemperedDistribution hθ.le a (atomicSchwartzBump θ hθ s n) =
      coefficient a s n := by
  rw [toTemperedDistribution_apply_eq_coefficient_mul hθ]
  · rw [atomicSchwartzBump_center, mul_one]
  · intro t m hne
    exact atomicSchwartzBump_other_root hθ hne

/-- Any test function supported in the isolating ball sees only its central coefficient. -/
theorem toTemperedDistribution_apply_of_tsupport_subset_isolatingBall (hθ : 0 < θ)
    (a : ShiftedAtomicData θ) (s : RootSign) (n : ℕ) (φ : SchwartzMap ℝ ℂ)
    (hφ : tsupport φ ⊆
      Metric.ball (signedShiftedRadius θ s n)
        (shiftedRootIsolationRadius θ (signedShiftedRadius θ s n))) :
    toTemperedDistribution hθ.le a φ =
      coefficient a s n * φ (signedShiftedRadius θ s n) := by
  apply toTemperedDistribution_apply_eq_coefficient_mul hθ
  intro t m hne
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have hroot : signedShiftedRadius θ t m ∈ shiftedRootSet θ :=
    signedShiftedRadius_mem_shiftedRootSet θ t m
  have hball := hφ hmem
  have hinter : signedShiftedRadius θ t m ∈
      shiftedRootSet θ ∩
        Metric.ball (signedShiftedRadius θ s n)
          (shiftedRootIsolationRadius θ (signedShiftedRadius θ s n)) :=
    ⟨hroot, hball⟩
  rw [shiftedRootSet_inter_isolatingBall hθ
    (signedShiftedRadius_mem_shiftedRootSet θ s n)] at hinter
  have hpoints : signedShiftedRadius θ t m = signedShiftedRadius θ s n :=
    Set.mem_singleton_iff.1 hinter
  exact hne (signedShiftedRadius_injective hθ hpoints.symm)

/-- The atomic functional vanishes on the complement of its prescribed root container. -/
theorem isVanishingOn_compl_shiftedRootSet (hθ : 0 < θ) (a : ShiftedAtomicData θ) :
    Distribution.IsVanishingOn (toTemperedDistribution hθ.le a)
      (shiftedRootSet θ)ᶜ := by
  intro φ hφ
  have hzero (s : RootSign) (n : ℕ) : φ (signedShiftedRadius θ s n) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact (hφ hmem) (signedShiftedRadius_mem_shiftedRootSet θ s n)
  rw [toTemperedDistribution_apply]
  have hpos : (∑' n, a.1.val n * φ (shiftedRadius θ n)) = 0 := by
    calc
      (∑' n, a.1.val n * φ (shiftedRadius θ n)) = ∑' _n : ℕ, (0 : ℂ) := by
        apply tsum_congr
        intro n
        have hz : φ (shiftedRadius θ n) = 0 := by simpa using hzero .positive n
        rw [hz]
        simp
      _ = 0 := by simp
  have hneg : (∑' n, a.2.val n * φ (-shiftedRadius θ n)) = 0 := by
    calc
      (∑' n, a.2.val n * φ (-shiftedRadius θ n)) = ∑' _n : ℕ, (0 : ℂ) := by
        apply tsum_congr
        intro n
        have hz : φ (-shiftedRadius θ n) = 0 := by simpa using hzero .negative n
        rw [hz]
        simp
      _ = 0 := by simp
  rw [hpos, hneg, add_zero]

/-- Distributional support is contained in the prescribed shifted-root set. -/
theorem dsupport_toTemperedDistribution_subset (hθ : 0 < θ) (a : ShiftedAtomicData θ) :
    Distribution.dsupport (toTemperedDistribution hθ.le a) ⊆ shiftedRootSet θ := by
  intro x hx
  rw [Distribution.mem_dsupport_iff] at hx
  exact hx (shiftedRootSet θ) (isVanishingOn_compl_shiftedRootSet hθ a)
    (shiftedRootSet_isClosed hθ)

/-- A signed root carrying a nonzero coefficient belongs to distributional support. -/
theorem signedShiftedRadius_mem_dsupport_of_coefficient_ne_zero (hθ : 0 < θ)
    (a : ShiftedAtomicData θ) (s : RootSign) (n : ℕ)
    (ha : coefficient a s n ≠ 0) :
    signedShiftedRadius θ s n ∈
      Distribution.dsupport (toTemperedDistribution hθ.le a) := by
  rw [Distribution.mem_dsupport_iff_forall_exists_ne]
  intro U hxU hUopen
  let x := signedShiftedRadius θ s n
  let r := shiftedRootIsolationRadius θ x
  have hr : 0 < r := shiftedRootIsolationRadius_pos hθ x
  have hxball : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hnhds : U ∩ Metric.ball x r ∈ nhds x :=
    (hUopen.inter Metric.isOpen_ball).mem_nhds ⟨hxU, hxball⟩
  obtain ⟨f, hftsupport, hfcompact, hfsmooth, _hfrange, hfx⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) hnhds
  have hcomplexCompact : HasCompactSupport (Complex.ofRealCLM ∘ f) :=
    hfcompact.comp_left rfl
  let φ : SchwartzMap ℝ ℂ := hcomplexCompact.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hfsmooth)
  have hφtsupport : tsupport φ ⊆ tsupport f := by
    change tsupport (Complex.ofRealCLM ∘ f) ⊆ tsupport f
    exact tsupport_comp_subset rfl f
  have hφU : tsupport φ ⊆ U :=
    hφtsupport.trans (hftsupport.trans Set.inter_subset_left)
  have hφball : tsupport φ ⊆ Metric.ball x r :=
    hφtsupport.trans (hftsupport.trans Set.inter_subset_right)
  refine ⟨φ, hφU, ?_⟩
  have heval := toTemperedDistribution_apply_of_tsupport_subset_isolatingBall
    hθ a s n φ (by simpa [x, r] using hφball)
  rw [heval]
  have hφx : φ x = 1 := by
    change Complex.ofReal (f x) = 1
    rw [hfx]
    exact Complex.ofReal_one
  rw [show signedShiftedRadius θ s n = x from rfl, hφx, mul_one]
  exact ha

/-- The set of signed shifted roots whose attached coefficient is nonzero. -/
def nonzeroAtomSet (a : ShiftedAtomicData θ) : Set ℝ :=
  {x | ∃ s : RootSign, ∃ n : ℕ,
    coefficient a s n ≠ 0 ∧ x = signedShiftedRadius θ s n}

theorem nonzeroAtomSet_subset_dsupport (hθ : 0 < θ) (a : ShiftedAtomicData θ) :
    nonzeroAtomSet a ⊆ Distribution.dsupport (toTemperedDistribution hθ.le a) := by
  rintro x ⟨s, n, hcoeff, rfl⟩
  exact signedShiftedRadius_mem_dsupport_of_coefficient_ne_zero hθ a s n hcoeff

theorem dsupport_toTemperedDistribution_subset_nonzeroAtomSet
    (hθ : 0 < θ) (a : ShiftedAtomicData θ) :
    Distribution.dsupport (toTemperedDistribution hθ.le a) ⊆ nonzeroAtomSet a := by
  intro x hx
  have hxroot := dsupport_toTemperedDistribution_subset hθ a hx
  rcases hxroot with ⟨s, n, rfl⟩
  refine ⟨s, n, ?_, rfl⟩
  intro hcoeff
  let r := shiftedRootIsolationRadius θ (signedShiftedRadius θ s n)
  let B := Metric.ball (signedShiftedRadius θ s n) r
  have hr : 0 < r := shiftedRootIsolationRadius_pos hθ _
  have hvanish : Distribution.IsVanishingOn (toTemperedDistribution hθ.le a) B := by
    intro φ hφ
    rw [toTemperedDistribution_apply_of_tsupport_subset_isolatingBall hθ a s n φ
      (by simpa [B, r] using hφ), hcoeff, zero_mul]
  have hnotvanish := (Distribution.mem_dsupport_iff_not_isVanishingOn
    (f := toTemperedDistribution hθ.le a) (signedShiftedRadius θ s n)).1 hx B
    (by exact Metric.mem_ball_self hr) Metric.isOpen_ball
  exact hnotvanish hvanish

/-- Exact support characterization: no closure is needed because a subset of this locally finite
root family is already closed. -/
theorem dsupport_toTemperedDistribution_eq_nonzeroAtomSet
    (hθ : 0 < θ) (a : ShiftedAtomicData θ) :
    Distribution.dsupport (toTemperedDistribution hθ.le a) = nonzeroAtomSet a :=
  Set.Subset.antisymm
    (dsupport_toTemperedDistribution_subset_nonzeroAtomSet hθ a)
    (nonzeroAtomSet_subset_dsupport hθ a)

theorem nonzeroAtomSet_isClosed (hθ : 0 < θ) (a : ShiftedAtomicData θ) :
    IsClosed (nonzeroAtomSet a) := by
  rw [← dsupport_toTemperedDistribution_eq_nonzeroAtomSet hθ a]
  exact Distribution.isClosed_dsupport

/-- A zero atomic distribution has every signed coefficient equal to zero. -/
theorem coefficient_eq_zero_of_toTemperedDistribution_eq_zero (hθ : 0 < θ)
    {a : ShiftedAtomicData θ} (ha : toTemperedDistribution hθ.le a = 0)
    (s : RootSign) (n : ℕ) : coefficient a s n = 0 := by
  calc
    coefficient a s n =
        toTemperedDistribution hθ.le a (atomicSchwartzBump θ hθ s n) :=
      (toTemperedDistribution_atomicSchwartzBump hθ a s n).symm
    _ = 0 := by rw [ha]; rfl

/-- The general shifted-atomic constructor is injective. -/
theorem toTemperedDistribution_injective (hθ : 0 < θ) :
    Function.Injective (toTemperedDistribution hθ.le :
      ShiftedAtomicData θ → TemperedDistribution ℝ ℂ) := by
  rw [← LinearMap.ker_eq_bot]
  rw [LinearMap.ker_eq_bot']
  intro a ha
  apply Prod.ext
  · apply Subtype.ext
    funext n
    exact coefficient_eq_zero_of_toTemperedDistribution_eq_zero hθ ha .positive n
  · apply Subtype.ext
    funext n
    exact coefficient_eq_zero_of_toTemperedDistribution_eq_zero hθ ha .negative n

theorem toTemperedDistribution_ker_eq_bot (hθ : 0 < θ) :
    (toTemperedDistribution hθ.le :
      ShiftedAtomicData θ →ₗ[ℂ] TemperedDistribution ℝ ℂ).ker = ⊥ :=
  LinearMap.ker_eq_bot.2 (toTemperedDistribution_injective hθ)

end ShiftedAtomicData

namespace EvenAtomicData

variable {θ : ℝ}

@[simp]
theorem toTemperedDistribution_atomicSchwartzBump (hθ : 0 < θ)
    (a : EvenAtomicData θ) (s : RootSign) (n : ℕ) :
    toTemperedDistribution hθ.le a (atomicSchwartzBump θ hθ s n) = a.val n := by
  change ShiftedAtomicData.toTemperedDistribution hθ.le (ShiftedAtomicData.ofEven a)
    (atomicSchwartzBump θ hθ s n) = _
  rw [ShiftedAtomicData.toTemperedDistribution_atomicSchwartzBump]
  cases s <;> rfl

theorem toTemperedDistribution_injective (hθ : 0 < θ) :
    Function.Injective (toTemperedDistribution hθ.le :
      EvenAtomicData θ → TemperedDistribution ℝ ℂ) := by
  intro a b hab
  apply ShiftedAtomicData.ofEven_injective
  apply ShiftedAtomicData.toTemperedDistribution_injective hθ
  exact hab

theorem toTemperedDistribution_ker_eq_bot (hθ : 0 < θ) :
    (toTemperedDistribution hθ.le :
      EvenAtomicData θ →ₗ[ℂ] TemperedDistribution ℝ ℂ).ker = ⊥ :=
  LinearMap.ker_eq_bot.2 (toTemperedDistribution_injective hθ)

theorem dsupport_toTemperedDistribution_subset (hθ : 0 < θ) (a : EvenAtomicData θ) :
    Distribution.dsupport (toTemperedDistribution hθ.le a) ⊆ shiftedRootSet θ := by
  exact ShiftedAtomicData.dsupport_toTemperedDistribution_subset hθ
    (ShiftedAtomicData.ofEven a)

theorem signedShiftedRadius_mem_dsupport_of_ne_zero (hθ : 0 < θ)
    (a : EvenAtomicData θ) (s : RootSign) (n : ℕ) (ha : a.val n ≠ 0) :
    signedShiftedRadius θ s n ∈
      Distribution.dsupport (toTemperedDistribution hθ.le a) := by
  change signedShiftedRadius θ s n ∈ Distribution.dsupport
    (ShiftedAtomicData.toTemperedDistribution hθ.le (ShiftedAtomicData.ofEven a))
  apply ShiftedAtomicData.signedShiftedRadius_mem_dsupport_of_coefficient_ne_zero
    hθ (ShiftedAtomicData.ofEven a) s n
  cases s <;> exact ha

end EvenAtomicData

namespace OddAtomicData

variable {θ : ℝ}

@[simp]
theorem toTemperedDistribution_atomicSchwartzBump (hθ : 0 < θ)
    (a : OddAtomicData θ) (s : RootSign) (n : ℕ) :
    toTemperedDistribution hθ.le a (atomicSchwartzBump θ hθ s n) =
      match s with
      | .positive => a.val n
      | .negative => -a.val n := by
  change ShiftedAtomicData.toTemperedDistribution hθ.le (ShiftedAtomicData.ofOdd a)
    (atomicSchwartzBump θ hθ s n) = _
  rw [ShiftedAtomicData.toTemperedDistribution_atomicSchwartzBump]
  cases s <;> rfl

theorem toTemperedDistribution_injective (hθ : 0 < θ) :
    Function.Injective (toTemperedDistribution hθ.le :
      OddAtomicData θ → TemperedDistribution ℝ ℂ) := by
  intro a b hab
  apply ShiftedAtomicData.ofOdd_injective
  apply ShiftedAtomicData.toTemperedDistribution_injective hθ
  exact hab

theorem toTemperedDistribution_ker_eq_bot (hθ : 0 < θ) :
    (toTemperedDistribution hθ.le :
      OddAtomicData θ →ₗ[ℂ] TemperedDistribution ℝ ℂ).ker = ⊥ :=
  LinearMap.ker_eq_bot.2 (toTemperedDistribution_injective hθ)

theorem dsupport_toTemperedDistribution_subset (hθ : 0 < θ) (a : OddAtomicData θ) :
    Distribution.dsupport (toTemperedDistribution hθ.le a) ⊆ shiftedRootSet θ := by
  exact ShiftedAtomicData.dsupport_toTemperedDistribution_subset hθ
    (ShiftedAtomicData.ofOdd a)

theorem signedShiftedRadius_mem_dsupport_of_ne_zero (hθ : 0 < θ)
    (a : OddAtomicData θ) (s : RootSign) (n : ℕ) (ha : a.val n ≠ 0) :
    signedShiftedRadius θ s n ∈
      Distribution.dsupport (toTemperedDistribution hθ.le a) := by
  change signedShiftedRadius θ s n ∈ Distribution.dsupport
    (ShiftedAtomicData.toTemperedDistribution hθ.le (ShiftedAtomicData.ofOdd a))
  apply ShiftedAtomicData.signedShiftedRadius_mem_dsupport_of_coefficient_ne_zero
    hθ (ShiftedAtomicData.ofOdd a) s n
  cases s
  · exact ha
  · exact neg_ne_zero.mpr ha

end OddAtomicData

end

end MeyerProblem
