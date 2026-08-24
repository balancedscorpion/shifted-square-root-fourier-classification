import MeyerProblem.Basic

/-!
# Shifted square-root geometry

This file formalises the signed support points

`+-sqrt (n + theta)`, for `n : Nat`.

The hypothesis `0 < theta` is used precisely where the positive and negative branches must be
disjoint.  Statements that only need the square-root arguments to be nonnegative use the weaker
hypothesis `0 <= theta`.
-/

namespace MeyerProblem

noncomputable section

open Metric Set

/-- The two branches of the shifted square-root support. -/
inductive RootSign where
  | positive
  | negative
  deriving DecidableEq, Repr

instance : Fintype RootSign where
  elems := {.positive, .negative}
  complete s := by cases s <;> simp

namespace RootSign

/-- Reverse the sign of a shifted root. -/
def negate : RootSign -> RootSign
  | positive => negative
  | negative => positive

@[simp]
theorem negate_positive : negate positive = negative := rfl

@[simp]
theorem negate_negative : negate negative = positive := rfl

@[simp]
theorem negate_negate (s : RootSign) : negate (negate s) = s := by
  cases s <;> rfl

theorem negate_ne (s : RootSign) : negate s ≠ s := by
  cases s <;> simp

end RootSign

/-- `sqrt (n + theta)`, with `n` coerced to the reals. -/
def shiftedRadius (theta : Real) (n : Nat) : Real :=
  Real.sqrt ((n : Real) + theta)

/-- The shifted radius with one of the two possible signs. -/
def signedShiftedRadius (theta : Real) (s : RootSign) (n : Nat) : Real :=
  match s with
  | .positive => shiftedRadius theta n
  | .negative => -shiftedRadius theta n

/-- The positive branch of the prescribed support. -/
def positiveShiftedRootSet (theta : Real) : Set Real :=
  Set.range (shiftedRadius theta)

/-- The negative branch of the prescribed support. -/
def negativeShiftedRootSet (theta : Real) : Set Real :=
  Set.range fun n => -shiftedRadius theta n

/-- The prescribed support container consisting of both signed shifted square roots. -/
def shiftedRootSet (theta : Real) : Set Real :=
  {x | exists s n, x = signedShiftedRadius theta s n}

@[simp]
theorem shiftedRadius_nonneg (theta : Real) (n : Nat) :
    0 ≤ shiftedRadius theta n :=
  Real.sqrt_nonneg _

theorem shiftedRadius_pos {theta : Real} (htheta : 0 < theta) (n : Nat) :
    0 < shiftedRadius theta n := by
  apply Real.sqrt_pos.2
  positivity

theorem shiftedRadius_ne_zero {theta : Real} (htheta : 0 < theta) (n : Nat) :
    shiftedRadius theta n ≠ 0 :=
  (shiftedRadius_pos htheta n).ne'

theorem shiftedRadius_sq {theta : Real} (htheta : 0 ≤ theta) (n : Nat) :
    shiftedRadius theta n ^ 2 = (n : Real) + theta := by
  exact Real.sq_sqrt (by positivity)

theorem signedShiftedRadius_sq {theta : Real} (htheta : 0 ≤ theta)
    (s : RootSign) (n : Nat) :
    signedShiftedRadius theta s n ^ 2 = (n : Real) + theta := by
  cases s <;> simp [signedShiftedRadius, shiftedRadius_sq htheta]

@[simp]
theorem signedShiftedRadius_positive (theta : Real) (n : Nat) :
    signedShiftedRadius theta .positive n = shiftedRadius theta n :=
  rfl

@[simp]
theorem signedShiftedRadius_negative (theta : Real) (n : Nat) :
    signedShiftedRadius theta .negative n = -shiftedRadius theta n :=
  rfl

@[simp]
theorem signedShiftedRadius_negate (theta : Real) (s : RootSign) (n : Nat) :
    signedShiftedRadius theta s.negate n = -signedShiftedRadius theta s n := by
  cases s <;> simp [RootSign.negate, signedShiftedRadius]

@[simp]
theorem abs_signedShiftedRadius (theta : Real) (s : RootSign) (n : Nat) :
    |signedShiftedRadius theta s n| = shiftedRadius theta n := by
  cases s <;> simp [signedShiftedRadius, shiftedRadius_nonneg]

theorem shiftedRadius_strictMono {theta : Real} (htheta : 0 ≤ theta) :
    StrictMono (shiftedRadius theta) := by
  intro m n hmn
  apply Real.sqrt_lt_sqrt
  · positivity
  · have hmn' : (m : Real) < (n : Real) := by exact_mod_cast hmn
    simpa [add_comm] using add_lt_add_right hmn' theta

theorem shiftedRadius_injective {theta : Real} (htheta : 0 ≤ theta) :
    Function.Injective (shiftedRadius theta) :=
  (shiftedRadius_strictMono htheta).injective

theorem signedShiftedRadius_injective_fixedSign {theta : Real} (htheta : 0 ≤ theta)
    (s : RootSign) : Function.Injective (signedShiftedRadius theta s) := by
  cases s
  · exact shiftedRadius_injective htheta
  · intro m n hmn
    simp only [signedShiftedRadius, neg_inj] at hmn
    exact shiftedRadius_injective htheta hmn

theorem signedShiftedRadius_pos {theta : Real} (htheta : 0 < theta) (n : Nat) :
    0 < signedShiftedRadius theta .positive n :=
  shiftedRadius_pos htheta n

theorem signedShiftedRadius_neg {theta : Real} (htheta : 0 < theta) (n : Nat) :
    signedShiftedRadius theta .negative n < 0 := by
  simp [signedShiftedRadius, shiftedRadius_pos htheta n]

theorem signedShiftedRadius_ne_zero {theta : Real} (htheta : 0 < theta)
    (s : RootSign) (n : Nat) : signedShiftedRadius theta s n ≠ 0 := by
  cases s
  · exact (signedShiftedRadius_pos htheta n).ne'
  · exact (signedShiftedRadius_neg htheta n).ne

/-- For positive shift, the signed parametrisation has neither collisions within a branch nor
collisions between the two branches. -/
theorem signedShiftedRadius_injective {theta : Real} (htheta : 0 < theta) :
    Function.Injective
      (fun p : RootSign × Nat => signedShiftedRadius theta p.1 p.2) := by
  rintro ⟨s, n⟩ ⟨t, m⟩ h
  cases s <;> cases t
  · have hnm : n = m := shiftedRadius_injective htheta.le (by
      simpa [signedShiftedRadius] using h)
    subst m
    rfl
  · simp only [signedShiftedRadius] at h
    have hn := shiftedRadius_pos htheta n
    have hm := shiftedRadius_pos htheta m
    exfalso
    nlinarith
  · simp only [signedShiftedRadius] at h
    have hn := shiftedRadius_pos htheta n
    have hm := shiftedRadius_pos htheta m
    exfalso
    nlinarith
  · simp only [signedShiftedRadius, neg_inj] at h
    have hnm := shiftedRadius_injective htheta.le h
    subst m
    rfl

theorem signedShiftedRadius_eq_iff {theta : Real} (htheta : 0 < theta)
    {s t : RootSign} {n m : Nat} :
    signedShiftedRadius theta s n = signedShiftedRadius theta t m ↔ s = t ∧ n = m := by
  constructor
  · intro h
    have hp : (s, n) = (t, m) := signedShiftedRadius_injective htheta h
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem shiftedRadius_succ_sub {theta : Real} (htheta : 0 ≤ theta) (n : Nat) :
    shiftedRadius theta (n + 1) - shiftedRadius theta n =
      1 / (shiftedRadius theta (n + 1) + shiftedRadius theta n) := by
  have hpos : 0 < shiftedRadius theta (n + 1) := by
    apply Real.sqrt_pos.2
    positivity
  have hdenom : shiftedRadius theta (n + 1) + shiftedRadius theta n ≠ 0 := by
    exact (add_pos_of_pos_of_nonneg hpos (shiftedRadius_nonneg theta n)).ne'
  apply (eq_div_iff hdenom).2
  calc
    (shiftedRadius theta (n + 1) - shiftedRadius theta n) *
        (shiftedRadius theta (n + 1) + shiftedRadius theta n) =
        shiftedRadius theta (n + 1) ^ 2 - shiftedRadius theta n ^ 2 := by ring
    _ = ((n + 1 : Nat) : Real) + theta - ((n : Real) + theta) := by
      rw [shiftedRadius_sq htheta, shiftedRadius_sq htheta]
    _ = 1 := by norm_num

theorem shiftedRadius_lt_succ {theta : Real} (htheta : 0 ≤ theta) (n : Nat) :
    shiftedRadius theta n < shiftedRadius theta (n + 1) :=
  shiftedRadius_strictMono htheta (by omega)

theorem shiftedRadius_succ_le_add_one {theta : Real} (htheta : 0 ≤ theta) (n : Nat) :
    shiftedRadius theta (n + 1) ≤ shiftedRadius theta n + 1 := by
  have hn := shiftedRadius_nonneg theta n
  have hsucc := shiftedRadius_nonneg theta (n + 1)
  have hn_sq := shiftedRadius_sq htheta n
  have hsucc_sq := shiftedRadius_sq htheta (n + 1)
  norm_num at hsucc_sq
  nlinarith

/-- The gap to the next radius has an explicit reciprocal-linear lower bound. -/
theorem shiftedRadius_succ_gap_lower {theta : Real} (htheta : 0 ≤ theta) (n : Nat) :
    1 / (2 * (1 + shiftedRadius theta n)) ≤
      shiftedRadius theta (n + 1) - shiftedRadius theta n := by
  rw [shiftedRadius_succ_sub htheta]
  apply one_div_le_one_div_of_le
  · have hpos : 0 < shiftedRadius theta (n + 1) := by
      apply Real.sqrt_pos.2
      positivity
    exact add_pos_of_pos_of_nonneg hpos (shiftedRadius_nonneg theta n)
  · have hle := shiftedRadius_succ_le_add_one htheta n
    nlinarith [shiftedRadius_nonneg theta n]

/-- Any later radius is at least the explicit next-neighbour gap away. -/
theorem shiftedRadius_forward_gap_lower {theta : Real} (htheta : 0 ≤ theta)
    {n m : Nat} (hnm : n < m) :
    1 / (2 * (1 + shiftedRadius theta n)) ≤
      shiftedRadius theta m - shiftedRadius theta n := by
  have hsucc_le : shiftedRadius theta (n + 1) ≤ shiftedRadius theta m := by
    apply (shiftedRadius_strictMono htheta).monotone
    omega
  exact (shiftedRadius_succ_gap_lower htheta n).trans (sub_le_sub_right hsucc_le _)

/-- The gap to any other radius, measured from the radius at `n`, has the same reciprocal-linear
lower bound. -/
theorem shiftedRadius_abs_sub_lower {theta : Real} (htheta : 0 ≤ theta)
    {n m : Nat} (hnm : n ≠ m) :
    1 / (2 * (1 + shiftedRadius theta n)) ≤
      |shiftedRadius theta n - shiftedRadius theta m| := by
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · have hmono : shiftedRadius theta n ≤ shiftedRadius theta m :=
      (shiftedRadius_strictMono htheta).monotone hlt.le
    rw [abs_of_nonpos (sub_nonpos.2 hmono)]
    simpa only [neg_sub] using shiftedRadius_forward_gap_lower htheta hlt
  · have hmono : shiftedRadius theta m ≤ shiftedRadius theta n :=
      (shiftedRadius_strictMono htheta).monotone hgt.le
    rw [abs_of_nonneg (sub_nonneg.2 hmono)]
    have hdenom :
        2 * (1 + shiftedRadius theta m) ≤ 2 * (1 + shiftedRadius theta n) := by
      nlinarith
    have hrecip :
        1 / (2 * (1 + shiftedRadius theta n)) ≤
          1 / (2 * (1 + shiftedRadius theta m)) := by
      apply one_div_le_one_div_of_le
      · nlinarith [shiftedRadius_nonneg theta m]
      · exact hdenom
    exact hrecip.trans (shiftedRadius_forward_gap_lower htheta hgt)

/-- A concrete constant used in the uniform reciprocal-polynomial separation estimate. -/
def shiftedRootSeparationConstant (theta : Real) : Real :=
  min (1 / 4) (Real.sqrt theta)

theorem shiftedRootSeparationConstant_nonneg {theta : Real} (_htheta : 0 ≤ theta) :
    0 ≤ shiftedRootSeparationConstant theta := by
  simp [shiftedRootSeparationConstant]

theorem shiftedRootSeparationConstant_pos {theta : Real} (htheta : 0 < theta) :
    0 < shiftedRootSeparationConstant theta := by
  simp [shiftedRootSeparationConstant, Real.sqrt_pos.2 htheta]

theorem shiftedRootSeparationConstant_le_quarter (theta : Real) :
    shiftedRootSeparationConstant theta ≤ 1 / 4 :=
  min_le_left _ _

theorem shiftedRootSeparationConstant_le_sqrt (theta : Real) :
    shiftedRootSeparationConstant theta ≤ Real.sqrt theta :=
  min_le_right _ _

theorem shiftedRootSeparationConstant_div_le_radiusGapScale
    {theta : Real} (_htheta : 0 ≤ theta) (n : Nat) :
    shiftedRootSeparationConstant theta / (1 + shiftedRadius theta n) ≤
      1 / (2 * (1 + shiftedRadius theta n)) := by
  have hdenom : 0 < 1 + shiftedRadius theta n := by
    nlinarith [shiftedRadius_nonneg theta n]
  rw [div_le_iff₀ hdenom]
  have hc := shiftedRootSeparationConstant_le_quarter theta
  field_simp
  nlinarith

theorem sqrt_theta_le_shiftedRadius {theta : Real} (_htheta : 0 ≤ theta) (n : Nat) :
    Real.sqrt theta ≤ shiftedRadius theta n := by
  apply Real.sqrt_le_sqrt
  exact le_add_of_nonneg_left (by positivity : (0 : Real) ≤ n)

theorem shiftedRootSeparationConstant_div_le_sqrt {theta : Real} (htheta : 0 ≤ theta)
    (n : Nat) :
    shiftedRootSeparationConstant theta / (1 + shiftedRadius theta n) ≤
      Real.sqrt theta := by
  have hc0 := shiftedRootSeparationConstant_nonneg htheta
  have hr0 := shiftedRadius_nonneg theta n
  have hdenom : 0 < 1 + shiftedRadius theta n := by nlinarith
  have hdiv :
      shiftedRootSeparationConstant theta / (1 + shiftedRadius theta n) ≤
        shiftedRootSeparationConstant theta := by
    rw [div_le_iff₀ hdenom]
    nlinarith
  exact hdiv.trans (shiftedRootSeparationConstant_le_sqrt theta)

/-- Distinct signed roots are separated by an explicit reciprocal-linear function of the first
root.  The asymmetry is intentional: it makes the result directly usable as an isolation radius
at the first root. -/
theorem shiftedRoot_gap_lower_bound {theta : Real} (htheta : 0 < theta)
    {s t : RootSign} {n m : Nat}
    (hne : signedShiftedRadius theta s n ≠ signedShiftedRadius theta t m) :
    shiftedRootSeparationConstant theta /
        (1 + |signedShiftedRadius theta s n|) ≤
      dist (signedShiftedRadius theta s n) (signedShiftedRadius theta t m) := by
  cases s <;> cases t
  · have hnm : n ≠ m := by
      intro h
      subst m
      exact hne rfl
    calc
      shiftedRootSeparationConstant theta /
          (1 + |signedShiftedRadius theta .positive n|) =
          shiftedRootSeparationConstant theta / (1 + shiftedRadius theta n) := by
        rw [abs_signedShiftedRadius]
      _ ≤ 1 / (2 * (1 + shiftedRadius theta n)) :=
        shiftedRootSeparationConstant_div_le_radiusGapScale htheta.le n
      _ ≤ |shiftedRadius theta n - shiftedRadius theta m| :=
        shiftedRadius_abs_sub_lower htheta.le hnm
      _ = dist (signedShiftedRadius theta .positive n)
          (signedShiftedRadius theta .positive m) := by
        simp [signedShiftedRadius, Real.dist_eq]
  · calc
      shiftedRootSeparationConstant theta /
          (1 + |signedShiftedRadius theta .positive n|) =
          shiftedRootSeparationConstant theta / (1 + shiftedRadius theta n) := by
        rw [abs_signedShiftedRadius]
      _ ≤ Real.sqrt theta :=
        shiftedRootSeparationConstant_div_le_sqrt htheta.le n
      _ ≤ shiftedRadius theta m := sqrt_theta_le_shiftedRadius htheta.le m
      _ ≤ dist (signedShiftedRadius theta .positive n)
          (signedShiftedRadius theta .negative m) := by
        rw [Real.dist_eq]
        simp only [signedShiftedRadius]
        rw [sub_neg_eq_add, abs_of_nonneg]
        · exact le_add_of_nonneg_left (shiftedRadius_nonneg theta n)
        · exact add_nonneg (shiftedRadius_nonneg theta n) (shiftedRadius_nonneg theta m)
  · calc
      shiftedRootSeparationConstant theta /
          (1 + |signedShiftedRadius theta .negative n|) =
          shiftedRootSeparationConstant theta / (1 + shiftedRadius theta n) := by
        rw [abs_signedShiftedRadius]
      _ ≤ Real.sqrt theta :=
        shiftedRootSeparationConstant_div_le_sqrt htheta.le n
      _ ≤ shiftedRadius theta n := sqrt_theta_le_shiftedRadius htheta.le n
      _ ≤ dist (signedShiftedRadius theta .negative n)
          (signedShiftedRadius theta .positive m) := by
        rw [Real.dist_eq]
        simp only [signedShiftedRadius]
        rw [abs_of_nonpos]
        · rw [neg_sub, sub_neg_eq_add]
          exact le_add_of_nonneg_left (shiftedRadius_nonneg theta m)
        · nlinarith [shiftedRadius_nonneg theta n, shiftedRadius_nonneg theta m]
  · have hnm : n ≠ m := by
      intro h
      subst m
      exact hne rfl
    calc
      shiftedRootSeparationConstant theta /
          (1 + |signedShiftedRadius theta .negative n|) =
          shiftedRootSeparationConstant theta / (1 + shiftedRadius theta n) := by
        rw [abs_signedShiftedRadius]
      _ ≤ 1 / (2 * (1 + shiftedRadius theta n)) :=
        shiftedRootSeparationConstant_div_le_radiusGapScale htheta.le n
      _ ≤ |shiftedRadius theta n - shiftedRadius theta m| :=
        shiftedRadius_abs_sub_lower htheta.le hnm
      _ = dist (signedShiftedRadius theta .negative n)
          (signedShiftedRadius theta .negative m) := by
        rw [Real.dist_eq]
        simp only [signedShiftedRadius]
        rw [← abs_neg]
        congr 1
        ring

/-- Set-level form of `shiftedRoot_gap_lower_bound`. -/
theorem shiftedRootSet_pairwise_separated {theta : Real} (htheta : 0 < theta) :
    (shiftedRootSet theta).Pairwise fun x y =>
      shiftedRootSeparationConstant theta / (1 + |x|) ≤ dist x y := by
  intro x hx y hy hxy
  rcases hx with ⟨s, n, rfl⟩
  rcases hy with ⟨t, m, rfl⟩
  exact shiftedRoot_gap_lower_bound htheta hxy

/-- The explicit radius of an isolating interval around a shifted root. -/
def shiftedRootIsolationRadius (theta x : Real) : Real :=
  shiftedRootSeparationConstant theta / (1 + |x|)

theorem shiftedRootIsolationRadius_pos {theta : Real} (htheta : 0 < theta) (x : Real) :
    0 < shiftedRootIsolationRadius theta x := by
  apply div_pos (shiftedRootSeparationConstant_pos htheta)
  nlinarith [abs_nonneg x]

theorem shiftedRootIsolationRadius_mul_one_add_abs (theta x : Real) :
    shiftedRootIsolationRadius theta x * (1 + |x|) =
      shiftedRootSeparationConstant theta := by
  apply div_mul_cancel₀
  nlinarith [abs_nonneg x]

/-- The open ball with the explicit reciprocal-linear radius contains no other shifted root. -/
theorem shiftedRootSet_inter_isolatingBall {theta : Real} (htheta : 0 < theta)
    {x : Real} (hx : x ∈ shiftedRootSet theta) :
    shiftedRootSet theta ∩ Metric.ball x (shiftedRootIsolationRadius theta x) = {x} := by
  apply Set.Subset.antisymm
  · rintro y ⟨hy, hyball⟩
    have hyx : y = x := by
      by_contra hne
      have hsep := shiftedRootSet_pairwise_separated htheta hx hy (fun hxy => hne hxy.symm)
      have hlt : dist x y < shiftedRootIsolationRadius theta x := by
        simpa [dist_comm] using Metric.mem_ball.1 hyball
      exact (not_lt_of_ge hsep) hlt
    exact Set.mem_singleton_iff.2 hyx
  · intro y hy
    have hyx : y = x := Set.mem_singleton_iff.1 hy
    subst y
    exact ⟨hx, Metric.mem_ball_self (shiftedRootIsolationRadius_pos htheta x)⟩

/-- Equivalent interval formulation of the isolating-ball theorem. -/
theorem shiftedRootSet_inter_isolatingIoo {theta : Real} (htheta : 0 < theta)
    {x : Real} (hx : x ∈ shiftedRootSet theta) :
    shiftedRootSet theta ∩
        Set.Ioo (x - shiftedRootIsolationRadius theta x)
          (x + shiftedRootIsolationRadius theta x) = {x} := by
  rw [← Real.ball_eq_Ioo]
  exact shiftedRootSet_inter_isolatingBall htheta hx

theorem shiftedRootSet_isDiscrete {theta : Real} (htheta : 0 < theta) :
    IsDiscrete (shiftedRootSet theta) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  refine ⟨Metric.ball x (shiftedRootIsolationRadius theta x), Metric.isOpen_ball, ?_⟩
  rw [Set.inter_comm, shiftedRootSet_inter_isolatingBall htheta hx]

theorem sqrt_nat_le_shiftedRadius {theta : Real} (htheta : 0 ≤ theta) (n : Nat) :
    Real.sqrt n ≤ shiftedRadius theta n := by
  apply Real.sqrt_le_sqrt
  exact le_add_of_nonneg_right htheta

theorem shiftedRadius_le_sqrt_succ {theta : Real} (htheta : theta ≤ 1) (n : Nat) :
    shiftedRadius theta n ≤ Real.sqrt (n + 1) := by
  apply Real.sqrt_le_sqrt
  norm_num
  exact htheta

@[simp]
theorem signedShiftedRadius_mem_shiftedRootSet (theta : Real) (s : RootSign) (n : Nat) :
    signedShiftedRadius theta s n ∈ shiftedRootSet theta :=
  ⟨s, n, rfl⟩

theorem mem_shiftedRootSet_iff {theta x : Real} :
    x ∈ shiftedRootSet theta ↔ exists s n, x = signedShiftedRadius theta s n :=
  Iff.rfl

theorem mem_shiftedRootSet_iff_exists_sign {theta x : Real} :
    x ∈ shiftedRootSet theta ↔
      exists n : Nat, x = shiftedRadius theta n ∨ x = -shiftedRadius theta n := by
  constructor
  · rintro ⟨s, n, rfl⟩
    cases s
    · exact ⟨n, Or.inl rfl⟩
    · exact ⟨n, Or.inr rfl⟩
  · rintro ⟨n, hn | hn⟩
    · exact ⟨.positive, n, hn⟩
    · exact ⟨.negative, n, hn⟩

theorem shiftedRootSet_eq_union (theta : Real) :
    shiftedRootSet theta = positiveShiftedRootSet theta ∪ negativeShiftedRootSet theta := by
  ext x
  constructor
  · rintro ⟨s, n, rfl⟩
    cases s
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr ⟨n, rfl⟩
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact ⟨.positive, n, rfl⟩
    · exact ⟨.negative, n, rfl⟩

theorem shiftedRootSet_eq_range (theta : Real) :
    shiftedRootSet theta =
      Set.range fun p : RootSign × Nat => signedShiftedRadius theta p.1 p.2 := by
  ext x
  constructor
  · rintro ⟨s, n, rfl⟩
    exact ⟨(s, n), rfl⟩
  · rintro ⟨⟨s, n⟩, rfl⟩
    exact signedShiftedRadius_mem_shiftedRootSet theta s n

theorem shiftedRootSet_eq_iUnion_singleton (theta : Real) :
    shiftedRootSet theta =
      ⋃ p : RootSign × Nat, {signedShiftedRadius theta p.1 p.2} := by
  rw [Set.iUnion_singleton_eq_range]
  exact shiftedRootSet_eq_range theta

theorem positive_negativeShiftedRootSet_disjoint {theta : Real} (htheta : 0 < theta) :
    Disjoint (positiveShiftedRootSet theta) (negativeShiftedRootSet theta) := by
  rw [Set.disjoint_left]
  rintro x ⟨n, rfl⟩ ⟨m, hm⟩
  have hn := shiftedRadius_pos htheta n
  have hmpos := shiftedRadius_pos htheta m
  nlinarith

/-- Only finitely many shifted roots lie in a closed ball about the origin. -/
theorem shiftedRootSet_inter_closedBall_finite {theta : Real} (htheta : 0 ≤ theta)
    (R : Real) :
    (shiftedRootSet theta ∩ Metric.closedBall 0 R).Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (R ^ 2)
  let candidates : Set Real :=
    Set.range (fun k : Fin N => shiftedRadius theta k) ∪
      Set.range (fun k : Fin N => -shiftedRadius theta k)
  have hcandidates : candidates.Finite :=
    (Set.finite_range _).union (Set.finite_range _)
  apply hcandidates.subset
  rintro x ⟨⟨s, n, rfl⟩, hxball⟩
  have habs : |signedShiftedRadius theta s n| ≤ R := by
    simpa [Real.dist_eq] using (Metric.mem_closedBall.1 hxball)
  have hrle : shiftedRadius theta n ≤ R := by
    simpa using habs
  have hsq := shiftedRadius_sq htheta n
  have hrnonneg := shiftedRadius_nonneg theta n
  have hRnonneg : 0 ≤ R := hrnonneg.trans hrle
  have hsquares : shiftedRadius theta n ^ 2 ≤ R ^ 2 :=
    (sq_le_sq₀ hrnonneg hRnonneg).2 hrle
  have hnR : (n : Real) ≤ R ^ 2 := by
    nlinarith
  have hnNReal : (n : Real) < (N : Real) := hnR.trans_lt hN
  have hnN : n < N := by exact_mod_cast hnNReal
  cases s
  · exact Or.inl ⟨⟨n, hnN⟩, rfl⟩
  · exact Or.inr ⟨⟨n, hnN⟩, rfl⟩

/-- A bounded set meets the shifted-root set in only finitely many points. -/
theorem shiftedRootSet_inter_isBounded_finite {theta : Real} (htheta : 0 ≤ theta)
    {s : Set Real} (hs : Bornology.IsBounded s) :
    (shiftedRootSet theta ∩ s).Finite := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  exact (shiftedRootSet_inter_closedBall_finite htheta R).subset
    (Set.inter_subset_inter_right _ hR)

/-- In particular, every bounded closed interval meets the support in a finite set. -/
theorem shiftedRootSet_inter_Icc_finite {theta : Real} (htheta : 0 ≤ theta)
    (a b : Real) :
    (shiftedRootSet theta ∩ Set.Icc a b).Finite :=
  shiftedRootSet_inter_isBounded_finite htheta (Metric.isBounded_Icc a b)

/-- The roadmap's compact-local-finiteness statement. -/
theorem shiftedRootSet_inter_compact_finite {theta : Real} (htheta : 0 ≤ theta)
    {K : Set Real} (hK : IsCompact K) :
    (shiftedRootSet theta ∩ K).Finite :=
  shiftedRootSet_inter_isBounded_finite htheta hK.isBounded

theorem compact_inter_shiftedRootSet_finite {theta : Real} (htheta : 0 ≤ theta)
    {K : Set Real} (hK : IsCompact K) :
    (K ∩ shiftedRootSet theta).Finite := by
  simpa [Set.inter_comm] using shiftedRootSet_inter_compact_finite htheta hK

/-- The singleton family indexed by signed roots is locally finite. -/
theorem shiftedRootSingletons_locallyFinite {theta : Real} (htheta : 0 < theta) :
    LocallyFinite
      (fun p : RootSign × Nat => ({signedShiftedRadius theta p.1 p.2} : Set Real)) := by
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
  have hvalues :
      (shiftedRootSet theta ∩ Metric.closedBall x 1).Finite :=
    shiftedRootSet_inter_isBounded_finite htheta.le Metric.isBounded_closedBall
  have hpreimage :
      ((fun p : RootSign × Nat => signedShiftedRadius theta p.1 p.2) ⁻¹'
        (shiftedRootSet theta ∩ Metric.closedBall x 1)).Finite :=
    hvalues.preimage (signedShiftedRadius_injective htheta).injOn
  apply hpreimage.subset
  intro p hp
  have hpball : signedShiftedRadius theta p.1 p.2 ∈ Metric.ball x 1 :=
    Set.singleton_inter_nonempty.1 hp
  exact ⟨signedShiftedRadius_mem_shiftedRootSet theta p.1 p.2,
    Metric.ball_subset_closedBall hpball⟩

theorem shiftedRootSet_isClosed {theta : Real} (htheta : 0 < theta) :
    IsClosed (shiftedRootSet theta) := by
  rw [shiftedRootSet_eq_iUnion_singleton]
  exact (shiftedRootSingletons_locallyFinite htheta).isClosed_iUnion fun _ =>
    isClosed_singleton

theorem shiftedRootSet_neg_mem_iff (theta x : Real) :
    -x ∈ shiftedRootSet theta ↔ x ∈ shiftedRootSet theta := by
  constructor
  · rintro ⟨s, n, hs⟩
    refine ⟨s.negate, n, ?_⟩
    rw [signedShiftedRadius_negate]
    linarith
  · rintro ⟨s, n, hs⟩
    refine ⟨s.negate, n, ?_⟩
    rw [signedShiftedRadius_negate]
    linarith

theorem shiftedRootSet_symmetric (theta : Real) :
    (fun x : Real => -x) '' shiftedRootSet theta = shiftedRootSet theta := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (shiftedRootSet_neg_mem_iff theta y).2 hy
  · intro hx
    refine ⟨-x, (shiftedRootSet_neg_mem_iff theta x).2 hx, ?_⟩
    simp

end

end MeyerProblem
