import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import MeyerProblem.Appendix.ThetaFundamentalDomain

/-!
# The projective theta group and its elliptic stabilizer

This module proves the literal projective presentation of the theta group.  The fractional-linear
action kills the central matrices `±1`; its image is the free product of the order-two inversion
factor and the infinite cyclic even-translation factor.  Injectivity is proved by ping-pong on the
two disjoint regions inside and outside the unit semicircle.

The same concrete action then gives exact stabilizer classifications: strict fundamental-region
points have trivial projective stabilizer, while `i` has projective stabilizer of order two.  The
latter identifies the canonical orbifold coefficient as `1/2`.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Cardinal Complex Equiv Matrix Matrix.SpecialLinearGroup Monoid Set
open scoped MatrixGroups Pointwise UpperHalfPlane

/-! ## The projective action and its two factors -/

/-- The fractional-linear action, bundled as a homomorphism to permutations. -/
def thetaActionHom : SL(2, ℤ) →* Equiv.Perm UpperHalfPlane :=
  MulAction.toPermHom SL(2, ℤ) UpperHalfPlane

@[simp]
theorem thetaActionHom_neg_one :
    thetaActionHom (-1 : SL(2, ℤ)) = 1 := by
  apply Equiv.ext
  intro z
  change (-1 : SL(2, ℤ)) • z = z
  simp

/-- Projective inversion. -/
def thetaSProjective : Equiv.Perm UpperHalfPlane :=
  thetaActionHom ModularGroup.S

/-- Projective translation by two. -/
def thetaTProjective : Equiv.Perm UpperHalfPlane :=
  thetaActionHom (Modular.T ^ 2)

@[simp]
theorem thetaSProjective_apply (z : UpperHalfPlane) :
    thetaSProjective z = thetaInversion z := by
  simp [thetaSProjective, thetaActionHom]

@[simp]
theorem thetaTProjective_apply (z : UpperHalfPlane) :
    thetaTProjective z = (2 : ℝ) +ᵥ z := by
  change Modular.T ^ 2 • z = (2 : ℝ) +ᵥ z
  exact T_sq_smul z

/-- Projective inversion has exact order dividing two. -/
@[simp]
theorem thetaSProjective_sq : thetaSProjective ^ 2 = 1 := by
  apply Equiv.ext
  intro z
  change thetaSProjective (thetaSProjective z) = z
  rw [thetaSProjective_apply, thetaSProjective_apply]
  exact thetaInversion_involutive z

/-- Projective inversion is nontrivial. -/
theorem thetaSProjective_ne_one : thetaSProjective ≠ 1 := by
  intro h
  have hz := Equiv.congr_fun h (thetaDouble UpperHalfPlane.I)
  rw [thetaSProjective_apply] at hz
  have him := congrArg UpperHalfPlane.im hz
  rw [thetaInversion_im] at him
  norm_num [thetaDouble, Complex.normSq_apply] at him

@[simp]
theorem thetaActionHom_neg_S :
    thetaActionHom (-ModularGroup.S) = thetaSProjective := by
  rw [show -ModularGroup.S = (-1 : SL(2, ℤ)) * ModularGroup.S by simp,
    map_mul, thetaActionHom_neg_one, one_mul]
  rfl

/-- The inversion factor `C₂` and the infinite cyclic translation factor. -/
def ThetaProjectiveFactor : Bool → Type
  | false => Multiplicative (ZMod 2)
  | true => Multiplicative ℤ

instance thetaProjectiveFactorGroup (i : Bool) : Group (ThetaProjectiveFactor i) := by
  cases i <;> simp only [ThetaProjectiveFactor] <;> infer_instance

instance thetaProjectiveFactorDecidableEq (i : Bool) :
    DecidableEq (ThetaProjectiveFactor i) := by
  cases i <;> simp only [ThetaProjectiveFactor] <;> infer_instance

/-- The order-two factor maps its generator to projective inversion. -/
def thetaSFactorHom : Multiplicative (ZMod 2) →* Equiv.Perm UpperHalfPlane := by
  let zhom : ℤ →+ Additive (Equiv.Perm UpperHalfPlane) :=
    zmultiplesHom (Additive (Equiv.Perm UpperHalfPlane)) (Additive.ofMul thetaSProjective)
  have htwo : zhom 2 = 0 := by
    change Additive.ofMul (thetaSProjective ^ (2 : ℤ)) = 0
    simp [thetaSProjective_sq]
  exact AddMonoidHom.toMultiplicativeLeft (ZMod.lift 2 ⟨zhom, htwo⟩)

/-- The infinite cyclic factor maps its generator to translation by two. -/
def thetaTFactorHom : Multiplicative ℤ →* Equiv.Perm UpperHalfPlane :=
  zpowersHom (Equiv.Perm UpperHalfPlane) thetaTProjective

/-- The two factor maps, indexed by `Bool`. -/
def thetaProjectiveFactorHom :
    ∀ i, ThetaProjectiveFactor i →* Equiv.Perm UpperHalfPlane
  | false => thetaSFactorHom
  | true => thetaTFactorHom

@[simp]
theorem thetaSFactorHom_generator :
    thetaSFactorHom (Multiplicative.ofAdd (1 : ZMod 2)) = thetaSProjective := by
  simp only [thetaSFactorHom, AddMonoidHom.coe_toMultiplicativeLeft,
    Function.comp_apply, toAdd_ofAdd]
  change Additive.toMul ((ZMod.lift 2 _) ((1 : ℤ) : ZMod 2)) = thetaSProjective
  rw [ZMod.lift_coe]
  rfl

@[simp]
theorem thetaTFactorHom_apply (n : Multiplicative ℤ) :
    thetaTFactorHom n = thetaTProjective ^ n.toAdd :=
  rfl

/-- The only nonidentity element of the order-two factor is its standard generator. -/
theorem eq_thetaSFactor_generator_of_ne_one
    (h : Multiplicative (ZMod 2)) (hh : h ≠ 1) :
    h = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hcases : h.toAdd = 0 ∨ h.toAdd = 1 := by
    generalize ha : h.toAdd = a
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hcases with hzero | hone
  · exfalso
    apply hh
    apply Multiplicative.ext
    simpa using hzero
  · apply Multiplicative.ext
    exact hone

/-! ## Ping-pong on the unit semicircle -/

/-- The open region inside the unit semicircle. -/
def thetaPingInside : Set UpperHalfPlane :=
  {z | ‖(z : ℂ)‖ < 1}

/-- The open region outside the unit semicircle. -/
def thetaPingOutside : Set UpperHalfPlane :=
  {z | 1 < ‖(z : ℂ)‖}

theorem thetaPingInside_nonempty : thetaPingInside.Nonempty := by
  refine ⟨thetaHalf UpperHalfPlane.I, ?_⟩
  norm_num [thetaPingInside, thetaHalf]

theorem thetaPingOutside_nonempty : thetaPingOutside.Nonempty := by
  refine ⟨thetaDouble UpperHalfPlane.I, ?_⟩
  norm_num [thetaPingOutside, thetaDouble]

theorem thetaPingInside_disjoint_outside :
    Disjoint thetaPingInside thetaPingOutside := by
  rw [Set.disjoint_left]
  intro z hzin hzout
  change ‖(z : ℂ)‖ < 1 at hzin
  change 1 < ‖(z : ℂ)‖ at hzout
  exact (not_lt_of_ge (le_of_lt hzout)) hzin

/-- Inversion sends the outside ping-pong region strictly inside. -/
theorem thetaSProjective_maps_outside :
    thetaSProjective • thetaPingOutside ⊆ thetaPingInside := by
  rintro _ ⟨z, hz, rfl⟩
  change thetaSProjective z ∈ thetaPingInside
  rw [thetaSProjective_apply]
  change ‖(thetaInversion z : ℂ)‖ < 1
  rw [thetaInversion_coe, norm_neg, norm_inv]
  exact inv_lt_one_of_one_lt₀ hz

/-- Every integral power of projective translation by two is the corresponding even
translation on the upper half-plane. -/
@[simp]
theorem thetaTProjective_zpow_apply (n : ℤ) (z : UpperHalfPlane) :
    (thetaTProjective ^ n) z = (((2 * n : ℤ) : ℝ) +ᵥ z) := by
  rw [thetaTProjective, ← map_zpow]
  change (Modular.T ^ 2) ^ n • z = (((2 * n : ℤ) : ℝ) +ᵥ z)
  rw [← zpow_natCast] -- Regard the inner square as an integral power.
  rw [← _root_.zpow_mul]
  exact UpperHalfPlane.modular_T_zpow_smul z (2 * n)

/-- Every nonzero even translation sends the inside ping-pong region strictly outside. -/
theorem thetaTProjective_zpow_maps_inside (n : ℤ) (hn : n ≠ 0) :
    thetaTProjective ^ n • thetaPingInside ⊆ thetaPingOutside := by
  rintro _ ⟨z, hz, rfl⟩
  change (thetaTProjective ^ n) z ∈ thetaPingOutside
  rw [thetaTProjective_zpow_apply]
  change 1 < ‖((((2 * n : ℤ) : ℝ) +ᵥ z : UpperHalfPlane) : ℂ)‖
  have hzre : |z.re| < 1 := (Complex.abs_re_le_norm (z : ℂ)).trans_lt hz
  have hzre' := abs_lt.mp hzre
  have hnCases : n ≤ -1 ∨ 1 ≤ n := by omega
  have hre : 1 < |z.re + 2 * (n : ℝ)| := by
    rcases hnCases with hnneg | hnpos
    · have hnnegR : (n : ℝ) ≤ -1 := by exact_mod_cast hnneg
      rw [abs_of_neg]
      · linarith
      · linarith
    · have hnposR : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
      rw [abs_of_pos]
      · linarith
      · linarith
  have hreNorm :=
    Complex.abs_re_le_norm (((((2 * n : ℤ) : ℝ) +ᵥ z : UpperHalfPlane) : ℂ))
  have hreNorm' :
      |z.re + 2 * (n : ℝ)| ≤
        ‖(((((2 * n : ℤ) : ℝ) +ᵥ z : UpperHalfPlane) : ℂ))‖ := by
    simpa [UpperHalfPlane.coe_vadd, add_comm, mul_comm] using hreNorm
  exact hre.trans_le hreNorm'

/-! ## The free-product presentation -/

/-- The ping-pong region belonging to each free-product factor. -/
def thetaPingSet : Bool → Set UpperHalfPlane
  | false => thetaPingInside
  | true => thetaPingOutside

theorem thetaPingSet_nonempty (i : Bool) : (thetaPingSet i).Nonempty := by
  cases i
  · exact thetaPingInside_nonempty
  · exact thetaPingOutside_nonempty

theorem thetaPingSet_pairwise_disjoint :
    Pairwise (fun i j => Disjoint (thetaPingSet i) (thetaPingSet j)) := by
  intro i j hij
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact thetaPingInside_disjoint_outside
  · exact thetaPingInside_disjoint_outside.symm
  · exact (hij rfl).elim

/-- The two factor actions satisfy the hypotheses of the ping-pong lemma. -/
theorem thetaProjective_pingPong :
    Pairwise fun i j => ∀ h : ThetaProjectiveFactor i, h ≠ 1 →
      thetaProjectiveFactorHom i h • thetaPingSet j ⊆ thetaPingSet i := by
  intro i j hij
  cases i <;> cases j
  · exact (hij rfl).elim
  · intro h hh
    rw [eq_thetaSFactor_generator_of_ne_one h hh]
    change thetaSFactorHom (Multiplicative.ofAdd (1 : ZMod 2)) •
      thetaPingOutside ⊆ thetaPingInside
    rw [thetaSFactorHom_generator]
    exact thetaSProjective_maps_outside
  · intro h hh
    change Multiplicative ℤ at h
    have hn : h.toAdd ≠ (0 : ℤ) := by
      intro hzero
      apply hh
      apply Multiplicative.ext
      change h.toAdd = (0 : ℤ)
      exact hzero
    change thetaTFactorHom h • thetaPingInside ⊆ thetaPingOutside
    rw [thetaTFactorHom_apply]
    exact thetaTProjective_zpow_maps_inside h.toAdd hn
  · exact (hij rfl).elim

/-- The cardinality side-condition for ping-pong is supplied by the infinite cyclic factor. -/
theorem thetaProjectiveFactor_cardinality :
    3 ≤ #(Bool) ∨ ∃ i, 3 ≤ #(ThetaProjectiveFactor i) := by
  right
  refine ⟨true, ?_⟩
  change 3 ≤ #(ℤ)
  rw [Cardinal.mk_int]
  exact Cardinal.natCast_le_aleph0

/-- The abstract free product of projective inversion and even translation. -/
abbrev ThetaProjectiveFreeProduct :=
  Monoid.CoprodI ThetaProjectiveFactor

/-- Evaluation of an abstract reduced word in the projective theta generators. -/
def thetaProjectiveLift :
    ThetaProjectiveFreeProduct →* Equiv.Perm UpperHalfPlane :=
  Monoid.CoprodI.lift thetaProjectiveFactorHom

/-- Ping-pong gives uniqueness of every reduced word in the two projective generators. -/
theorem thetaProjectiveLift_injective :
    Function.Injective thetaProjectiveLift := by
  exact Monoid.CoprodI.lift_injective_of_ping_pong
    thetaProjectiveFactorHom thetaProjectiveFactor_cardinality thetaPingSet
    thetaPingSet_nonempty thetaPingSet_pairwise_disjoint thetaProjective_pingPong

theorem range_thetaSFactorHom :
    thetaSFactorHom.range = Subgroup.zpowers thetaSProjective := by
  apply le_antisymm
  · rintro g ⟨h, rfl⟩
    by_cases hh : h = 1
    · subst h
      simp
    · rw [eq_thetaSFactor_generator_of_ne_one h hh, thetaSFactorHom_generator]
      exact Subgroup.mem_zpowers thetaSProjective
  · apply Subgroup.zpowers_le_of_mem
    exact ⟨Multiplicative.ofAdd (1 : ZMod 2), thetaSFactorHom_generator⟩

theorem range_thetaTFactorHom :
    thetaTFactorHom.range = Subgroup.zpowers thetaTProjective :=
  Subgroup.range_zpowersHom thetaTProjective

/-- The projective theta group is the image of the integral theta group in permutations. -/
def thetaProjectiveGroup : Subgroup (Equiv.Perm UpperHalfPlane) :=
  ThetaGroup.map thetaActionHom

theorem thetaProjectiveGroup_eq_closure :
    thetaProjectiveGroup =
      Subgroup.closure {thetaSProjective, thetaTProjective} := by
  unfold thetaProjectiveGroup ThetaGroup
  rw [MonoidHom.map_closure]
  congr 1
  ext g
  simp [thetaGenerators, thetaSProjective, thetaTProjective, eq_comm]

/-- The kernel of the theta action consists exactly of the two central matrices. -/
theorem thetaActionHom_eq_one_iff_of_mem_ThetaGroup
    (gamma : SL(2, ℤ)) (hgamma : gamma ∈ ThetaGroup) :
    thetaActionHom gamma = 1 ↔ gamma = 1 ∨ gamma = -1 := by
  constructor
  · intro hkernel
    let z := thetaDouble UpperHalfPlane.I
    have hz : z ∈ thetaFundamentalDomainOpen := by
      norm_num [z, thetaFundamentalDomainOpen, thetaDouble]
    have hfix : gamma • z = z := by
      change thetaActionHom gamma z = z
      rw [hkernel]
      rfl
    exact eq_one_or_neg_one_of_mem_thetaFundamentalDomainOpen gamma hgamma z hz
      (by rw [hfix]; exact hz)
  · rintro (rfl | rfl)
    · simp
    · exact thetaActionHom_neg_one

/-- The projective action restricted to the theta group. -/
def thetaProjectiveActionHom :
    ThetaGroup →* Equiv.Perm UpperHalfPlane :=
  thetaActionHom.comp ThetaGroup.subtype

theorem thetaProjectiveActionHom_range :
    thetaProjectiveActionHom.range = thetaProjectiveGroup := by
  ext g
  rw [MonoidHom.mem_range, show g ∈ thetaProjectiveGroup ↔
    ∃ gamma ∈ ThetaGroup, thetaActionHom gamma = g by
      exact Subgroup.mem_map]
  constructor
  · rintro ⟨gamma, rfl⟩
    exact ⟨gamma, gamma.property, rfl⟩
  · rintro ⟨gamma, hgamma, rfl⟩
    exact ⟨⟨gamma, hgamma⟩, rfl⟩

/-- Membership in the central kernel is exactly equality to `I` or `-I` at matrix level. -/
theorem mem_thetaProjectiveActionHom_ker_iff (gamma : ThetaGroup) :
    gamma ∈ thetaProjectiveActionHom.ker ↔
      (gamma : SL(2, ℤ)) = 1 ∨ (gamma : SL(2, ℤ)) = -1 := by
  rw [MonoidHom.mem_ker]
  exact thetaActionHom_eq_one_iff_of_mem_ThetaGroup gamma gamma.property

/-- The ping-pong image is exactly the projective image of the concrete theta group. -/
theorem thetaProjectiveLift_range_eq_thetaProjectiveGroup :
    thetaProjectiveLift.range = thetaProjectiveGroup := by
  rw [thetaProjectiveLift, Monoid.CoprodI.range_eq_iSup, iSup_bool_eq]
  change thetaTFactorHom.range ⊔ thetaSFactorHom.range = thetaProjectiveGroup
  rw [range_thetaTFactorHom, range_thetaSFactorHom,
    Subgroup.zpowers_eq_closure, Subgroup.zpowers_eq_closure,
    ← Subgroup.closure_union, thetaProjectiveGroup_eq_closure]
  congr 1
  ext g
  simp

/-- Literal group isomorphism `C₂ * ℤ ≃ Γϑ/{±I}` in its faithful action model. -/
noncomputable def thetaProjectiveFreeProductEquiv :
    ThetaProjectiveFreeProduct ≃* thetaProjectiveGroup :=
  (MulEquiv.ofBijective thetaProjectiveLift.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr thetaProjectiveLift_injective,
      MonoidHom.rangeRestrict_surjective thetaProjectiveLift⟩).trans
    (MulEquiv.subgroupCongr thetaProjectiveLift_range_eq_thetaProjectiveGroup)

@[simp]
theorem thetaProjectiveFreeProductEquiv_coe (w : ThetaProjectiveFreeProduct) :
    ((thetaProjectiveFreeProductEquiv w : thetaProjectiveGroup) :
      Equiv.Perm UpperHalfPlane) = thetaProjectiveLift w :=
  rfl

/-- Every projective theta transformation has one and only one reduced alternating word in
projective inversion and nonzero even translations. -/
noncomputable def thetaProjectiveReducedWordEquiv :
    thetaProjectiveGroup ≃ Monoid.CoprodI.Word ThetaProjectiveFactor :=
  thetaProjectiveFreeProductEquiv.symm.toEquiv.trans Monoid.CoprodI.Word.equiv

/-- Noether's first isomorphism theorem, with the range identified as the projective theta
group.  Together with `mem_thetaProjectiveActionHom_ker_iff`, this is the quotient by `{±I}`. -/
noncomputable def thetaCentralQuotientEquiv :
    ThetaGroup ⧸ thetaProjectiveActionHom.ker ≃* thetaProjectiveGroup :=
  (QuotientGroup.quotientKerEquivRange thetaProjectiveActionHom).trans
    (MulEquiv.subgroupCongr thetaProjectiveActionHom_range)

/-- The exact central-quotient presentation `Γϑ/{±I} ≃ C₂ * ℤ`. -/
noncomputable def thetaCentralQuotientFreeProductEquiv :
    ThetaGroup ⧸ thetaProjectiveActionHom.ker ≃* ThetaProjectiveFreeProduct :=
  thetaCentralQuotientEquiv.trans thetaProjectiveFreeProductEquiv.symm

/-! ## The elliptic stabilizer at `i` -/

/-- The inversion generator as an element of the integral theta group. -/
def thetaSMatrix : ThetaGroup :=
  ⟨ModularGroup.S, S_mem_ThetaGroup⟩

@[simp]
theorem thetaSMatrix_smul_I :
    thetaSMatrix • UpperHalfPlane.I = UpperHalfPlane.I := by
  change ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I
  exact ModularGroup.stabilizer_I.mpr (by simp)

/-- At matrix level, the stabilizer of `i` is the cyclic order-four group generated by `S`.
Its central square is `-I`. -/
theorem thetaMatrix_stabilizer_I_eq_zpowers :
    MulAction.stabilizer ThetaGroup UpperHalfPlane.I =
      Subgroup.zpowers thetaSMatrix := by
  apply le_antisymm
  · intro gamma hgamma
    rw [MulAction.mem_stabilizer_iff] at hgamma
    have hfix : (gamma : SL(2, ℤ)) • UpperHalfPlane.I = UpperHalfPlane.I := hgamma
    have hcases := ModularGroup.stabilizer_I.mp hfix
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
    rcases hcases with hone | hnegOne | hS | hnegS
    · have hgammaOne : gamma = 1 := Subtype.ext hone
      rw [hgammaOne]
      exact (Subgroup.zpowers thetaSMatrix).one_mem
    · have hgammaSq : gamma = thetaSMatrix ^ 2 := by
        apply Subtype.ext
        change (gamma : SL(2, ℤ)) = ModularGroup.S ^ 2
        rw [S_sq]
        exact hnegOne
      rw [hgammaSq]
      exact Subgroup.npow_mem_zpowers thetaSMatrix 2
    · have hgammaS : gamma = thetaSMatrix := Subtype.ext hS
      rw [hgammaS]
      exact Subgroup.mem_zpowers thetaSMatrix
    · have hgammaCube : gamma = thetaSMatrix ^ 3 := by
        apply Subtype.ext
        change (gamma : SL(2, ℤ)) = ModularGroup.S ^ 3
        calc
          (gamma : SL(2, ℤ)) = -ModularGroup.S := hnegS
          _ = (-1 : SL(2, ℤ)) * ModularGroup.S := by simp
          _ = ModularGroup.S ^ 2 * ModularGroup.S := by rw [S_sq]
          _ = ModularGroup.S ^ 3 := by simp [pow_succ]
      rw [hgammaCube]
      exact Subgroup.npow_mem_zpowers thetaSMatrix 3
  · apply Subgroup.zpowers_le_of_mem
    rw [MulAction.mem_stabilizer_iff]
    exact thetaSMatrix_smul_I

/-- Projective inversion as an element of the projective theta group. -/
def thetaSProjectiveElement : thetaProjectiveGroup :=
  ⟨thetaSProjective, Subgroup.mem_map.mpr
    ⟨ModularGroup.S, S_mem_ThetaGroup, rfl⟩⟩

@[simp]
theorem thetaSProjectiveElement_sq : thetaSProjectiveElement ^ 2 = 1 := by
  apply Subtype.ext
  exact thetaSProjective_sq

theorem thetaSProjectiveElement_ne_one : thetaSProjectiveElement ≠ 1 := by
  intro h
  apply thetaSProjective_ne_one
  exact congrArg Subtype.val h

theorem orderOf_thetaSProjectiveElement :
    orderOf thetaSProjectiveElement = 2 := by
  apply (orderOf_eq_iff (by norm_num)).mpr
  constructor
  · exact thetaSProjectiveElement_sq
  · intro m hm hpos
    have hmOne : m = 1 := by omega
    subst m
    simpa using thetaSProjectiveElement_ne_one

@[simp]
theorem thetaSProjectiveElement_smul_I :
    thetaSProjectiveElement • UpperHalfPlane.I = UpperHalfPlane.I := by
  change thetaSProjective UpperHalfPlane.I = UpperHalfPlane.I
  change ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I
  exact ModularGroup.stabilizer_I.mpr (by simp)

/-- Every point in the strict fundamental region has trivial projective stabilizer. -/
theorem thetaProjective_stabilizer_eq_bot_of_mem_thetaFundamentalDomainOpen
    (z : UpperHalfPlane) (hz : z ∈ thetaFundamentalDomainOpen) :
    MulAction.stabilizer thetaProjectiveGroup z = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro p hp
  rw [MulAction.mem_stabilizer_iff] at hp
  have hpMap := p.property
  change (p : Equiv.Perm UpperHalfPlane) ∈ ThetaGroup.map thetaActionHom at hpMap
  rw [Subgroup.mem_map] at hpMap
  rcases hpMap with ⟨gamma, hgamma, hmap⟩
  change (p : Equiv.Perm UpperHalfPlane) • z = z at hp
  have hpfix : (p : Equiv.Perm UpperHalfPlane) z = z := by
    simpa only [Equiv.Perm.smul_def] using hp
  have hgammaFix : gamma • z = z := by
    change thetaActionHom gamma z = z
    rw [hmap]
    exact hpfix
  rcases eq_one_or_neg_one_of_mem_thetaFundamentalDomainOpen gamma hgamma z hz
      (by rw [hgammaFix]; exact hz) with hcentral | hcentral
  · apply Subtype.ext
    change (p : Equiv.Perm UpperHalfPlane) = 1
    rw [← hmap, hcentral]
    simp
  · apply Subtype.ext
    change (p : Equiv.Perm UpperHalfPlane) = 1
    rw [← hmap, hcentral]
    exact thetaActionHom_neg_one

/-- The projective stabilizer of `i` is precisely the order-two subgroup generated by inversion. -/
theorem thetaProjective_stabilizer_I_eq_zpowers :
    MulAction.stabilizer thetaProjectiveGroup UpperHalfPlane.I =
      Subgroup.zpowers thetaSProjectiveElement := by
  apply le_antisymm
  · intro p hp
    rw [MulAction.mem_stabilizer_iff] at hp
    have hpMap := p.property
    change (p : Equiv.Perm UpperHalfPlane) ∈ ThetaGroup.map thetaActionHom at hpMap
    rw [Subgroup.mem_map] at hpMap
    rcases hpMap with ⟨gamma, hgamma, hmap⟩
    change (p : Equiv.Perm UpperHalfPlane) • UpperHalfPlane.I =
      UpperHalfPlane.I at hp
    have hpfix : (p : Equiv.Perm UpperHalfPlane) UpperHalfPlane.I =
        UpperHalfPlane.I := by
      simpa only [Equiv.Perm.smul_def] using hp
    have hgammaFix : gamma • UpperHalfPlane.I = UpperHalfPlane.I := by
      change thetaActionHom gamma UpperHalfPlane.I = UpperHalfPlane.I
      rw [hmap]
      exact hpfix
    have hcases := ModularGroup.stabilizer_I.mp hgammaFix
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
    rcases hcases with hone | hnegOne | hS | hnegS
    · have hpOne : p = 1 := by
        apply Subtype.ext
        change (p : Equiv.Perm UpperHalfPlane) = 1
        rw [← hmap, hone]
        simp
      rw [hpOne]
      exact (Subgroup.zpowers thetaSProjectiveElement).one_mem
    · have hpOne : p = 1 := by
        apply Subtype.ext
        change (p : Equiv.Perm UpperHalfPlane) = 1
        rw [← hmap, hnegOne]
        exact thetaActionHom_neg_one
      rw [hpOne]
      exact (Subgroup.zpowers thetaSProjectiveElement).one_mem
    · have hpS : p = thetaSProjectiveElement := by
        apply Subtype.ext
        change (p : Equiv.Perm UpperHalfPlane) = thetaSProjective
        rw [← hmap, hS]
        rfl
      rw [hpS]
      exact Subgroup.mem_zpowers thetaSProjectiveElement
    · have hpS : p = thetaSProjectiveElement := by
        apply Subtype.ext
        change (p : Equiv.Perm UpperHalfPlane) = thetaSProjective
        rw [← hmap, hnegS]
        exact thetaActionHom_neg_S
      rw [hpS]
      exact Subgroup.mem_zpowers thetaSProjectiveElement
  · apply Subgroup.zpowers_le_of_mem
    rw [MulAction.mem_stabilizer_iff]
    exact thetaSProjectiveElement_smul_I

/-- The elliptic projective stabilizer has exactly two elements. -/
theorem natCard_thetaProjective_stabilizer_I :
    Nat.card (MulAction.stabilizer thetaProjectiveGroup UpperHalfPlane.I) = 2 := by
  rw [thetaProjective_stabilizer_I_eq_zpowers, Nat.card_zpowers,
    orderOf_thetaSProjectiveElement]

/-- The reciprocal stabilizer weight at the elliptic point is exactly one half. -/
theorem thetaElliptic_orbifold_weight_eq_half :
    (Nat.card (MulAction.stabilizer thetaProjectiveGroup UpperHalfPlane.I) : ℝ)⁻¹ =
      (1 : ℝ) / 2 := by
  rw [natCard_thetaProjective_stabilizer_I]
  norm_num

/-- Dividing an integral vanishing multiplicity by the elliptic stabilizer order contributes
the standard half-weight. -/
theorem thetaElliptic_multiplicity_div_stabilizer_card (n : ℕ) :
    (n : ℝ) /
        (Nat.card (MulAction.stabilizer thetaProjectiveGroup UpperHalfPlane.I) : ℝ) =
      (n : ℝ) / 2 := by
  rw [natCard_thetaProjective_stabilizer_I]
  norm_num

end

end MeyerProblem.Appendix
