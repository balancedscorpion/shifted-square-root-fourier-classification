import MeyerProblem.PolynomialGrowth

/-!
# Shifted atomic coefficient data

This module separates unrestricted coefficient pairs from pairs whose two sequences have polynomial
growth. The parameter `θ` records the support container on which the coefficients will later be
interpreted; no geometric hypothesis is needed for the coefficient-space algebra itself.
-/

namespace MeyerProblem

noncomputable section

/-- Unrestricted positive- and negative-root coefficients. These data acquire only a local,
compact-support interpretation until summability or temperedness has been proved. -/
abbrev RawShiftedAtomicData (_θ : ℝ) := (ℕ → ℂ) × (ℕ → ℂ)

/-- Polynomially growing positive- and negative-root coefficients. -/
abbrev ShiftedAtomicData (_θ : ℝ) := PolynomialGrowthSequence × PolynomialGrowthSequence

/-- Polynomially growing coefficients for an even atomic distribution. -/
abbrev EvenAtomicData (_θ : ℝ) := PolynomialGrowthSequence

/-- Polynomially growing coefficients for an odd atomic distribution. -/
abbrev OddAtomicData (_θ : ℝ) := PolynomialGrowthSequence

namespace ShiftedAtomicData

variable {θ : ℝ}

/-- Coefficients at the positive shifted roots. -/
def pos (a : ShiftedAtomicData θ) : PolynomialGrowthSequence := a.1

/-- Coefficients at the negative shifted roots. -/
def neg (a : ShiftedAtomicData θ) : PolynomialGrowthSequence := a.2

/-- Forget polynomial growth while retaining both coefficient sequences. -/
def toRaw : ShiftedAtomicData θ →ₗ[ℂ] RawShiftedAtomicData θ :=
  { toFun := fun a => (a.1, a.2)
    map_add' := by
      intro a b
      rfl
    map_smul' := by
      intro c a
      rfl }

/-- Reflection through the origin swaps the positive- and negative-root coefficients. -/
def reflect : ShiftedAtomicData θ →ₗ[ℂ] ShiftedAtomicData θ where
  toFun a := (a.2, a.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem reflect_apply (a : ShiftedAtomicData θ) : reflect a = (a.2, a.1) :=
  rfl

@[simp]
theorem reflect_pos (a : ShiftedAtomicData θ) : (reflect a).1 = a.2 :=
  rfl

@[simp]
theorem reflect_neg (a : ShiftedAtomicData θ) : (reflect a).2 = a.1 :=
  rfl

@[simp]
theorem reflect_involutive (a : ShiftedAtomicData θ) : reflect (reflect a) = a := by
  ext <;> rfl

@[simp]
theorem reflect_zero : reflect (0 : ShiftedAtomicData θ) = 0 := by
  rfl

@[simp]
theorem reflect_eq_self_iff (a : ShiftedAtomicData θ) : reflect a = a ↔ a.1 = a.2 := by
  constructor
  · intro h
    exact (congrArg Prod.fst h).symm
  · intro h
    exact Prod.ext h.symm h

@[simp]
theorem reflect_eq_neg_iff (a : ShiftedAtomicData θ) : reflect a = -a ↔ a.2 = -a.1 := by
  constructor
  · intro h
    exact congrArg Prod.fst h
  · intro h
    apply Prod.ext
    · exact h
    · simpa using (congrArg Neg.neg h).symm

/-- Package one coefficient sequence as even positive/negative data. -/
def ofEven : EvenAtomicData θ →ₗ[ℂ] ShiftedAtomicData θ where
  toFun a := (a, a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Package one coefficient sequence as odd positive/negative data. -/
def ofOdd : OddAtomicData θ →ₗ[ℂ] ShiftedAtomicData θ where
  toFun a := (a, -a)
  map_add' := by
    intro a b
    ext <;> simp [add_comm]
  map_smul' := by
    intro c a
    ext <;> simp

@[simp]
theorem ofEven_apply (a : EvenAtomicData θ) : ofEven a = (a, a) :=
  rfl

@[simp]
theorem ofOdd_apply (a : OddAtomicData θ) : ofOdd a = (a, -a) :=
  rfl

@[simp]
theorem reflect_ofEven (a : EvenAtomicData θ) : reflect (ofEven a) = ofEven a := by
  rfl

@[simp]
theorem reflect_ofOdd (a : OddAtomicData θ) : reflect (ofOdd a) = -(ofOdd a) := by
  ext <;> simp [ofOdd, reflect]

theorem ofEven_injective : Function.Injective (ofEven (θ := θ)) := by
  intro a b h
  exact congrArg Prod.fst h

theorem ofOdd_injective : Function.Injective (ofOdd (θ := θ)) := by
  intro a b h
  simpa [ofOdd] using congrArg Prod.fst h

end ShiftedAtomicData

end


end MeyerProblem
