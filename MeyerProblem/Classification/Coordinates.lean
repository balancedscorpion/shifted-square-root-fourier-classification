import MeyerProblem.Classification.Main

/-!
# Generator coordinates for the shifted-root classification

This module packages the unique scalar decompositions from the main classification as linear
equivalences.  It gives the paper's coefficients a computable linear API rather than leaving them
behind existential quantifiers.
-/

namespace MeyerProblem

noncomputable section

namespace Classification

variable {theta : ℝ}

/-- The synthesis map from the two generator coefficients in the first parameter range. -/
def evenOddCoordinateLinearMap (htheta : 0 < theta) (htheta8 : theta ≤ 1 / 8) :
    (ℂ × ℂ) →ₗ[ℂ] MeyerSpace theta htheta.le :=
  (LinearMap.toSpanSingleton ℂ _
      (evenGenerator theta htheta htheta8).1).coprod
    (LinearMap.toSpanSingleton ℂ _
      (oddGenerator theta htheta (by linarith)).1)

@[simp]
theorem evenOddCoordinateLinearMap_apply (htheta : 0 < theta)
    (htheta8 : theta ≤ 1 / 8) (p : ℂ × ℂ) :
    evenOddCoordinateLinearMap htheta htheta8 p =
      p.1 • (evenGenerator theta htheta htheta8).1 +
        p.2 • (oddGenerator theta htheta (by linarith)).1 :=
  rfl

/-- In the first range, the ordered even/odd generator coefficients are linearly equivalent to
the complete admissible space, as in the paper's final classification section. -/
def evenOddCoordinateEquiv (htheta : 0 < theta) (htheta8 : theta ≤ 1 / 8) :
    (ℂ × ℂ) ≃ₗ[ℂ] MeyerSpace theta htheta.le :=
  LinearEquiv.ofBijective (evenOddCoordinateLinearMap htheta htheta8) <| by
    constructor
    · intro p q hpq
      obtain ⟨hc, hd⟩ := even_odd_decomposition_unique htheta htheta8 hpq
      exact Prod.ext hc hd
    · intro x
      obtain ⟨p, hp, _⟩ := existsUnique_even_odd_decomposition htheta htheta8 x
      exact ⟨p, hp⟩

@[simp]
theorem evenOddCoordinateEquiv_apply (htheta : 0 < theta)
    (htheta8 : theta ≤ 1 / 8) (p : ℂ × ℂ) :
    evenOddCoordinateEquiv htheta htheta8 p =
      p.1 • (evenGenerator theta htheta htheta8).1 +
        p.2 • (oddGenerator theta htheta (by linarith)).1 :=
  rfl

/-- The synthesis map from the odd generator coefficient in the middle parameter range. -/
def oddCoordinateLinearMap (htheta : 0 < theta) (htheta38 : theta ≤ 3 / 8) :
    ℂ →ₗ[ℂ] MeyerSpace theta htheta.le :=
  LinearMap.toSpanSingleton ℂ _ (oddGenerator theta htheta htheta38).1

@[simp]
theorem oddCoordinateLinearMap_apply (htheta : 0 < theta)
    (htheta38 : theta ≤ 3 / 8) (d : ℂ) :
    oddCoordinateLinearMap htheta htheta38 d =
      d • (oddGenerator theta htheta htheta38).1 :=
  rfl

/-- In the middle range, the odd generator coefficient is linearly equivalent to the complete
admissible space, as in the paper's final classification section. -/
def oddCoordinateEquiv (htheta : 0 < theta) (htheta8 : 1 / 8 < theta)
    (htheta38 : theta ≤ 3 / 8) :
    ℂ ≃ₗ[ℂ] MeyerSpace theta htheta.le :=
  LinearEquiv.ofBijective (oddCoordinateLinearMap htheta htheta38) <| by
    constructor
    · intro d d' hdd'
      exact odd_decomposition_unique htheta htheta38 hdd'
    · intro x
      obtain ⟨d, hd, _⟩ := existsUnique_odd_decomposition htheta htheta8 htheta38 x
      exact ⟨d, hd⟩

@[simp]
theorem oddCoordinateEquiv_apply (htheta : 0 < theta) (htheta8 : 1 / 8 < theta)
    (htheta38 : theta ≤ 3 / 8) (d : ℂ) :
    oddCoordinateEquiv htheta htheta8 htheta38 d =
      d • (oddGenerator theta htheta htheta38).1 :=
  rfl

end Classification

end

end MeyerProblem
