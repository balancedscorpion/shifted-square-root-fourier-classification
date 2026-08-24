import MeyerProblem.Appendix.CuspContour
import MeyerProblem.Appendix.GlobalDivisor
import TauCeti.Analysis.Contour.Cauchy.Homotopy
import TauCeti.Analysis.Contour.PwC1ImmersionOn
import TauCeti.Analysis.Contour.Winding.Number.Partition
import TauCeti.Analysis.Contour.Winding.Proximity
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The closed truncated theta boundary

This file packages the actual six-piece boundary used in the theta-group argument principle.
The lower end is the cusp-one horocycle in the paper chart, split at the two unit-circle
intersections; the other pieces are the paired vertical sides, the top horizontal, and the
clockwise unit arc.  Every point of the contour stays in the upper half-plane.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex Set

/-- The paper cusp-one horocycle in complex coordinates. -/
def thetaPaperCuspPoint (B x : ℝ) : ℂ :=
  1 - ((x : ℂ) + (B : ℂ) * Complex.I)⁻¹

@[simp] theorem thetaPaperCuspPoint_zero {B : ℝ} :
    thetaPaperCuspPoint B 0 = 1 + (B⁻¹ : ℝ) * Complex.I := by
  unfold thetaPaperCuspPoint
  simp only [Complex.ofReal_zero, zero_add]
  rw [mul_inv_rev, Complex.inv_I]
  push_cast
  ring

/-- Right vertical side, from the cusp cut to the ceiling. -/
def thetaBoundarySegment1 (B H t : ℝ) : ℂ :=
  AffineMap.lineMap (1 + B⁻¹ * Complex.I) (1 + H * Complex.I) t

/-- Ceiling, traversed from right to left. -/
def thetaBoundarySegment2 (H t : ℝ) : ℂ :=
  AffineMap.lineMap (1 + H * Complex.I) (-1 + H * Complex.I) (t - 1)

/-- Left vertical side, from the ceiling to the cusp cut. -/
def thetaBoundarySegment3 (B H t : ℝ) : ℂ :=
  AffineMap.lineMap (-1 + H * Complex.I) (-1 + B⁻¹ * Complex.I) (t - 2)

/-- Left half of the cusp-one horocycle, from the vertical side to the unit circle. -/
def thetaBoundarySegment4 (B t : ℝ) : ℂ :=
  thetaPaperCuspPoint B ((3 - t) / 2) - 2

/-- Clockwise unit arc between the two cusp-cut intersections. -/
def thetaBoundarySegment5 (B t : ℝ) : ℂ :=
  circleMap 0 1
    ((Real.pi - thetaCuspCutAngle B) +
      (t - 4) * (2 * thetaCuspCutAngle B - Real.pi))

/-- Right half of the cusp-one horocycle, from the unit circle back to the vertical side. -/
def thetaBoundarySegment6 (B t : ℝ) : ℂ :=
  thetaPaperCuspPoint B ((6 - t) / 2)

/-- The genuine closed truncated theta boundary, parametrized on `[0,6]`. -/
def thetaBoundary (B H : ℝ) : ℝ → ℂ := fun t =>
  if t ≤ 1 then thetaBoundarySegment1 B H t
  else if t ≤ 2 then thetaBoundarySegment2 H t
  else if t ≤ 3 then thetaBoundarySegment3 B H t
  else if t ≤ 4 then thetaBoundarySegment4 B t
  else if t ≤ 5 then thetaBoundarySegment5 B t
  else thetaBoundarySegment6 B t

theorem thetaBoundary_of_le_one {B H t : ℝ} (h : t ≤ 1) :
    thetaBoundary B H t = thetaBoundarySegment1 B H t := by
  simp [thetaBoundary, h]

theorem thetaBoundary_of_one_lt_of_le_two {B H t : ℝ} (h1 : 1 < t) (h2 : t ≤ 2) :
    thetaBoundary B H t = thetaBoundarySegment2 H t := by
  simp [thetaBoundary, not_le.mpr h1, h2]

theorem thetaBoundary_of_two_lt_of_le_three {B H t : ℝ} (h2 : 2 < t) (h3 : t ≤ 3) :
    thetaBoundary B H t = thetaBoundarySegment3 B H t := by
  simp [thetaBoundary, not_le.mpr h2, h3, not_le.mpr (by linarith : (1 : ℝ) < t)]

theorem thetaBoundary_of_three_lt_of_le_four {B H t : ℝ} (h3 : 3 < t) (h4 : t ≤ 4) :
    thetaBoundary B H t = thetaBoundarySegment4 B t := by
  simp [thetaBoundary, not_le.mpr h3, h4,
    not_le.mpr (by linarith : (1 : ℝ) < t), not_le.mpr (by linarith : (2 : ℝ) < t)]

theorem thetaBoundary_of_four_lt_of_le_five {B H t : ℝ} (h4 : 4 < t) (h5 : t ≤ 5) :
    thetaBoundary B H t = thetaBoundarySegment5 B t := by
  simp [thetaBoundary, not_le.mpr h4, h5,
    not_le.mpr (by linarith : (1 : ℝ) < t), not_le.mpr (by linarith : (2 : ℝ) < t),
    not_le.mpr (by linarith : (3 : ℝ) < t)]

theorem thetaBoundary_of_five_lt {B H t : ℝ} (h5 : 5 < t) :
    thetaBoundary B H t = thetaBoundarySegment6 B t := by
  simp [thetaBoundary, not_le.mpr h5,
    not_le.mpr (by linarith : (1 : ℝ) < t), not_le.mpr (by linarith : (2 : ℝ) < t),
    not_le.mpr (by linarith : (3 : ℝ) < t), not_le.mpr (by linarith : (4 : ℝ) < t)]

private theorem circleMap_pi_sub_eq_neg_rightUnitArcPoint_inv (a : ℝ) :
    circleMap 0 1 (Real.pi - a) = -(rightUnitArcPoint a)⁻¹ := by
  simp only [circleMap, zero_add, rightUnitArcPoint]
  rw [← Complex.exp_neg]
  rw [show -Complex.exp (-((a : ℂ) * Complex.I)) =
      Complex.exp ((Real.pi : ℂ) * Complex.I) *
        Complex.exp (-((a : ℂ) * Complex.I)) by
    rw [Complex.exp_pi_mul_I]
    ring]
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem thetaBoundary_seam_four {B : ℝ} (hB : 0 < B) :
    thetaBoundarySegment4 B 4 = thetaBoundarySegment5 B 4 := by
  rw [show thetaBoundarySegment4 B 4 =
      1 - ((-(1 / 2 : ℝ) : ℂ) + (B : ℂ) * Complex.I)⁻¹ - 2 by
    simp [thetaBoundarySegment4, thetaPaperCuspPoint]
    ring]
  rw [thetaPaperCusp_left_endpoint hB]
  simpa [thetaBoundarySegment5] using
    (circleMap_pi_sub_eq_neg_rightUnitArcPoint_inv (thetaCuspCutAngle B)).symm

private theorem thetaBoundary_seam_five {B : ℝ} (hB : 0 < B) :
    thetaBoundarySegment5 B 5 = thetaBoundarySegment6 B 5 := by
  rw [show thetaBoundarySegment5 B 5 =
      rightUnitArcPoint (thetaCuspCutAngle B) by
    simp [thetaBoundarySegment5, rightUnitArcPoint, circleMap]
    congr 1
    ring]
  rw [← thetaPaperCusp_right_endpoint hB]
  simp [thetaBoundarySegment6, thetaPaperCuspPoint]
  congr 2
  norm_num

@[simp] theorem thetaBoundary_zero (B H : ℝ) :
    thetaBoundary B H 0 = 1 + B⁻¹ * Complex.I := by
  rw [thetaBoundary_of_le_one (by norm_num)]
  simp [thetaBoundarySegment1, AffineMap.lineMap_apply]

@[simp] theorem thetaBoundary_six {B H : ℝ} :
    thetaBoundary B H 6 = 1 + B⁻¹ * Complex.I := by
  rw [thetaBoundary_of_five_lt (by norm_num)]
  simpa [thetaBoundarySegment6] using (thetaPaperCuspPoint_zero (B := B))

/-- The six-piece theta contour is closed. -/
theorem thetaBoundary_closed {B H : ℝ} :
    thetaBoundary B H 0 = thetaBoundary B H 6 := by simp

/-- The truncated theta boundary is continuous; the cusp-chart branches are regular because
their imaginary coordinate is the positive constant `B`. -/
theorem continuous_thetaBoundary {B H : ℝ} (hB : 0 < B) :
    Continuous (thetaBoundary B H) := by
  have hden : ∀ x : ℝ, ((x : ℂ) + (B : ℂ) * Complex.I) ≠ 0 := by
    intro x hx
    have him : B = 0 := by simpa using congrArg Complex.im hx
    exact hB.ne' him
  have hcusp : Continuous (thetaPaperCuspPoint B) := by
    unfold thetaPaperCuspPoint
    exact continuous_const.sub ((Complex.continuous_ofReal.add
      (Complex.continuous_ofReal.comp continuous_const |>.mul continuous_const)).inv₀ hden)
  have h1 : Continuous (thetaBoundarySegment1 B H) := by
    unfold thetaBoundarySegment1
    fun_prop
  have h2 : Continuous (thetaBoundarySegment2 H) := by
    unfold thetaBoundarySegment2
    fun_prop
  have h3 : Continuous (thetaBoundarySegment3 B H) := by
    unfold thetaBoundarySegment3
    fun_prop
  have h4 : Continuous (thetaBoundarySegment4 B) := by
    unfold thetaBoundarySegment4
    fun_prop
  have h5 : Continuous (thetaBoundarySegment5 B) := by
    unfold thetaBoundarySegment5
    fun_prop
  have h6 : Continuous (thetaBoundarySegment6 B) := by
    unfold thetaBoundarySegment6
    fun_prop
  unfold thetaBoundary
  refine Continuous.if_le h1
    (Continuous.if_le h2
      (Continuous.if_le h3
        (Continuous.if_le h4 (Continuous.if_le h5 h6 continuous_id continuous_const
          fun t ht => ?_) continuous_id continuous_const fun t ht => ?_)
        continuous_id continuous_const fun t ht => ?_)
      continuous_id continuous_const fun t ht => ?_)
    continuous_id continuous_const fun t ht => ?_
  · subst t
    norm_num
    exact thetaBoundary_seam_five hB
  · subst t
    norm_num
    exact thetaBoundary_seam_four hB
  · subst t
    norm_num
    simp [thetaBoundarySegment3, thetaBoundarySegment4, thetaPaperCuspPoint,
      AffineMap.lineMap_apply]
    ring
  · subst t
    norm_num
    simp [thetaBoundarySegment2, thetaBoundarySegment3, AffineMap.lineMap_apply]
    ring
  · subst t
    norm_num
    simp [thetaBoundarySegment1, thetaBoundarySegment2, AffineMap.lineMap_apply]
    ring

/-! ## Piecewise smooth immersion -/

/-- The five genuine seams of the six-piece contour. -/
def thetaBoundaryCorners : Finset ℝ := {1, 2, 3, 4, 5}

@[simp]
theorem mem_thetaBoundaryCorners {t : ℝ} :
    t ∈ thetaBoundaryCorners ↔ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by
  simp [thetaBoundaryCorners]

/-- On `[0,1]` the assembled boundary agrees with its right vertical side. -/
theorem eqOn_thetaBoundarySegment1 (B H : ℝ) :
    EqOn (thetaBoundary B H) (thetaBoundarySegment1 B H) (Icc 0 1) :=
  fun _ ht => thetaBoundary_of_le_one ht.2

/-- On `[1,2]` the assembled boundary agrees with its ceiling. -/
theorem eqOn_thetaBoundarySegment2 (B H : ℝ) :
    EqOn (thetaBoundary B H) (thetaBoundarySegment2 H) (Icc 1 2) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | h1
  · rw [thetaBoundary_of_le_one le_rfl]
    simp [thetaBoundarySegment1, thetaBoundarySegment2, AffineMap.lineMap_apply]
    ring
  · exact thetaBoundary_of_one_lt_of_le_two h1 ht.2

/-- On `[2,3]` the assembled boundary agrees with its left vertical side. -/
theorem eqOn_thetaBoundarySegment3 (B H : ℝ) :
    EqOn (thetaBoundary B H) (thetaBoundarySegment3 B H) (Icc 2 3) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | h2
  · rw [thetaBoundary_of_one_lt_of_le_two (by norm_num) le_rfl]
    simp [thetaBoundarySegment2, thetaBoundarySegment3, AffineMap.lineMap_apply]
    ring
  · exact thetaBoundary_of_two_lt_of_le_three h2 ht.2

/-- On `[3,4]` the assembled boundary agrees with its left cusp horocycle. -/
theorem eqOn_thetaBoundarySegment4 (B H : ℝ) :
    EqOn (thetaBoundary B H) (thetaBoundarySegment4 B) (Icc 3 4) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | h3
  · rw [thetaBoundary_of_two_lt_of_le_three (by norm_num) le_rfl]
    simp [thetaBoundarySegment3, thetaBoundarySegment4,
      thetaPaperCuspPoint, AffineMap.lineMap_apply]
    ring
  · exact thetaBoundary_of_three_lt_of_le_four h3 ht.2

/-- On `[4,5]` the assembled boundary agrees with its clockwise unit arc. -/
theorem eqOn_thetaBoundarySegment5 (B H : ℝ) (hB : 0 < B) :
    EqOn (thetaBoundary B H) (thetaBoundarySegment5 B) (Icc 4 5) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | h4
  · rw [thetaBoundary_of_three_lt_of_le_four (by norm_num) le_rfl]
    exact thetaBoundary_seam_four hB
  · exact thetaBoundary_of_four_lt_of_le_five h4 ht.2

/-- On `[5,6]` the assembled boundary agrees with its right cusp horocycle. -/
theorem eqOn_thetaBoundarySegment6 (B H : ℝ) (hB : 0 < B) :
    EqOn (thetaBoundary B H) (thetaBoundarySegment6 B) (Icc 5 6) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | h5
  · rw [thetaBoundary_of_four_lt_of_le_five (by norm_num) le_rfl]
    exact thetaBoundary_seam_five hB
  · exact thetaBoundary_of_five_lt h5

private theorem thetaCuspDenom_ne_zero {B : ℝ} (hB : 0 < B) (x : ℝ) :
    ((x : ℂ) + (B : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have him : B = 0 := by simpa using congrArg Complex.im h
  exact hB.ne' him

/-- Velocity of the paper cusp chart before applying an inner real reparameterization. -/
def thetaPaperCuspVelocity (B x : ℝ) : ℂ :=
  (((x : ℂ) + (B : ℂ) * Complex.I)⁻¹) *
    (((x : ℂ) + (B : ℂ) * Complex.I)⁻¹)

theorem contDiff_thetaPaperCuspPoint {B : ℝ} (hB : 0 < B) {n : WithTop ℕ∞} :
    ContDiff ℝ n (thetaPaperCuspPoint B) := by
  unfold thetaPaperCuspPoint
  apply contDiff_const.sub
  apply ContDiff.inv
  · exact Complex.ofRealCLM.contDiff.add contDiff_const
  · exact thetaCuspDenom_ne_zero hB

theorem contDiff_thetaBoundarySegment1 (B H : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (thetaBoundarySegment1 B H) := by
  unfold thetaBoundarySegment1
  fun_prop

theorem contDiff_thetaBoundarySegment2 (H : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (thetaBoundarySegment2 H) := by
  unfold thetaBoundarySegment2
  fun_prop

theorem contDiff_thetaBoundarySegment3 (B H : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (thetaBoundarySegment3 B H) := by
  unfold thetaBoundarySegment3
  fun_prop

theorem contDiff_thetaBoundarySegment4 {B : ℝ} (hB : 0 < B) {n : WithTop ℕ∞} :
    ContDiff ℝ n (thetaBoundarySegment4 B) := by
  unfold thetaBoundarySegment4
  exact ((contDiff_thetaPaperCuspPoint hB).comp (by fun_prop)).sub contDiff_const

theorem contDiff_thetaBoundarySegment5 (B : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (thetaBoundarySegment5 B) := by
  unfold thetaBoundarySegment5
  exact (contDiff_circleMap 0 1).comp (by fun_prop)

theorem contDiff_thetaBoundarySegment6 {B : ℝ} (hB : 0 < B) {n : WithTop ℕ∞} :
    ContDiff ℝ n (thetaBoundarySegment6 B) := by
  unfold thetaBoundarySegment6
  exact (contDiff_thetaPaperCuspPoint hB).comp (by fun_prop)

/-- A corner-free interval in `[0,6]` lies in one of the six smooth pieces. -/
theorem subset_thetaBoundary_piece_of_disjoint_corners {c d : ℝ}
    (hcd : Icc c d ⊆ Icc (0 : ℝ) 6)
    (hdis : Disjoint (thetaBoundaryCorners : Set ℝ) (Ioo c d)) :
    Icc c d ⊆ Icc (0 : ℝ) 1 ∨
      Icc c d ⊆ Icc (1 : ℝ) 2 ∨
      Icc c d ⊆ Icc (2 : ℝ) 3 ∨
      Icc c d ⊆ Icc (3 : ℝ) 4 ∨
      Icc c d ⊆ Icc (4 : ℝ) 5 ∨
      Icc c d ⊆ Icc (5 : ℝ) 6 := by
  have hbp : ∀ m : ℝ, m ∈ thetaBoundaryCorners → m ∉ Ioo c d := fun m hm =>
    Set.disjoint_left.mp hdis (Finset.mem_coe.mpr hm)
  rcases le_or_gt d 1 with hd1 | hd1
  · exact Or.inl fun x hx => ⟨(hcd hx).1, hx.2.trans hd1⟩
  · have hc1 : 1 ≤ c := le_of_not_gt fun hc => hbp 1 (by simp) ⟨hc, hd1⟩
    rcases le_or_gt d 2 with hd2 | hd2
    · exact Or.inr (Or.inl fun x hx => ⟨hc1.trans hx.1, hx.2.trans hd2⟩)
    · have hc2 : 2 ≤ c := le_of_not_gt fun hc => hbp 2 (by simp) ⟨hc, hd2⟩
      rcases le_or_gt d 3 with hd3 | hd3
      · exact Or.inr (Or.inr (Or.inl fun x hx => ⟨hc2.trans hx.1, hx.2.trans hd3⟩))
      · have hc3 : 3 ≤ c := le_of_not_gt fun hc => hbp 3 (by simp) ⟨hc, hd3⟩
        rcases le_or_gt d 4 with hd4 | hd4
        · exact Or.inr (Or.inr (Or.inr (Or.inl fun x hx =>
            ⟨hc3.trans hx.1, hx.2.trans hd4⟩)))
        · have hc4 : 4 ≤ c := le_of_not_gt fun hc => hbp 4 (by simp) ⟨hc, hd4⟩
          rcases le_or_gt d 5 with hd5 | hd5
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun x hx =>
              ⟨hc4.trans hx.1, hx.2.trans hd5⟩))))
          · have hc5 : 5 ≤ c := le_of_not_gt fun hc => hbp 5 (by simp) ⟨hc, hd5⟩
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun x hx =>
              ⟨hc5.trans hx.1, (hcd hx).2⟩))))

/-- Smoothness on every corner-free closed subinterval. -/
theorem contDiffOn_thetaBoundary {B H c d : ℝ} (hB : 0 < B)
    (hcd : Icc c d ⊆ Icc (0 : ℝ) 6)
    (hdis : Disjoint (thetaBoundaryCorners : Set ℝ) (Ioo c d)) :
    ContDiffOn ℝ n (thetaBoundary B H) (Icc c d) := by
  rcases subset_thetaBoundary_piece_of_disjoint_corners hcd hdis with h | h | h | h | h | h
  · exact (contDiff_thetaBoundarySegment1 B H).contDiffOn.congr
      (eqOn_thetaBoundarySegment1 B H) |>.mono h
  · exact (contDiff_thetaBoundarySegment2 H).contDiffOn.congr
      (eqOn_thetaBoundarySegment2 B H) |>.mono h
  · exact (contDiff_thetaBoundarySegment3 B H).contDiffOn.congr
      (eqOn_thetaBoundarySegment3 B H) |>.mono h
  · exact (contDiff_thetaBoundarySegment4 hB).contDiffOn.congr
      (eqOn_thetaBoundarySegment4 B H) |>.mono h
  · exact (contDiff_thetaBoundarySegment5 B).contDiffOn.congr
      (eqOn_thetaBoundarySegment5 B H hB) |>.mono h
  · exact (contDiff_thetaBoundarySegment6 hB).contDiffOn.congr
      (eqOn_thetaBoundarySegment6 B H hB) |>.mono h

/-- Derivative of the paper cusp chart along its real coordinate. -/
theorem hasDerivAt_thetaPaperCuspPoint {B x : ℝ} (hB : 0 < B) :
    HasDerivAt (thetaPaperCuspPoint B) (thetaPaperCuspVelocity B x) x := by
  have hd : HasDerivAt (fun y : ℝ => (y : ℂ) + (B : ℂ) * Complex.I) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp.add_const ((B : ℂ) * Complex.I)
  have hinv := hd.inv (thetaCuspDenom_ne_zero hB x)
  have hout := hinv.const_sub (1 : ℂ)
  change HasDerivAt (fun y : ℝ =>
    1 - ((y : ℂ) + (B : ℂ) * Complex.I)⁻¹) (thetaPaperCuspVelocity B x) x
  simpa [thetaPaperCuspVelocity, div_eq_mul_inv, pow_two] using hout

theorem hasDerivAt_thetaBoundarySegment1 (B H t : ℝ) :
    HasDerivAt (thetaBoundarySegment1 B H)
      (((1 : ℂ) + H * Complex.I) - ((1 : ℂ) + B⁻¹ * Complex.I)) t := by
  change HasDerivAt
    (AffineMap.lineMap ((1 : ℂ) + B⁻¹ * Complex.I) ((1 : ℂ) + H * Complex.I)) _ t
  exact AffineMap.hasDerivAt_lineMap

theorem hasDerivAt_thetaBoundarySegment2 (H t : ℝ) :
    HasDerivAt (thetaBoundarySegment2 H)
      (((-1 : ℂ) + H * Complex.I) - ((1 : ℂ) + H * Complex.I)) t := by
  have hinner : HasDerivAt (fun s : ℝ => s - 1) 1 t := by
    simpa using (hasDerivAt_id t).sub_const 1
  have hcomp := ((AffineMap.hasDerivAt_lineMap
    (a := (1 : ℂ) + H * Complex.I) (b := (-1 : ℂ) + H * Complex.I)
    (x := t - 1)).hasFDerivAt.comp t hinner.hasFDerivAt).hasDerivAt
  change HasDerivAt
    (AffineMap.lineMap ((1 : ℂ) + H * Complex.I) ((-1 : ℂ) + H * Complex.I) ∘
      fun s : ℝ => s - 1) _ t
  exact hcomp.congr_deriv (by
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply])

theorem hasDerivAt_thetaBoundarySegment3 (B H t : ℝ) :
    HasDerivAt (thetaBoundarySegment3 B H)
      (((-1 : ℂ) + B⁻¹ * Complex.I) - ((-1 : ℂ) + H * Complex.I)) t := by
  have hinner : HasDerivAt (fun s : ℝ => s - 2) 1 t := by
    simpa using (hasDerivAt_id t).sub_const 2
  have hcomp := ((AffineMap.hasDerivAt_lineMap
    (a := (-1 : ℂ) + H * Complex.I) (b := (-1 : ℂ) + B⁻¹ * Complex.I)
    (x := t - 2)).hasFDerivAt.comp t hinner.hasFDerivAt).hasDerivAt
  change HasDerivAt
    (AffineMap.lineMap ((-1 : ℂ) + H * Complex.I) ((-1 : ℂ) + B⁻¹ * Complex.I) ∘
      fun s : ℝ => s - 2) _ t
  exact hcomp.congr_deriv (by
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply])

theorem hasDerivAt_thetaBoundarySegment4 {B : ℝ} (hB : 0 < B) (t : ℝ) :
    HasDerivAt (thetaBoundarySegment4 B)
      (((-1 / 2 : ℝ) : ℂ) * thetaPaperCuspVelocity B ((3 - t) / 2)) t := by
  have hinner : HasDerivAt (fun s : ℝ => (3 - s) / 2) (-1 / 2 : ℝ) t :=
    ((hasDerivAt_id t).const_sub 3).div_const 2
  have hcomp := ((hasDerivAt_thetaPaperCuspPoint hB
    (x := (3 - t) / 2)).hasFDerivAt.comp t hinner.hasFDerivAt).hasDerivAt
  change HasDerivAt (fun s : ℝ =>
    thetaPaperCuspPoint B ((3 - s) / 2) - 2) _ t
  exact (hcomp.sub_const 2).congr_deriv (by
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply])

theorem hasDerivAt_thetaBoundarySegment5 (B t : ℝ) :
    HasDerivAt (thetaBoundarySegment5 B)
      (((2 * thetaCuspCutAngle B - Real.pi : ℝ) : ℂ) *
        (thetaBoundarySegment5 B t * Complex.I)) t := by
  let angle : ℝ → ℝ := fun s =>
    (Real.pi - thetaCuspCutAngle B) +
      (s - 4) * (2 * thetaCuspCutAngle B - Real.pi)
  have hangle : HasDerivAt angle (2 * thetaCuspCutAngle B - Real.pi) t := by
    simpa [angle] using (((hasDerivAt_id t).sub_const 4).mul_const
      (2 * thetaCuspCutAngle B - Real.pi)).const_add
        (Real.pi - thetaCuspCutAngle B)
  have hcomp := ((hasDerivAt_circleMap 0 1
    (angle t)).hasFDerivAt.comp t hangle.hasFDerivAt).hasDerivAt
  change HasDerivAt (circleMap 0 1 ∘ angle) _ t
  simpa [thetaBoundarySegment5, angle, one_apply_eq_self] using hcomp

theorem hasDerivAt_thetaBoundarySegment6 {B : ℝ} (hB : 0 < B) (t : ℝ) :
    HasDerivAt (thetaBoundarySegment6 B)
      (((-1 / 2 : ℝ) : ℂ) * thetaPaperCuspVelocity B ((6 - t) / 2)) t := by
  have hinner : HasDerivAt (fun s : ℝ => (6 - s) / 2) (-1 / 2 : ℝ) t :=
    ((hasDerivAt_id t).const_sub 6).div_const 2
  have hcomp := ((hasDerivAt_thetaPaperCuspPoint hB
    (x := (6 - t) / 2)).hasFDerivAt.comp t hinner.hasFDerivAt).hasDerivAt
  change HasDerivAt (fun s : ℝ => thetaPaperCuspPoint B ((6 - s) / 2)) _ t
  exact hcomp.congr_deriv (by
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply])

/-- The cut angle is strictly below `π/2` once the cusp height is strictly above `1/2`. -/
theorem two_mul_thetaCuspCutAngle_lt_pi {B : ℝ} (hB : 1 / 2 < B) :
    2 * thetaCuspCutAngle B < Real.pi := by
  have hBpos : 0 < B := by linarith
  have hq : 1 / (2 * B) < (1 : ℝ) := by
    rw [div_lt_one (by positivity : 0 < 2 * B)]
    linarith
  have hatan := Real.arctan_strictMono hq
  rw [Real.arctan_one] at hatan
  unfold thetaCuspCutAngle
  linarith

private theorem thetaBoundarySegment1_deriv_ne_zero {B H : ℝ} (hBH : B⁻¹ < H) :
    (((1 : ℂ) + H * Complex.I) - ((1 : ℂ) + B⁻¹ * Complex.I)) ≠ 0 := by
  intro hzero
  have him : H - B⁻¹ = 0 := by simpa using congrArg Complex.im hzero
  exact (sub_ne_zero.mpr hBH.ne') him

private theorem thetaBoundarySegment3_deriv_ne_zero {B H : ℝ} (hBH : B⁻¹ < H) :
    (((-1 : ℂ) + B⁻¹ * Complex.I) - ((-1 : ℂ) + H * Complex.I)) ≠ 0 := by
  intro hzero
  have him : B⁻¹ - H = 0 := by simpa using congrArg Complex.im hzero
  exact (sub_ne_zero.mpr hBH.ne) him

private theorem thetaCuspSegment_deriv_ne_zero {B x : ℝ} (hB : 0 < B) :
    (((-1 / 2 : ℝ) : ℂ) * thetaPaperCuspVelocity B x) ≠ 0 := by
  exact mul_ne_zero (by norm_num)
    (show thetaPaperCuspVelocity B x ≠ 0 by
      unfold thetaPaperCuspVelocity
      exact mul_ne_zero (inv_ne_zero (thetaCuspDenom_ne_zero hB x))
        (inv_ne_zero (thetaCuspDenom_ne_zero hB x)))

private theorem thetaBoundarySegment5_deriv_ne_zero {B t : ℝ} (hB : 1 / 2 < B) :
    ((2 * thetaCuspCutAngle B - Real.pi : ℝ) : ℂ) *
        (thetaBoundarySegment5 B t * Complex.I) ≠ 0 := by
  refine mul_ne_zero ?_ (mul_ne_zero ?_ Complex.I_ne_zero)
  · exact Complex.ofReal_ne_zero.mpr
      (sub_ne_zero.mpr (two_mul_thetaCuspCutAngle_lt_pi hB).ne)
  · simpa [thetaBoundarySegment5] using
      (circleMap_ne_center (c := (0 : ℂ)) (R := (1 : ℝ)) (θ :=
        (Real.pi - thetaCuspCutAngle B) +
          (t - 4) * (2 * thetaCuspCutAngle B - Real.pi)) one_ne_zero)

/-- The six-piece theta boundary is a piecewise-`C¹` immersion. -/
theorem isPwC1ImmersionOn_thetaBoundary {B H : ℝ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) :
    TauCeti.Contour.IsPwC1ImmersionOn (thetaBoundary B H) 0 6 := by
  have hBpos : 0 < B := by linarith
  refine TauCeti.Contour.IsPwC1ImmersionOn.of_breakpoints
    (continuous_thetaBoundary hBpos).continuousOn thetaBoundaryCorners ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, mem_thetaBoundaryCorners] at hx
    rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 6),
      max_eq_right (by norm_num : (0 : ℝ) ≤ 6)]
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  · intro c d hcd hsub hdis
    have hsub' : Icc c d ⊆ Icc (0 : ℝ) 6 := by
      rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)] at hsub
    refine ⟨contDiffOn_thetaBoundary hBpos hsub' hdis, fun t ht => ?_⟩
    have huniq : UniqueDiffWithinAt ℝ (Icc c d) t := uniqueDiffOn_Icc hcd t ht
    rcases subset_thetaBoundary_piece_of_disjoint_corners hsub' hdis with
      h | h | h | h | h | h
    · rw [derivWithin_congr (fun s hs => eqOn_thetaBoundarySegment1 B H (h hs))
          (eqOn_thetaBoundarySegment1 B H (h ht)),
        (hasDerivAt_thetaBoundarySegment1 B H t).hasDerivWithinAt.derivWithin huniq]
      exact thetaBoundarySegment1_deriv_ne_zero hBH
    · rw [derivWithin_congr (fun s hs => eqOn_thetaBoundarySegment2 B H (h hs))
          (eqOn_thetaBoundarySegment2 B H (h ht)),
        (hasDerivAt_thetaBoundarySegment2 H t).hasDerivWithinAt.derivWithin huniq]
      norm_num
    · rw [derivWithin_congr (fun s hs => eqOn_thetaBoundarySegment3 B H (h hs))
          (eqOn_thetaBoundarySegment3 B H (h ht)),
        (hasDerivAt_thetaBoundarySegment3 B H t).hasDerivWithinAt.derivWithin huniq]
      exact thetaBoundarySegment3_deriv_ne_zero hBH
    · rw [derivWithin_congr (fun s hs => eqOn_thetaBoundarySegment4 B H (h hs))
          (eqOn_thetaBoundarySegment4 B H (h ht)),
        (hasDerivAt_thetaBoundarySegment4 hBpos t).hasDerivWithinAt.derivWithin huniq]
      exact thetaCuspSegment_deriv_ne_zero hBpos
    · rw [derivWithin_congr (fun s hs => eqOn_thetaBoundarySegment5 B H hBpos (h hs))
          (eqOn_thetaBoundarySegment5 B H hBpos (h ht)),
        (hasDerivAt_thetaBoundarySegment5 B t).hasDerivWithinAt.derivWithin huniq]
      exact thetaBoundarySegment5_deriv_ne_zero hB
    · rw [derivWithin_congr (fun s hs => eqOn_thetaBoundarySegment6 B H hBpos (h hs))
          (eqOn_thetaBoundarySegment6 B H hBpos (h ht)),
        (hasDerivAt_thetaBoundarySegment6 hBpos t).hasDerivWithinAt.derivWithin huniq]
      exact thetaCuspSegment_deriv_ne_zero hBpos

/-! ## Upper-half-plane containment -/

/-- Every point of a positive-height paper cusp horocycle lies strictly above the real axis. -/
theorem thetaPaperCuspPoint_im_pos {B x : ℝ} (hB : 0 < B) :
    0 < (thetaPaperCuspPoint B x).im := by
  rw [thetaPaperCuspPoint, Complex.sub_im, Complex.one_im, Complex.inv_im]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, zero_mul, mul_one, add_zero, zero_sub, neg_div, neg_neg]
  exact div_pos (by simpa using hB)
    (Complex.normSq_pos.mpr (thetaCuspDenom_ne_zero hB x))

/-- The cusp cut angle is strictly positive at every positive height. -/
theorem thetaCuspCutAngle_pos {B : ℝ} (hB : 0 < B) :
    0 < thetaCuspCutAngle B := by
  unfold thetaCuspCutAngle
  exact mul_pos (by norm_num) (Real.arctan_pos.mpr (by positivity))

private theorem thetaBoundarySegment1_im_pos {B H t : ℝ}
    (hB : 0 < B) (hBH : B⁻¹ < H) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (thetaBoundarySegment1 B H t).im := by
  rw [thetaBoundarySegment1, AffineMap.lineMap_apply_module]
  simp only [Complex.add_im, Complex.real_smul, Complex.one_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, zero_mul,
    add_zero]
  have hBinv : 0 < B⁻¹ := inv_pos.mpr hB
  have hH : 0 < H := hBinv.trans hBH
  nlinarith [ht.1, ht.2]

private theorem thetaBoundarySegment2_im_pos {H t : ℝ} (hH : 0 < H) :
    0 < (thetaBoundarySegment2 H t).im := by
  rw [thetaBoundarySegment2, AffineMap.lineMap_apply_module]
  simp only [Complex.add_im, Complex.real_smul, Complex.one_im, Complex.neg_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
    mul_one, zero_mul, add_zero]
  nlinarith

private theorem thetaBoundarySegment3_im_pos {B H t : ℝ}
    (hB : 0 < B) (hBH : B⁻¹ < H) (ht : t ∈ Icc (2 : ℝ) 3) :
    0 < (thetaBoundarySegment3 B H t).im := by
  rw [thetaBoundarySegment3, AffineMap.lineMap_apply_module]
  simp only [Complex.add_im, Complex.real_smul, Complex.neg_im, Complex.one_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
    mul_one, zero_mul, add_zero]
  have hBinv : 0 < B⁻¹ := inv_pos.mpr hB
  have hH : 0 < H := hBinv.trans hBH
  nlinarith [ht.1, ht.2]

private theorem thetaBoundarySegment4_im_pos {B t : ℝ} (hB : 0 < B) :
    0 < (thetaBoundarySegment4 B t).im := by
  simpa [thetaBoundarySegment4] using thetaPaperCuspPoint_im_pos (B := B) (x := (3 - t) / 2) hB

private theorem thetaBoundarySegment5_im_pos {B t : ℝ}
    (hB : 1 / 2 < B) (ht : t ∈ Icc (4 : ℝ) 5) :
    0 < (thetaBoundarySegment5 B t).im := by
  let a := thetaCuspCutAngle B
  let u := t - 4
  let phi := (Real.pi - a) + u * (2 * a - Real.pi)
  have hBpos : 0 < B := by linarith
  have ha0 : 0 < a := thetaCuspCutAngle_pos hBpos
  have h2a : 2 * a < Real.pi := two_mul_thetaCuspCutAngle_lt_pi hB
  have hu : u ∈ Icc (0 : ℝ) 1 := by
    exact ⟨by dsimp [u]; linarith [ht.1], by dsimp [u]; linarith [ht.2]⟩
  have hphi0 : 0 < phi := by
    dsimp [phi]
    nlinarith [hu.1, hu.2]
  have hphipi : phi < Real.pi := by
    dsimp [phi]
    nlinarith [hu.1, hu.2]
  have hsin : 0 < Real.sin phi := Real.sin_pos_of_pos_of_lt_pi hphi0 hphipi
  rw [thetaBoundarySegment5]
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
  rw [Complex.exp_ofReal_mul_I_im]
  simpa [phi, a, u] using hsin

private theorem thetaBoundarySegment6_im_pos {B t : ℝ} (hB : 0 < B) :
    0 < (thetaBoundarySegment6 B t).im := by
  simpa [thetaBoundarySegment6] using thetaPaperCuspPoint_im_pos (B := B) (x := (6 - t) / 2) hB

/-- Every point of the completed contour lies in the complex upper half-plane. -/
theorem thetaBoundary_im_pos {B H t : ℝ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (ht : t ∈ uIcc (0 : ℝ) 6) :
    0 < (thetaBoundary B H t).im := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)] at ht
  have hBpos : 0 < B := by linarith
  have hH : 0 < H := (inv_pos.mpr hBpos).trans hBH
  rcases le_or_gt t 1 with h1 | h1
  · rw [thetaBoundary_of_le_one h1]
    exact thetaBoundarySegment1_im_pos hBpos hBH ⟨ht.1, h1⟩
  rcases le_or_gt t 2 with h2 | h2
  · rw [thetaBoundary_of_one_lt_of_le_two h1 h2]
    exact thetaBoundarySegment2_im_pos hH
  rcases le_or_gt t 3 with h3 | h3
  · rw [thetaBoundary_of_two_lt_of_le_three h2 h3]
    exact thetaBoundarySegment3_im_pos hBpos hBH ⟨h2.le, h3⟩
  rcases le_or_gt t 4 with h4 | h4
  · rw [thetaBoundary_of_three_lt_of_le_four h3 h4]
    exact thetaBoundarySegment4_im_pos hBpos
  rcases le_or_gt t 5 with h5 | h5
  · rw [thetaBoundary_of_four_lt_of_le_five h4 h5]
    exact thetaBoundarySegment5_im_pos hB ⟨h4.le, h5⟩
  · rw [thetaBoundary_of_five_lt h5]
    exact thetaBoundarySegment6_im_pos hBpos

theorem thetaBoundary_mem_upperHalfPlaneSet {B H t : ℝ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (ht : t ∈ uIcc (0 : ℝ) 6) :
    thetaBoundary B H t ∈ UpperHalfPlane.upperHalfPlaneSet := by
  change 0 < (thetaBoundary B H t).im
  exact thetaBoundary_im_pos hB hBH ht

/-! ## A compact straight-line contraction -/

/-- The compact sweep obtained by joining every contour point to its base point by a straight
segment.  It is the concrete filling used below to prove null-homology without reparametrizing the
piecewise-smooth raw curve as a bundled path. -/
def thetaBoundaryContractionSweep (B H : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ =>
      AffineMap.lineMap (thetaBoundary B H p.2) (thetaBoundary B H 0) p.1) ''
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 6)

/-- The contraction sweep is compact. -/
theorem isCompact_thetaBoundaryContractionSweep {B H : ℝ} (hB : 0 < B) :
    IsCompact (thetaBoundaryContractionSweep B H) := by
  apply (isCompact_Icc.prod isCompact_Icc).image
  have hgamma : Continuous (fun p : ℝ × ℝ => thetaBoundary B H p.2) :=
    (continuous_thetaBoundary hB).comp continuous_snd
  have hbase : Continuous (fun _p : ℝ × ℝ => thetaBoundary B H 0) := continuous_const
  exact hgamma.lineMap hbase continuous_fst

/-- Every contour point belongs to its straight-line contraction sweep. -/
theorem thetaBoundary_mem_contractionSweep {B H t : ℝ}
    (ht : t ∈ uIcc (0 : ℝ) 6) :
    thetaBoundary B H t ∈ thetaBoundaryContractionSweep B H := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)] at ht
  refine ⟨(0, t), ⟨by norm_num, ht⟩, ?_⟩
  simp [AffineMap.lineMap_apply]

/-- The entire affine contraction stays in the upper half-plane. -/
theorem thetaBoundaryContractionSweep_subset_upperHalfPlaneSet {B H : ℝ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) :
    thetaBoundaryContractionSweep B H ⊆ UpperHalfPlane.upperHalfPlaneSet := by
  rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
  have ht' : t ∈ uIcc (0 : ℝ) 6 := by
    simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)] using ht
  have hzero : (0 : ℝ) ∈ uIcc (0 : ℝ) 6 := left_mem_uIcc
  exact (convex_halfSpace_im_gt 0).lineMap_mem
    (thetaBoundary_mem_upperHalfPlaneSet hB hBH ht')
    (thetaBoundary_mem_upperHalfPlaneSet hB hBH hzero) hs

/-- Any open set containing the straight-line sweep is an ambient null-homology domain for the
raw six-piece contour. -/
theorem isNullHomologous_thetaBoundary_of_contractionSweep_subset {B H : ℝ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) {U : Set ℂ}
    (hsweep : thetaBoundaryContractionSweep B H ⊆ U) :
    TauCeti.Contour.IsNullHomologous (thetaBoundary B H) 0 6 U := by
  rw [TauCeti.Contour.isNullHomologous_iff]
  intro w hw
  let c : ℝ → ℂ := fun _ => thetaBoundary B H 0
  have hcurve := (isPwC1ImmersionOn_thetaBoundary hB hBH).isPiecewiseC1On
  have hconst : TauCeti.Contour.IsPiecewiseC1On c 0 6 :=
    TauCeti.Contour.IsPiecewiseC1On.of_contDiffOn contDiffOn_const
  have hseg : ∀ t ∈ uIcc (0 : ℝ) 6,
      w ∉ segment ℝ (thetaBoundary B H t) (c t) := by
    intro t ht hwseg
    apply hw
    apply hsweep
    rw [segment_eq_image_lineMap] at hwseg
    obtain ⟨s, hs, rfl⟩ := hwseg
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)] at ht
    exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩
  have hwind := hcurve.windingNumber_eq_of_notMem_segment hconst
    thetaBoundary_closed rfl hseg
  rw [TauCeti.Contour.windingNumber_const] at hwind
  exact hwind.symm

/-! ## Zero-free cusp and ceiling choices -/

/-- Above one fixed cusp parameter, every paper cusp horocycle is zero-free.  The quantified
threshold form lets later constructions enlarge the parameter to meet independent radius bounds. -/
theorem exists_B0_thetaPaperCuspPoint_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∃ B₀ : ℝ, 1 / 2 < B₀ ∧ ∀ B : ℝ, B₀ ≤ B →
      ∀ x : ℝ, thetaComplexRescaledFun f (thetaPaperCuspPoint B x) ≠ 0 := by
  obtain ⟨A, hA⟩ := exists_im_ge_thetaRescaledFun_sigmaOne_ne_zero
    f hf delta hkappa htheta hepsilon
  let B₀ : ℝ := max A 1
  have hB₀ : 1 / 2 < B₀ := lt_of_lt_of_le (by norm_num) (le_max_right A 1)
  refine ⟨B₀, hB₀, fun B hB x => ?_⟩
  have hBpos : 0 < B := hB₀.trans_le hB |>.trans' (by norm_num)
  let z : UpperHalfPlane :=
    ⟨(x : ℂ) + (B : ℂ) * Complex.I, by simpa using hBpos⟩
  have hzheight : A ≤ ((-1 : ℝ) +ᵥ z).im := by
    rw [UpperHalfPlane.vadd_im]
    simpa [z] using (le_max_left A 1).trans hB
  have hne := hA ((-1 : ℝ) +ᵥ z) hzheight
  rw [← sigmaOnePaper_smul] at hne
  have hpoint : thetaPaperCuspPoint B x = ((sigmaOnePaper • z : UpperHalfPlane) : ℂ) := by
    rw [sigmaOnePaper_apply]
    rfl
  rw [hpoint, thetaComplexRescaledFun_coe]
  exact hne

/-- At a sufficiently high paper cusp horocycle, the raw theta function has no zeros. -/
theorem exists_B_thetaPaperCuspPoint_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∃ B : ℝ, 1 / 2 < B ∧
      ∀ x : ℝ, thetaComplexRescaledFun f (thetaPaperCuspPoint B x) ≠ 0 := by
  obtain ⟨B₀, hB₀, hzero⟩ :=
    exists_B0_thetaPaperCuspPoint_ne_zero f hf delta hkappa htheta hepsilon
  exact ⟨B₀, hB₀, hzero B₀ le_rfl⟩

/-- Translation pairing transfers zero-freeness from the right paper cusp to the left one. -/
theorem thetaPaperCuspPoint_sub_two_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) {B : ℝ} (hB : 0 < B)
    (hright : ∀ x : ℝ,
      thetaComplexRescaledFun f (thetaPaperCuspPoint B x) ≠ 0) (x : ℝ) :
    thetaComplexRescaledFun f (thetaPaperCuspPoint B x - 2) ≠ 0 := by
  let z : UpperHalfPlane :=
    ⟨thetaPaperCuspPoint B x - 2, by simpa using thetaPaperCuspPoint_im_pos (B := B) (x := x) hB⟩
  intro hzero
  have hz0 : thetaRescaledFun f z = 0 := by
    rw [← thetaComplexRescaledFun_coe]
    exact hzero
  have htranslate := thetaRescaledFun_translate_two f z
  have htranslate0 : thetaRescaledFun f ((2 : ℝ) +ᵥ z) = 0 := by
    rw [htranslate, hz0, mul_zero]
  apply hright x
  rw [show thetaPaperCuspPoint B x = (((2 : ℝ) +ᵥ z : UpperHalfPlane) : ℂ) by
    rw [UpperHalfPlane.coe_vadd]
    push_cast
    change thetaPaperCuspPoint B x = 2 + (thetaPaperCuspPoint B x - 2)
    ring]
  rw [thetaComplexRescaledFun_coe]
  exact htranslate0

/-- The ceiling has constant imaginary coordinate. -/
@[simp]
theorem thetaBoundarySegment2_im (H t : ℝ) :
    (thetaBoundarySegment2 H t).im = H := by
  rw [thetaBoundarySegment2, AffineMap.lineMap_apply_module]
  simp only [Complex.add_im, Complex.real_smul, Complex.one_im, Complex.neg_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
    mul_one, zero_mul, add_zero]
  ring

/-- Above one fixed ceiling height, every horizontal ceiling is zero-free. -/
theorem exists_H0_thetaBoundarySegment2_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      ∀ t : ℝ, thetaComplexRescaledFun f (thetaBoundarySegment2 H t) ≠ 0 := by
  obtain ⟨A, hA⟩ := exists_im_ge_thetaRescaledFun_ne_zero f hf
  let H₀ : ℝ := max A 1
  have hH₀ : 0 < H₀ := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  refine ⟨H₀, hH₀, fun H hH t => ?_⟩
  have hHpos : 0 < H := hH₀.trans_le hH
  let z : UpperHalfPlane :=
    ⟨thetaBoundarySegment2 H t, by rw [thetaBoundarySegment2_im]; exact hHpos⟩
  have hzheight : A ≤ z.im := by
    change A ≤ (thetaBoundarySegment2 H t).im
    rw [thetaBoundarySegment2_im]
    exact (le_max_left A 1).trans hH
  have hz := hA z hzheight
  simpa only [← thetaComplexRescaledFun_coe] using hz

/-- Simultaneous sufficiently-large cusp and ceiling parameters.  All three truncating pieces
(the two cusp horocycles and the ceiling) are zero-free. -/
theorem exists_B_H_thetaBoundary_cusp_ceiling_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    ∃ B H : ℝ, 1 / 2 < B ∧ B⁻¹ < H ∧
      (∀ t : ℝ, thetaComplexRescaledFun f (thetaBoundarySegment4 B t) ≠ 0) ∧
      (∀ t : ℝ, thetaComplexRescaledFun f (thetaBoundarySegment6 B t) ≠ 0) ∧
      ∀ t : ℝ, thetaComplexRescaledFun f (thetaBoundarySegment2 H t) ≠ 0 := by
  obtain ⟨B, hB, hright⟩ :=
    exists_B_thetaPaperCuspPoint_ne_zero f hf delta hkappa htheta hepsilon
  obtain ⟨A, hA⟩ := exists_im_ge_thetaRescaledFun_ne_zero f hf
  let H : ℝ := max A (B⁻¹ + 1)
  have hBH : B⁻¹ < H := lt_of_lt_of_le (lt_add_one _) (le_max_right A (B⁻¹ + 1))
  have hBpos : 0 < B := by linarith
  have hHpos : 0 < H := (inv_pos.mpr hBpos).trans hBH
  refine ⟨B, H, hB, hBH, ?_, ?_, ?_⟩
  · intro t
    simpa [thetaBoundarySegment4] using
      thetaPaperCuspPoint_sub_two_ne_zero f hBpos hright ((3 - t) / 2)
  · intro t
    simpa [thetaBoundarySegment6] using hright ((6 - t) / 2)
  · intro t
    let z : UpperHalfPlane :=
      ⟨thetaBoundarySegment2 H t, by rw [thetaBoundarySegment2_im]; exact hHpos⟩
    have hzheight : A ≤ z.im := by
      change A ≤ (thetaBoundarySegment2 H t).im
      rw [thetaBoundarySegment2_im]
      exact le_max_left A (B⁻¹ + 1)
    have hz := hA z hzheight
    simpa only [← thetaComplexRescaledFun_coe] using hz

/-- Simultaneous zero-free truncation parameters can be chosen above any prescribed lower bounds.
The ceiling is also chosen strictly above `1`. -/
theorem exists_B_H_ge_thetaBoundary_cusp_ceiling_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (Bmin Hmin : ℝ) :
    ∃ B H : ℝ, Bmin ≤ B ∧ Hmin ≤ H ∧ 1 / 2 < B ∧ 1 < H ∧ B⁻¹ < H ∧
      (∀ t : ℝ, thetaComplexRescaledFun f (thetaBoundarySegment4 B t) ≠ 0) ∧
      (∀ t : ℝ, thetaComplexRescaledFun f (thetaBoundarySegment6 B t) ≠ 0) ∧
      ∀ t : ℝ, thetaComplexRescaledFun f (thetaBoundarySegment2 H t) ≠ 0 := by
  obtain ⟨B₀, hB₀, hcusp⟩ :=
    exists_B0_thetaPaperCuspPoint_ne_zero f hf delta hkappa htheta hepsilon
  obtain ⟨H₀, _hH₀, hceiling⟩ := exists_H0_thetaBoundarySegment2_ne_zero f hf
  let B : ℝ := max B₀ Bmin
  let H : ℝ := max (max H₀ Hmin) (max 2 (B⁻¹ + 1))
  have hB₀B : B₀ ≤ B := le_max_left _ _
  have hBminB : Bmin ≤ B := le_max_right _ _
  have hB : 1 / 2 < B := hB₀.trans_le hB₀B
  have hBpos : 0 < B := by linarith
  have hH₀H : H₀ ≤ H :=
    (le_max_left H₀ Hmin).trans (le_max_left (max H₀ Hmin) (max 2 (B⁻¹ + 1)))
  have hHminH : Hmin ≤ H :=
    (le_max_right H₀ Hmin).trans (le_max_left (max H₀ Hmin) (max 2 (B⁻¹ + 1)))
  have htwoH : 2 ≤ H :=
    (le_max_left 2 (B⁻¹ + 1)).trans (le_max_right (max H₀ Hmin) (max 2 (B⁻¹ + 1)))
  have hinvH : B⁻¹ + 1 ≤ H :=
    (le_max_right 2 (B⁻¹ + 1)).trans
      (le_max_right (max H₀ Hmin) (max 2 (B⁻¹ + 1)))
  have hright := hcusp B hB₀B
  refine ⟨B, H, hBminB, hHminH, hB, by linarith, by linarith, ?_, ?_, ?_⟩
  · intro t
    simpa [thetaBoundarySegment4] using
      thetaPaperCuspPoint_sub_two_ne_zero f hBpos hright ((3 - t) / 2)
  · intro t
    simpa [thetaBoundarySegment6] using hright ((6 - t) / 2)
  · exact hceiling H hH₀H

/-! ## A finite argument-principle package -/

/-- The integer order used in the theta argument-principle sum.  On the upper half-plane this is
the genuine finite analytic order; the fallback branch is irrelevant to the chosen ambient set. -/
def thetaArgumentPrincipleOrder
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) (z : ℂ) : ℤ :=
  if hz : 0 < z.im then (thetaInteriorOrder f hf ⟨z, hz⟩ : ℤ) else 0

/-- All geometric and analytic data required by Tau Ceti's principal-value argument principle for
one sufficiently truncated theta contour. -/
structure ThetaBoundaryArgumentPrincipleData
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0) where
  /-- Cusp-one truncation parameter. -/
  B : ℝ
  /-- Height of the horizontal ceiling. -/
  H : ℝ
  hB : 1 / 2 < B
  hH : 1 < H
  hBH : B⁻¹ < H
  /-- Bounded open upper-half-plane neighbourhood in which the contour is null-homologous. -/
  U : Set ℂ
  /-- Finite zero set used by the generalized argument principle. -/
  zeros : Finset ℂ
  isOpen_U : IsOpen U
  U_subset_upperHalfPlaneSet : U ⊆ UpperHalfPlane.upperHalfPlaneSet
  boundary_mem_U : ∀ t ∈ uIcc (0 : ℝ) 6, thetaBoundary B H t ∈ U
  immersion : TauCeti.Contour.IsPwC1ImmersionOn (thetaBoundary B H) 0 6
  closed : thetaBoundary B H 0 = thetaBoundary B H 6
  cuspLeft_ne_zero :
    ∀ t : ℝ, thetaComplexRescaledFun f (thetaBoundarySegment4 B t) ≠ 0
  cuspRight_ne_zero :
    ∀ t : ℝ, thetaComplexRescaledFun f (thetaBoundarySegment6 B t) ≠ 0
  ceiling_ne_zero :
    ∀ t : ℝ, thetaComplexRescaledFun f (thetaBoundarySegment2 H t) ≠ 0
  nullHomologous :
    TauCeti.Contour.IsNullHomologous (thetaBoundary B H) 0 6 U
  base_not_mem : thetaBoundary B H 0 ∉ (zeros : Set ℂ)
  zero_mem_of_mem_U : ∀ z ∈ U, thetaComplexRescaledFun f z = 0 → z ∈ zeros
  closedInteriorZero_mem : ∀ z ∈ thetaClosedInteriorZeroSet f, z ∈ zeros
  offZeros : ∀ z ∈ U, z ∉ zeros →
    AnalyticAt ℂ (thetaComplexRescaledFun f) z ∧ thetaComplexRescaledFun f z ≠ 0
  meromorphicAt : ∀ s ∈ zeros, s ∈ U →
    MeromorphicAt (thetaComplexRescaledFun f) s
  order_eq : ∀ s ∈ zeros, s ∈ U →
    meromorphicOrderAt (thetaComplexRescaledFun f) s =
      (thetaArgumentPrincipleOrder f hf s : WithTop ℤ)

namespace ThetaBoundaryArgumentPrincipleData

/-- Every zero with nonzero contour weight is in the finite argument-principle set. -/
theorem zero_mem_of_windingNumber_ne_zero
    {kappa theta : ℝ} {epsilon : ℂ}
    {f : AutomorphicSeries kappa theta epsilon} {hf : f ≠ 0}
    (d : ThetaBoundaryArgumentPrincipleData f hf) {z : ℂ}
    (hz : thetaComplexRescaledFun f z = 0)
    (hwind : TauCeti.Contour.windingNumber (thetaBoundary d.B d.H) 0 6 z ≠ 0) :
    z ∈ d.zeros := by
  apply d.zero_mem_of_mem_U z
  · by_contra hzU
    exact hwind (d.nullHomologous z hzU)
  · exact hz

end ThetaBoundaryArgumentPrincipleData

/-- Argument-principle data can be chosen above arbitrary cusp and ceiling lower bounds.  The
finite set contains every zero in the ambient neighbourhood and every zero represented in the
closed theta fundamental region. -/
theorem exists_thetaBoundaryArgumentPrincipleData_ge
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta))
    (Bmin Hmin : ℝ) :
    ∃ d : ThetaBoundaryArgumentPrincipleData f hf,
      Bmin ≤ d.B ∧ Hmin ≤ d.H := by
  classical
  obtain ⟨B, H, hBmin, hHmin, hB, hH, hBH, hcuspLeft, hcuspRight, hceiling⟩ :=
    exists_B_H_ge_thetaBoundary_cusp_ceiling_ne_zero
      f hf delta hkappa htheta hepsilon Bmin Hmin
  let sweep : Set ℂ := thetaBoundaryContractionSweep B H
  let seed : Set ℂ := sweep ∪ thetaClosedInteriorZeroSet f
  have hsweepCompact : IsCompact sweep := by
    exact isCompact_thetaBoundaryContractionSweep (by linarith)
  have hclosedZeroFinite : (thetaClosedInteriorZeroSet f).Finite :=
    finite_thetaClosedInteriorZeroSet f hf delta hkappa htheta hepsilon
  have hseedCompact : IsCompact seed := by
    exact hsweepCompact.union hclosedZeroFinite.isCompact
  have hseedUpper : seed ⊆ UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    rcases hz with hz | hz
    · exact thetaBoundaryContractionSweep_subset_upperHalfPlaneSet hB hBH hz
    · exact hz.1
  obtain ⟨r, hr, hrUpper⟩ := hseedCompact.exists_cthickening_subset_open
    UpperHalfPlane.isOpen_upperHalfPlaneSet hseedUpper
  let U : Set ℂ := Metric.thickening r seed
  let K : Set ℂ := Metric.cthickening r seed
  have hUOpen : IsOpen U := Metric.isOpen_thickening
  have hKCompact : IsCompact K := hseedCompact.cthickening
  have hUK : U ⊆ K := Metric.thickening_subset_cthickening r seed
  have hKUpper : K ⊆ UpperHalfPlane.upperHalfPlaneSet := hrUpper
  have hseedU : seed ⊆ U := Metric.self_subset_thickening hr seed
  have hzeroFinite :
      {z | z ∈ K ∧ thetaComplexRescaledFun f z = 0}.Finite :=
    finite_zeroSet_on_compact f hf hKCompact hKUpper
  let S : Finset ℂ := hzeroFinite.toFinset
  have hmemS (z : ℂ) :
      z ∈ S ↔ z ∈ K ∧ thetaComplexRescaledFun f z = 0 := by
    simp [S]
  have hboundaryU : ∀ t ∈ uIcc (0 : ℝ) 6, thetaBoundary B H t ∈ U := by
    intro t ht
    apply hseedU
    exact Or.inl (thetaBoundary_mem_contractionSweep ht)
  have hnull : TauCeti.Contour.IsNullHomologous (thetaBoundary B H) 0 6 U :=
    isNullHomologous_thetaBoundary_of_contractionSweep_subset hB hBH fun z hz =>
      hseedU (Or.inl hz)
  have hbase : thetaBoundary B H 0 ∉ (S : Set ℂ) := by
    intro hzS
    have hzero : thetaComplexRescaledFun f (thetaBoundary B H 0) = 0 :=
      (hmemS _).mp hzS |>.2
    apply hcuspRight 6
    simpa [thetaBoundarySegment6] using hzero
  have hzeroMemU : ∀ z ∈ U, thetaComplexRescaledFun f z = 0 → z ∈ S := by
    intro z hzU hzzero
    exact (hmemS z).mpr ⟨hUK hzU, hzzero⟩
  have hclosedZeroMem : ∀ z ∈ thetaClosedInteriorZeroSet f, z ∈ S := by
    intro z hz
    apply hzeroMemU z
    · exact hseedU (Or.inr hz)
    · exact hz.2.2.2
  have hoff : ∀ z ∈ U, z ∉ S →
      AnalyticAt ℂ (thetaComplexRescaledFun f) z ∧
        thetaComplexRescaledFun f z ≠ 0 := by
    intro z hzU hzS
    have hzUpper := hKUpper (hUK hzU)
    refine ⟨analyticOnNhd_thetaComplexRescaledFun f z hzUpper, ?_⟩
    intro hzzero
    exact hzS (hzeroMemU z hzU hzzero)
  have hmero : ∀ s ∈ S, s ∈ U →
      MeromorphicAt (thetaComplexRescaledFun f) s := by
    intro s _hsS hsU
    exact (analyticOnNhd_thetaComplexRescaledFun f s (hKUpper (hUK hsU))).meromorphicAt
  have hord : ∀ s ∈ S, s ∈ U →
      meromorphicOrderAt (thetaComplexRescaledFun f) s =
        (thetaArgumentPrincipleOrder f hf s : WithTop ℤ) := by
    intro s _hsS hsU
    have hsUpper := hKUpper (hUK hsU)
    have hsAnalytic := analyticOnNhd_thetaComplexRescaledFun f s hsUpper
    rw [hsAnalytic.meromorphicOrderAt_eq]
    rw [← natCast_thetaInteriorOrder f hf ⟨s, hsUpper⟩]
    have hspos : 0 < s.im := hsUpper
    simp [thetaArgumentPrincipleOrder, hspos]
  let d : ThetaBoundaryArgumentPrincipleData f hf :=
    { B := B
      H := H
      hB := hB
      hH := hH
      hBH := hBH
      U := U
      zeros := S
      isOpen_U := hUOpen
      U_subset_upperHalfPlaneSet := fun z hz => hKUpper (hUK hz)
      boundary_mem_U := hboundaryU
      immersion := isPwC1ImmersionOn_thetaBoundary hB hBH
      closed := thetaBoundary_closed
      cuspLeft_ne_zero := hcuspLeft
      cuspRight_ne_zero := hcuspRight
      ceiling_ne_zero := hceiling
      nullHomologous := hnull
      base_not_mem := hbase
      zero_mem_of_mem_U := hzeroMemU
      closedInteriorZero_mem := hclosedZeroMem
      offZeros := hoff
      meromorphicAt := hmero
      order_eq := hord }
  exact ⟨d, hBmin, hHmin⟩

/-- A parameter-free existence form of the complete theta argument-principle package. -/
theorem exists_thetaBoundaryArgumentPrincipleData
    {kappa theta : ℝ} {epsilon : ℂ}
    (f : AutomorphicSeries kappa theta epsilon) (hf : f ≠ 0)
    (delta : ℝ) (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    (hepsilon : epsilon =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * delta)) :
    Nonempty (ThetaBoundaryArgumentPrincipleData f hf) := by
  obtain ⟨d, _hB, _hH⟩ := exists_thetaBoundaryArgumentPrincipleData_ge
    f hf delta hkappa htheta hepsilon 0 0
  exact ⟨d⟩

end

end MeyerProblem.Appendix
