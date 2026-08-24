import MeyerProblem.Appendix.ThetaWinding
import TauCeti.Analysis.Contour.LogDerivFTC

/-!
# Exact half-weights on the vertical sides of the theta contour

This module evaluates the generalized winding number of the actual six-piece theta contour at
ordinary points of either vertical side.  The proof uses a slit-plane logarithmic telescope with
the spatial excision synchronized to the affine vertical parameter.
-/

namespace MeyerProblem.Appendix

noncomputable section

open Complex Filter MeasureTheory Set Topology
open TauCeti.Contour

variable {B H s t epsilon : ℝ} {w : ℂ}

/-! ## A slit-plane telescope for the six-piece contour -/

private theorem theta_telescope_piece_of_slit_branch {a b : ℝ} {c : ℂ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hc : c ≠ 0) (hab : a ≤ b)
    (hsub : Icc a b ⊆ Icc (0 : ℝ) 6)
    (hslit : ∀ t ∈ Icc a b, (thetaBoundary B H t - w) * c ∈ Complex.slitPlane) :
    IntervalIntegrable
      (fun t ↦ deriv (fun s ↦ thetaBoundary B H s - w) t /
        (thetaBoundary B H t - w)) volume a b ∧
    ∫ t in a..b, deriv (fun s ↦ thetaBoundary B H s - w) t /
        (thetaBoundary B H t - w) =
      Complex.log ((thetaBoundary B H b - w) * c) -
        Complex.log ((thetaBoundary B H a - w) * c) := by
  have hne : ∀ t ∈ Icc a b, thetaBoundary B H t ≠ w := fun t ht heq ↦
    Complex.slitPlane_ne_zero (hslit t ht) (by rw [heq, sub_self, zero_mul])
  have hint : IntervalIntegrable
      (fun t ↦ (thetaBoundary B H t - w)⁻¹ * deriv (thetaBoundary B H) t) volume a b :=
    intervalIntegrable_inv_sub_mul_deriv
      (continuous_thetaBoundary (show 0 < B by linarith)).continuousOn
      (fun t ht ↦ hne t (by rwa [uIcc_of_le hab] at ht))
      (((isPwC1ImmersionOn_thetaBoundary hB hBH).isPiecewiseC1On
          |>.intervalIntegrable_deriv).mono_set
        (by rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]; exact hsub))
  have hfun :
      (fun t ↦ deriv (fun s ↦ thetaBoundary B H s - w) t * c /
          ((thetaBoundary B H t - w) * c)) =
        fun t ↦ deriv (fun s ↦ thetaBoundary B H s - w) t /
          (thetaBoundary B H t - w) :=
    funext fun t ↦ mul_div_mul_right _ _ hc
  have hfun2 :
      (fun t ↦ deriv (fun s ↦ thetaBoundary B H s - w) t /
          (thetaBoundary B H t - w)) =
        fun t ↦ (thetaBoundary B H t - w)⁻¹ * deriv (thetaBoundary B H) t :=
    funext fun t ↦ by rw [deriv_sub_const, inv_mul_eq_div]
  obtain ⟨P, hP, hdiff⟩ :=
    (isPwC1ImmersionOn_thetaBoundary hB hBH).isPiecewiseC1On
      |>.exists_countable_differentiableAt
  have hdiff' : ∀ t ∈ Ioo (min a b) (max a b) \ P,
      HasDerivAt (fun s ↦ (thetaBoundary B H s - w) * c)
        (deriv (fun s ↦ thetaBoundary B H s - w) t * c) t := by
    intro t ht
    have ht06 : t ∈ Ioo (0 : ℝ) 6 := by
      rw [min_eq_left hab, max_eq_right hab] at ht
      have ha := hsub (left_mem_Icc.mpr hab)
      have hb := hsub (right_mem_Icc.mpr hab)
      exact ⟨ha.1.trans_lt ht.1.1, ht.1.2.trans_le hb.2⟩
    have hd := hdiff t ⟨by simpa using ht06, ht.2⟩
    simpa only [deriv_sub_const] using
      (hd.hasDerivAt.sub_const w).mul_const c
  have hmain := integral_deriv_div_eq_log_sub_log
    (f := fun s ↦ (thetaBoundary B H s - w) * c)
    (f' := fun t ↦ deriv (fun s ↦ thetaBoundary B H s - w) t * c)
    hP
    ((((continuous_thetaBoundary (show 0 < B by linarith)).sub continuous_const).mul
      continuous_const).continuousOn)
    hdiff' (fun t ht ↦ hslit t (by rwa [uIcc_of_le hab] at ht))
    (by rw [hfun, hfun2]; exact hint)
  rw [hfun] at hmain
  exact ⟨by rw [hfun2]; exact hint, hmain⟩

private theorem theta_truncated_integral_spec_of_slit_branch
    {t₀ delta : ℝ} {c : ℂ}
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hc : c ≠ 0)
    (h0 : 0 ≤ t₀ - delta) (hdelta : 0 < delta) (h6 : t₀ + delta ≤ 6)
    (hslit : ∀ t ∈ Icc (0 : ℝ) 6, t ∉ Ioo (t₀ - delta) (t₀ + delta) →
      (thetaBoundary B H t - w) * c ∈ Complex.slitPlane)
    (hfar_left : ∀ s ∈ Ioo (0 : ℝ) (t₀ - delta),
      epsilon < ‖thetaBoundary B H s - w‖)
    (hfar_right : ∀ s ∈ Ioo (t₀ + delta) (6 : ℝ),
      epsilon < ‖thetaBoundary B H s - w‖)
    (hnear : ∀ s ∈ Icc (t₀ - delta) (t₀ + delta),
      ‖thetaBoundary B H s - w‖ ≤ epsilon) :
    IntervalIntegrable (fun t ↦ if epsilon < ‖thetaBoundary B H t - w‖
        then (thetaBoundary B H t - w)⁻¹ * deriv (thetaBoundary B H) t else 0)
      volume 0 6 ∧
    ∫ t in (0 : ℝ)..6, (if epsilon < ‖thetaBoundary B H t - w‖
        then (thetaBoundary B H t - w)⁻¹ * deriv (thetaBoundary B H) t else 0) =
      Complex.log ((thetaBoundary B H (t₀ - delta) - w) * c) -
        Complex.log ((thetaBoundary B H (t₀ + delta) - w) * c) := by
  have hab2 : t₀ - delta ≤ t₀ + delta := by linarith
  obtain ⟨hiL, heL⟩ := theta_telescope_piece_of_slit_branch hB hBH hc h0
    (Icc_subset_Icc le_rfl (by linarith))
    (fun t ht ↦ hslit t ⟨ht.1, by linarith [ht.2]⟩
      (fun hmem ↦ absurd ht.2 (not_le.mpr hmem.1)))
  obtain ⟨hiR, heR⟩ := theta_telescope_piece_of_slit_branch hB hBH hc h6
    (Icc_subset_Icc (by linarith) le_rfl)
    (fun t ht ↦ hslit t ⟨by linarith [ht.1], ht.2⟩
      (fun hmem ↦ absurd ht.1 (not_le.mpr hmem.2)))
  have haeL := ae_logDeriv_sub_eq_truncated
    (γ := thetaBoundary B H) (z₀ := w) (ε := epsilon) h0 hfar_left
  have haeR := ae_logDeriv_sub_eq_truncated
    (γ := thetaBoundary B H) (z₀ := w) (ε := epsilon) h6 hfar_right
  obtain ⟨hiM, hM0⟩ :=
    intervalIntegrable_truncated_and_integral_truncated_eq_zero_of_norm_le
      (γ := thetaBoundary B H) (z₀ := w)
      (g := fun s ↦ (thetaBoundary B H s - w)⁻¹ * deriv (thetaBoundary B H) s)
      (Filter.Eventually.of_forall fun s hs ↦ hnear s
        (Ioc_subset_Icc_self (by rwa [uIoc_of_le hab2] at hs)))
  have hiL' := hiL.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr haeL)
  have hiR' := hiR.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr haeR)
  refine ⟨(hiL'.trans hiM).trans hiR', ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hiL'.trans hiM) hiR',
    ← intervalIntegral.integral_add_adjacent_intervals hiL' hiM, hM0, add_zero,
    ← intervalIntegral.integral_congr_ae haeL,
    ← intervalIntegral.integral_congr_ae haeR, heL, heR, thetaBoundary_closed]
  ring

/-! ## Geometry of the vertical crossings -/

private theorem thetaPaperCuspPoint_im_formula_halfWeights {B x : ℝ} (hB : 0 < B) :
    (thetaPaperCuspPoint B x).im = B / (x ^ 2 + B ^ 2) := by
  have hden : x ^ 2 + B ^ 2 ≠ 0 := by positivity
  rw [thetaPaperCuspPoint, Complex.sub_im, Complex.one_im, Complex.inv_im]
  simp [Complex.normSq_apply]
  field_simp [hden]

private theorem thetaPaperCuspPoint_im_le_inv_halfWeights {B x : ℝ} (hB : 0 < B) :
    (thetaPaperCuspPoint B x).im ≤ B⁻¹ := by
  have hden : 0 < x ^ 2 + B ^ 2 := by positivity
  rw [thetaPaperCuspPoint_im_formula_halfWeights hB, inv_eq_one_div]
  rw [div_le_div_iff₀ hden hB]
  nlinarith [sq_nonneg x]

private theorem thetaBoundary_sub_rightVertical {B H s : ℝ} {w : ℂ}
    (hre : w.re = 1) (hs : s ≤ 1) :
    thetaBoundary B H s - w =
      (((B⁻¹ - w.im) + s * (H - B⁻¹) : ℝ) : ℂ) * Complex.I := by
  rw [thetaBoundary_of_le_one hs]
  refine Complex.ext ?_ ?_ <;>
    norm_num [thetaBoundarySegment1, AffineMap.lineMap_apply, hre] <;> ring

private theorem thetaBoundary_sub_leftVertical {B H s : ℝ} {w : ℂ}
    (hre : w.re = -1) (hs : s ∈ Icc (2 : ℝ) 3) :
    thetaBoundary B H s - w =
      (((H - w.im) + (s - 2) * (B⁻¹ - H) : ℝ) : ℂ) * Complex.I := by
  rcases eq_or_lt_of_le hs.1 with rfl | h2
  · rw [thetaBoundary_of_one_lt_of_le_two (by norm_num) (by norm_num)]
    refine Complex.ext ?_ ?_ <;>
      simp [thetaBoundarySegment2, AffineMap.lineMap_apply, hre] <;> ring
  · rw [thetaBoundary_of_two_lt_of_le_three h2 hs.2]
    refine Complex.ext ?_ ?_ <;>
      norm_num [thetaBoundarySegment3, AffineMap.lineMap_apply, hre] <;> ring

private theorem theta_slit_branch_vertical_right
    (hB : 1 / 2 < B) (hre : w.re = 1) (ht : t ∈ Icc (0 : ℝ) 6)
    (hne : thetaBoundary B H t ≠ w) :
    (thetaBoundary B H t - w) * (-1) ∈ Complex.slitPlane := by
  have hre0 : 0 ≤ (w - thetaBoundary B H t).re := by
    rw [Complex.sub_re, hre]
    linarith [(abs_le.mp (abs_re_thetaBoundary_le_one (H := H) hB ht)).2]
  rw [mul_neg_one, neg_sub, Complex.mem_slitPlane_iff]
  rcases eq_or_ne (w - thetaBoundary B H t).im 0 with him0 | him0
  · rcases lt_or_eq_of_le hre0 with h | h
    · exact Or.inl h
    · refine absurd (sub_eq_zero.mp ?_).symm hne
      exact Complex.ext (by simpa using h.symm) (by simpa using him0)
  · exact Or.inr him0

private theorem theta_slit_branch_vertical_left
    (hB : 1 / 2 < B) (hre : w.re = -1) (ht : t ∈ Icc (0 : ℝ) 6)
    (hne : thetaBoundary B H t ≠ w) :
    thetaBoundary B H t - w ∈ Complex.slitPlane := by
  have hre0 : 0 ≤ (thetaBoundary B H t - w).re := by
    rw [Complex.sub_re, hre]
    linarith [(abs_le.mp (abs_re_thetaBoundary_le_one (H := H) hB ht)).1]
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_ne (thetaBoundary B H t - w).im 0 with him0 | him0
  · rcases lt_or_eq_of_le hre0 with h | h
    · exact Or.inl h
    · refine absurd (sub_eq_zero.mp ?_) hne
      exact Complex.ext (by simpa using h.symm) (by simpa using him0)
  · exact Or.inr him0

private theorem log_eps_I_sub_log_neg_eps_I (hepsilon : 0 < epsilon) :
    Complex.log ((epsilon : ℂ) * Complex.I) -
        Complex.log (((-epsilon : ℝ) : ℂ) * Complex.I) =
      (Real.pi : ℂ) * Complex.I := by
  rw [show (((-epsilon : ℝ) : ℂ) * Complex.I) =
      (epsilon : ℂ) * -Complex.I by push_cast; ring,
    Complex.log_ofReal_mul hepsilon Complex.I_ne_zero,
    Complex.log_ofReal_mul hepsilon (neg_ne_zero.mpr Complex.I_ne_zero),
    Complex.log_I, Complex.log_neg_I]
  ring

private theorem lt_norm_thetaBoundary_sub_right_of_one_le
    (hB : 1 / 2 < B) (hre : w.re = 1)
    (hepsilon_one : epsilon < 1) (hepsilon_arc : epsilon < ‖w‖ - 1)
    (hepsilon_top : epsilon < H - w.im)
    (hepsilon_bottom : epsilon < w.im - B⁻¹)
    (hs : s ∈ Icc (1 : ℝ) 6) :
    epsilon < ‖thetaBoundary B H s - w‖ := by
  have hBpos : 0 < B := by linarith
  rcases le_or_gt s 2 with h2 | h2
  · have him : (thetaBoundary B H s - w).im = H - w.im := by
      rw [Complex.sub_im, eqOn_thetaBoundarySegment2 B H ⟨hs.1, h2⟩,
        thetaBoundarySegment2_im]
    calc
      epsilon < H - w.im := hepsilon_top
      _ ≤ |(thetaBoundary B H s - w).im| := by rw [him]; exact le_abs_self _
      _ ≤ ‖thetaBoundary B H s - w‖ := Complex.abs_im_le_norm _
  rcases le_or_gt s 3 with h3 | h3
  · have hre' : (thetaBoundary B H s - w).re = -2 := by
      rw [Complex.sub_re, eqOn_thetaBoundarySegment3 B H ⟨h2.le, h3⟩, hre]
      norm_num [thetaBoundarySegment3, AffineMap.lineMap_apply]
    calc
      epsilon < 1 := hepsilon_one
      _ ≤ |(thetaBoundary B H s - w).re| := by rw [hre']; norm_num
      _ ≤ ‖thetaBoundary B H s - w‖ := Complex.abs_re_le_norm _
  rcases le_or_gt s 4 with h4 | h4
  · have himle : (thetaBoundary B H s).im ≤ B⁻¹ := by
      rw [eqOn_thetaBoundarySegment4 B H ⟨h3.le, h4⟩, thetaBoundarySegment4,
        Complex.sub_im]
      norm_num
      exact thetaPaperCuspPoint_im_le_inv_halfWeights hBpos
    calc
      epsilon < w.im - B⁻¹ := hepsilon_bottom
      _ ≤ -(thetaBoundary B H s - w).im := by rw [Complex.sub_im]; linarith
      _ ≤ |(thetaBoundary B H s - w).im| := neg_le_abs _
      _ ≤ ‖thetaBoundary B H s - w‖ := Complex.abs_im_le_norm _
  rcases le_or_gt s 5 with h5 | h5
  · have hnorm : ‖thetaBoundary B H s‖ = 1 := by
      rw [eqOn_thetaBoundarySegment5 B H hBpos ⟨h4.le, h5⟩,
        thetaBoundarySegment5, norm_circleMap_zero, abs_one]
    calc
      epsilon < ‖w‖ - 1 := hepsilon_arc
      _ = ‖w‖ - ‖thetaBoundary B H s‖ := by rw [hnorm]
      _ ≤ ‖w - thetaBoundary B H s‖ := norm_sub_norm_le _ _
      _ = ‖thetaBoundary B H s - w‖ := norm_sub_rev _ _
  · have himle : (thetaBoundary B H s).im ≤ B⁻¹ := by
      rw [eqOn_thetaBoundarySegment6 B H hBpos ⟨h5.le, hs.2⟩,
        thetaBoundarySegment6]
      exact thetaPaperCuspPoint_im_le_inv_halfWeights hBpos
    calc
      epsilon < w.im - B⁻¹ := hepsilon_bottom
      _ ≤ -(thetaBoundary B H s - w).im := by rw [Complex.sub_im]; linarith
      _ ≤ |(thetaBoundary B H s - w).im| := neg_le_abs _
      _ ≤ ‖thetaBoundary B H s - w‖ := Complex.abs_im_le_norm _

private theorem lt_norm_thetaBoundary_sub_left_of_le_two_or_three_le
    (hB : 1 / 2 < B) (hre : w.re = -1)
    (hepsilon_one : epsilon < 1) (hepsilon_arc : epsilon < ‖w‖ - 1)
    (hepsilon_top : epsilon < H - w.im)
    (hepsilon_bottom : epsilon < w.im - B⁻¹)
    (hs : s ∈ Icc (0 : ℝ) 6) (hoff : s ≤ 2 ∨ 3 ≤ s) :
    epsilon < ‖thetaBoundary B H s - w‖ := by
  have hBpos : 0 < B := by linarith
  rcases hoff with h2 | h3
  · rcases le_or_gt s 1 with h1 | h1
    · have hre' : (thetaBoundary B H s - w).re = 2 := by
        rw [Complex.sub_re, thetaBoundary_of_le_one h1, hre]
        norm_num [thetaBoundarySegment1, AffineMap.lineMap_apply]
      calc
        epsilon < 1 := hepsilon_one
        _ ≤ |(thetaBoundary B H s - w).re| := by rw [hre']; norm_num
        _ ≤ ‖thetaBoundary B H s - w‖ := Complex.abs_re_le_norm _
    · have him : (thetaBoundary B H s - w).im = H - w.im := by
        rw [Complex.sub_im, eqOn_thetaBoundarySegment2 B H ⟨h1.le, h2⟩,
          thetaBoundarySegment2_im]
      calc
        epsilon < H - w.im := hepsilon_top
        _ ≤ |(thetaBoundary B H s - w).im| := by rw [him]; exact le_abs_self _
        _ ≤ ‖thetaBoundary B H s - w‖ := Complex.abs_im_le_norm _
  · rcases le_or_gt s 4 with h4 | h4
    · have himle : (thetaBoundary B H s).im ≤ B⁻¹ := by
        rw [eqOn_thetaBoundarySegment4 B H ⟨h3, h4⟩, thetaBoundarySegment4,
          Complex.sub_im]
        norm_num
        exact thetaPaperCuspPoint_im_le_inv_halfWeights hBpos
      calc
        epsilon < w.im - B⁻¹ := hepsilon_bottom
        _ ≤ -(thetaBoundary B H s - w).im := by rw [Complex.sub_im]; linarith
        _ ≤ |(thetaBoundary B H s - w).im| := neg_le_abs _
        _ ≤ ‖thetaBoundary B H s - w‖ := Complex.abs_im_le_norm _
    rcases le_or_gt s 5 with h5 | h5
    · have hnorm : ‖thetaBoundary B H s‖ = 1 := by
        rw [eqOn_thetaBoundarySegment5 B H hBpos ⟨h4.le, h5⟩,
          thetaBoundarySegment5, norm_circleMap_zero, abs_one]
      calc
        epsilon < ‖w‖ - 1 := hepsilon_arc
        _ = ‖w‖ - ‖thetaBoundary B H s‖ := by rw [hnorm]
        _ ≤ ‖w - thetaBoundary B H s‖ := norm_sub_norm_le _ _
        _ = ‖thetaBoundary B H s - w‖ := norm_sub_rev _ _
    · have himle : (thetaBoundary B H s).im ≤ B⁻¹ := by
        rw [eqOn_thetaBoundarySegment6 B H hBpos ⟨h5.le, hs.2⟩,
          thetaBoundarySegment6]
        exact thetaPaperCuspPoint_im_le_inv_halfWeights hBpos
      calc
        epsilon < w.im - B⁻¹ := hepsilon_bottom
        _ ≤ -(thetaBoundary B H s - w).im := by rw [Complex.sub_im]; linarith
        _ ≤ |(thetaBoundary B H s - w).im| := neg_le_abs _
        _ ≤ ‖thetaBoundary B H s - w‖ := Complex.abs_im_le_norm _

/-! ## The right vertical side -/

private theorem rightVertical_window_endpoints
    (hre : w.re = 1) (hepsilon : 0 < epsilon)
    (hepsilon_top : epsilon < H - w.im)
    (hepsilon_bottom : epsilon < w.im - B⁻¹) :
    0 < (w.im - B⁻¹) / (H - B⁻¹) - epsilon / (H - B⁻¹) ∧
    (w.im - B⁻¹) / (H - B⁻¹) + epsilon / (H - B⁻¹) < 1 ∧
    thetaBoundary B H
        ((w.im - B⁻¹) / (H - B⁻¹) - epsilon / (H - B⁻¹)) - w =
      ((-epsilon : ℝ) : ℂ) * Complex.I ∧
    thetaBoundary B H
        ((w.im - B⁻¹) / (H - B⁻¹) + epsilon / (H - B⁻¹)) - w =
      (epsilon : ℂ) * Complex.I := by
  have hq : 0 < H - B⁻¹ := by linarith
  have ht₀q : (w.im - B⁻¹) / (H - B⁻¹) * (H - B⁻¹) = w.im - B⁻¹ :=
    div_mul_cancel₀ _ hq.ne'
  have hdeltaq : epsilon / (H - B⁻¹) * (H - B⁻¹) = epsilon :=
    div_mul_cancel₀ _ hq.ne'
  have hleft : 0 < (w.im - B⁻¹) / (H - B⁻¹) -
      epsilon / (H - B⁻¹) := by
    rw [← sub_div]
    exact div_pos (by linarith) hq
  have hright : (w.im - B⁻¹) / (H - B⁻¹) +
      epsilon / (H - B⁻¹) < 1 := by
    rw [← add_div, div_lt_one hq]
    linarith
  have hdelta : 0 < epsilon / (H - B⁻¹) := div_pos hepsilon hq
  have hleft_one :
      (w.im - B⁻¹) / (H - B⁻¹) - epsilon / (H - B⁻¹) ≤ 1 := by
    linarith
  have hright_one :
      (w.im - B⁻¹) / (H - B⁻¹) + epsilon / (H - B⁻¹) ≤ 1 := hright.le
  refine ⟨hleft, hright, ?_, ?_⟩
  · rw [thetaBoundary_sub_rightVertical hre hleft_one]
    refine congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) ?_
    rw [sub_mul, ht₀q, hdeltaq]
    ring
  · rw [thetaBoundary_sub_rightVertical hre hright_one]
    refine congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) ?_
    rw [add_mul, ht₀q, hdeltaq]
    ring

private theorem rightVertical_window_bounds
    (hB : 1 / 2 < B) (hre : w.re = 1) (hepsilon : 0 < epsilon)
    (hepsilon_one : epsilon < 1) (hepsilon_arc : epsilon < ‖w‖ - 1)
    (hepsilon_top : epsilon < H - w.im)
    (hepsilon_bottom : epsilon < w.im - B⁻¹) :
    (∀ s ∈ Ioo (0 : ℝ)
        ((w.im - B⁻¹) / (H - B⁻¹) - epsilon / (H - B⁻¹)),
      epsilon < ‖thetaBoundary B H s - w‖) ∧
    (∀ s ∈ Ioo
        ((w.im - B⁻¹) / (H - B⁻¹) + epsilon / (H - B⁻¹)) 6,
      epsilon < ‖thetaBoundary B H s - w‖) ∧
    ∀ s ∈ Icc
        ((w.im - B⁻¹) / (H - B⁻¹) - epsilon / (H - B⁻¹))
        ((w.im - B⁻¹) / (H - B⁻¹) + epsilon / (H - B⁻¹)),
      ‖thetaBoundary B H s - w‖ ≤ epsilon := by
  have hq : 0 < H - B⁻¹ := by linarith
  have hdelta : 0 < epsilon / (H - B⁻¹) := div_pos hepsilon hq
  obtain ⟨hleft, hright, -, -⟩ :=
    rightVertical_window_endpoints hre hepsilon hepsilon_top hepsilon_bottom
  have ht₀q : (w.im - B⁻¹) / (H - B⁻¹) * (H - B⁻¹) = w.im - B⁻¹ :=
    div_mul_cancel₀ _ hq.ne'
  have hdeltaq : epsilon / (H - B⁻¹) * (H - B⁻¹) = epsilon :=
    div_mul_cancel₀ _ hq.ne'
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hlt := mul_lt_mul_of_pos_right hs.2 hq
    rw [sub_mul, ht₀q, hdeltaq] at hlt
    rw [thetaBoundary_sub_rightVertical hre (by linarith [hs.2, hright, hdelta]),
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact lt_of_lt_of_le
      (show epsilon < -((B⁻¹ - w.im) + s * (H - B⁻¹)) by linarith)
      (neg_le_abs _)
  · rcases le_or_gt s 1 with h1 | h1
    · have hlt := mul_lt_mul_of_pos_right hs.1 hq
      rw [add_mul, ht₀q, hdeltaq] at hlt
      rw [thetaBoundary_sub_rightVertical hre h1, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      exact lt_of_lt_of_le
        (show epsilon < (B⁻¹ - w.im) + s * (H - B⁻¹) by linarith)
        (le_abs_self _)
    · exact lt_norm_thetaBoundary_sub_right_of_one_le hB hre hepsilon_one
        hepsilon_arc hepsilon_top hepsilon_bottom ⟨h1.le, hs.2.le⟩
  · have hle := mul_le_mul_of_nonneg_right hs.1 hq.le
    have hre' := mul_le_mul_of_nonneg_right hs.2 hq.le
    rw [sub_mul, ht₀q, hdeltaq] at hle
    rw [add_mul, ht₀q, hdeltaq] at hre'
    rw [thetaBoundary_sub_rightVertical hre (by linarith [hs.2, hright, hdelta]),
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem rightVertical_truncated_integral
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hre : w.re = 1)
    (hnorm : 1 < ‖w‖) (hbottom : B⁻¹ < w.im) (htop : w.im < H)
    (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1)
    (hepsilon_arc : epsilon < ‖w‖ - 1)
    (hepsilon_top : epsilon < H - w.im)
    (hepsilon_bottom : epsilon < w.im - B⁻¹) :
    IntervalIntegrable (fun t ↦ if epsilon < ‖thetaBoundary B H t - w‖
        then (thetaBoundary B H t - w)⁻¹ * deriv (thetaBoundary B H) t else 0)
      volume 0 6 ∧
    ∫ t in (0 : ℝ)..6, (if epsilon < ‖thetaBoundary B H t - w‖
        then (thetaBoundary B H t - w)⁻¹ * deriv (thetaBoundary B H) t else 0) =
      (Real.pi : ℂ) * Complex.I := by
  have hq : 0 < H - B⁻¹ := sub_pos.mpr hBH
  have hdelta : 0 < epsilon / (H - B⁻¹) := div_pos hepsilon hq
  obtain ⟨hleft, hright, hL, hR⟩ :=
    rightVertical_window_endpoints hre hepsilon hepsilon_top hepsilon_bottom
  obtain ⟨hfarL, hfarR, hnear⟩ := rightVertical_window_bounds hB hre hepsilon
    hepsilon_one hepsilon_arc hepsilon_top hepsilon_bottom
  obtain ⟨hint, hval⟩ := theta_truncated_integral_spec_of_slit_branch
    (w := w) (epsilon := epsilon) hB hBH (c := -1) (neg_ne_zero.mpr one_ne_zero)
    hleft.le hdelta (by linarith [hright])
    (fun t ht hout ↦ theta_slit_branch_vertical_right hB hre ht (by
      intro heq
      rcases le_or_gt t 1 with h1 | h1
      · have hformula := thetaBoundary_sub_rightVertical
          (B := B) (H := H) (s := t) (w := w) hre h1
        rw [heq, sub_self] at hformula
        have hzero : (B⁻¹ - w.im) + t * (H - B⁻¹) = 0 := by
          simpa using congrArg Complex.im hformula.symm
        have ht₀ : t = (w.im - B⁻¹) / (H - B⁻¹) := by
          rw [eq_div_iff hq.ne']
          linarith
        apply hout
        rw [ht₀]
        exact ⟨by linarith, by linarith⟩
      · have hfar := lt_norm_thetaBoundary_sub_right_of_one_le hB hre
          hepsilon_one hepsilon_arc hepsilon_top hepsilon_bottom ⟨h1.le, ht.2⟩
        rw [heq, sub_self, norm_zero] at hfar
        linarith))
    hfarL hfarR hnear
  refine ⟨hint, ?_⟩
  rw [hval, hL, hR,
    show (((-epsilon : ℝ) : ℂ) * Complex.I * -1) =
      (epsilon : ℂ) * Complex.I by push_cast; ring,
    show ((epsilon : ℂ) * Complex.I * -1) =
      ((-epsilon : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact log_eps_I_sub_log_neg_eps_I hepsilon

/-- The index principal value at an ordinary point of the right vertical side is `πi`. -/
theorem hasCauchyPVAt_thetaBoundary_rightVertical
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hre : w.re = 1)
    (hnorm : 1 < ‖w‖) (hbottom : B⁻¹ < w.im) (htop : w.im < H) :
    HasCauchyPVAt (thetaBoundary B H) 0 6 (fun z ↦ (z - w)⁻¹) w
      ((Real.pi : ℂ) * Complex.I) := by
  have hb : 0 < min (min 1 (‖w‖ - 1)) (min (H - w.im) (w.im - B⁻¹)) :=
    lt_min (lt_min one_pos (by linarith)) (lt_min (by linarith) (by linarith))
  have hIoo : Ioo (0 : ℝ)
      (min (min 1 (‖w‖ - 1)) (min (H - w.im) (w.im - B⁻¹))) ∈
        nhdsWithin (0 : ℝ) (Ioi 0) := by
    rw [← Ioi_inter_Iio]
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hb))
  have hspec : ∀ epsilon ∈ Ioo (0 : ℝ)
      (min (min 1 (‖w‖ - 1)) (min (H - w.im) (w.im - B⁻¹))),
      IntervalIntegrable (fun t ↦ if epsilon < ‖thetaBoundary B H t - w‖
          then (thetaBoundary B H t - w)⁻¹ * deriv (thetaBoundary B H) t else 0)
        volume 0 6 ∧
      ∫ t in (0 : ℝ)..6, (if epsilon < ‖thetaBoundary B H t - w‖
          then (thetaBoundary B H t - w)⁻¹ * deriv (thetaBoundary B H) t else 0) =
        (Real.pi : ℂ) * Complex.I := by
    intro epsilon hepsilon
    exact rightVertical_truncated_integral hB hBH hre hnorm hbottom htop hepsilon.1
      (hepsilon.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (hepsilon.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (hepsilon.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      (hepsilon.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  exact HasCauchyPVAt.of_tendsto tendsto_const_nhds (eventually_of_mem hIoo hspec)

/-- An ordinary point of the right vertical side has generalized winding weight `1/2`. -/
@[simp]
theorem windingNumber_thetaBoundary_rightVertical
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hre : w.re = 1)
    (hnorm : 1 < ‖w‖) (hbottom : B⁻¹ < w.im) (htop : w.im < H) :
    windingNumber (thetaBoundary B H) 0 6 w = 1 / 2 := by
  rw [windingNumber_eq_of_hasCauchyPVAt
    (hasCauchyPVAt_thetaBoundary_rightVertical hB hBH hre hnorm hbottom htop)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-! ## The left vertical side -/

private theorem leftVertical_window_endpoints
    (hre : w.re = -1) (hepsilon : 0 < epsilon)
    (hepsilon_top : epsilon < H - w.im)
    (hepsilon_bottom : epsilon < w.im - B⁻¹) :
    2 < 2 + (H - w.im) / (H - B⁻¹) - epsilon / (H - B⁻¹) ∧
    2 + (H - w.im) / (H - B⁻¹) + epsilon / (H - B⁻¹) < 3 ∧
    thetaBoundary B H
        (2 + (H - w.im) / (H - B⁻¹) - epsilon / (H - B⁻¹)) - w =
      (epsilon : ℂ) * Complex.I ∧
    thetaBoundary B H
        (2 + (H - w.im) / (H - B⁻¹) + epsilon / (H - B⁻¹)) - w =
      ((-epsilon : ℝ) : ℂ) * Complex.I := by
  have hq : 0 < H - B⁻¹ := by linarith
  have ht₀q : (H - w.im) / (H - B⁻¹) * (H - B⁻¹) = H - w.im :=
    div_mul_cancel₀ _ hq.ne'
  have hdeltaq : epsilon / (H - B⁻¹) * (H - B⁻¹) = epsilon :=
    div_mul_cancel₀ _ hq.ne'
  have hleft : 2 < 2 + (H - w.im) / (H - B⁻¹) -
      epsilon / (H - B⁻¹) := by
    have : 0 < (H - w.im - epsilon) / (H - B⁻¹) :=
      div_pos (by linarith) hq
    rw [sub_div] at this
    linarith
  have hright : 2 + (H - w.im) / (H - B⁻¹) +
      epsilon / (H - B⁻¹) < 3 := by
    have : (H - w.im + epsilon) / (H - B⁻¹) < 1 := by
      rw [div_lt_one hq]
      linarith
    rw [add_div] at this
    linarith
  have hdelta : 0 < epsilon / (H - B⁻¹) := div_pos hepsilon hq
  refine ⟨hleft, hright, ?_, ?_⟩
  · rw [thetaBoundary_sub_leftVertical hre
      ⟨hleft.le, by linarith [hright, hdelta]⟩]
    refine congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) ?_
    rw [show 2 + (H - w.im) / (H - B⁻¹) - epsilon / (H - B⁻¹) - 2 =
      (H - w.im) / (H - B⁻¹) - epsilon / (H - B⁻¹) by ring]
    linear_combination -ht₀q + hdeltaq
  · rw [thetaBoundary_sub_leftVertical hre
      ⟨by linarith [hleft, hdelta], hright.le⟩]
    refine congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) ?_
    rw [show 2 + (H - w.im) / (H - B⁻¹) + epsilon / (H - B⁻¹) - 2 =
      (H - w.im) / (H - B⁻¹) + epsilon / (H - B⁻¹) by ring]
    linear_combination -ht₀q - hdeltaq

private theorem leftVertical_window_bounds
    (hB : 1 / 2 < B) (hre : w.re = -1) (hepsilon : 0 < epsilon)
    (hepsilon_one : epsilon < 1) (hepsilon_arc : epsilon < ‖w‖ - 1)
    (hepsilon_top : epsilon < H - w.im)
    (hepsilon_bottom : epsilon < w.im - B⁻¹) :
    (∀ s ∈ Ioo (0 : ℝ)
        (2 + (H - w.im) / (H - B⁻¹) - epsilon / (H - B⁻¹)),
      epsilon < ‖thetaBoundary B H s - w‖) ∧
    (∀ s ∈ Ioo
        (2 + (H - w.im) / (H - B⁻¹) + epsilon / (H - B⁻¹)) 6,
      epsilon < ‖thetaBoundary B H s - w‖) ∧
    ∀ s ∈ Icc
        (2 + (H - w.im) / (H - B⁻¹) - epsilon / (H - B⁻¹))
        (2 + (H - w.im) / (H - B⁻¹) + epsilon / (H - B⁻¹)),
      ‖thetaBoundary B H s - w‖ ≤ epsilon := by
  have hq : 0 < H - B⁻¹ := by linarith
  have hdelta : 0 < epsilon / (H - B⁻¹) := div_pos hepsilon hq
  obtain ⟨hleft, hright, -, -⟩ :=
    leftVertical_window_endpoints hre hepsilon hepsilon_top hepsilon_bottom
  have ht₀q : (H - w.im) / (H - B⁻¹) * (H - B⁻¹) = H - w.im :=
    div_mul_cancel₀ _ hq.ne'
  have hdeltaq : epsilon / (H - B⁻¹) * (H - B⁻¹) = epsilon :=
    div_mul_cancel₀ _ hq.ne'
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rcases lt_or_ge s 2 with h2 | h2
    · exact lt_norm_thetaBoundary_sub_left_of_le_two_or_three_le hB hre hepsilon_one
        hepsilon_arc hepsilon_top hepsilon_bottom ⟨hs.1.le, by linarith [hs.2, hright]⟩
          (Or.inl h2.le)
    · have hlt := mul_lt_mul_of_pos_right hs.2 hq
      rw [show (2 + (H - w.im) / (H - B⁻¹) - epsilon / (H - B⁻¹)) *
          (H - B⁻¹) = 2 * (H - B⁻¹) +
            (H - w.im) / (H - B⁻¹) * (H - B⁻¹) -
              epsilon / (H - B⁻¹) * (H - B⁻¹) by ring,
        ht₀q, hdeltaq] at hlt
      rw [thetaBoundary_sub_leftVertical hre
          ⟨h2, by linarith [hs.2, hright, hdelta]⟩,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact lt_of_lt_of_le
        (show epsilon < (H - w.im) + (s - 2) * (B⁻¹ - H) by nlinarith)
        (le_abs_self _)
  · rcases le_or_gt s 3 with h3 | h3
    · have hlt := mul_lt_mul_of_pos_right hs.1 hq
      rw [show (2 + (H - w.im) / (H - B⁻¹) + epsilon / (H - B⁻¹)) *
          (H - B⁻¹) = 2 * (H - B⁻¹) +
            (H - w.im) / (H - B⁻¹) * (H - B⁻¹) +
              epsilon / (H - B⁻¹) * (H - B⁻¹) by ring,
        ht₀q, hdeltaq] at hlt
      rw [thetaBoundary_sub_leftVertical hre ⟨by linarith [hs.1, hleft, hdelta], h3⟩,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact lt_of_lt_of_le
        (show epsilon < -((H - w.im) + (s - 2) * (B⁻¹ - H)) by nlinarith)
        (neg_le_abs _)
    · exact lt_norm_thetaBoundary_sub_left_of_le_two_or_three_le hB hre hepsilon_one
        hepsilon_arc hepsilon_top hepsilon_bottom ⟨by linarith [hs.1, hleft], hs.2.le⟩
          (Or.inr h3.le)
  · have hle := mul_le_mul_of_nonneg_right hs.1 hq.le
    have hre' := mul_le_mul_of_nonneg_right hs.2 hq.le
    rw [show (2 + (H - w.im) / (H - B⁻¹) - epsilon / (H - B⁻¹)) *
        (H - B⁻¹) = 2 * (H - B⁻¹) +
          (H - w.im) / (H - B⁻¹) * (H - B⁻¹) -
            epsilon / (H - B⁻¹) * (H - B⁻¹) by ring,
      ht₀q, hdeltaq] at hle
    rw [show (2 + (H - w.im) / (H - B⁻¹) + epsilon / (H - B⁻¹)) *
        (H - B⁻¹) = 2 * (H - B⁻¹) +
          (H - w.im) / (H - B⁻¹) * (H - B⁻¹) +
            epsilon / (H - B⁻¹) * (H - B⁻¹) by ring,
      ht₀q, hdeltaq] at hre'
    rw [thetaBoundary_sub_leftVertical hre ⟨by linarith [hs.1, hleft, hdelta],
        by linarith [hs.2, hright, hdelta]⟩,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private theorem leftVertical_truncated_integral
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hre : w.re = -1)
    (hnorm : 1 < ‖w‖) (hbottom : B⁻¹ < w.im) (htop : w.im < H)
    (hepsilon : 0 < epsilon) (hepsilon_one : epsilon < 1)
    (hepsilon_arc : epsilon < ‖w‖ - 1)
    (hepsilon_top : epsilon < H - w.im)
    (hepsilon_bottom : epsilon < w.im - B⁻¹) :
    IntervalIntegrable (fun t ↦ if epsilon < ‖thetaBoundary B H t - w‖
        then (thetaBoundary B H t - w)⁻¹ * deriv (thetaBoundary B H) t else 0)
      volume 0 6 ∧
    ∫ t in (0 : ℝ)..6, (if epsilon < ‖thetaBoundary B H t - w‖
        then (thetaBoundary B H t - w)⁻¹ * deriv (thetaBoundary B H) t else 0) =
      (Real.pi : ℂ) * Complex.I := by
  have hq : 0 < H - B⁻¹ := sub_pos.mpr hBH
  have hdelta : 0 < epsilon / (H - B⁻¹) := div_pos hepsilon hq
  obtain ⟨hleft, hright, hL, hR⟩ :=
    leftVertical_window_endpoints hre hepsilon hepsilon_top hepsilon_bottom
  obtain ⟨hfarL, hfarR, hnear⟩ := leftVertical_window_bounds hB hre hepsilon
    hepsilon_one hepsilon_arc hepsilon_top hepsilon_bottom
  obtain ⟨hint, hval⟩ := theta_truncated_integral_spec_of_slit_branch
    (w := w) (epsilon := epsilon) hB hBH (c := 1) one_ne_zero
    (by linarith [hleft]) hdelta (by linarith [hright])
    (fun t ht hout ↦ by
      simpa using theta_slit_branch_vertical_left hB hre ht (by
        intro heq
        by_cases hmid : t ∈ Icc (2 : ℝ) 3
        · have hformula := thetaBoundary_sub_leftVertical
            (B := B) (H := H) (s := t) (w := w) hre hmid
          rw [heq, sub_self] at hformula
          have hzero : (H - w.im) + (t - 2) * (B⁻¹ - H) = 0 := by
            simpa using congrArg Complex.im hformula.symm
          have hmul : (t - 2) * (H - B⁻¹) = H - w.im := by nlinarith
          have hdiv : t - 2 = (H - w.im) / (H - B⁻¹) :=
            (eq_div_iff hq.ne').2 hmul
          have ht₀ : t = 2 + (H - w.im) / (H - B⁻¹) := by linarith
          apply hout
          rw [ht₀]
          exact ⟨by linarith, by linarith⟩
        · have hoff : t ≤ 2 ∨ 3 ≤ t := by
            rcases le_or_gt t 2 with h2 | h2
            · exact Or.inl h2
            · exact Or.inr (le_of_not_gt fun h3 ↦ hmid ⟨h2.le, h3.le⟩)
          have hfar := lt_norm_thetaBoundary_sub_left_of_le_two_or_three_le hB hre
            hepsilon_one hepsilon_arc hepsilon_top hepsilon_bottom ht hoff
          rw [heq, sub_self, norm_zero] at hfar
          linarith))
    hfarL hfarR hnear
  refine ⟨hint, ?_⟩
  rw [hval, hL, hR, mul_one, mul_one]
  exact log_eps_I_sub_log_neg_eps_I hepsilon

/-- The index principal value at an ordinary point of the left vertical side is `πi`. -/
theorem hasCauchyPVAt_thetaBoundary_leftVertical
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hre : w.re = -1)
    (hnorm : 1 < ‖w‖) (hbottom : B⁻¹ < w.im) (htop : w.im < H) :
    HasCauchyPVAt (thetaBoundary B H) 0 6 (fun z ↦ (z - w)⁻¹) w
      ((Real.pi : ℂ) * Complex.I) := by
  have hb : 0 < min (min 1 (‖w‖ - 1)) (min (H - w.im) (w.im - B⁻¹)) :=
    lt_min (lt_min one_pos (by linarith)) (lt_min (by linarith) (by linarith))
  have hIoo : Ioo (0 : ℝ)
      (min (min 1 (‖w‖ - 1)) (min (H - w.im) (w.im - B⁻¹))) ∈
        nhdsWithin (0 : ℝ) (Ioi 0) := by
    rw [← Ioi_inter_Iio]
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hb))
  have hspec : ∀ epsilon ∈ Ioo (0 : ℝ)
      (min (min 1 (‖w‖ - 1)) (min (H - w.im) (w.im - B⁻¹))),
      IntervalIntegrable (fun t ↦ if epsilon < ‖thetaBoundary B H t - w‖
          then (thetaBoundary B H t - w)⁻¹ * deriv (thetaBoundary B H) t else 0)
        volume 0 6 ∧
      ∫ t in (0 : ℝ)..6, (if epsilon < ‖thetaBoundary B H t - w‖
          then (thetaBoundary B H t - w)⁻¹ * deriv (thetaBoundary B H) t else 0) =
        (Real.pi : ℂ) * Complex.I := by
    intro epsilon hepsilon
    exact leftVertical_truncated_integral hB hBH hre hnorm hbottom htop hepsilon.1
      (hepsilon.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (hepsilon.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (hepsilon.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      (hepsilon.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  exact HasCauchyPVAt.of_tendsto tendsto_const_nhds (eventually_of_mem hIoo hspec)

/-- An ordinary point of the left vertical side has generalized winding weight `1/2`. -/
@[simp]
theorem windingNumber_thetaBoundary_leftVertical
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hre : w.re = -1)
    (hnorm : 1 < ‖w‖) (hbottom : B⁻¹ < w.im) (htop : w.im < H) :
    windingNumber (thetaBoundary B H) 0 6 w = 1 / 2 := by
  rw [windingNumber_eq_of_hasCauchyPVAt
    (hasCauchyPVAt_thetaBoundary_leftVertical hB hBH hre hnorm hbottom htop)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- Uniform vertical-side interface used by orbit bookkeeping. -/
theorem windingNumber_thetaBoundary_vertical
    (hB : 1 / 2 < B) (hBH : B⁻¹ < H) (hre : w.re = 1 ∨ w.re = -1)
    (hnorm : 1 < ‖w‖) (hbottom : B⁻¹ < w.im) (htop : w.im < H) :
    windingNumber (thetaBoundary B H) 0 6 w = 1 / 2 := by
  rcases hre with hre | hre
  · exact windingNumber_thetaBoundary_rightVertical hB hBH hre hnorm hbottom htop
  · exact windingNumber_thetaBoundary_leftVertical hB hBH hre hnorm hbottom htop

end

end MeyerProblem.Appendix
