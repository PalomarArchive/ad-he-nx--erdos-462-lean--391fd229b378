module

public import Erdos462.Gamma.BacklundDigammaStirling
public import Erdos462.SpectralEuler
public import Erdos462.SpectralMoment

/-! # The real part of the logarithmic derivative on the row line

The Fourier weight 4/(4+t²) arises by comparing the resolvents on the
two lines symmetric about Re s = 1/2. This removes the constant in
a genus-one Hadamard expansion. -/

@[expose] public section
namespace Erdos462RH.ChirreHagen.Spectral
open Complex Real Filter

/-- Twice the real part of the logarithmic derivative of the completed xi
function, expanded into its two elementary poles, Gamma factor and Euler factor. -/
noncomputable def rowMajorant (s : ℂ) : ℝ :=
  2 * (s⁻¹.re + (s-1)⁻¹.re) - Real.log π + (Complex.digamma (s/2)).re +
    2 * (deriv riemannZeta s / riemannZeta s).re

private theorem invRe_le {s : ℂ} (ht : 14 ≤ |s.im|) (hs : 0 ≤ s.re) :
    s⁻¹.re ≤ s.re / 196 := by
  have ht2 : 196 ≤ s.im^2 := by nlinarith [sq_abs s.im, sq_nonneg (|s.im|-14)]
  have hh : 196 ≤ normSq s := by rw [normSq_apply]; nlinarith [sq_nonneg s.re]
  rw [Complex.inv_re]
  exact div_le_div_of_nonneg_left hs (by norm_num) hh

/-- The arithmetic and Γ factors give the required row majorant with no zero hypothesis. -/
theorem rowMajorant_le_log {s : ℂ} (hs : s.re = 5/2) (ht : 14 ≤ |s.im|) :
    rowMajorant s ≤ Real.log |s.im| := by
  let w := s / 2
  have hwr : w.re = 5/4 := by simp [w, Complex.div_ofNat_re, hs]; norm_num
  have hwi : w.im = s.im / 2 := by simp [w, Complex.div_ofNat_im]
  have hwim : 7 ≤ |w.im| := by rw [hwi, abs_div]; norm_num; linarith
  have hsq : 196 ≤ s.im^2 := by nlinarith [sq_abs s.im, sq_nonneg (|s.im|-14)]
  have hsn : ‖w‖ ≤ 0.55 * |s.im| := by
    have e := Complex.sq_norm w
    rw [normSq_apply, hwr, hwi] at e
    nlinarith [sq_abs s.im, norm_nonneg w, abs_nonneg s.im]
  have hlog : Real.log ‖w‖ ≤ Real.log |s.im| - 0.5 := by
    have hne : 0 < ‖w‖ := lt_of_lt_of_le (by rw [hwr]; norm_num) (Complex.re_le_norm w)
    have h := Real.log_le_log hne hsn
    rw [Real.log_mul (by norm_num) (by linarith : |s.im| ≠ 0)] at h
    have hsmall : Real.log (0.55:ℝ) ≤ -0.5 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<0.55^2)
      rw [Real.log_pow] at hh
      have he := Real.exp_one_lt_d9
      rw [← Real.log_exp (-0.5), Real.log_le_log_iff (by norm_num) (Real.exp_pos _)]
      rw [show (-0.5:ℝ) = -(1/2) by norm_num, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      have eq : Real.exp (1/2)^2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1/2)]
    linarith
  have hga := TernaryGoldbach.RSBounds.BacklundZeta23.StirlingVert.digamma_stirling
    (by linarith : 0 < w.re) (by linarith : 1/2 ≤ |w.im|)
  have hh := (Complex.re_le_norm _).trans hga
  have hinv : 0 ≤ ((1/2:ℂ)/w).re := by
    rw [div_eq_mul_inv, show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num, Complex.re_ofReal_mul, inv_re]
    rw [hwr]
    have := normSq_nonneg w
    positivity
  have he : 3 / w.im^2 ≤ 0.062 := by
    have hw2 : 49 ≤ w.im^2 := by nlinarith [sq_abs w.im, sq_nonneg (|w.im|-7)]
    rw [div_le_iff₀ (by linarith : 0 < w.im^2)]
    linarith
  simp only [add_re, sub_re, Complex.log_re] at hh
  have hpi : 1 ≤ Real.log π := (Real.le_log_iff_exp_le Real.pi_pos).2
    (by linarith [Real.pi_gt_three, Real.exp_one_lt_d9])
  have h1 := invRe_le ht (show 0 ≤ s.re by rw [hs]; norm_num)
  have h2 := invRe_le (s := s-1) (by simpa using ht) (by simp [hs]; norm_num)
  have hz := (Complex.re_le_norm _).trans (zeta_logderiv_five_halves hs)
  unfold rowMajorant
  change _ - _ + (Complex.digamma w).re + _ ≤ _
  simp only [sub_re, one_re, hs] at h1 h2
  linarith

/-- The two regularized reciprocal terms in a genus-one product have this real difference. -/
theorem resolvent_diff_re (t u : ℝ) :
    (((5/2+(t:ℂ)*I) - (1/2+(u:ℂ)*I))⁻¹ -
      ((-3/2+(t:ℂ)*I) - (1/2+(u:ℂ)*I))⁻¹).re = K (t-u) := by
  rw [sub_re, inv_re, inv_re, normSq_apply, normSq_apply]
  simp [K, Complex.sub_re, Complex.sub_im, div_eq_mul_inv]
  <;> ring_nf

/-- Subtracting the two Hadamard sums cancels the common constant and the
regularizing term. The sums use one index per zero with multiplicity. -/
theorem row_from_resolvents {γ : ι → ℝ} (t : ℝ) (s : Finset ι) (D E : ℂ)
    (hplus : HasSum (fun i => ((5/2+(t:ℂ)*I) - rho γ i)⁻¹ + (rho γ i)⁻¹) D)
    (hminus : HasSum (fun i => ((-3/2+(t:ℂ)*I) - rho γ i)⁻¹ + (rho γ i)⁻¹) E) :
    (∑ j ∈ s, K (t - γ j)) ≤ (D-E).re := by
  have hm := Complex.reCLM.hasSum (hplus.sub hminus)
  have hk : HasSum (fun j => K (t-γ j)) (D-E).re := by
    refine hm.congr_fun (fun i => ?_)
    simp only [Complex.reCLM_apply, Pi.sub_apply, add_sub_add_right_eq_sub]
    exact (resolvent_diff_re t (γ i)).symm
  rw [← hk.tsum_eq]
  exact hk.summable.sum_le_tsum s (fun i _ => K_nonneg _)

end Erdos462RH.ChirreHagen.Spectral
