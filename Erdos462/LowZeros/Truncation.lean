module

public import Erdos462.Schoenfeld.PNTPort.StrongPNT.ZetaBounds
public import Erdos462.SpectralMoment

/-! # The first-order truncation error for the critical-line certificate -/

@[expose] public section
open Real Complex MeasureTheory Set

theorem Erdos462RH.sawtooth_truncation {N : ℕ} (hN : N ≠ 0) {s : ℂ}
    (hs : 0 < s.re) (hs₁ : s ≠ 1) :
    ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 N, (n : ℂ)^(-s) + (N : ℂ)^(1-s)/(s-1) -
      (N : ℂ)^(-s)/2)‖ ≤ ‖s‖*(N:ℝ)^(-s.re)/(2*s.re) := by
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hsum : (∑ n ∈ Finset.range (N+1), 1/(n:ℂ)^s) = ∑ n ∈ Finset.Icc 1 N, (n:ℂ)^(-s) := by
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (by omega : 0 ≤ N),
      ← Finset.Icc_succ_left_eq_Ioc]
    simp [hs0, cpow_neg, one_div]
  let f := fun t : ℝ => ((⌊t⌋:ℂ)+1/2-t)/(t:ℂ)^(s+1)
  have heq : riemannZeta s - (∑ n ∈ Finset.Icc 1 N, (n:ℂ)^(-s) +
      (N:ℂ)^(1-s)/(s-1) - (N:ℂ)^(-s)/2) = s*∫ t in Ioi (N:ℝ), f t := by
    rw [← Zeta0EqZeta (Nat.pos_of_ne_zero hN) hs hs₁, riemannZeta0, hsum]
    dsimp [f]
    have hfrac : (-(N:ℂ)^(1-s))/(1-s) = (N:ℂ)^(1-s)/(s-1) := by
      rw [neg_div, ← div_neg, neg_sub]
    rw [hfrac]
    ring
  rw [heq, norm_mul]
  have hInt := integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re+1)< -1) hn
  have hb : ‖∫ t in Ioi (N:ℝ), f t‖ ≤ ∫ t in Ioi (N:ℝ), (1/2)*t^(-(s.re+1)) := by
    apply norm_integral_le_of_norm_le (hInt.const_mul (1/2))
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (N:ℝ)))] with t ht
    have ht0 : 0 < t := hn.trans ht
    have hfr : ‖((⌊t⌋:ℂ)+1/2-t)‖ ≤ 1/2 := by
      have hh := ZetaSum_aux1_3 t
      have he : ((⌊t⌋:ℂ)+1/2-t) = (((⌊t⌋:ℝ)+1/2-t:ℝ):ℂ) := by push_cast; ring
      rw [he, Complex.norm_real]; exact hh
    dsimp [f]
    rw [norm_div, norm_cpow_eq_rpow_re_of_pos ht0, add_re, one_re, Real.rpow_neg ht0.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hfr (by positivity)
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hn,
    show -(s.re+1)+1 = -s.re by ring] at hb
  have hh := mul_le_mul_of_nonneg_left hb (norm_nonneg s)
  calc _ ≤ _ := hh
       _ = _ := by ring
