module

public import Erdos462.LocalMoment
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.ZetaValues

/-! # The Euler-product term in the Hadamard row bound -/

@[expose] public section
namespace Erdos462RH.ChirreHagen.Spectral
open Complex Real Filter

/-- Uniform in the height on Re s = 5/2. The n = 1 term vanishes;
the remaining majorant is ζ(2) - 1. -/
theorem zeta_logderiv_five_halves {s : ℂ} (hs : s.re = 5/2) :
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ 0.65 := by
  let a := fun n : ℕ => LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) s n
  let b := fun n : ℕ => 1/(n:ℝ)^2
  have hb : HasSum b (π^2/6) := hasSum_zeta_two
  have ht (n : ℕ) (hn : 2 ≤ n) : ‖a n‖ ≤ b n := by
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog : Real.log n ≤ √n := by
      have hr := Real.sqrt_pos.mpr hn0
      have h := Real.log_le_sub_one_of_pos (div_pos hr (Real.exp_pos 1))
      rw [Real.log_div hr.ne' (Real.exp_pos 1).ne', Real.log_sqrt hn0.le, Real.log_exp] at h
      have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
      have hq : √n / Real.exp 1 ≤ √n / 2 := div_le_div_of_nonneg_left hr.le (by norm_num) he
      linarith
    have hz : (n:ℝ)^(5/2:ℝ) = (n:ℝ)^2 * √n := by
      rw [show (5/2:ℝ) = (2:ℝ)+(1/2:ℝ) by norm_num, Real.rpow_add hn0,
        ← Real.sqrt_eq_rpow, Real.rpow_two]
    dsimp [a,b]
    rw [LSeries.norm_term_eq, if_neg (by omega), hs, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, hz, div_le_div_iff₀ (by positivity) (by positivity)]
    have hh := mul_le_mul_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans hlog)
      (sq_nonneg (n:ℝ))
    linarith
  have ha (n : ℕ) : ‖a n‖ ≤ b n := by
    rcases n with _|n
    · simp [a,b,LSeries.term]
    rcases n with _|n
    · simp [a,b,LSeries.term]
    · exact ht _ (by omega)
  have hsa := hb.summable.of_nonneg_of_le (fun n => norm_nonneg (a n)) ha
  have htail := hsa.sum_add_tsum_nat_add 2
  have hbtail := hb.summable.sum_add_tsum_nat_add 2
  have hcomp := ((summable_nat_add_iff 2).mpr hsa).tsum_le_tsum (fun n => ha (n+2))
    ((summable_nat_add_iff 2).mpr hb.summable)
  rw [hb.tsum_eq] at hbtail
  have haz : ∑ i ∈ Finset.range 2, ‖a i‖ = 0 := by norm_num [Finset.sum_range_succ,a,LSeries.term]
  have hbz : ∑ i ∈ Finset.range 2, b i = 1 := by norm_num [Finset.sum_range_succ,b]
  rw [haz, zero_add] at htail
  rw [hbz] at hbtail
  have hl := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (show 1 < s.re by rw [hs]; norm_num)
  have he : deriv riemannZeta s / riemannZeta s = -(∑' n, a n) := by
    change _ = -LSeries _ s
    rw [hl]; ring
  rw [he, norm_neg]
  have hnorm := norm_tsum_le_tsum_norm hsa
  nlinarith [Real.pi_lt_d4, Real.pi_pos,
    mul_pos (sub_pos.mpr Real.pi_lt_d4) (show 0 < (3.1416:ℝ)+π by positivity)]

end Erdos462RH.ChirreHagen.Spectral
