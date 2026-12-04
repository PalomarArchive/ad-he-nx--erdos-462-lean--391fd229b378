module

public import Erdos462.ZeroMoment

/-! The part of Chirre–Hagen (3.6) where a relative interval contains
at most one integer. This estimate uses the elementary Chebyshev bound for ψ. -/

@[expose] public section

namespace Erdos462RH.ChirreHagen
open Real Chebyshev MeasureTheory Set

private theorem psi_increment_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hshort : b ≤ a+1) :
    ψ b - ψ a ≤ Real.log b := by
  have h₁ := Nat.floor_le_floor hab
  have h₂ := Nat.floor_le_floor hshort
  rw [Nat.floor_add_one (by linarith : 0 ≤ a)] at h₂
  rw [psi_eq_sum_Icc, psi_eq_sum_Icc]
  rcases Nat.eq_or_lt_of_le h₁ with h | h
  · rw [h, sub_self]
    exact Real.log_nonneg (ha.trans hab)
  · have e : ⌊b⌋₊ = ⌊a⌋₊ + 1 := by omega
    rw [e, Finset.sum_Icc_succ_top (by omega), add_sub_cancel_left]
    have hnb : ((⌊a⌋₊ + 1 : ℕ) : ℝ) ≤ b := by
      rw [← e]; exact Nat.floor_le (by linarith)
    exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by positivity) hnb)

private theorem local_coefficient_lower : 10000 ≤ Ccal 100 1.677 (5/10^11) := by
  have hs : √6 ≤ (2.5:ℝ) := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hden := mul_le_mul hs Real.pi_lt_four.le Real.pi_pos.le (by norm_num : (0:ℝ)≤2.5)
  have hc : (0.2:ℝ) ≤ 2.0282 / (√6 * π) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  let k : ℝ := (1+5/10^11)*(100^2+1/(1.677:ℝ)^2)*((1.677^3+1)/(1.677-1))
  have hk : 50000 ≤ k := by norm_num [k]
  have hmain := mul_le_mul hc hk (by norm_num : (0:ℝ)≤50000)
    (by positivity : 0 ≤ 2.0282 / (√6 * π))
  have htr : (0:ℝ) ≤ 13/10^18*(1+1/(5/10^11))*((1.677:ℝ)^3-1/(100:ℝ)^3)*
      ((1.677+1)/1.677^2) := by norm_num
  dsimp [k] at hmain
  unfold Ccal
  linarith only [hmain, htr]

private theorem global_short_psi {d Y : ℝ} (hd : 0 < d) (hmax : d ≤ 1/10^13)
    (hY : 1 ≤ Y) (hshort : d*Y ≤ 1) :
    (∫ y in (1:ℝ)..Y, V d y^2) ≤ d*Y^2*Real.log (ell d/d)^2 := by
  let L := Real.log (ell d/d)
  let inc := fun y : ℝ => ψ ((1+d)*y) - ψ y
  have h25 : 25 ≤ L := scale_log_lower hd hmax
  have hd1 : d ≤ 1 := by linarith
  have hpos : 0 < Y := by linarith
  have iψ : Monotone Chebyshev.psi := fun _ _ h => psi_mono h
  have isψ : Monotone (fun y : ℝ => ψ ((1+d)*y)) :=
    fun u v huv => psi_mono (mul_le_mul_of_nonneg_left huv (by linarith))
  have hi : IntervalIntegrable inc volume 1 Y := isψ.intervalIntegrable.sub iψ.intervalIntegrable
  have hℓ : 2 ≤ ell d := by
    have hs : 1 ≤ √(1+d) := Real.one_le_sqrt.mpr (by linarith)
    unfold ell
    linarith
  have hyLog : (1+d)*Y ≤ ell d/d := by
    rw [le_div_iff₀ hd]
    calc (1+d)*Y*d = (1+d)*(d*Y) := by ring
      _ ≤ (1+d)*1 := mul_le_mul_of_nonneg_left hshort (by linarith)
      _ ≤ _ := by linarith
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hY (V_sq_ii hd (by norm_num) hY)
    ((hi.const_mul L).add (intervalIntegrable_const (c := (d*Y)^2))) (fun y hy => by
      have hy0 : 0 ≤ y := by linarith [hy.1]
      have hdy0 := mul_nonneg hd.le hy0
      have hdy : d*y ≤ d*Y := mul_le_mul_of_nonneg_left hy.2 hd.le
      have hin0 : 0 ≤ inc y := sub_nonneg.mpr (psi_mono (by nlinarith))
      have hinL : inc y ≤ L := by
        apply (psi_increment_le hy.1 (by nlinarith) (by linarith [hshort] : (1+d)*y ≤ y+1)).trans
        apply Real.log_le_log (mul_pos (by linarith) (by linarith [hy.1]))
        exact (mul_le_mul_of_nonneg_left hy.2 (by linarith)).trans hyLog
      change (inc y-d*y)^2 ≤ L * inc y + (d*Y)^2
      nlinarith [mul_le_mul_of_nonneg_right hinL hin0, mul_nonneg hin0 hdy0,
        pow_le_pow_left₀ hdy0 hdy 2])
  rw [intervalIntegral.integral_add (hi.const_mul L) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hψ := psi_le_const_mul_self (x := (1+d)*Y) (by positivity)
  have hlog4 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have hψ' : ψ ((1+d)*Y) ≤ 14*Y := by
    apply hψ.trans
    have hh := mul_le_mul (show Real.log 4+4 ≤ 7 by linarith)
      (show (1+d)*Y ≤ 2*Y by nlinarith [mul_le_mul_of_nonneg_right hd1 hpos.le])
      (by positivity : 0 ≤ (1+d)*Y) (by norm_num : (0:ℝ)≤7)
    linarith
  have hu : (∫ y in (1:ℝ)..Y, inc y) ≤ 14*(d*Y^2) :=
    (intDpsi_le hY hd).trans (by
      calc d*Y*ψ ((1+d)*Y) ≤ d*Y*(14*Y) := mul_le_mul_of_nonneg_left hψ' (by positivity)
        _ = _ := by ring)
  have hterm : (Y-1)*(d*Y)^2 ≤ d*Y^2 := by
    calc (Y-1)*(d*Y)^2 ≤ Y*((d*Y)*(d*Y)) := by rw [← sq]; gcongr; linarith
      _ ≤ Y*((d*Y)*1) := by gcongr
      _ = _ := by ring
  have hLsq : 14*L + 1 ≤ L^2 := by nlinarith [sq_nonneg (L-25)]
  apply hmono.trans
  calc L * (∫ y in (1:ℝ)..Y, inc y) + (Y-1)*(d*Y)^2
        ≤ L*(14*(d*Y^2)) + d*Y^2 := add_le_add (mul_le_mul_of_nonneg_left hu (by linarith)) hterm
    _ = d*Y^2*(14*L+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLsq (by positivity)

/-- Equation (3.6) holds without an analytic hypothesis whenever `d * (100*x) ≤ 1`. -/
theorem local36_of_short_increment {x d : ℝ} (hx : √2 * 1.677 ≤ x) (hd : 0 < d)
    (hmax : d ≤ 1/10^13) (hshort : d*(100*x) ≤ 1) :
    (∫ y in x..100*x, V d y^2) ≤ Ccal 100 1.677 (5/10^11)*d*
      Real.log (ell d/d)^2*x^2 := by
  have hs : (1:ℝ) ≤ √2 := by norm_num
  have hx1 : 1 ≤ x := by linarith
  have hx100 : 1 ≤ 100*x := by linarith
  have hi := intervalIntegral.integral_mono_interval hx1 (by linarith : x ≤ 100*x) le_rfl
    (Filter.Eventually.of_forall (fun t => sq_nonneg (V d t))) (V_sq_ii hd (by norm_num) hx100)
  apply (hi.trans (global_short_psi hd hmax hx100 hshort)).trans
  calc _ = 10000*(d*Real.log (ell d/d)^2*x^2) := by ring
    _ ≤ Ccal 100 1.677 (5/10^11)*(d*Real.log (ell d/d)^2*x^2) :=
      mul_le_mul_of_nonneg_right local_coefficient_lower (by positivity)
    _ = _ := by ring

/-- All permitted widths at every height up to 10¹¹. -/
theorem local36_through_1e11 {x d : ℝ} (hx : √2 * 1.677 ≤ x) (hX : x ≤ 10^11)
    (hd : 0 < d) (hmax : d ≤ 1/10^13) :
    (∫ y in x..100*x, V d y^2) ≤ Ccal 100 1.677 (5/10^11)*d*
      Real.log (ell d/d)^2*x^2 := by
  apply local36_of_short_increment hx hd hmax
  calc d*(100*x) ≤ d*(100*10^11) := mul_le_mul_of_nonneg_left (by linarith) hd.le
    _ ≤ (1/10^13)*(100*10^11) := mul_le_mul_of_nonneg_right hmax (by norm_num)
    _ = _ := by norm_num

/-- Only longer increments require the estimate from nontrivial zeros. -/
theorem local36_of_large_zero_moment
    (hz : ∀ x d : ℝ, √2*1.677 ≤ x → 0 < d → d ≤ 1/10^13 →
      1 < d*(100*x) → ZeroMean34At x d) : Local36 := by
  intro x d hx hd hmax
  rcases le_or_gt (d*(100*x)) 1 with h | h
  · exact local36_of_short_increment hx hd hmax h
  · exact local36_at_of_zeroMean34_at hx hd hmax (hz x d hx hd hmax h)

end Erdos462RH.ChirreHagen
