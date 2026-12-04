module

public import Erdos462.Geometry
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

namespace Erdos462RH
open Set MeasureTheory
open scoped ENNReal

/-- On the smaller factor band, the reciprocal map expands Lebesgue measure by at most four. -/
theorem reciprocal_volume_le {N : ℝ} (hN : 0 < N) {E : Set ℝ} (hE : MeasurableSet E)
    (hlo : ∀ v ∈ E, N/2 ≤ v) :
    volume ((fun v : ℝ => N^2/v) '' E) ≤ 4 * volume E := by
  have hpos (v) (hv : v ∈ E) : 0 < v := by linarith [hlo v hv]
  have hd : ∀ v ∈ E, HasDerivWithinAt (fun t : ℝ => N^2/t) (-(N^2)/v^2) E v := by
    intro v hv
    simpa using ((hasDerivAt_const v (N^2)).fun_div (hasDerivAt_id v)
      (hpos v hv).ne').hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ => N^2/t) E := by
    intro v hv w hw he
    change N^2/v = N^2/w at he
    have hcross := (div_eq_div_iff (hpos v hv).ne' (hpos w hw).ne').1 he
    exact (mul_left_cancel₀ (pow_ne_zero 2 hN.ne') hcross).symm
  calc
    _ = ∫⁻ v in E, ENNReal.ofReal (|-(N^2)/v^2|) := by
      simpa using lintegral_image_eq_lintegral_abs_deriv_mul hE hd hinj (fun _ => 1)
    _ ≤ ∫⁻ _v in E, (4 : ℝ≥0∞) := by
      apply setLIntegral_mono measurable_const
      intro v hv
      have hsq : N^2 ≤ (2*v)^2 := pow_le_pow_left₀ hN.le (by linarith [hlo v hv]) 2
      have hval : |-(N^2)/v^2| ≤ 4 := by
        rw [neg_div, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (sq_pos_of_pos (hpos v hv))]
        nlinarith
      calc
        _ ≤ ENNReal.ofReal 4 := ENNReal.ofReal_le_ofReal hval
        _ = 4 := by norm_num
    _ = _ := by simp

end Erdos462RH
