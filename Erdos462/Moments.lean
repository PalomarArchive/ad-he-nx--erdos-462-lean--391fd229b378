module

public import Erdos462.Problem
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Erdos462RH
open MeasureTheory Set Filter
open scoped Interval

theorem measurable_squareError (d : ℝ) : Measurable (squareError d) := by
  have ht := Chebyshev.theta_mono.measurable
  exact (((ht.comp (measurable_const.mul measurable_id)).sub ht).sub
    (measurable_const.mul measurable_id)).pow_const 2

theorem squareError_nonneg (d v : ℝ) : 0 ≤ squareError d v := sq_nonneg _

theorem integrable_squareError {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 ≤ d) :
    IntervalIntegrable (squareError d) volume a b := by
  let K := Chebyshev.theta ((1+d)*b) + Chebyshev.theta b + d*b
  have hc : IntervalIntegrable (fun _ : ℝ => K^2) volume a b := intervalIntegrable_const
  apply hc.mono_fun' (measurable_squareError d).aestronglyMeasurable
  rw [uIoc_of_le hab]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with v hv
  have hv0 : 0 ≤ v := ha.trans hv.1.le
  have hvb := hv.2
  have h1 := Chebyshev.theta_mono (mul_le_mul_of_nonneg_left hvb (show 0 ≤ 1+d by linarith))
  have h2 := Chebyshev.theta_mono hvb
  have h3 := mul_le_mul_of_nonneg_left hvb hd
  have ha' := Chebyshev.theta_nonneg ((1+d)*v)
  have hb' := Chebyshev.theta_nonneg v
  have hdv := mul_nonneg hd hv0
  rw [Real.norm_eq_abs, abs_of_nonneg (squareError_nonneg _ _)]
  unfold squareError
  dsimp [K]
  apply sq_le_sq' <;> linarith

/-- Restricting the Selberg integral to a smaller factor interval. -/
theorem local_moment_le {a b Y d : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ Y)
    (hd : 0 ≤ d) : (∫ v in a..b, squareError d v) ≤ Jtheta Y d := by
  apply intervalIntegral.integral_mono_interval ha hab hb
  · exact Filter.Eventually.of_forall (fun t => squareError_nonneg d t)
  · exact integrable_squareError (by norm_num) (ha.trans (hab.trans hb)) hd

/-- An exceptional set on which the squared error is at least k has controlled measure. -/
theorem exceptional_cost {a b Y d k : ℝ} {E : Set ℝ} (hE : MeasurableSet E)
    (hsub : E ⊆ Ioc a b) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ Y) (hd : 0 ≤ d)
    (hbad : ∀ v ∈ E, k ≤ squareError d v) : k * volume.real E ≤ Jtheta Y d := by
  have hi := (integrable_squareError (by linarith : 0 ≤ a) hab hd).1
  have hfinite : volume E ≠ ⊤ := (lt_of_le_of_lt (measure_mono hsub) measure_Ioc_lt_top).ne
  calc
    k * volume.real E ≤ ∫ v in E, squareError d v :=
      setIntegral_ge_of_const_le_real hE hfinite hbad (hi.mono_set hsub)
    _ ≤ ∫ v in Ioc a b, squareError d v :=
      setIntegral_mono_set hi (Filter.Eventually.of_forall (squareError_nonneg d)) (Filter.Eventually.of_forall (fun _ hx => hsub hx))
    _ = ∫ v in a..b, squareError d v := (intervalIntegral.integral_of_le hab).symm
    _ ≤ Jtheta Y d := local_moment_le ha hab hb hd

/-- The bad starts on the left-open band. Endpoints have measure zero. -/
def badStarts (a b d : ℝ) : Set ℝ :=
  Ioc a b ∩ {v | Chebyshev.theta ((1+d)*v) - Chebyshev.theta v < d*v/2}

theorem measurableSet_badStarts (a b d : ℝ) : MeasurableSet (badStarts a b d) := by
  have ht := Chebyshev.theta_mono.measurable
  exact measurableSet_Ioc.inter (measurableSet_lt
    ((ht.comp (measurable_const.mul measurable_id)).sub ht)
    ((measurable_const.mul measurable_id).div_const 2))

theorem badStarts_cost {a b Y d : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ Y)
    (hd : 0 ≤ d) : (d*a/2)^2 * volume.real (badStarts a b d) ≤ Jtheta Y d := by
  apply exceptional_cost (measurableSet_badStarts ..) (fun _ hv => hv.1) ha hab hb hd
  intro v hv
  have hav := mul_le_mul_of_nonneg_left hv.1.1.le hd
  have hlow : Chebyshev.theta ((1+d)*v) - Chebyshev.theta v < d*v/2 := hv.2
  have hneg : d*a/2 ≤ -(Chebyshev.theta ((1+d)*v) - Chebyshev.theta v - d*v) := by
    linarith only [hav, hlow]
  have hpos : 0 ≤ d*a/2 := by positivity
  simpa only [squareError, neg_sq] using (pow_le_pow_left₀ hpos hneg 2)

end Erdos462RH
