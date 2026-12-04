module

public import Erdos462.LocalMoment

/-! The deduction of the fixed-parameter local estimate (3.6) from the
averaged estimate (3.4) in Chirre and Hagen, arXiv:2512.23534v1, Section 3.
All integrals are with respect to Lebesgue measure. -/

@[expose] public section

namespace Erdos462RH.ChirreHagen
open Real MeasureTheory Set

/-- The trivial-zero correction in the difference of the two explicit formulas.
The log-ratio is written as `log (1 + t)` to control it near zero. -/
noncomputable def trivialCorrection (d y : ℝ) : ℝ :=
  -(Real.log (1 + (d * (2+d) / (1+d)^2) / (y^2-1))) / 2

/-- In the range of (3.4), this is exactly the difference of logarithms in the paper. -/
theorem trivialCorrection_eq {d y : ℝ} (hd : 0 < d) (hy : 1 < y) :
    trivialCorrection d y =
      -(Real.log (1 - 1 / ((1+d)*y)^2) - Real.log (1 - 1/y^2)) / 2 := by
  have hd1 : 0 < 1+d := by linarith
  have hy2 : 1 < y^2 := by nlinarith
  have hdy : 1 < ((1+d)*y)^2 := by
    have := mul_lt_mul_of_pos_right (show 1 < 1+d by linarith) (by linarith : 0 < y)
    nlinarith [sq_nonneg ((1+d)*y - 1)]
  have ha : 0 < 1 - 1/y^2 := by rw [sub_pos, div_lt_one (by positivity)]; exact hy2
  have hb : 0 < 1 - 1/((1+d)*y)^2 := by rw [sub_pos, div_lt_one (by positivity)]; exact hdy
  rw [← Real.log_div hb.ne' ha.ne']
  unfold trivialCorrection
  congr 3
  field_simp [hd1.ne', ne_of_gt (sub_pos.mpr hy2), ne_of_gt (show 0 < y by linarith)]
  ring

private theorem abs_correction_le {d y : ℝ} (hd : 0 < d) (hy : 2 ≤ y) :
    |trivialCorrection d y| ≤ 2*d / y^2 := by
  have hp : 0 < y^2-1 := by nlinarith
  have hd1 : 0 < 1+d := by linarith
  let t := (d*(2+d)/(1+d)^2)/(y^2-1)
  have ht : 0 ≤ t := div_nonneg (by positivity) hp.le
  have hnum : d*(2+d)/(1+d)^2 ≤ 2*d := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg d, pow_pos hd 3]
  have ht' : t ≤ 2*d/(y^2-1) := div_le_div_of_nonneg_right hnum hp.le
  have hlog : Real.log (1+t) ≤ t := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+t by linarith)]
  have hlog0 : 0 ≤ Real.log (1+t) := Real.log_nonneg (by linarith)
  change |-(Real.log (1+t)) / 2| ≤ _
  rw [abs_div, abs_neg, abs_of_nonneg hlog0, abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (2*d/(y^2-1))/2 := by linarith
    _ ≤ _ := by
      have hy2 : 0 < y^2 := by positivity
      rw [div_le_div_iff₀ (by norm_num) hy2]
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]
      nlinarith [mul_nonneg hd.le (show 0 ≤ y^2-2 by nlinarith)]

private theorem correction_continuousOn {d a b : ℝ} (hd : 0 < d) (ha : 1 < a) (hab : a ≤ b) :
    ContinuousOn (trivialCorrection d) (uIcc a b) := by
  rw [uIcc_of_le hab]
  have hden (y : ℝ) (hy : y ∈ Icc a b) : 0 < y^2-1 := by nlinarith [hy.1]
  have ht (y : ℝ) (hy : y ∈ Icc a b) : 0 ≤ d*(2+d)/(1+d)^2/(y^2-1) :=
    div_nonneg (by positivity) (hden y hy).le
  unfold trivialCorrection
  fun_prop (disch := first | exact fun y hy => (hden y hy).ne' |
    exact fun y hy => ne_of_gt (by linarith [ht y hy]) | positivity)

/-- The nontrivial-zero contribution, specified using the arithmetic side of (3.2). -/
noncomputable def zeroPart (d y : ℝ) : ℝ := V d y - trivialCorrection d y

private theorem zeroPart_sq_ii {d a b : ℝ} (hd : 0 < d) (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun y => zeroPart d y ^ 2) volume a b := by
  have hc := correction_continuousOn hd ha hab
  have hψd : Monotone fun y : ℝ => Chebyshev.psi ((1+d)*y) :=
    fun u v huv => Chebyshev.psi_mono (mul_le_mul_of_nonneg_left huv (by linarith))
  have hψ : Monotone Chebyshev.psi := fun _ _ h => Chebyshev.psi_mono h
  have hid : IntervalIntegrable (fun y : ℝ => d*y) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hv : IntervalIntegrable (V d) volume a b :=
    (hψd.intervalIntegrable.sub hψ.intervalIntegrable).sub hid
  have hcross := hv.mul_continuousOn hc
  have hi := ((V_sq_ii hd (by linarith) hab).sub (hcross.const_mul 2)).add
    ((hc.pow 2).intervalIntegrable)
  apply hi.congr
  intro y _
  change V d y ^ 2 - 2 * (V d y * trivialCorrection d y) + trivialCorrection d y^2 =
    (V d y - trivialCorrection d y)^2
  ring

/-- Equation (3.4), with κ = 100 and λ = 1.677. The paper's strict bound implies this form. -/
def ZeroMean34At (x d : ℝ) : Prop :=
  (∫ ν in (1:ℝ)..1.677, ∫ y in x*ν/1.677..100*x*ν, zeroPart d y^2) ≤
    (2.0282 / (√6 * π)) * (100^2 + 1 / (1.677:ℝ)^2) * ((1.677:ℝ)^3+1) *
      d * Real.log (ell d / d)^2 * x^2

/-- The arithmetic form of (3.4) throughout its parameter range. -/
def ZeroMean34 : Prop := ∀ x d : ℝ, √2 * 1.677 ≤ x → 0 < d → d ≤ 1 / 10^13 →
  ZeroMean34At x d

private theorem sqrt_two_lb : (1.4 : ℝ) ≤ √2 := by
  rw [← Real.sqrt_sq (show (0:ℝ) ≤ 1.4 by norm_num)]
  exact Real.sqrt_le_sqrt (by norm_num)

/-- A fixed window lies inside every window in the average over ν. -/
theorem local_zeroPart_le_average {x d : ℝ} (hx : √2 * 1.677 ≤ x) (hd : 0 < d) :
    (1.677 - 1) * (∫ y in x..100*x, zeroPart d y^2) ≤
      ∫ ν in (1:ℝ)..1.677, ∫ y in x*ν/1.677..100*x*ν, zeroPart d y^2 := by
  let f := fun y : ℝ => zeroPart d y^2
  let a := x / 1.677
  let F := fun t : ℝ => ∫ y in a..t, f y
  have hx2 : 2 ≤ x := by linarith [sqrt_two_lb]
  have ha : 1 < a := by dsimp [a]; rw [lt_div_iff₀ (by norm_num)]; linarith
  have hnon (u v : ℝ) : 0 ≤ᵐ[volume.restrict (Ioc u v)] f :=
    Filter.Eventually.of_forall fun _ => sq_nonneg _
  have hF {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) : F s ≤ F t :=
    intervalIntegral.integral_mono_interval le_rfl hs hst (hnon a t)
      (zeroPart_sq_ii hd ha (hs.trans hst))
  have dom (ν : ℝ) (hν : ν ∈ Icc (1:ℝ) 1.677) :
      a ≤ x*ν/1.677 ∧ x*ν/1.677 ≤ x ∧ 100*x ≤ 100*x*ν := by
    dsimp [a]; constructor
    · rw [div_le_div_iff_of_pos_right (by norm_num)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ x) (sub_nonneg.mpr hν.1)]
    · constructor
      · rw [div_le_iff₀ (by norm_num)]
        exact mul_le_mul_of_nonneg_left hν.2 (by linarith)
      · nlinarith [mul_nonneg (by linarith : 0 ≤ x) (sub_nonneg.mpr hν.1)]
  have huw : uIcc (1:ℝ) 1.677 = Icc 1 1.677 := uIcc_of_le (by norm_num)
  have hlo : MonotoneOn (fun ν : ℝ => F (x*ν/1.677)) (uIcc 1 1.677) := by
    rw [huw]; intro u hu v _ huv
    exact hF (dom u hu).1 (by gcongr)
  have hhi : MonotoneOn (fun ν : ℝ => F (100*x*ν)) (uIcc 1 1.677) := by
    rw [huw]; intro u hu v _ huv
    obtain ⟨hl, hm, ht⟩ := dom u hu
    exact hF (by linarith) (mul_le_mul_of_nonneg_left huv (by linarith))
  have hi : IntervalIntegrable (fun ν : ℝ => ∫ y in x*ν/1.677..100*x*ν, f y)
      volume 1 1.677 := by
    apply (hhi.intervalIntegrable.sub hlo.intervalIntegrable).congr
    intro ν hν
    have hh := uIoc_subset_uIcc hν
    rw [huw] at hh
    obtain ⟨hl, hm, ht⟩ := dom ν hh
    have e := intervalIntegral.integral_add_adjacent_intervals
      (zeroPart_sq_ii hd ha hl) (zeroPart_sq_ii hd (ha.trans_le hl) (by linarith : x*ν/1.677 ≤ 100*x*ν))
    change F (100*x*ν) - F (x*ν/1.677) = _
    dsimp [F,f] at *
    linarith
  have hm := intervalIntegral.integral_mono_on (show (1:ℝ) ≤ 1.677 by norm_num)
    (intervalIntegrable_const (c := ∫ y in x..100*x, f y)) hi (fun ν hν => by
      obtain ⟨hl, hm, ht⟩ := dom ν hν
      exact intervalIntegral.integral_mono_interval hm (by linarith) ht (hnon _ _)
        (zeroPart_sq_ii hd (ha.trans_le hl) (by linarith)))
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using hm

private theorem correction_sq_block {a b d : ℝ} (hd : 0 < d) (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ y in a..b, trivialCorrection d y^2) ≤ (b-a) * (2*d/a^2)^2 := by
  have hc : ContinuousOn (fun y => trivialCorrection d y^2) (uIcc a b) :=
    (correction_continuousOn hd (by linarith : 1 < a) hab).pow 2
  have h := intervalIntegral.integral_mono_on (μ := volume) hab hc.intervalIntegrable
    (intervalIntegrable_const (c := (2*d/a^2)^2)) (fun y hy => by
      have hpoint := abs_correction_le hd (ha.trans hy.1)
      have hu : 2*d/y^2 ≤ 2*d/a^2 := div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_left₀ (by linarith) hy.1 2)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hpoint.trans hu) 2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using h

/-- An elementary integral estimate for the trivial zeros. -/
theorem correction_integral {x d : ℝ} (hd : 0 < d) (hx : 2 ≤ x) :
    (∫ y in x..100*x, trivialCorrection d y^2) ≤ 13.5 * d^2 / x^3 := by
  have h1 := correction_sq_block hd hx (by linarith : x ≤ 4*x)
  have h2 := correction_sq_block hd (by linarith : 2 ≤ 4*x) (by linarith : 4*x ≤ 100*x)
  have i1 : IntervalIntegrable (fun y => trivialCorrection d y^2) volume x (4*x) :=
    ((correction_continuousOn hd (by linarith : 1 < x)
    (by linarith : x ≤ 4*x)).pow 2).intervalIntegrable
  have i2 : IntervalIntegrable (fun y => trivialCorrection d y^2) volume (4*x) (100*x) :=
    ((correction_continuousOn hd (by linarith : 1 < 4*x)
    (by linarith : 4*x ≤ 100*x)).pow 2).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  apply (add_le_add h1 h2).trans_eq
  field_simp [ne_of_gt (show 0 < x by linarith)]
  ring

theorem scale_log_lower {d : ℝ} (hd : 0 < d) (hmax : d ≤ 1/10^13) :
    25 ≤ Real.log (ell d/d) := by
  have hs : 1 ≤ √(1+d) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+d by linarith)
  have he : 2 ≤ ell d := by unfold ell; linarith
  have hlarge : (2:ℝ)^40 ≤ ell d/d := by
    rw [le_div_iff₀ hd]
    norm_num at hmax ⊢
    linarith
  have h := Real.log_le_log (by norm_num) hlarge
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

private theorem correction_scaled {x d : ℝ} (hx : √2 * 1.677 ≤ x) (hd : 0 < d)
    (hmax : d ≤ 1/10^13) :
    (∫ y in x..100*x, trivialCorrection d y^2) ≤
      (13 / 10^18 * ((1.677:ℝ)^3-1/(100:ℝ)^3) * ((1.677+1)/1.677^2)) *
        d * Real.log (ell d/d)^2 * x^2 := by
  have hx' : (2.25:ℝ) ≤ x := by linarith [sqrt_two_lb]
  have hx0 : 0 < x := by linarith
  have h5 : 50 ≤ x^5 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.25) hx' 5
    norm_num at this
    linarith
  have hL : 625 ≤ Real.log (ell d/d)^2 := by
    have := scale_log_lower hd hmax
    nlinarith [sq_nonneg (Real.log (ell d/d) - 25)]
  have hLx := mul_le_mul hL h5 (by norm_num : (0:ℝ) ≤ 50) (sq_nonneg _)
  let k : ℝ := 13 / 10^18 * ((1.677:ℝ)^3-1/(100:ℝ)^3) * ((1.677+1)/1.677^2)
  have hk : (5:ℝ)/10^17 ≤ k := by norm_num [k]
  have hM : 13.5*d ≤ k * (Real.log (ell d/d)^2 * x^5) := by
    apply le_trans _ (mul_le_mul hk hLx (by norm_num) (by dsimp [k]; norm_num))
    linarith
  apply (correction_integral hd (by linarith : 2 ≤ x)).trans
  rw [div_le_iff₀ (by positivity)]
  calc 13.5 * d^2 ≤ (k*(Real.log (ell d/d)^2*x^5))*d := by
         convert mul_le_mul_of_nonneg_right hM hd.le using 1
         ring
    _ = _ := by dsimp [k]; ring

/-- The nontrivial-zero bound (3.4) suffices for (3.6), including the exact coefficient.
The correction integral and the removal of the average are proved above. -/
theorem local36_at_of_zeroMean34_at {x d : ℝ} (hx : √2 * 1.677 ≤ x) (hd : 0 < d)
    (hmax : d ≤ 1 / 10^13) (hz : ZeroMean34At x d) :
    (∫ y in x..100*x, V d y^2) ≤ Ccal 100 1.677 (5/10^11) * d *
        Real.log (ell d/d)^2 * x^2 := by
  have hx2 : 2 ≤ x := by linarith [sqrt_two_lb]
  have hx100 : x ≤ 100*x := by linarith
  let η : ℝ := 5/10^11
  let M := d * Real.log (ell d/d)^2 * x^2
  let A := (2.0282 / (√6 * π)) * (100^2 + 1/(1.677:ℝ)^2) *
    ((1.677^3+1)/(1.677-1))
  let B : ℝ := 13 / 10^18 * ((1.677:ℝ)^3-1/(100:ℝ)^3) * ((1.677+1)/1.677^2)
  have he : 0 < η := by norm_num [η]
  have ha : (∫ y in x..100*x, zeroPart d y^2) ≤ A*M := by
    have hut := (local_zeroPart_le_average hx hd).trans hz
    apply le_of_mul_le_mul_left (a := 1.677-1) _ (by norm_num : (0:ℝ) < 1.677-1)
    apply hut.trans_eq
    dsimp [A,M]; ring
  have hb : (∫ y in x..100*x, trivialCorrection d y^2) ≤ B*M := by
    apply (correction_scaled hx hd hmax).trans_eq
    dsimp [B,M]; ring
  have ia := zeroPart_sq_ii hd (by linarith : 1 < x) hx100
  have ib : IntervalIntegrable (fun y => trivialCorrection d y^2) volume x (100*x) :=
    ((correction_continuousOn hd (by linarith : 1 < x) hx100).pow 2).intervalIntegrable
  have hyoung (a b : ℝ) : (a+b)^2 ≤ (1+η)*a^2 + (1+1/η)*b^2 := by
    field_simp
    nlinarith [sq_nonneg (η*a-b)]
  have hs := intervalIntegral.integral_mono_on hx100 (V_sq_ii hd (by linarith) hx100)
    ((ia.const_mul (1+η)).add (ib.const_mul (1+1/η))) (fun y _ => by
      simpa only [zeroPart, sub_add_cancel] using hyoung (zeroPart d y) (trivialCorrection d y))
  rw [intervalIntegral.integral_add (ia.const_mul (1+η)) (ib.const_mul (1+1/η)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hs
  apply hs.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1+η))
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1+1/η))).trans_eq
  dsimp [M,A,B,η,Ccal]
  ring

theorem local36_of_zeroMean34 (hz : ZeroMean34) : Local36 :=
  fun x d hx hd hmax => local36_at_of_zeroMean34_at hx hd hmax (hz x d hx hd hmax)

end Erdos462RH.ChirreHagen
