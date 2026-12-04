module

public import Erdos462.PrimePrimitive

/-! # From a single integrated von Mangoldt formula to all relative increments -/

@[expose] public section
namespace Erdos462RH.ChirreHagen.Spectral
open Complex Real MeasureTheory Set Filter Topology
variable {ι : Type*}

noncomputable def rawSum (s : Finset ι) (γ : ι → ℝ) (y : ℝ) : ℂ :=
  ∑ i ∈ s, (y:ℂ)^(rho γ i + 1)/(rho γ i*(rho γ i+1))

noncomputable def rawMain (A B y : ℝ) : ℝ :=
  y^2/2 - psiOne y - trivialPrimitive y + A*y + B

private noncomputable def smoothRaw (A y : ℝ) := y^2/2 - trivialPrimitive y + A*y

private noncomputable def rawSlope (A t : ℝ) := t - Real.log (1-(t^2)⁻¹)/2 + A

private theorem raw_deriv (A : ℝ) {y : ℝ} (hy : 1 < y) :
    HasDerivAt (smoothRaw A) (rawSlope A y) y := by
  have hh := ((((hasDerivAt_pow 2 y).div_const 2).sub (trivialPrimitive_deriv hy)).add
    ((hasDerivAt_id y).const_mul A))
  convert hh using 1
  · rfl
  · unfold rawSlope
    simp

private theorem slope_cont (A : ℝ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ContinuousOn (rawSlope A) (uIcc a b) := by
  rw [uIcc_of_le hab]
  have h {y : ℝ} (hy : y ∈ Icc a b) : 1-(y^2)⁻¹ ≠ 0 := by
    have hh : 1 < y^2 := by nlinarith [hy.1, sq_nonneg (y-1)]
    rw [inv_eq_one_div]; exact (sub_pos.mpr ((div_lt_one (by linarith)).mpr hh)).ne'
  have h2 (y : ℝ) (hy : y ∈ Icc a b) : y^2 ≠ 0 := pow_ne_zero 2 (by linarith [hy.1])
  unfold rawSlope
  fun_prop (disch := first | exact fun y hy => h hy |
    exact h2)

private theorem rawMain_diff {a b : ℝ} (A B : ℝ) (ha : 1 < a) (hab : a ≤ b) :
    rawMain A B b - rawMain A B a =
    ∫ t in a..b, rawSlope A t - Chebyshev.psi t := by
  have hp : Monotone Chebyshev.psi := fun _ _ h => Chebyshev.psi_mono h
  have hs := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := smoothRaw A) (f' := rawSlope A)
    (fun t ht => raw_deriv A (by rw [uIcc_of_le hab] at ht; linarith [ht.1]))
    (slope_cont A ha hab).intervalIntegrable
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (a := 0) (b := a) (c := b) (μ := volume) hp.intervalIntegrable hp.intervalIntegrable
  rw [intervalIntegral.integral_sub (slope_cont A ha hab).intervalIntegrable hp.intervalIntegrable, hs]
  simp only [rawMain, smoothRaw, psiOne_eq_integral (show 0 ≤ a by linarith),
    psiOne_eq_integral (show 0 ≤ b by linarith)]
  linarith

private theorem raw_interval_integrable (A : ℝ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => rawSlope A t - Chebyshev.psi t) volume a b :=
  (slope_cont A ha hab).intervalIntegrable.sub
    (show Monotone Chebyshev.psi from fun _ _ h => Chebyshev.psi_mono h).intervalIntegrable

private theorem relative_rawMain {d a b : ℝ} (A B : ℝ) (hd : 0 < d) (ha : 1 < a) (hab : a ≤ b) :
    (rawMain A B ((1+d)*b)-rawMain A B ((1+d)*a))/(1+d) -
      (rawMain A B b - rawMain A B a) = -(∫ y in a..b, V d y - Bf d y) := by
  let k := 1+d
  have hk : 0 < k := by dsimp [k]; linarith
  have hak : 1 < k*a := by dsimp [k]; nlinarith [mul_pos hd (show 0 < a by linarith)]
  have habk := mul_le_mul_of_nonneg_left hab hk.le
  let F := fun t => rawSlope A t - Chebyshev.psi t
  change (rawMain A B (k*b)-rawMain A B (k*a))/k - _ = _
  rw [rawMain_diff A B hak habk, rawMain_diff A B ha hab]
  have hc := intervalIntegral.integral_comp_mul_left F (a := a) (b := b) hk.ne'
  rw [smul_eq_mul] at hc
  change (∫ t in k*a..k*b, F t)/k - (∫ t in a..b, F t) = _
  rw [div_eq_inv_mul, ← hc]
  have hi : IntervalIntegrable (fun t => F (k*t)) volume a b :=
    by
    simpa [mul_div_cancel_left₀ _ hk.ne', F] using
      (raw_interval_integrable A hak habk).comp_mul_left (c := k)
  rw [← intervalIntegral.integral_sub hi (raw_interval_integrable A ha hab), ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp [F,rawSlope,V,Bf,k]
  ring

/-- Two evaluations of a single primitive give the finite primitive of a relative increment. -/
theorem finite_relative_raw (Z : Finset ι) (γ : ι → ℝ) {d y : ℝ}
    (hd : 0 < d) (hy : 0 < y) :
    primitive Z (cδ γ d) γ y = rawSum Z γ ((1+d)*y)/(1+d:ℝ) - rawSum Z γ y := by
  unfold primitive rawSum
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hk : 0 < 1+d := by linarith
  have hkc : ((1+d:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  rw [ofReal_mul, mul_cpow_ofReal_nonneg hk.le hy.le, cpow_add _ _ hkc, cpow_one]
  unfold cδ
  field_simp
  <;> ring

/-- The absolutely convergent integrated formula is needed for only one arithmetic
function. The arbitrary affine terms cancel from every relative interval. -/
theorem integrated_of_raw {γ : ι → ℝ} {Z : ℕ → Finset ι} {A B : ℝ}
    (hr : ∀ y : ℝ, 1 < y → Tendsto (fun n => (rawSum (Z n) γ y).re) atTop (𝓝 (rawMain A B y)))
    {d : ℝ} (hd : 0 < d) : IntegratedA γ Z d := by
  intro a b ha hab
  have hy (t : ℝ) (ht : 1 < t) : 1 < (1+d)*t := by nlinarith [mul_pos hd (show 0 < t by linarith)]
  have hb : 1 < b := ha.trans_le hab
  have h := ((((hr _ (hy _ hb)).sub (hr _ (hy _ ha))).div_const (1+d)).sub ((hr _ hb).sub (hr _ ha)))
  rw [relative_rawMain A B hd ha hab] at h
  refine h.congr' (.of_forall fun n => ?_)
  dsimp only
  rw [finite_relative_raw _ _ hd (by linarith : 0 < a), finite_relative_raw _ _ hd (by linarith : 0 < b)]
  simp only [sub_re, Complex.div_ofReal_re]
  ring

end Erdos462RH.ChirreHagen.Spectral
