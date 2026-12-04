module

public import Erdos462.SpectralMoment
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Dilation averages of finite critical-line sums

A backward average shortens each Fourier coefficient. Its real part is a
difference of finite primitives. Thus the integrated explicit formula can be
used without differentiating a conditionally convergent series of zeros. -/

@[expose] public section
namespace Erdos462RH.ChirreHagen.Spectral
open Complex Real MeasureTheory Set Filter Topology
variable {ι : Type*}

/-- Multiplier of the average over the dilation interval [1-h,1]. -/
noncomputable def multiplier (γ : ι → ℝ) (h : ℝ) (i : ι) : ℂ :=
  (1-((1-h : ℝ) : ℂ)^(rho γ i+1))/((h : ℂ)*(rho γ i+1))

theorem norm_multiplier_le_one {γ : ι → ℝ} {h : ℝ} (hh : 0 < h) (hh1 : h < 1)
    (i : ι) : ‖multiplier γ h i‖ ≤ 1 := by
  have hi := integral_cpow (a := 1-h) (b := 1)
    (r := rho γ i) (Or.inl (by norm_num [rho]))
  have hnum : ∀ t ∈ uIoc (1-h) 1, ‖(t : ℂ) ^ rho γ i‖ ≤ 1 := by
    intro t ht
    rw [uIoc_of_le (by linarith)] at ht
    rw [norm_cpow_eq_rpow_re_of_pos (by linarith [ht.1] : 0 < t)]
    apply Real.rpow_le_one (by linarith [ht.1]) ht.2
    norm_num [rho]
  have hv := intervalIntegral.norm_integral_le_of_norm_le_const hnum
  rw [hi] at hv
  have he : multiplier γ h i = (((1 : ℂ) ^ (rho γ i+1) -
      ((1-h : ℝ) : ℂ)^(rho γ i+1))/(rho γ i+1))/h := by
    simp [multiplier, div_div, mul_comm]
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, div_le_one hh]
  simpa [abs_of_pos hh] using hv

/-- Finite primitive with derivative P s c γ on the positive half-line. -/
noncomputable def primitive (s : Finset ι) (c : ι → ℂ) (γ : ι → ℝ) (y : ℝ) : ℂ :=
  ∑ i ∈ s, c i * (y : ℂ)^(rho γ i+1)/(rho γ i+1)

/-- The averaged finite sum is exactly a difference quotient of the primitive. -/
theorem average_eq {γ : ι → ℝ} (s : Finset ι) (c : ι → ℂ) {h y : ℝ}
    (hh : 0 < h) (hh1 : h < 1) (hy : 0 < y) :
    P s (fun i => c i * multiplier γ h i) γ y =
      (primitive s c γ y - primitive s c γ ((1-h)*y))/(↑h*↑y) := by
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  unfold P primitive
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  change c i * multiplier γ h i * (y:ℂ)^rho γ i = _
  rw [ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by linarith : 0 ≤ 1-h) hy.le,
    cpow_add _ _ hy', cpow_one]
  unfold multiplier
  field_simp
  <;> ring

/-- Real interval differences of the integrated zero sum. Only the primitive,
which has an additional divisor ρ+1, occurs in this analytic hypothesis. -/
def IntegratedA (γ : ι → ℝ) (Z : ℕ → Finset ι) (d : ℝ) : Prop :=
  ∀ a b : ℝ, 1 < a → a ≤ b →
    Tendsto (fun n => (primitive (Z n) (cδ γ d) γ b -
      primitive (Z n) (cδ γ d) γ a).re) atTop
      (𝓝 (-(∫ y in a..b, V d y - Bf d y)))

/-- The arithmetic average obtained from the integrated explicit formula. -/
noncomputable def arithAverage (d h y : ℝ) : ℝ :=
  -(∫ t in ((1-h)*y)..y, V d t - Bf d t)/(h*y)

theorem re_average_limit {γ : ι → ℝ} {Z : ℕ → Finset ι} {d h y : ℝ}
    (he : IntegratedA γ Z d) (hh : 0 < h) (hh4 : h ≤ 1/4) (hy : 2 ≤ y) :
    Tendsto (fun n => (P (Z n) (fun i => cδ γ d i * multiplier γ h i) γ y).re)
      atTop (𝓝 (arithAverage d h y)) := by
  have hy0 : 0 < y := by linarith
  have ha : 1 < (1-h)*y := by nlinarith [mul_nonneg (sub_nonneg.mpr hh4) hy0.le]
  have hb : (1-h)*y ≤ y := by nlinarith [mul_pos hh hy0]
  have ht := (he _ _ ha hb).div_const (h*y)
  refine ht.congr' (.of_forall fun n => ?_)
  dsimp only
  rw [average_eq (Z n) (cδ γ d) hh (by linarith) hy0, ← ofReal_mul, Complex.div_ofReal_re]

end Erdos462RH.ChirreHagen.Spectral
