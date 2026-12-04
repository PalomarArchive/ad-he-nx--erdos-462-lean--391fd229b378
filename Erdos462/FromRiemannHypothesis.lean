module

public import Erdos462.ClassicalInputs
public import Erdos462.Count.C
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Hadamard
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth

/-! # The local mean-square bound under the classical Riemann hypothesis -/

@[expose] public section
namespace Erdos462RH.ChirreHagen.Spectral
open Complex TauCeti.LFunctions

theorem finiteXiBound_proved : FiniteXiBound := by
  intro s hs A
  have hh : 1 ≤ s.re := by linarith
  have hz := zetaEntireCompletion_ne_zero_of_one_le_re hh
  have h0 : zetaEntireCompletion 0 ≠ 0 := by simp
  have hle (z : ℂ) (h : zetaEntireCompletion z = 0) : z.re ≤ s.re :=
    ((re_mem_Ioo_of_zetaEntireCompletion_eq_zero h).2.le).trans hh
  have H := riemannZetaData_hasFunctionalEquation.sum_analyticOrderNatAt_entireCompletion_mul_re_one_div_sub_le
    riemannZetaData_hasMeromorphicContinuation
    (by simpa only [riemannZetaData_entireCompletion] using orderLE_zetaEntireCompletion)
    (by simpa only [riemannZetaData_entireCompletion] using h0)
    (by simpa only [riemannZetaData_entireCompletion] using hz)
    (by simpa only [riemannZetaData_entireCompletion] using hle) A
  have ex : zetaEntireCompletion = xi := funext fun z => zetaEntireCompletion_def z
  simpa only [riemannZetaData_entireCompletion, ex] using H

theorem positive_count_proved (T : ℝ) (hT : 1000 ≤ T) :
    |(NT T : ℝ) - ZeroCounts.Mt T| ≤ ZeroCounts.Rt T := by
  have hu := SchoenfeldS1.NT_le_Mt_add_RtB (show 14 ≤ T by linarith)
  have hl := SchoenfeldS1.Mt_sub_RtB_le_NT hT
  change (SchoenfeldS1.NT T : ℝ) ≤ ZeroCounts.Mt T + ZeroCounts.Rt T at hu
  change ZeroCounts.Mt T - ZeroCounts.Rt T ≤ (SchoenfeldS1.NT T : ℝ) at hl
  change |(SchoenfeldS1.NT T : ℝ) - ZeroCounts.Mt T| ≤ ZeroCounts.Rt T
  rw [abs_le]
  constructor <;> linarith

end Erdos462RH.ChirreHagen.Spectral

namespace Erdos462RH.ChirreHagen
theorem local36_of_riemannHypothesis (rh : RiemannHypothesis) : Local36 :=
  Spectral.local36_of_xi_and_positive_count rh Spectral.finiteXiBound_proved Spectral.positive_count_proved
end Erdos462RH.ChirreHagen
