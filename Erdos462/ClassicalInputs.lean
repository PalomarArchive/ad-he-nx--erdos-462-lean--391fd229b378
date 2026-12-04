module
public import Erdos462.CompletedRows
public import Erdos462.PositiveZeroCount
public import Erdos462.ChirreHagenBridge

/-! # The published local inequality from its two classical zero estimates -/

@[expose] public section
namespace Erdos462RH.ChirreHagen.Spectral
/-- The finite ξ partial-fraction bound and the classical two-sided positive zero count
supply the two zero estimates required by the local mean-square theorem. -/
theorem local36_of_xi_and_positive_count (rh : RiemannHypothesis)
    (hxi : FiniteXiBound)
    (hcount : ∀ T : ℝ, 1000 ≤ T → |(NT T : ℝ) - ZeroCounts.Mt T| ≤ ZeroCounts.Rt T) :
    Local36 :=
  local36_of_row_and_count rh (row_of_finiteXiBound rh hxi) (backlund_of_positive_count rh hcount)

end Erdos462RH.ChirreHagen.Spectral
