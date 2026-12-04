module

public import Main
public import Erdos462.RHConclusion

/-! # Applying the community formalization of Alpöge's theorem
The Lake manifest pins both the RH formalization and its dependencies. -/

@[expose] public section
open scoped BigOperators

namespace Erdos462RH.WithAlpoge
theorem local36 : Erdos462RH.ChirreHagen.Local36 :=
  Erdos462RH.ChirreHagen.local36_of_riemannHypothesis _root_.riemannHypothesis

theorem balanced_semiprimes (x : ℝ) (hx : 96*10^36 ≤ x) :
    ∃ S : Finset ℕ,
      (∀ n ∈ S, x < (n : ℝ) ∧ (n : ℝ) < x + 384 * Real.sqrt x * (Real.log x)^2 ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p*q ∧
          Real.sqrt x / 2 < q ∧ (q : ℝ) < Real.sqrt x ∧ Real.sqrt x < p ∧
          (p : ℝ) < 3 * Real.sqrt x) ∧
      (14/3) * Real.sqrt x ≤ (S.card : ℝ) ∧
      14/9 ≤ ∑ n ∈ S, (n.minFac : ℝ) / n :=
  theorem_1_1_of_local36 local36 x hx

theorem composite_sum_384 (x : ℝ) (hx : 96*10^36 ≤ x) :
    14/9 ≤ ∑ n ∈ (Finset.Icc ⌈x⌉₊ ⌊x + 384 * Real.sqrt x * (Real.log x)^2⌋₊).filter
        (fun n => 2 ≤ n ∧ ¬ n.Prime), (n.minFac : ℝ) / n :=
  composite_sum_384_of_local36 local36 x hx

end Erdos462RH.WithAlpoge
