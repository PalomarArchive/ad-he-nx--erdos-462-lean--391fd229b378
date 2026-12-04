module

public import Erdos462.FromRiemannHypothesis

/-! # Explicit balanced semiprimes and the composite sum under classical RH -/

@[expose] public section
namespace Erdos462RH
open scoped BigOperators

theorem theorem_1_1_of_riemannHypothesis (rh : RiemannHypothesis) (x : ℝ) (hx : 96*10^36 ≤ x) :
    ∃ S : Finset ℕ,
      (∀ n ∈ S, x < (n : ℝ) ∧ (n : ℝ) < x + 384 * Real.sqrt x * (Real.log x)^2 ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p*q ∧
          Real.sqrt x / 2 < q ∧ (q : ℝ) < Real.sqrt x ∧ Real.sqrt x < p ∧
          (p : ℝ) < 3 * Real.sqrt x) ∧
      (14/3) * Real.sqrt x ≤ (S.card : ℝ) ∧
      14/9 ≤ ∑ n ∈ S, (n.minFac : ℝ) / n :=
  theorem_1_1_of_local36 (ChirreHagen.local36_of_riemannHypothesis rh) x hx

theorem composite_sum_384_of_riemannHypothesis (rh : RiemannHypothesis) (x : ℝ) (hx : 96*10^36 ≤ x) :
    14/9 ≤ ∑ n ∈ (Finset.Icc ⌈x⌉₊ ⌊x + 384 * Real.sqrt x * (Real.log x)^2⌋₊).filter
        (fun n => 2 ≤ n ∧ ¬ n.Prime), (n.minFac : ℝ) / n :=
  composite_sum_384_of_local36 (ChirreHagen.local36_of_riemannHypothesis rh) x hx

end Erdos462RH
