module

public import WithAlpoge

/-! # Proofs of the three Palomar statements -/

@[expose] public section
open scoped BigOperators
namespace Erdos462Palomar

/-- Counts distinct balanced semiprimes in the open interval and bounds their combined least-prime-factor weight. -/
theorem balanced_semiprimes (x : ℝ) (hx : 96*10^36 ≤ x) :
    ∃ S : Finset ℕ,
      (∀ n ∈ S, x < (n : ℝ) ∧ (n : ℝ) < x + 384 * Real.sqrt x * (Real.log x)^2 ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p*q ∧
          Real.sqrt x / 2 < q ∧ (q : ℝ) < Real.sqrt x ∧ Real.sqrt x < p ∧
          (p : ℝ) < 3 * Real.sqrt x) ∧
      (14/3) * Real.sqrt x ≤ (S.card : ℝ) ∧
      14/9 ≤ ∑ n ∈ S, (n.minFac : ℝ) / n :=
  Erdos462RH.WithAlpoge.balanced_semiprimes x hx

/-- Bounds the sum of the least prime factor divided by the integer over all composites in the closed interval. -/
theorem composite_sum_384 (x : ℝ) (hx : 96*10^36 ≤ x) :
    14/9 ≤ ∑ n ∈ (Finset.Icc ⌈x⌉₊ ⌊x + 384 * Real.sqrt x * (Real.log x)^2⌋₊).filter
        (fun n => 2 ≤ n ∧ ¬ n.Prime), (n.minFac : ℝ) / n :=
  Erdos462RH.WithAlpoge.composite_sum_384 x hx

/-- Chirre and Hagen’s inequality (3.6) at the parameter values used for the explicit interval. -/
theorem local_mean_square (x δ : ℝ) (hx : Real.sqrt 2 * 1.677 ≤ x)
    (hδ : 0 < δ) (hmax : δ ≤ 1 / 10^13) :
    let κ : ℝ := 100
    let lam : ℝ := 1.677
    let η : ℝ := 5 / 10^11
    let A := (1 + η) * (2.0282 / (Real.sqrt 6 * Real.pi)) * (κ^2 + 1 / lam^2) *
        ((lam^3 + 1) / (lam - 1)) +
        13 / 10^18 * (1 + 1 / η) * (lam^3 - 1 / κ^3) * ((lam + 1) / lam^2)
    ∫ y in x..100*x, (Chebyshev.psi ((1+δ)*y) - Chebyshev.psi y - δ*y)^2
      ≤ A * δ * Real.log ((Real.sqrt (1+δ) + 1)/δ)^2 * x^2 :=
  Erdos462RH.WithAlpoge.local36 x δ hx hδ hmax

end Erdos462Palomar
