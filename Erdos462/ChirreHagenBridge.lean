module

public import Erdos462.LocalMoment
public import Erdos462.Statement

/-! Chirre and Hagen, (3.6), at the parameters used for their Theorem 2.
The conclusions below use the local integral inequality as an explicit premise. -/

@[expose] public section

namespace Erdos462RH
open scoped BigOperators

/-- Both factor scales are in the range of Chirre–Hagen's Theorem 2. -/
theorem psiAtFactors_of_local36 (h : ChirreHagen.Local36) : PsiAtFactors := by
  intro N hN Y hY
  have hYmin : (10 : ℝ)^13 ≤ Y := by
    rcases Set.mem_insert_iff.mp hY with rfl | hs
    · linarith
    · rw [Set.mem_singleton_iff.mp hs]
      linarith
  obtain ⟨hd, hdmax, _⟩ := delta_range hN
  exact ChirreHagen.theorem2_of_local36 h Y (delta N) hYmin hd hdmax

/-- The paper's open-interval count and weight, from (3.6). -/
theorem theorem_1_1_of_local36 (h : ChirreHagen.Local36) (x : ℝ) (hx : 96*10^36 ≤ x) :
    ∃ S : Finset ℕ,
      (∀ n ∈ S, x < (n : ℝ) ∧ (n : ℝ) < x + 384 * Real.sqrt x * (Real.log x)^2 ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p*q ∧
          Real.sqrt x / 2 < q ∧ (q : ℝ) < Real.sqrt x ∧ Real.sqrt x < p ∧
          (p : ℝ) < 3 * Real.sqrt x) ∧
      (14/3) * Real.sqrt x ≤ (S.card : ℝ) ∧
      14/9 ≤ ∑ n ∈ S, (n.minFac : ℝ) / n :=
  balanced_certificate_of_bounds (explicit_bounds_of_psi (psiAtFactors_of_local36 h)) x hx

/-- The mass of all composites in the closed window, with the same constants. -/
theorem composite_sum_384_of_local36 (h : ChirreHagen.Local36) (x : ℝ) (hx : 96*10^36 ≤ x) :
    14/9 ≤ ∑ n ∈ (Finset.Icc ⌈x⌉₊ ⌊x + 384 * Real.sqrt x * (Real.log x)^2⌋₊).filter
        (fun n => 2 ≤ n ∧ ¬ n.Prime), (n.minFac : ℝ) / n :=
  composite_sum_384_of_twoScale (twoScale_of_psi (psiAtFactors_of_local36 h)) x hx

end Erdos462RH
