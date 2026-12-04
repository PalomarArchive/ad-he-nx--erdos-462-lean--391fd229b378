module

public import Erdos462.PrimePowers

/-! # The open-interval certificate and the closed composite sum -/

@[expose] public section

namespace Erdos462RH
open scoped BigOperators

/-- Express the canonical balanced set as a certificate in Mathlib notation. -/
theorem balanced_certificate_of_bounds (h : ExplicitBounds)
    (x : ℝ) (hx : 96*10^36 ≤ x) :
    ∃ S : Finset ℕ,
      (∀ n ∈ S, x < (n : ℝ) ∧ (n : ℝ) < x + 384 * Real.sqrt x * (Real.log x)^2 ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p*q ∧
          Real.sqrt x / 2 < q ∧ (q : ℝ) < Real.sqrt x ∧ Real.sqrt x < p ∧
          (p : ℝ) < 3 * Real.sqrt x) ∧
      (14/3) * Real.sqrt x ≤ (S.card : ℝ) ∧
      14/9 ≤ ∑ n ∈ S, (n.minFac : ℝ) / n := by
  classical
  obtain ⟨hcard, hmass⟩ := h x hx
  refine ⟨interiorProducts x, ?_, hcard, hmass⟩
  intro n hn
  have hbal : Balanced x n := (Finset.mem_filter.mp (interiorProducts_subset x hn)).2
  have hlt : (n : ℝ) < x + width 384 x := by
    unfold interiorProducts at hn
    exact (Finset.mem_filter.mp hn).2
  exact ⟨hbal.1, hlt, hbal.2⟩

/-- Express the composite sum from the two factor scales in Mathlib notation. -/
theorem composite_sum_384_of_twoScale (bounds : TwoScaleBound)
    (x : ℝ) (hx : 96*10^36 ≤ x) :
    14/9 ≤ ∑ n ∈ (Finset.Icc ⌈x⌉₊ ⌊x + 384 * Real.sqrt x * (Real.log x)^2⌋₊).filter
        (fun n => 2 ≤ n ∧ ¬ n.Prime), (n.minFac : ℝ) / n := by
  classical
  have h : 14/9 ≤ ∑ n ∈ composites 384 x, weight n := composite_mass_of_twoScale bounds hx
  have heq : composites 384 x
      = (Finset.Icc ⌈x⌉₊ ⌊x + 384 * Real.sqrt x * (Real.log x)^2⌋₊).filter
          (fun n => 2 ≤ n ∧ ¬ n.Prime) := by
    ext n
    simp only [composites, window, width, Composite, Finset.mem_filter]
  rw [heq] at h
  exact h

end Erdos462RH
