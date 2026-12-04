module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Chebyshev

/-! # The real interval, balanced prime products, and the relative theta integral -/

@[expose] public section

namespace Erdos462RH
open scoped BigOperators

noncomputable def width (C x : ℝ) : ℝ := C * Real.sqrt x * (Real.log x)^2

noncomputable def window (C x : ℝ) : Finset ℕ :=
  Finset.Icc ⌈x⌉₊ ⌊x + width C x⌋₊

noncomputable def weight (n : ℕ) : ℝ := (n.minFac : ℝ) / n

def Composite (n : ℕ) : Prop := 2 ≤ n ∧ ¬ n.Prime

noncomputable def composites (C x : ℝ) : Finset ℕ := by
  classical exact (window C x).filter Composite

def Balanced (x : ℝ) (n : ℕ) : Prop :=
  x < (n : ℝ) ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p*q ∧
    Real.sqrt x / 2 < q ∧ (q : ℝ) < Real.sqrt x ∧ Real.sqrt x < p ∧
    (p : ℝ) < 3 * Real.sqrt x

noncomputable def productsAt (C x : ℝ) : Finset ℕ := by
  classical exact (window C x).filter (Balanced x)

noncomputable def products (x : ℝ) : Finset ℕ := productsAt 384 x

noncomputable def squareError (d v : ℝ) : ℝ :=
  (Chebyshev.theta ((1+d)*v) - Chebyshev.theta v - d*v)^2

/-- Unweighted relative Selberg integral, Chirre–Hagen (1.1). -/
noncomputable def Jtheta (Y d : ℝ) : ℝ := ∫ v in (1 : ℝ)..Y, squareError d v

end Erdos462RH
