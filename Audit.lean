module

public import Erdos462Solution
public import Lean.Util.CollectAxioms
public import Lean.Elab.Command

open Lean Elab Command
elab "verify_axioms " n:ident : command => do
  let name ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo n
  let axioms ← Lean.collectAxioms name
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let extra := axioms.filter (fun a => !allowed.contains a)
  unless extra.isEmpty do throwError "Unexpected axioms in {name}: {extra}"
  logInfo m!"{name}: {axioms}"

example : Erdos462RH.ChirreHagen.Local36 := Erdos462RH.WithAlpoge.local36

open scoped BigOperators

example (x : ℝ) (hx : (9.6 : ℝ) * 10^37 ≤ x) :
    (14 : ℝ) / 9 ≤
      ∑ n ∈ (Finset.Icc ⌈x⌉₊ ⌊x + 384 * Real.sqrt x * (Real.log x)^2⌋₊).filter
        (fun n => 2 ≤ n ∧ ¬ n.Prime), (n.minFac : ℝ) / n :=
  Erdos462RH.WithAlpoge.composite_sum_384 x
    (le_trans (by norm_num : (96 : ℝ) * 10^36 ≤ (9.6 : ℝ) * 10^37) hx)

verify_axioms _root_.riemannHypothesis
verify_axioms Erdos462RH.WithAlpoge.local36
verify_axioms Erdos462RH.WithAlpoge.balanced_semiprimes
verify_axioms Erdos462RH.WithAlpoge.composite_sum_384

verify_axioms Erdos462Palomar.balanced_semiprimes
verify_axioms Erdos462Palomar.composite_sum_384
verify_axioms Erdos462Palomar.local_mean_square
