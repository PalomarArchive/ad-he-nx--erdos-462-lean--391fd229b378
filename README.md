# Balanced semiprimes in short intervals and Erdős problem 462

Adam Henriksson

For every real x ≥ 9.6 × 10³⁷, the open interval from x to x + 384√x(log x)² contains at least (14/3)√x distinct products n = pq of primes with √x/2 < q < √x < p < 3√x. Write P⁻(n) for the least prime factor of n. These products contribute at least 14/9 to the sum of P⁻(n)/n. The same lower bound holds over all composites in the closed interval. Logarithms are natural.

[Erdos462Challenge.lean](Erdos462Challenge.lean) states the count, the composite sum, and Chirre and Hagen’s local mean-square inequality at the parameters used in the proof. [Erdos462Solution.lean](Erdos462Solution.lean) proves all three. The interval results have the sole hypothesis x ≥ 9.6 × 10³⁷.

Use `import Erdos462` to access all three theorems in the `Erdos462Palomar` namespace.

## Relation to Erdős problem 462

Erdős and Graham asked whether some fixed C > 0 gives a positive lower bound for the sum of P⁻(n)/n over all integers in [x, x + C√x(log x)²] for every sufficiently large x. Their preceding sum excludes primes. The composite-only bound above answers both readings with C = 384, since restoring prime terms only increases the sum. In the printed strict inequality one may take c′ = 1. The paper also treats every fixed C > 0 in Theorem 1.2. The interval statements selected here formalize Theorem 1.1 and its consequence at C = 384. [Erdős and Graham, p. 92](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf) · [Theorem 1.1](https://doi.org/10.5281/zenodo.24422158)

Tao observed that the composite question leads to products of two primes near √x, as Zhang records in §1.1. Here the prime factors are on opposite sides of √x. For n = pq with q < p, the weight is 1/p, so each counted product contributes at least 1/(3√x). Related RH-conditional treatments include work by Mori, lixiang90 and Martins. [Tao’s comment](https://www.erdosproblems.com/forum/thread/462) · [Zhang, §1.1](https://arxiv.org/html/2608.24930v2#S1.SS1) · [Mori](https://doi.org/10.5281/zenodo.24210937) · [lixiang90](https://github.com/lixiang90/jsp-375-selberg-semiprimes/tree/beb0207cfee1a14b8b957a39ab7806a67f92310b) · [Martins](https://doi.org/10.5281/zenodo.24431352)

The third theorem bounds the integral on [x, 100x] of the squared error in approximating ψ((1+δ)y) − ψ(y) by δy. Here ψ sums log p over prime powers pᵏ up to its argument, k ≥ 1. The bound is Chirre and Hagen’s (3.6) with κ = 100, λ = 1.677 and η = 5 × 10⁻¹¹, valid for x ≥ √2 · λ and 0 < δ ≤ 10⁻¹³. Applied at two factor scales, it controls the measure of starts where a prime interval contains too few primes. Integrating the resulting pair count gives distinct products after accounting for the measure of starts at which each pair can occur. [Chirre and Hagen, §3](https://arxiv.org/html/2512.23534v1#S3) · [Factor-scale deduction](Erdos462/ChirreHagenBridge.lean)

The Lean proof derives (3.6) from Mathlib’s classical Riemann hypothesis and supplies that hypothesis with `riemannHypothesis` from the pinned readable edition of Levent Alpöge’s proof. All three submitted statements therefore have their RH input discharged in Lean. [Analytic implication](Erdos462/FromRiemannHypothesis.lean) · [Application](WithAlpoge.lean) · [RH source and credits](https://github.com/leanprover-community/riemann-hypothesis/blob/c72fa175a5edcfeeed9f7bda4cee0fe295f428ae/NOTICE)

## Verification

With the pinned Lean toolchain installed, run the build and axiom audit from the repository root.

```sh
lake build
lake env lean Audit.lean
```

For the sandboxed comparison, use a fresh checkout with no existing `.lake` directory and run `lake comparator --config comparator.json` on Linux with bubblewrap installed as an unprivileged user. The challenge imports only Mathlib modules. Its three deliberate placeholders specify the targets. The solution supplies their proofs. The axiom audit allows only propositional extensionality, classical choice and the quotient axiom. The [GitHub Actions workflow](.github/workflows/palomar.yml) runs Palomar’s preflight on pushes to `main` or by manual dispatch. The registry runs its own verification after submission.

## Attribution and licence

Original material is licensed under CC BY 4.0. Adapted files retain their upstream licences. The mathematical research, programs and formalization were developed with AI assistance, principally GPT-6.2 Astra. Adam Henriksson is responsible for this contribution. [Sources, authors and licence notices](THIRD_PARTY.md)
