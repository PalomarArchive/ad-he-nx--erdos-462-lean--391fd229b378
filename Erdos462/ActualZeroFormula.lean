module

public import Erdos462.RawZeroFormula
public import Erdos462.SpectralUnsmoothing
public import Erdos462.Schoenfeld.PNTPort.ExplicitPsi1.DudekLemma4
public import Mathlib.Topology.Compactness.Lindelof

/-! # The real zeta zeros in the integrated explicit formula

Zeros are counted with analytic multiplicity. The summable complex series
for ψ₁ is converted into real interval differences, cancelling its affine
terms. The Riemann hypothesis is used only to identify each zero with its
critical-line parametrization. The multiplicity conversion adapts
SchoenfeldPort's DudekTrudgian proof (see THIRD_PARTY.md). -/

@[expose] public section
namespace Erdos462RH.ChirreHagen.Spectral
open Complex Real Filter Topology Set
open SchoenfeldPort.PNTPort.ExplicitPsi1 SchoenfeldPort.PNTPort.ExplicitPsi1.Trivial

abbrev ZeroIndex := Σ z : Zall, Fin (analyticOrderNatAt riemannZeta (z:ℂ))

noncomputable def ordinate (i : ZeroIndex) : ℝ := (i.1 : ℂ).im

theorem rho_ordinate (rh : RiemannHypothesis) (i : ZeroIndex) :
    rho ordinate i = (i.1 : ℂ) := by
  have hh0 := i.1.2.2
  have hh1 := Zall_re_lt i.1.2
  have hh := rh (i.1:ℂ) i.1.2.1 (by
    rintro ⟨n, hn⟩; rw [hn] at hh0; simp at hh0; linarith [Nat.cast_nonneg (α := ℝ) n])
    (by intro h; rw [h] at hh1; norm_num at hh1)
  apply Complex.ext <;> simp [rho,ordinate,hh]

private noncomputable def termOne (y : ℝ) (z : ℂ) : ℂ := (y:ℂ)^(z+1)/(z*(z+1))

private theorem term_fiber {y : ℝ} (hy : 0 < y) (z : ℂ) :
    (y:ℂ)*zterm y z = (analyticOrderNatAt riemannZeta z:ℂ)*termOne y z := by
  unfold zterm termOne
  rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr hy.ne'), Complex.cpow_one]
  ring

private theorem raw_term_hasSum {y : ℝ} (hy : 0 < y) :
    HasSum (fun i : ZeroIndex => termOne y (i.1:ℂ)) ((y:ℂ)*∑' z : Zall, zterm y z) := by
  have hzn := (summable_zterm hy).norm
  have hfib (z : Zall) : ∑' _ : Fin (analyticOrderNatAt riemannZeta (z:ℂ)), ‖termOne y z‖ =
      y*‖zterm y z‖ := by
    rw [tsum_fintype, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h := congrArg norm (term_fiber hy (z:ℂ))
    simpa [norm_mul,abs_of_pos hy] using h.symm
  have hsn : Summable (fun i : ZeroIndex => ‖termOne y (i.1:ℂ)‖) := by
    rw [summable_sigma_of_nonneg fun _ => norm_nonneg _]
    exact ⟨fun _ => Summable.of_finite, by simpa only [hfib] using (hzn.mul_left y)⟩
  have hs := hsn.of_norm
  convert hs.hasSum using 1
  rw [hs.tsum_sigma' (fun _ => Summable.of_finite), ← tsum_mul_left]
  apply tsum_congr
  intro z
  rw [tsum_fintype]
  change (y:ℂ)*zterm y (z:ℂ) = ∑ _ : Fin (analyticOrderNatAt riemannZeta (z:ℂ)), termOne y (z:ℂ)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,term_fiber hy]

private theorem trivial_tsum {y : ℝ} (hy : 1 < y) :
    y * ∑' n, tb y n = trivialPrimitive y := by
  rw [← tsum_mul_left, ← (trivial_series hy).tsum_eq]
  apply tsum_congr
  intro n
  unfold tb
  rw [show -2*((n:ℝ)+1) = -(((2*n+2:ℕ):ℝ)) by push_cast; ring]
  rw [Real.rpow_neg (by linarith), Real.rpow_natCast, one_div, inv_pow]
  ring

private theorem raw_actual_limit {Z : ℕ → Finset ZeroIndex} (hZ : Tendsto Z atTop atTop)
    (rh : RiemannHypothesis) {y : ℝ} (hy : 1 < y) :
    Tendsto (fun n => (rawSum (Z n) ordinate y).re) atTop
      (𝓝 (rawMain (-Real.log (2*π)) (deriv riemannZeta (-1) / riemannZeta (-1)).re y)) := by
  have hc := (raw_term_hasSum (show 0 < y by linarith)).comp hZ
  have h := Complex.continuous_re.continuousAt.tendsto.comp hc
  change Tendsto (fun n => (∑ i ∈ Z n, termOne y (i.1:ℂ)).re) atTop (𝓝 (Zreal y)) at h
  have e : Zreal y = rawMain (-Real.log (2*π)) (deriv riemannZeta (-1) / riemannZeta (-1)).re y := by
    have hh := psi1_formula hy
    rw [trivial_tsum hy] at hh
    change psiOne y = _ at hh
    unfold rawMain; linarith
  rw [e] at h
  simpa only [rawSum, rho_ordinate rh, termOne] using h

/-- Under ordinary mathlib RH the real zeta zeros supply the integrated explicit formula
for all relative increments, using one common exhaustion for every interval and scale. -/
theorem integratedA_of_riemannHypothesis (rh : RiemannHypothesis) :
    ∃ Z : ℕ → Finset ZeroIndex, Tendsto Z atTop atTop ∧ ∀ d : ℝ, 0 < d → IntegratedA ordinate Z d := by
  have hc : Zall.Countable := by
    apply Set.Countable.mono (s₂ := riemannZetaZeros)
    · intro z hz; exact hz.1
    · exact isClosed_riemannZetaZeros.isLindelof.countable_of_isDiscrete isDiscrete_riemannZetaZeros
  haveI : Countable Zall := hc.to_subtype
  obtain ⟨Z, _, hZ⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset ZeroIndex)
  exact ⟨Z,hZ,fun _ hd => integrated_of_raw (fun _ hy => raw_actual_limit hZ rh hy) hd⟩

/-- After inserting the actual explicit formula, only estimates on the actual ordinates remain. -/
theorem local36_of_ordinate_estimates (rh : RiemannHypothesis) (hrow : HadamardK ordinate)
    (h14 : Ordinates14 ordinate) (hc : ZeroCounts.BacklundCount ordinate) : Local36 := by
  obtain ⟨Z,_,hZ⟩ := integratedA_of_riemannHypothesis rh
  exact local36_of_integrated (fun d hd _ => hZ d hd) hrow h14 hc

end Erdos462RH.ChirreHagen.Spectral
