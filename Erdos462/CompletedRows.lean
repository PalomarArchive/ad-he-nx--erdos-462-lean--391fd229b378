module

public import Erdos462.ActualZeroBounds
public import Erdos462.SpectralRows

/-! # The finite Hadamard inequality for the completed zeta function

Use twice Riemann's ξ-function. Its factors other than ζ are analytic
units on the open critical strip, so its analytic order agrees with the
multiplicity used in the explicit formula. -/

@[expose] public section
namespace Erdos462RH.ChirreHagen.Spectral
open Complex Real Filter Topology
open SchoenfeldPort.PNTPort.ExplicitPsi1

noncomputable def xi (s : ℂ) : ℂ := s * (s-1) * completedRiemannZeta₀ s + 1
private noncomputable def unitFactor (s : ℂ) : ℂ := s * (s-1) * Gammaℝ s

private lemma xi_eq {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) : xi s = unitFactor s * riemannZeta s := by
  have h0 : s ≠ 0 := by intro h; simp [h] at hs
  have he : xi s = s*(s-1)*completedRiemannZeta s := by
    rw [xi, completedRiemannZeta_eq]
    have hn : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
    field_simp
    ring
  rw [he, riemannZeta_def_of_ne_zero h0]
  unfold unitFactor
  field_simp [Gammaℝ_ne_zero_of_re_pos hs]

private lemma factored_near {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    xi =ᶠ[𝓝 s] unitFactor * riemannZeta := by
  filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds hs),
    eventually_ne_nhds h1] with z hz hz1 using xi_eq hz hz1

private lemma gammaR_analytic {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Gammaℝ s := by
  simpa only [Pi.inv_def, inv_inv] using
    (differentiable_Gammaℝ_inv.analyticAt s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))

theorem xi_order {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    analyticOrderNatAt xi s = analyticOrderNatAt riemannZeta s := by
  have h0 : s ≠ 0 := by intro h; simp [h] at hs
  have hu : AnalyticAt ℂ unitFactor s :=
    (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul (gammaR_analytic hs)
  have hn : unitFactor s ≠ 0 := mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) (Gammaℝ_ne_zero_of_re_pos hs)
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr (factored_near hs h1), analyticOrderAt_mul hu (analyticAt_zeta h1),
    analyticOrderAt_eq_zero.mpr (Or.inr hn), zero_add]

private theorem gammaR_logDeriv {s : ℂ} (hs : 0 < s.re) :
    logDeriv Gammaℝ s = -(Real.log π : ℂ)/2 + digamma (s/2)/2 := by
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw : 0 < (s/2).re := by rw [div_ofNat_re]; linarith
  have hg := Complex.differentiableAt_Gamma _ ((fun n h => by
    rw [h] at hw; simp at hw; linarith [Nat.cast_nonneg (α := ℝ) n]) : ∀ n : ℕ, s/2 ≠ -n)
  let a := fun z : ℂ => -z/2
  let b := fun z : ℂ => z/2
  have ha : HasDerivAt a (-(1:ℂ)/2) s := (hasDerivAt_id s).neg.div_const 2
  have hb : HasDerivAt b ((1:ℂ)/2) s := (hasDerivAt_id s).div_const 2
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (π:ℂ)^z) (a s) := differentiableAt_id.const_cpow (Or.inl hp)
  change logDeriv (((fun z : ℂ => (π:ℂ)^z) ∘ a) * (Complex.Gamma ∘ b)) s = _
  rw [logDeriv_mul (f := (fun z : ℂ => (π:ℂ)^z) ∘ a) (g := Complex.Gamma ∘ b) s (Complex.cpow_ne_zero_iff.mpr (Or.inl hp)) (Gamma_ne_zero_of_re_pos hw)
    (hpow.comp s ha.differentiableAt) (hg.comp s hb.differentiableAt),
    logDeriv_comp hpow ha.differentiableAt, logDeriv_comp (g := b) hg hb.differentiableAt,
    ha.deriv, hb.deriv, Complex.logDeriv_const_cpow hp]
  change Complex.log (π:ℂ) * _ + digamma (s/2) * _ = _
  rw [← Complex.ofReal_log Real.pi_pos.le]
  ring

/-- The arithmetic majorant really is twice the real logarithmic derivative of ξ. -/
theorem xi_row_value (s : ℂ) (hs : s.re = 5/2) : 2 * (logDeriv xi s).re = rowMajorant s := by
  have hp : 0 < s.re := by linarith
  have h0 : s ≠ 0 := by intro h; simp [h] at hp
  have h1 : s ≠ 1 := by intro h; simp [h] at hs; norm_num at hs
  have hz := riemannZeta_ne_zero_of_one_lt_re (s := s) (by linarith)
  have hg := Gammaℝ_ne_zero_of_re_pos hp
  have hu : unitFactor s ≠ 0 := mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) hg
  have hd : DifferentiableAt ℂ (fun s : ℂ => s-1) s := (differentiableAt_id.sub_const 1)
  have hdu : DifferentiableAt ℂ unitFactor s :=
    (differentiableAt_id.mul hd).mul (gammaR_analytic hp).differentiableAt
  have he := (logDeriv_congr_nhds (factored_near hp h1)).eq_of_nhds
  rw [he, logDeriv_mul _ hu hz hdu (differentiableAt_riemannZeta h1)]
  have he' : unitFactor = (id * (fun z : ℂ => z-1)) * Gammaℝ := rfl
  rw [he', logDeriv_mul (f := id * (fun z : ℂ => z-1)) (g := Gammaℝ) s (mul_ne_zero h0 (sub_ne_zero.mpr h1)) hg
    (differentiableAt_id.mul hd) (gammaR_analytic hp).differentiableAt,
    logDeriv_mul (f := id) (g := fun z : ℂ => z-1) s h0 (sub_ne_zero.mpr h1) differentiableAt_id hd, logDeriv_id, gammaR_logDeriv hp]
  have hsub : logDeriv (fun z : ℂ => z-1) s = (s-1)⁻¹ := by
    have hh : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const 1
    rw [logDeriv_apply, hh.deriv, one_div]
  rw [hsub]
  simp [rowMajorant, logDeriv_apply, one_div, Complex.div_ofNat_re]; ring

/-- A finite form of the standard partial-fraction bound for twice Riemann's ξ,
written as a sum over distinct zeros weighted by their analytic orders. -/
def FiniteXiBound : Prop := ∀ (s : ℂ), s.re = 5/2 → ∀ A : Finset ℂ,
  ∑ z ∈ A, (analyticOrderNatAt xi z : ℝ) * (1/(s-z)).re ≤ (logDeriv xi s).re

private lemma kernel_eq (t u : ℝ) :
    K (t-u) = 2 * (1 / ((5/2+(t:ℂ)*I) - (1/2+(u:ℂ)*I))).re := by
  rw [one_div, inv_re, normSq_apply]
  simp [K, Complex.sub_re, Complex.sub_im, div_eq_mul_inv]; ring_nf

/-- Convert the finite ξ bound to the row estimate for the actual zeros, including multiplicity. -/
theorem row_of_finiteXiBound (rh : RiemannHypothesis) (hxi : FiniteXiBound) : HadamardK ordinate := by
  classical
  intro S i
  let t := ordinate i
  let s : ℂ := 5/2 + (t : ℂ)*I
  have hs : s.re = 5/2 := by simp [s]
  let A : Finset Zall := S.image Sigma.fst
  let U : Finset ZeroIndex := A.sigma (fun _ => Finset.univ)
  have sub : S ⊆ U := fun j hj => Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hj, Finset.mem_univ _⟩
  let w (z : ℂ) : ℝ := (1/(s-z)).re
  have hk (j : ZeroIndex) : K (t-ordinate j) = 2*w (j.1:ℂ) := by
    change K (t-ordinate j) = 2*(1/(s-(j.1:ℂ))).re
    rw [← rho_ordinate rh j]
    exact kernel_eq _ _
  have hor (z : Zall) : analyticOrderNatAt xi (z:ℂ) = analyticOrderNatAt riemannZeta (z:ℂ) := by
    have hz := (Set.ext_iff.mp Zall_eq (z:ℂ)).mp z.2
    exact xi_order hz.2.1 (fun e => by rw [e] at hz; norm_num at hz)
  have hsum : ∑ j ∈ U, K (t-ordinate j) =
      2 * ∑ z ∈ A.image Subtype.val, (analyticOrderNatAt xi z : ℝ) * w z := by
    rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h), Finset.mul_sum]
    simp only [U, Finset.sum_sigma, hk]
    apply Finset.sum_congr rfl
    intro z hz
    rw [hor z, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  calc ∑ j ∈ S, K (t-ordinate j) ≤ ∑ j ∈ U, K (t-ordinate j) :=
         Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold K; positivity)
    _ = _ := hsum
    _ ≤ 2*(logDeriv xi s).re := mul_le_mul_of_nonneg_left (hxi s hs _) (by norm_num)
    _ = rowMajorant s := xi_row_value s hs
    _ ≤ Real.log |t| := by
      have him : s.im = t := by simp [s]
      rw [← him]
      exact rowMajorant_le_log hs (by rw [him]; exact (ordinate_abs_gt_fourteen rh i).le)

end Erdos462RH.ChirreHagen.Spectral
