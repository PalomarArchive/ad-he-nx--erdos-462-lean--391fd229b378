module

public import Erdos462.SpectralMoment
public import Erdos462.ShortIncrements

/-! # The published local inequality from finite spectral estimates

The smoothed kernel controls every truncated critical-line sum on [1,Y].
This module applies that bound at Y = 100x and absorbs the trivial zeros.
All parameters in the conclusion are those of Chirre–Hagen (3.6). -/

@[expose] public section
namespace Erdos462RH.ChirreHagen.Spectral
open Real MeasureTheory Set Filter

private theorem spectral_coefficient_lower : 16000 ≤ Ccal 100 1.677 (5/10^11) := by
  have hs : √6 ≤ (2.5:ℝ) := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hden := mul_le_mul hs Real.pi_lt_four.le Real.pi_pos.le (by norm_num : (0:ℝ)≤2.5)
  have hc : (0.2:ℝ) ≤ 2.0282 / (√6 * π) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  let k : ℝ := (1+5/10^11)*(100^2+1/(1.677:ℝ)^2)*((1.677^3+1)/(1.677-1))
  have hk : 80000 ≤ k := by norm_num [k]
  have hmain := mul_le_mul hc hk (by norm_num : (0:ℝ)≤80000)
    (by positivity : 0 ≤ 2.0282 / (√6 * π))
  have htr : (0:ℝ) ≤ 13/10^18*(1+1/(5/10^11))*((1.677:ℝ)^3-1/(100:ℝ)^3)*
      ((1.677+1)/1.677^2) := by norm_num
  dsimp [k] at hmain
  unfold Ccal
  linarith only [hmain, htr]

/-- The weighted sums required by the spectral estimate, from the Backlund count. -/
theorem weighted_counts {ι : Type*} {γ : ι → ℝ} (hc : ZeroCounts.BacklundCount γ) :
    Lemma26 γ :=
  fun _ hT s => ⟨ZeroCounts.part1 hc hT s, ZeroCounts.part2 hc hT s⟩

/-- Absorb the trivial zeros and restrict the smoothed estimate to the local window. -/
theorem local36_of_energy
    (h : ∀ d Y : ℝ, 0 < d → d ≤ 1/10^13 → 2 ≤ Y →
      (∫ y in Ioc 2 Y, (V d y - Bf d y)^2) ≤
        Y^2 * (1.29117*d*Real.log (ell d/d)^2)) : Local36 := by
  intro x d hx hd hmax
  have hs : (1.4 : ℝ) ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hx2 : 2 ≤ x := by linarith
  have hxy : x ≤ 100*x := by linarith
  have hY : 2 ≤ 100*x := hx2.trans hxy
  have hd1 : d ≤ 1 := by linarith
  have hv := (intervalIntegrable_iff_integrableOn_Ioc_of_le hY).mp
    (V_sq_ii hd (by norm_num) hY)
  have hb : ∀ y ∈ Ioc (2:ℝ) (100*x), Bf d y ^ 2 ≤ d^2 :=
    fun y hy => Bf_sq_le hd hd1 hy.1.le
  have ib : IntegrableOn (fun y => Bf d y ^ 2) (Ioc 2 (100*x)) := by
    refine Measure.integrableOn_of_bounded (M := d^2) measure_Ioc_lt_top.ne
      ((measurable_Bf d).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hb y hy
  have ig : IntegrableOn (fun y => (V d y - Bf d y)^2) (Ioc 2 (100*x)) := by
    apply Integrable.mono' ((hv.const_mul 2).add (ib.const_mul 2))
      (((measurable_V d hd.le).sub (measurable_Bf d)).pow_const 2).aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply, Pi.sub_apply]
    nlinarith [sq_nonneg (V d y + Bf d y)]
  have he := h d (100*x) hd hmax hY
  have hc : IntegrableOn (fun _ : ℝ => 11*d^2) (Ioc 2 (100*x)) := integrableOn_const
    (hs := measure_Ioc_lt_top.ne)
  have major := setIntegral_mono_on hv ((ig.const_mul 1.1).add hc) measurableSet_Ioc
    (fun y hy => show V d y ^ 2 ≤ 1.1 * (V d y - Bf d y)^2 + 11*d^2 by
      nlinarith [hb y hy, sq_nonneg (V d y - 11 * Bf d y)])
  simp only [Pi.add_apply] at major
  rw [integral_add (ig.const_mul 1.1) hc, integral_const_mul, setIntegral_const,
    Real.volume_real_Ioc_of_le hY, smul_eq_mul] at major
  have hl := (log_ell_bounds hd hmax).1
  have hscale : d^2 ≤ d*Real.log (ell d/d)^2 := by
    have hp : 0 ≤ Real.log (ell d/d)^2-1 := by nlinarith
    nlinarith [mul_nonneg hd.le hp, mul_nonneg hd.le (sub_nonneg.mpr hd1)]
  have hsmall : (100*x-2)*(11*d^2) ≤ 1100*(d*Real.log (ell d/d)^2*x^2) := by
    calc (100*x-2)*(11*d^2) ≤ 100*x*(11*(d*Real.log (ell d/d)^2)) := by gcongr <;> linarith
      _ ≤ 1100*(d*Real.log (ell d/d)^2*x^2) := by
        have hxx : x ≤ x^2 := by nlinarith [sq_nonneg (x-1)]
        have hh := mul_le_mul_of_nonneg_left hxx (show 0 ≤ d*Real.log (ell d/d)^2 by positivity)
        linarith
  have hsub : Ioc x (100*x) ⊆ Ioc 2 (100*x) := Ioc_subset_Ioc_left hx2
  rw [intervalIntegral.integral_of_le hxy]
  calc
    _ ≤ ∫ y in Ioc 2 (100*x), V d y ^ 2 :=
      setIntegral_mono_set hv (.of_forall fun y => sq_nonneg _) (.of_forall hsub)
    _ ≤ 16000 * (d*Real.log (ell d/d)^2*x^2) := by
      have hh := mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1.1)
      nlinarith [mul_nonneg (mul_nonneg hd.le (sq_nonneg (Real.log (ell d/d)))) (sq_nonneg x)]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right spectral_coefficient_lower
        (show 0 ≤ d*Real.log (ell d/d)^2*x^2 by positivity)
      linarith

/-- The zero-data version of (3.6), including the explicit formula and its truncations. -/
theorem local36_of_spectral_data {ι : Type*} {γ : ι → ℝ} {Z : ℕ → Finset ι}
    (hexp : ∀ d : ℝ, 0 < d → d ≤ 1/10^13 → ExplicitA γ Z d)
    (hrow : HadamardK γ) (h14 : Ordinates14 γ) (hcount : ZeroCounts.BacklundCount γ) :
    Local36 := by
  apply local36_of_energy
  intro d Y hd hm hY
  exact A_sq_le hd hm hY (hexp d hd hm) hrow h14
    (coefBound_of hd h14) (weighted_counts hcount)

end Erdos462RH.ChirreHagen.Spectral
