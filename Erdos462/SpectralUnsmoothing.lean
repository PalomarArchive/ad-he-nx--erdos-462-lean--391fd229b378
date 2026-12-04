module

public import Erdos462.SpectralLocal
public import Erdos462.SpectralPrimitive

/-! # The local inequality from the once-integrated explicit formula

Two applications of Fatou allow the limit over the zeros to be taken
before the dilation parameter tends to zero. The contraction bound for
each multiplier preserves the full numerical constant. -/

@[expose] public section
namespace Erdos462RH.ChirreHagen.Spectral
open Complex Real MeasureTheory Set Filter Topology
open scoped ENNReal
variable {ι : Type*}

private noncomputable def width (n : ℕ) : ℝ := (1 / ((n:ℝ)+1))/4

private theorem width_bounds (n : ℕ) : 0 < width n ∧ width n ≤ 1/4 := by
  constructor
  · unfold width; positivity
  · unfold width; gcongr; apply (div_le_one (by positivity)).2; linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem width_limit : Tendsto width atTop (𝓝 0) := by
  unfold width
  simpa only [zero_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 4

private theorem bf_continuousAt {d y : ℝ} (hd : 0 < d) (hy : 2 ≤ y) :
    ContinuousAt (Bf d) y := by
  have hp : 1 < y^2 := by nlinarith
  have hz : 1 < ((1+d)*y)^2 := by
    have hh : y ≤ (1+d)*y := by nlinarith [mul_nonneg hd.le (by linarith : 0 ≤ y)]
    nlinarith [sq_nonneg ((1+d)*y-y), mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0 ≤ y)]
  have nz {t : ℝ} (ht : 1 < t) : 1 - t⁻¹ ≠ 0 := by
    rw [inv_eq_one_div]; exact (sub_pos.mpr ((div_lt_one (by linarith)).mpr ht)).ne'
  unfold Bf
  fun_prop (disch := first | exact nz hp | exact nz hz | positivity)

private theorem average_limit {d y : ℝ} (hy : 2 ≤ y)
    (hc : ContinuousAt (fun t => V d t - Bf d t) y) (hd : 0 < d) :
    Tendsto (fun m => arithAverage d (width m) y) atTop (𝓝 (-(V d y - Bf d y))) := by
  let f := fun t => V d t - Bf d t
  have hm : Measurable f := (measurable_V d hd.le).sub (measurable_Bf d)
  have ht := intervalIntegral.integral_hasDerivAt_left
    (IntervalIntegrable.refl (f := f) (a := y)) hm.aestronglyMeasurable.stronglyMeasurableAtFilter hc
  have hlim : Tendsto (fun m => -(width m*y)) atTop (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, .of_forall fun m => neg_lt_zero.mpr (mul_pos (width_bounds m).1 (by linarith))⟩
    simpa using (width_limit.mul_const y).neg
  have hh := ht.tendsto_slope_zero_left.comp hlim
  refine hh.congr' (.of_forall fun m => ?_)
  dsimp only [Function.comp_apply, f]
  rw [intervalIntegral.integral_same, sub_zero, smul_eq_mul]
  unfold arithAverage
  rw [show y + -(width m*y) = (1-width m)*y by ring]
  ring

private theorem fatou_uniform {μ : Measure ℝ} (f : ℕ → ℝ → ℝ≥0∞)
    (hm : ∀ n, Measurable (f n)) {B : ℝ≥0∞} (hb : ∀ n, ∫⁻ y, f n y ∂μ ≤ B) :
    (∫⁻ y, liminf (fun n => f n y) atTop ∂μ) ≤ B := by
  refine (lintegral_liminf_le hm).trans ?_
  refine liminf_le_of_le (by isBoundedDefault) fun b h => ?_
  obtain ⟨n, hn⟩ := h.exists
  exact hn.trans (hb n)

/-- Uniform estimate for every contracted finite sum, including its real part. -/
private theorem finite_energy {γ : ι → ℝ} {d Y : ℝ} (hd : 0 < d) (hm : d ≤ 1/10^13)
    (hY : 2 ≤ Y) (hr : HadamardK γ) (h14 : Ordinates14 γ) (hn : Lemma26 γ)
    (s : Finset ι) (m : ℕ) :
    ∫⁻ y in Ioc 2 Y, ENNReal.ofReal ((P s (fun i => cδ γ d i * multiplier γ (width m) i) γ y).re^2)
      ≤ ENNReal.ofReal (Y^2*(1.29117*d*Real.log (ell d/d)^2)) := by
  let c := fun i => cδ γ d i * multiplier γ (width m) i
  have hY1 : 1 ≤ Y := by linarith
  have hInt : IntegrableOn (fun y => ‖P s c γ y‖^2) (Ioc 1 Y) := by
    have hI := integrableOn_P_W s c γ (show 0 < Y by linarith)
    refine (hI.mono_set (show Ioc (1:ℝ) Y ⊆ Ioi 0 from fun y hy => lt_trans one_pos hy.1)).congr_fun (fun y hy => ?_) measurableSet_Ioc
    simp [W, (div_le_one (by linarith : 0 < Y)).mpr hy.2]
  have hwin := interval_P_le s c γ hY1
  rw [intervalIntegral.integral_of_le hY1] at hwin
  have hdiag := diag_bound hd hm hr h14 (coefBound_of hd h14) hn s
  have hdiag' : (∑ i ∈ s, ‖c i‖^2 * ∑ j ∈ s, K (γ i - γ j)) ≤
      ∑ i ∈ s, ‖cδ γ d i‖^2 * ∑ j ∈ s, K (γ i - γ j) := by
    apply Finset.sum_le_sum
    intro i _
    have hi := norm_multiplier_le_one (γ := γ) (width_bounds m).1
      (show width m < 1 by linarith [(width_bounds m).2]) i
    have hc : ‖c i‖ ≤ ‖cδ γ d i‖ := by
      simpa [c, norm_mul] using mul_le_mul_of_nonneg_left hi (norm_nonneg (cδ γ d i))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2)
      (Finset.sum_nonneg fun j _ => K_nonneg _)
  have hset : Ioc (2:ℝ) Y ⊆ Ioc 1 Y := Ioc_subset_Ioc_left (by norm_num)
  calc
    _ ≤ ∫⁻ y in Ioc 2 Y, ENNReal.ofReal (‖P s c γ y‖ ^ 2) := by
      apply lintegral_mono
      intro y
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_abs (P s c γ y).re, pow_le_pow_left₀ (abs_nonneg _)
        (Complex.abs_re_le_norm (P s c γ y)) 2]
    _ ≤ ∫⁻ y in Ioc 1 Y, ENNReal.ofReal (‖P s c γ y‖ ^ 2) := lintegral_mono_set hset
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hInt (.of_forall fun y => sq_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hwin.trans (mul_le_mul_of_nonneg_left
      (hdiag'.trans hdiag) (sq_nonneg _)))

/-- The arithmetic mean square from real interval differences of the once-integrated
explicit formula. No convergence assumption on the unsmoothed series occurs. -/
theorem energy_of_integrated {γ : ι → ℝ} {Z : ℕ → Finset ι} {d Y : ℝ}
    (hd : 0 < d) (hm : d ≤ 1/10^13) (hY : 2 ≤ Y)
    (he : IntegratedA γ Z d) (hr : HadamardK γ) (h14 : Ordinates14 γ)
    (hn : Lemma26 γ) :
    (∫ y in Ioc 2 Y, (V d y - Bf d y)^2) ≤ Y^2*(1.29117*d*Real.log (ell d/d)^2) := by
  let μ := volume.restrict (Ioc (2:ℝ) Y)
  let B := Y^2*(1.29117*d*Real.log (ell d/d)^2)
  let f := fun (m n : ℕ) (y : ℝ) => ENNReal.ofReal
    ((P (Z n) (fun i => cδ γ d i * multiplier γ (width m) i) γ y).re ^ 2)
  let g := fun m y => liminf (fun n => f m n y) atTop
  have hf : ∀ m n, Measurable (f m n) := fun m n =>
    ENNReal.measurable_ofReal.comp (((Complex.continuous_re.measurable.comp
      (measurable_P _ _ _)).pow_const 2))
  have hg : ∀ m, Measurable (g m) := fun m => Measurable.liminf (hf m)
  have hmass : (∫⁻ y, liminf (fun m => g m y) atTop ∂μ) ≤ ENNReal.ofReal B :=
    fatou_uniform g hg (fun m => fatou_uniform (f m) (hf m)
      (fun n => finite_energy hd hm hY hr h14 hn (Z n) m))
  have hψ : Monotone Chebyshev.psi := fun _ _ h => Chebyshev.psi_mono h
  have hψ' : Monotone (fun y : ℝ => Chebyshev.psi ((1+d)*y)) :=
    fun a b hab => hψ (mul_le_mul_of_nonneg_left hab (by linarith))
  have heq : ∀ᵐ y ∂μ, ENNReal.ofReal ((V d y - Bf d y)^2) = liminf (fun m => g m y) atTop := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (2:ℝ)) (b := Y)),
      ae_restrict_of_ae (hψ.countable_not_continuousAt.ae_notMem volume),
      ae_restrict_of_ae (hψ'.countable_not_continuousAt.ae_notMem volume)] with y hy h1 h2
    have h1' : ContinuousAt Chebyshev.psi y := not_not.mp h1
    have h2' : ContinuousAt (fun t => Chebyshev.psi ((1+d)*t)) y := not_not.mp h2
    have hcont : ContinuousAt (fun t => V d t - Bf d t) y :=
      (((h2'.sub h1').sub (continuousAt_const.mul continuousAt_id)).sub (bf_continuousAt hd hy.1.le))
    have hgval (m : ℕ) : g m y = ENNReal.ofReal ((arithAverage d (width m) y)^2) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((re_average_limit he (width_bounds m).1 (width_bounds m).2 hy.1.le).pow 2)).liminf_eq
    simp_rw [hgval]
    have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((average_limit hy.1.le hcont hd).pow 2)
    simpa only [neg_sq, Function.comp_def] using hlim.liminf_eq.symm
  have hgm := (((measurable_V d hd.le).sub (measurable_Bf d)).pow_const 2).aestronglyMeasurable (μ := μ)
  change ∫ y, (V d y - Bf d y)^2 ∂μ ≤ B
  change AEStronglyMeasurable (fun y => (V d y - Bf d y)^2) μ at hgm
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => sq_nonneg _) hgm]
  exact ENNReal.toReal_le_of_le_ofReal (by dsimp [B]; positivity) ((lintegral_congr_ae heq).le.trans hmass)

/-- Published local parameters using the once-integrated explicit formula. -/
theorem local36_of_integrated {γ : ι → ℝ} {Z : ℕ → Finset ι}
    (he : ∀ d : ℝ, 0 < d → d ≤ 1/10^13 → IntegratedA γ Z d)
    (hr : HadamardK γ) (h14 : Ordinates14 γ) (hc : ZeroCounts.BacklundCount γ) : Local36 :=
  local36_of_energy fun d _ hd hm hY => energy_of_integrated hd hm hY (he d hd hm) hr h14 (weighted_counts hc)

end Erdos462RH.ChirreHagen.Spectral
