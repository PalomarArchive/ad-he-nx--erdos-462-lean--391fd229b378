module

public import Erdos462.Problem
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Erdos462.Reciprocal
public import Erdos462.Moments
public import Erdos462.PrimeWindows
public import Erdos462.Geometry

/-! ## Relative interval width -/

@[expose] public section

namespace Erdos462RH

/-- The relative factor-window width used in Theorem 1. -/
noncomputable def delta (N : ℝ) : ℝ := 512*(Real.log N)^2/N

theorem scale_from_threshold {x : ℝ} (hx : 96*10^36 ≤ x) : (9797:ℝ)*10^15 ≤ Real.sqrt x := by
  apply (Real.le_sqrt (by positivity) (by linarith : 0 ≤ x)).2
  norm_num at hx ⊢
  linarith

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
theorem delta_range {N : ℝ} (hN : (9797:ℝ)*10^15 ≤ N) :
    0 < delta N ∧ delta N ≤ 1/10^13 ∧
    0 ≤ Real.log ((20001/10000 : ℝ)/delta N) ∧
    Real.log ((20001/10000 : ℝ)/delta N) ≤ Real.log N := by
  let B : ℝ := 9797*10^15
  have hB : 0 < B := by dsimp [B]; positivity
  have hBN : B ≤ N := hN
  have hNp := hB.trans_le hBN
  have hEB : Real.exp 2 ≤ B := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    have he := Real.exp_one_lt_three.le
    have hsq := mul_le_mul he he (Real.exp_pos _).le (by norm_num)
    exact hsq.trans (by norm_num [B])
  have hlog : 1 ≤ Real.log N :=
    (Real.le_log_iff_exp_le hNp).2 (Real.exp_one_lt_three.le.trans (by dsimp [B] at hBN; linarith))
  have hd : 0 < delta N := by
    unfold delta
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith))) hNp
  have hratio := Real.log_div_sqrt_antitoneOn hEB (hEB.trans hBN) hBN
  have hsq := pow_le_pow_left₀ (div_nonneg (by linarith : 0 ≤ Real.log N)
    (Real.sqrt_nonneg N)) hratio 2
  change (Real.log N / Real.sqrt N)^2 ≤ (Real.log B / Real.sqrt B)^2 at hsq
  rw [div_pow, div_pow, Real.sq_sqrt hNp.le, Real.sq_sqrt hB.le] at hsq
  have hlB : Real.log B ≤ 656/15 := by
    have he : (1359/500 : ℝ) ≤ Real.exp 1 :=
      (by norm_num : (1359/500 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
    have hle : Real.log (1359/500 : ℝ) ≤ 1 :=
      (Real.log_le_iff_le_exp (by norm_num)).2 he
    have hpow : B^15 ≤ (1359/500 : ℝ)^656 := by
      rw [div_pow]
      apply (le_div_iff₀ (by positivity)).2
      have hn : (9797*10^15 : ℕ)^15 * 500^656 ≤ 1359^656 := by decide
      dsimp [B]
      exact_mod_cast hn
    have hcmp := Real.log_le_log (pow_pos hB 15) hpow
    rw [Real.log_pow, Real.log_pow] at hcmp
    norm_num1 at hcmp
    linarith only [hcmp,hle]
  have hB₁ : 1 ≤ B := by norm_num [B]
  have hsquare := pow_le_pow_left₀ (Real.log_nonneg hB₁) hlB 2
  have hδ : delta N ≤ 1/10^13 := calc
    delta N = 512*((Real.log N)^2/N) := by unfold delta; ring
    _ ≤ 512*((Real.log B)^2/B) := mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ ≤ 512*(((656/15:ℝ))^2/B) := by gcongr
    _ ≤ _ := by norm_num [B]
  refine ⟨hd, hδ, Real.log_nonneg ((le_div_iff₀ hd).2 (by linarith)), ?_⟩
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ hd, delta, mul_div_cancel₀ _ hNp.ne']
  nlinarith [sq_nonneg (Real.log N - 1)]

/-- Both factor scales have very short prime-power windows. This is the
additional domain required by LeanLab's alternate prime-power-to-prime estimate. -/
theorem short_factor_scales {N Y : ℝ} (hN : (9797:ℝ)*10^15 ≤ N) (hY : Y ≤ 2*N) :
    delta N * Real.sqrt Y < 1 := by
  have hNp : 0 < N := by linarith
  have hR : 0 < Real.sqrt N := Real.sqrt_pos.2 hNp
  have hC : (10:ℝ)^9 ≤ Real.sqrt N :=
    (Real.le_sqrt (by positivity) hNp.le).2 (by linarith)
  have hEC : Real.exp 2 ≤ (10:ℝ)^9 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    have he := Real.exp_one_lt_three.le
    exact (mul_le_mul he he (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have hmono := Real.log_div_sqrt_antitoneOn hEC (hEC.trans hC) hC
  have hpos : 0 ≤ Real.log (Real.sqrt N) := Real.log_nonneg (by linarith)
  have hsq := pow_le_pow_left₀ (div_nonneg hpos (Real.sqrt_nonneg _)) hmono 2
  change (Real.log (Real.sqrt N)/Real.sqrt (Real.sqrt N))^2 ≤
      (Real.log ((10:ℝ)^9)/Real.sqrt ((10:ℝ)^9))^2 at hsq
  rw [div_pow, div_pow, Real.sq_sqrt hR.le, Real.sq_sqrt (by positivity),
    Real.log_sqrt hNp.le] at hsq
  have hlogC : Real.log ((10:ℝ)^9) ≤ 81 := by
    rw [Real.log_pow]
    norm_num1
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have hpow := pow_le_pow_left₀ (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 10^9)) hlogC 2
  have hpre := (div_le_iff₀ hR).1 (hsq.trans (div_le_div_of_nonneg_right hpow (by positivity)))
  have hd := (delta_range hN).1
  have hscale : delta N * N = 512*(Real.log N)^2 := div_mul_cancel₀ _ hNp.ne'
  have htwo : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hY) hd.le)
  apply lt_of_mul_lt_mul_right (a := Real.sqrt N) _ hR.le
  calc
    delta N * Real.sqrt (2*N) * Real.sqrt N = Real.sqrt 2 * (512*(Real.log N)^2) := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), ← hscale]
      calc
        _ = Real.sqrt 2 * (delta N * (Real.sqrt N * Real.sqrt N)) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hNp.le]
    _ ≤ 2*(512*(Real.log N)^2) := mul_le_mul_of_nonneg_right htwo (by positivity)
    _ < 1*Real.sqrt N := by nlinarith only [hpre,hR]

end Erdos462RH

/-! ## Simultaneously good starts -/

namespace Erdos462RH
open MeasureTheory Set
open scoped ENNReal

/-- Both factor starts must be good for this same value of N. -/
noncomputable def goodStarts (N d : ℝ) : Set ℝ :=
  Ioo (3*N/2) (2*N) \ (badStarts (3*N/2) (2*N) d ∪
    ((fun v : ℝ => N^2/v) ⁻¹' badStarts (N/2) (2*N/3) d))

theorem measurableSet_goodStarts (N d : ℝ) : MeasurableSet (goodStarts N d) :=
  measurableSet_Ioo.diff ((measurableSet_badStarts ..).union
    ((measurable_const.div measurable_id) (measurableSet_badStarts ..)))

theorem badStarts_finite (a b d : ℝ) : volume (badStarts a b d) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono (show badStarts a b d ⊆ Ioc a b from fun _ h => h.1))
    measure_Ioc_lt_top).ne

theorem goodStarts_volume {N d : ℝ} (hN : 0 < N) :
    N/2 - volume.real (badStarts (3*N/2) (2*N) d) -
      4*volume.real (badStarts (N/2) (2*N/3) d) ≤ volume.real (goodStarts N d) := by
  let A := badStarts (3*N/2) (2*N) d
  let B := badStarts (N/2) (2*N/3) d
  let f := fun v : ℝ => N^2/v
  have invol (v : ℝ) : f (f v) = v := div_div_cancel₀ (pow_ne_zero 2 hN.ne')
  have heq : f ⁻¹' B = f '' B := by
    ext t
    constructor
    · intro ht
      exact ⟨f t, ht, invol t⟩
    · rintro ⟨s,hs,rfl⟩
      change f (f s) ∈ B
      rwa [invol]
  have hvol : volume (f ⁻¹' B) ≤ 4*volume B := heq ▸
    reciprocal_volume_le hN (measurableSet_badStarts ..) (fun v hv => hv.1.1.le)
  have hfin : 4*volume B ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (badStarts_finite (N/2) (2*N/3) d)
  have hpre : volume (f ⁻¹' B) ≠ ⊤ := (hvol.trans_lt hfin.lt_top).ne
  have hreal : volume.real (f ⁻¹' B) ≤ 4*volume.real B := by
    simpa [measureReal_def, ENNReal.toReal_mul] using ENNReal.toReal_mono hfin hvol
  have hdiff := le_measureReal_sdiff (μ := (volume : Measure ℝ))
    (s₁ := Ioo (3*N/2) (2*N)) (measure_union_ne_top (badStarts_finite (3*N/2) (2*N) d) hpre :
      volume (A ∪ f ⁻¹' B) ≠ ⊤)
  rw [Real.volume_real_Ioo_of_le (by linarith)] at hdiff
  have hu := measureReal_union_le (μ := (volume : Measure ℝ)) A (f ⁻¹' B)
  change N/2 - volume.real A - 4*volume.real B ≤
    volume.real (Ioo (3*N/2) (2*N) \ (A ∪ f ⁻¹' B))
  linarith

end Erdos462RH

/-! ## The two exceptional-set budgets -/

namespace Erdos462RH
open Set MeasureTheory

theorem goodStarts_increments {N d t : ℝ} (hN : 0 < N) (ht : t ∈ goodStarts N d) :
    d*t/2 ≤ Chebyshev.theta ((1+d)*t) - Chebyshev.theta t ∧
    d*(N^2/t)/2 ≤ Chebyshev.theta ((1+d)*(N^2/t)) - Chebyshev.theta (N^2/t) := by
  have htI : 3*N/2 < t ∧ t < 2*N := ht.1
  have htp : 0 < t := by linarith [htI.1]
  have hv₁ : N/2 < N^2/t := (lt_div_iff₀ htp).2 (by nlinarith [mul_pos hN (sub_pos.mpr htI.2)])
  have hv₂ : N^2/t ≤ 2*N/3 := (div_le_iff₀ htp).2 (by nlinarith [mul_pos hN (sub_pos.mpr htI.1)])
  constructor
  · exact le_of_not_gt (fun h => ht.2 (Or.inl ⟨⟨htI.1,htI.2.le⟩,h⟩))
  · exact le_of_not_gt (fun h => ht.2 (Or.inr ⟨⟨hv₁,hv₂⟩,h⟩))

/-- Both exceptional-measure budgets, for one fixed scale. -/
theorem band_budgets {N d L : ℝ} (hN : 2 ≤ N) (hd : 0 < d)
    (hscale : d*N = 512*L^2)
    (hbig : Jtheta (2*N) d ≤ 3*d*(2*N)^2*L^2)
    (hsmall : Jtheta (2*N/3) d ≤ 3*d*(2*N/3)^2*L^2) :
    volume.real (badStarts (3*N/2) (2*N) d) ≤ N/24 ∧
    volume.real (badStarts (N/2) (2*N/3) d) ≤ N/24 := by
  have hNpos : 0 < N := by linarith
  have hpos : 0 < (d*N)^2 := by positivity
  have hL : L^2 = d*N/512 := by linarith
  constructor
  · have he := (badStarts_cost (a := 3*N/2) (b := 2*N) (Y := 2*N)
          (by linarith) (by linarith) le_rfl hd.le).trans hbig
    refine le_of_mul_le_mul_left (a := (d*N)^2) ?_ hpos
    calc
      _ = (16/9)*((d*(3*N/2)/2)^2 * volume.real (badStarts (3*N/2) (2*N) d)) := by ring
      _ ≤ (16/9)*(3*d*(2*N)^2*L^2) := mul_le_mul_of_nonneg_left he (by norm_num)
      _ = _ := by rw [hL]; ring
  · have he := (badStarts_cost (a := N/2) (b := 2*N/3) (Y := 2*N/3)
          (by linarith) (by linarith) le_rfl hd.le).trans hsmall
    refine le_of_mul_le_mul_left (a := (d*N)^2) ?_ hpos
    calc
      _ = 16*((d*(N/2)/2)^2 * volume.real (badStarts (N/2) (2*N/3) d)) := by ring
      _ ≤ 16*(3*d*(2*N/3)^2*L^2) := mul_le_mul_of_nonneg_left he (by norm_num)
      _ = _ := by rw [hL]; ring

theorem simultaneous_measure {N d L : ℝ} (hN : 2 ≤ N) (hd : 0 < d)
    (hscale : d*N = 512*L^2)
    (hbig : Jtheta (2*N) d ≤ 3*d*(2*N)^2*L^2)
    (hsmall : Jtheta (2*N/3) d ≤ 3*d*(2*N/3)^2*L^2) :
    7*N/24 ≤ volume.real (goodStarts N d) := by
  obtain ⟨hi,hj⟩ := band_budgets hN hd hscale hbig hsmall
  linarith [goodStarts_volume (d := d) (by linarith : 0 < N)]

end Erdos462RH

/-! ## Uniform size of the good set -/

namespace Erdos462RH
open MeasureTheory

/-- Only two mean-square bounds at each scale enter the double count. -/
def TwoScaleBound : Prop := ∀ N : ℝ, 9797*10^15 ≤ N →
  ∀ Y ∈ ({2*N, 2*N/3} : Set ℝ),
    Jtheta Y (delta N) ≤ 3*(delta N)*Y^2*(Real.log N)^2

theorem overlap_of_twoScale (hS : TwoScaleBound) {x : ℝ} (hx : 96*10^36 ≤ x) :
    7 * Real.sqrt x / 24 ≤ volume.real (goodStarts (Real.sqrt x) (delta (Real.sqrt x))) := by
  let N := Real.sqrt x
  have hN : (9797:ℝ)*10^15 ≤ N := scale_from_threshold hx
  have hNp : 0 < N := by linarith
  have hd := (delta_range hN).1
  have hscale : delta N*N = 512*(Real.log N)^2 := by
    unfold delta
    exact div_mul_cancel₀ _ hNp.ne'
  exact simultaneous_measure (by linarith : 2 ≤ N) hd hscale
    (hS N hN (2*N) (by simp)) (hS N hN (2*N/3) (by simp))

end Erdos462RH

/-! ## Factor-window endpoints -/

namespace Erdos462RH
open MeasureTheory Set

/-- Factor windows at a common start have the required product range and ordering. -/
theorem factor_window_bounds {N d t p q : ℝ} (hN : 0 < N) (hd : 0 ≤ d)
    (hdsmall : d ≤ 1/10) (ht₁ : 3*N/2 < t) (ht₂ : t < 2*N)
    (hp₁ : t < p) (hp₂ : p ≤ (1+d)*t)
    (hq₁ : N^2/t < q) (hq₂ : q ≤ (1+d)*(N^2/t)) :
    N^2 < p*q ∧ p*q ≤ N^2 + 3*d*N^2 ∧
    N/2 < q ∧ q < N ∧ N < p ∧ p < 3*N := by
  have ht : 0 < t := by linarith
  have hu : 0 < 1+d := by linarith
  have hv : 0 < N^2/t := by positivity
  have hprod := mul_lt_mul_of_pos_right hp₁ (hv.trans hq₁)
  have hlow := (div_lt_iff₀ ht).1 hq₁
  have hhigh := mul_le_mul hp₂ hq₂ (hv.trans hq₁).le (by positivity)
  have hcancel : (1+d)*t*((1+d)*(N^2/t)) = (1+d)^2*N^2 := by field_simp
  rw [hcancel] at hhigh
  have hδ : (1+d)^2 ≤ 1+3*d := by nlinarith [mul_nonneg hd (show 0 ≤ 1-d by linarith)]
  have hsize := mul_le_mul_of_nonneg_right hδ (sq_nonneg N)
  have hv₁ : N/2 < N^2/t := (lt_div_iff₀ ht).2 (by nlinarith [mul_pos hN (sub_pos.mpr ht₂)])
  have hv₂ : N^2/t ≤ 2*N/3 := (div_le_iff₀ ht).2 (by nlinarith [mul_pos hN (sub_pos.mpr ht₁)])
  have hqhi := hq₂.trans (mul_le_mul_of_nonneg_left hv₂ hu.le)
  have hphi := hp₂.trans_lt (mul_lt_mul_of_pos_left ht₂ hu)
  have hNd := mul_le_mul_of_nonneg_right hdsmall hN.le
  exact ⟨by linarith only [hprod, hlow], by linarith only [hhigh, hsize], hv₁.trans hq₁,
    by nlinarith only [hqhi, hNd, hN], by linarith, by nlinarith only [hphi, hNd, hN]⟩

/-- The numerical upper endpoint from the two factor windows is exactly the paper's width. -/
theorem width_at_square {N : ℝ} (hN : 0 < N) :
    width 384 (N^2) = 3 * delta N * N^2 := by
  rw [width, Real.sqrt_sq hN.le, Real.log_pow, delta]
  push_cast
  field_simp
  ring

end Erdos462RH

/-! ## Integral double counting -/

namespace Erdos462RH
open MeasureTheory Set
open scoped BigOperators

/-- An integrated double count. Both the good-set lower bound and the per-pair
support upper bound are in real Lebesgue measure. -/
theorem incidence_comparison {ι : Type*} (s : Finset ι) (E : ι → Set ℝ) {G : Set ℝ}
    {K H : ℝ} (hG : MeasurableSet G) (hGfin : volume G ≠ ⊤)
    (hmeas : ∀ i ∈ s, MeasurableSet (E i)) (hfin : ∀ i ∈ s, volume (E i) ≠ ⊤)
    (hlen : ∀ i ∈ s, volume.real (E i) ≤ H)
    (hlower : ∀ t ∈ G, K ≤ ∑ i ∈ s, (E i).indicator (fun _ => (1:ℝ)) t) :
    K * volume.real G ≤ (s.card:ℝ)*H := by
  classical
  let f := fun t : ℝ => ∑ i ∈ s, (E i).indicator (fun _ => (1:ℝ)) t
  have hi : Integrable f volume := integrable_finsetSum s (fun i hi =>
    (integrable_indicator_iff (hmeas i hi)).2 (integrableOn_const (hfin i hi)))
  have hnon (t : ℝ) : 0 ≤ f t := by
    apply Finset.sum_nonneg
    intro i _
    by_cases ht : t ∈ E i <;> simp [ht]
  calc
    _ ≤ ∫ t in G, f t := setIntegral_ge_of_const_le_real hG hGfin hlower hi.integrableOn
    _ ≤ ∫ t, f t := setIntegral_le_integral hi (Filter.Eventually.of_forall hnon)
    _ ≤ _ := finite_incidence_bound s E H hmeas hfin hlen

/-- A finite family of unit indicators counts the active indices. -/
theorem active_card_le_incidence {ι : Type*} (s a : Finset ι) (E : ι → Set ℝ) (t : ℝ)
    (h : ∀ i ∈ a, i ∈ s ∧ t ∈ E i) :
    (a.card : ℝ) ≤ ∑ i ∈ s, (E i).indicator (fun _ => (1:ℝ)) t := by
  classical
  simp only [indicator_apply, Finset.sum_boole]
  exact_mod_cast Finset.card_le_card (show a ⊆ s.filter (fun i => t ∈ E i) from
    fun i hi => Finset.mem_filter.mpr (h i hi))

end Erdos462RH

/-! ## Finite prime-pair family -/

namespace Erdos462RH
open Set MeasureTheory
open scoped BigOperators

/-- Balanced products strictly inside the interval of coefficient `C`. -/
noncomputable def openProducts (C x : ℝ) : Finset ℕ := by
  classical exact (productsAt C x).filter (fun n => (n:ℝ) < x + width C x)

noncomputable def interiorProducts (x : ℝ) : Finset ℕ := openProducts 384 x

theorem interiorProducts_subset (x : ℝ) : interiorProducts x ⊆ products x :=
  Finset.filter_subset _ _

/-- A fixed finite family, independent of the integration variable. -/
noncomputable def candidatesFor (C N d : ℝ) : Finset (ℕ × ℕ) := by
  classical
  let primes := Nat.primesLE ⌊3*N⌋₊
  exact (primes ×ˢ primes).filter (fun z =>
    z.2 ≤ z.1 ∧ z.1*z.2 ∈ openProducts C (N^2) ∧ (z.1:ℝ) ≤ (1+d)*(2*N))

noncomputable def candidates (N d : ℝ) := candidatesFor 384 N d

noncomputable def pairStarts (N d : ℝ) (z : ℕ × ℕ) : Set ℝ :=
  starts (N^2) (3*N/2) (2*N) (1+d) z.1 z.2

theorem candidate_card_for (C N d : ℝ) : (candidatesFor C N d).card ≤ (openProducts C (N^2)).card := by
  apply pair_card_le_target
  intro z hz
  obtain ⟨hz₀, hqp, hm, _⟩ := Finset.mem_filter.mp hz
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hz₀
  exact ⟨(Nat.mem_primesLE.mp hp).2,(Nat.mem_primesLE.mp hq).2,hqp,hm⟩

theorem candidate_card_strict (N d : ℝ) : (candidates N d).card ≤ (interiorProducts (N^2)).card :=
  candidate_card_for 384 N d

theorem candidate_card (N d : ℝ) : (candidates N d).card ≤ (products (N^2)).card :=
  (candidate_card_strict N d).trans (Finset.card_le_card (interiorProducts_subset _))

theorem eligible_local_pair_for {C N d t : ℝ} (hN : 4 ≤ N) (hd : 0 < d) (hd' : d ≤ 1/10)
    (hw : width C (N^2) = 3*d*N^2)
    (ht : t ∈ goodStarts N d) {z : ℕ × ℕ}
    (hp : z.1 ∈ primeWindow t ((1+d)*t))
    (hq : z.2 ∈ primeWindow (N^2/t) ((1+d)*(N^2/t))) :
    z ∈ candidatesFor C N d ∧ t ∈ pairStarts N d z := by
  classical
  have hNp : 0 < N := by linarith
  have hu : 0 < 1+d := by linarith
  have htI : 3*N/2 < t ∧ t < 2*N := ht.1
  have htp : 0 < t := by linarith [htI.1]
  have hv : 0 < N^2/t := by positivity
  obtain ⟨hpp,hp₁,hp₂⟩ := (mem_primeWindow htp.le (mul_nonneg hu.le htp.le)).mp hp
  obtain ⟨hqp,hq₁,hq₂⟩ := (mem_primeWindow hv.le (mul_nonneg hu.le hv.le)).mp hq
  obtain ⟨hlo,hhi,hqlo,hqup,hplo,hpup⟩ := factor_window_bounds hNp hd.le
    (by linarith : d ≤ 1/10) htI.1 htI.2 hp₁ hp₂ hq₁ hq₂
  have hmem : z.1*z.2 ∈ productsAt C (N^2) := by
    apply mem_productsAt_of_factors hpp hqp hlo
    · rwa [hw]
    all_goals (rw [Real.sqrt_sq hNp.le]; assumption)
  have hstrict : z.1*z.2 ∈ openProducts C (N^2) := by
    refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
    rw [Nat.cast_mul, hw]
    have hcap := mul_le_mul hp₂ hq₂ (Nat.cast_nonneg _) (mul_nonneg hu.le htp.le)
    have he : (1+d)*t*((1+d)*(N^2/t)) = (1+d)^2*N^2 := by field_simp
    rw [he] at hcap
    have hδ : (1+d)^2 < 1+3*d := by
      nlinarith only [mul_pos hd (show 0 < 1-d by linarith)]
    nlinarith only [hcap, mul_lt_mul_of_pos_right hδ (sq_pos_of_pos hNp)]
  constructor
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpup.le,hpp⟩,
      Nat.mem_primesLE.mpr ⟨Nat.le_floor (by linarith : (z.2:ℝ) ≤ 3*N),hqp⟩⟩,
      ?_, hstrict, hp₂.trans (mul_le_mul_of_nonneg_left htI.2.le hu.le)⟩
    exact_mod_cast (hqup.trans hplo).le
  · exact (mem_starts htp hu (by exact_mod_cast hqp.pos)).2
      ⟨⟨htI.1.le,htI.2.le⟩,hp₁,hp₂,hq₁,hq₂⟩

theorem eligible_local_pair {N t : ℝ} (hN : (9797:ℝ)*10^15 ≤ N)
    (ht : t ∈ goodStarts N (delta N)) {z : ℕ × ℕ}
    (hp : z.1 ∈ primeWindow t ((1+delta N)*t))
    (hq : z.2 ∈ primeWindow (N^2/t) ((1+delta N)*(N^2/t))) :
    z ∈ candidates N (delta N) ∧ t ∈ pairStarts N (delta N) z := by
  have ⟨hd,hd',_,_⟩ := delta_range hN
  exact eligible_local_pair_for (by linarith) hd (by linarith) (width_at_square (by linarith)) ht hp hq

/-- Each good start contributes the product of two independently counted prime windows. -/
theorem incidence_at_good_start_for {C N d t : ℝ} (hN : 4 ≤ N) (hd : 0 < d) (hd' : d ≤ 1/10)
    (hw : width C (N^2) = 3*d*N^2)
    (ht : t ∈ goodStarts N d) :
    d^2*N^2/(16*(Real.log N)^2) ≤
      ∑ z ∈ candidatesFor C N d, (pairStarts N d z).indicator (fun _ => (1:ℝ)) t := by
  classical
  let v := N^2/t
  let P := primeWindow t ((1+d)*t)
  let Q := primeWindow v ((1+d)*v)
  have hNp : 0 < N := by linarith
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have htI : 3*N/2 < t ∧ t < 2*N := ht.1
  have htp : 0 < t := by linarith [htI.1]
  have hv : 0 < v := div_pos (sq_pos_of_pos hNp) htp
  have hvt : v ≤ t := by
    have hNt : N ≤ t := by linarith [htI.1]
    exact (div_le_iff₀ htp).2 (by nlinarith [mul_self_le_mul_self hNp.le hNt])
  have hbt : (1+d)*t ≤ N^2 := by
    have h := mul_le_mul_of_nonneg_right (show 1+d ≤ 2 by linarith) htp.le
    nlinarith only [h,htI.2,mul_nonneg hNp.le (show 0 ≤ N-4 by linarith)]
  have hbv : (1+d)*v ≤ N^2 :=
    (mul_le_mul_of_nonneg_left hvt (by linarith)).trans hbt
  obtain ⟨g₁,g₂⟩ := goodStarts_increments hNp ht
  have prime_count (a : ℝ) (ha : 0 < a) (hb : (1+d)*a ≤ N^2)
      (hg : d*a/2 ≤ Chebyshev.theta ((1+d)*a) - Chebyshev.theta a) :
      d*a/(4*Real.log N) ≤ ((primeWindow a ((1+d)*a)).card : ℝ) := by
    have hls : 0 < Real.log (N^2) := by rw [Real.log_pow]; positivity
    have hc := prime_supply ha.le (show a ≤ (1+d)*a by nlinarith [mul_nonneg hd.le ha.le]) hb hls hg
    rw [Real.log_pow] at hc
    convert hc using 1; push_cast; ring
  have hP := prime_count t htp hbt g₁
  have hQ := prime_count v hv hbv g₂
  have hm := mul_le_mul hP hQ (by positivity) (Nat.cast_nonneg _)
  have he : d^2*N^2/(16*(Real.log N)^2) =
      (d*t/(4*Real.log N))*(d*v/(4*Real.log N)) := by dsimp [v]; field_simp; ring
  calc
    _ = _ := he
    _ ≤ (P.card:ℝ)*Q.card := hm
    _ = ((P ×ˢ Q).card:ℝ) := by rw [Finset.card_product, Nat.cast_mul]
    _ ≤ _ := active_card_le_incidence _ _ _ _ (fun z hz => by
      obtain ⟨hp,hq⟩ := Finset.mem_product.mp hz
      exact eligible_local_pair_for hN hd hd' hw ht hp hq)

theorem incidence_at_good_start {N t : ℝ} (hN : (9797:ℝ)*10^15 ≤ N)
    (ht : t ∈ goodStarts N (delta N)) :
    (delta N)^2*N^2/(16*(Real.log N)^2) ≤
      ∑ z ∈ candidates N (delta N), (pairStarts N (delta N) z).indicator (fun _ => (1:ℝ)) t := by
  have ⟨hd,hd',_,_⟩ := delta_range hN
  exact incidence_at_good_start_for (by linarith) hd (by linarith) (width_at_square (by linarith)) ht

/-- The integral counting inequality for either analytic input. The slope and the
size of the good set are left as parameters. -/
theorem count_from_good_starts {C N d G : ℝ} (hN : 4 ≤ N) (hd : 0 < d) (hd' : d ≤ 1/10)
    (hw : width C (N^2) = 3*d*N^2) (hg : G ≤ volume.real (goodStarts N d)) :
    d^2*N^2/(16*(Real.log N)^2)*G ≤ ((openProducts C (N^2)).card:ℝ)*(d*(2*N)) := by
  have hNp : 0 < N := by linarith
  have hGfin : volume (goodStarts N d) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (show goodStarts N d ⊆ Ioo (3*N/2) (2*N) from
      fun _ ht => ht.1)) measure_Ioo_lt_top).ne
  have hpfin (z : ℕ × ℕ) : volume (pairStarts N d z) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (show pairStarts N d z ⊆ Icc (3*N/2) (2*N) from
      fun _ ht => ht.1.1)) measure_Icc_lt_top).ne
  have hlen (z : ℕ × ℕ) (hz : z ∈ candidatesFor C N d) :
      volume.real (pairStarts N d z) ≤ d*(2*N) :=
    starts_measure_le hd.le (Nat.cast_nonneg _) (Finset.mem_filter.mp hz).2.2.2
  have hi := incidence_comparison (candidatesFor C N d) (pairStarts N d) (measurableSet_goodStarts ..)
    hGfin (fun z _ => measurableSet_starts ..) (fun z _ => hpfin z) hlen
    (fun _ ht => incidence_at_good_start_for hN hd hd' hw ht)
  have hl := mul_le_mul_of_nonneg_left hg (show 0 ≤ d^2*N^2/(16*(Real.log N)^2) by positivity)
  have hc : ((candidatesFor C N d).card:ℝ) ≤ ((openProducts C (N^2)).card:ℝ) := by
    exact_mod_cast candidate_card_for C N d
  exact (hl.trans hi).trans (mul_le_mul_of_nonneg_right hc (by positivity))

/-- The complete reduction from the explicit Selberg estimate to the balanced count. -/
theorem strict_count_of_twoScale (hS : TwoScaleBound) :
    ∀ x : ℝ, 96*10^36 ≤ x → (14/3)*Real.sqrt x ≤ ((interiorProducts x).card:ℝ) := by
  intro x hx
  let N := Real.sqrt x
  let d := delta N
  have hN : (9797:ℝ)*10^15 ≤ N := scale_from_threshold hx
  have hNp : 0 < N := by linarith
  have hs : N^2 = x := Real.sq_sqrt (by linarith)
  have hd : 0 < d := (delta_range hN).1
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hg : 7*N/24 ≤ volume.real (goodStarts N d) := overlap_of_twoScale hS hx
  have htop := count_from_good_starts (by linarith : 4 ≤ N) hd
    (by have := (delta_range hN).2.1; dsimp [d]; linarith) (width_at_square hNp) hg
  have hid : d^2*N^2/(16*(Real.log N)^2)*(7*N/24) = ((14/3)*N)*(d*(2*N)) := by
    dsimp [d, delta]
    field_simp
    ring
  rw [hid] at htop
  have hresult := le_of_mul_le_mul_right htop (show 0 < d*(2*N) by positivity)
  rwa [hs] at hresult

/-- The mass of the interior balanced products alone. -/
theorem interior_mass_of_twoScale (hS : TwoScaleBound) {x : ℝ} (hx : 96*10^36 ≤ x) :
    14/9 ≤ ∑ n ∈ interiorProducts x, weight n := by
  classical
  have hN : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  calc
    (14/9:ℝ) ≤ ((interiorProducts x).card:ℝ)*(1/(3*Real.sqrt x)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      linarith [strict_count_of_twoScale hS x hx]
    _ = ∑ _n ∈ interiorProducts x, (1/(3*Real.sqrt x)) := by simp
    _ ≤ _ := Finset.sum_le_sum fun _ hn =>
      balanced_weight (Finset.mem_filter.mp (interiorProducts_subset x hn)).2

theorem composite_mass_of_twoScale (hS : TwoScaleBound) {x : ℝ} (hx : 96*10^36 ≤ x) :
    14/9 ≤ ∑ n ∈ composites 384 x, weight n := by
  classical
  apply (interior_mass_of_twoScale hS hx).trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hw,hb⟩ := Finset.mem_filter.mp (interiorProducts_subset x hn)
    exact Finset.mem_filter.mpr ⟨hw, product_is_composite hb⟩
  · intro n _ _
    unfold weight
    positivity

end Erdos462RH
