module

public import Erdos462.SpectralPrimitive
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The elementary terms of the integrated explicit formula -/

@[expose] public section
namespace Erdos462RH.ChirreHagen.Spectral
open Real MeasureTheory Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt

/-- The arithmetic primitive in the once-integrated von Mangoldt formula. -/
noncomputable def psiOne (y : ℝ) : ℝ := ∑ n ∈ Finset.Iic ⌊y⌋₊, (y - n) * Λ n

/-- The finite weighted sum is the integral of the right-continuous Chebyshev function. -/
theorem psiOne_eq_integral {y : ℝ} (hy : 0 ≤ y) :
    psiOne y = ∫ t in (0:ℝ)..y, Chebyshev.psi t := by
  let f (n : ℕ) (t : ℝ) := (Ici (n:ℝ)).indicator (fun _ => Λ n) t
  have hf (n : ℕ) : IntegrableOn (f n) (Ioc 0 y) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ici
  have hpoint {t : ℝ} (ht : t ∈ Ioc 0 y) :
      Chebyshev.psi t = ∑ n ∈ Finset.Iic ⌊y⌋₊, f n t := by
    rw [Chebyshev.psi_eq_sum_Icc]
    have hset : Finset.Icc 0 ⌊t⌋₊ = Finset.Iic ⌊t⌋₊ := by ext; simp
    rw [hset]
    have hsub : Finset.Iic ⌊t⌋₊ ⊆ Finset.Iic ⌊y⌋₊ := Finset.Iic_subset_Iic.mpr (Nat.floor_le_floor ht.2)
    calc
      _ = ∑ n ∈ Finset.Iic ⌊t⌋₊, f n t := by
        apply Finset.sum_congr rfl
        intro n hn
        have hle : (n:ℝ) ≤ t := (Nat.le_floor_iff ht.1.le).mp (Finset.mem_Iic.mp hn)
        simp [f, Set.indicator, hle]
      _ = _ := Finset.sum_subset hsub fun n _ hn => by
        have hh : ¬ (n:ℝ) ≤ t := by simpa [Nat.le_floor_iff ht.1.le] using hn
        simp [f, Set.indicator, hh]
  rw [intervalIntegral.integral_of_le hy, setIntegral_congr_fun measurableSet_Ioc (fun t ht => hpoint ht)]
  rw [integral_finsetSum _ (fun n _ => hf n)]
  unfold psiOne
  refine Finset.sum_congr rfl fun n hn => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [f]
  have hny := (Nat.le_floor_iff hy).mp (Finset.mem_Iic.mp hn)
  have he : Ioc (0:ℝ) y ∩ Ici (n:ℝ) = Icc (n:ℝ) y := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨⟨_, hz⟩, hn⟩; exact ⟨hn,hz⟩
    · rintro ⟨hn,hz⟩; exact ⟨⟨lt_of_lt_of_le (by exact_mod_cast hn0) hn,hz⟩,hn⟩
  simp [f, setIntegral_indicator measurableSet_Ici, he, Real.volume_real_Icc_of_le hny, smul_eq_mul]

/-- Elementary antiderivative of the trivial-zero logarithm. -/
noncomputable def trivialPrimitive (y : ℝ) : ℝ :=
  ((y+1)*Real.log (y+1)+(y-1)*Real.log (y-1)-2*y*Real.log y)/2

theorem trivialPrimitive_deriv {y : ℝ} (hy : 1 < y) :
    HasDerivAt trivialPrimitive (Real.log (1-(y^2)⁻¹)/2) y := by
  have h0 : 0 < y := by linarith
  have hp : y+1 ≠ 0 := by linarith
  have hm : y-1 ≠ 0 := by linarith
  have he : 1-(y^2)⁻¹ = (y+1)*(y-1)/y^2 := by field_simp; ring
  have hlog : Real.log (1-(y^2)⁻¹) = Real.log (y+1)+Real.log (y-1)-2*Real.log y := by
    rw [he, Real.log_div (mul_ne_zero hp hm) (by positivity), Real.log_mul hp hm, Real.log_pow]; norm_num
  have hi := hasDerivAt_id y
  have ha := hi.add_const 1
  have hb := hi.sub_const 1
  have hl := hi.log h0.ne'
  have h := (((ha.mul (ha.log hp)).add (hb.mul (hb.log hm))).sub
    ((hi.const_mul 2).mul hl)).div_const 2
  convert h using 1
  · rfl
  · rw [hlog]; dsimp; field_simp; ring

/-- The identical series in the once-integrated formula, written at t=1/y. -/
theorem trivial_series {y : ℝ} (hy : 1 < y) :
    HasSum (fun n : ℕ => y * (1/y)^(2*n+2) / ((2*(n:ℝ)+2)*(2*n+1))) (trivialPrimitive y) := by
  let t := 1/y
  have hpos : 0 < y := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have h1 : t < 1 := (div_lt_one hpos).mpr hy
  have ha := (Real.hasSum_log_sub_log_of_abs_lt_one (x := t) (by rwa [abs_of_pos ht])).mul_left (1/2)
  have hb := (Real.hasSum_pow_div_log_of_abs_lt_one (x := t^2)
    (by rw [abs_of_nonneg (sq_nonneg t)]; nlinarith [mul_pos (sub_pos.mpr h1) (by linarith : 0 < 1+t)])).mul_left (y/2)
  have hval : (1/2)*(Real.log (1+t)-Real.log (1-t)) -
      (y/2)*(-Real.log (1-t^2)) = trivialPrimitive y := by
    have he : 1-t^2=(1+t)*(1-t) := by ring
    rw [he, Real.log_mul (by linarith) (by linarith)]
    have ep : 1+t=(y+1)/y := by dsimp [t]; field_simp
    have em : 1-t=(y-1)/y := by dsimp [t]; field_simp
    rw [ep,em,Real.log_div (by linarith) hpos.ne',Real.log_div (by linarith) hpos.ne']
    unfold trivialPrimitive; ring
  rw [← hval]
  refine (ha.sub hb).congr_fun fun n => ?_
  change _ = (1/2) * (2*(1/(2*(n:ℝ)+1))*t^(2*n+1)) - (y/2)*((t^2)^(n+1)/(n+1))
  have hty : y*t=1 := by dsimp [t]; field_simp
  rw [← pow_mul, Nat.mul_add, Nat.mul_one]
  rw [show 2*n+2=2*n+1+1 by omega, pow_succ]
  change y*(t^(2*n+1)*t)/_ = _
  generalize t^(2*n+1) = A
  dsimp [t]
  field_simp
  <;> ring

end Erdos462RH.ChirreHagen.Spectral
