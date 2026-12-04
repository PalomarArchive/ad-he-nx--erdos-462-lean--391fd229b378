module
public import Erdos462.ActualZeroBounds

/-! # The classical positive-ordinate count with multiplicity
The finite-set comparisons adapt the HaveMindHive Schoenfeld formalization, S1A
and S1G, Apache 2.0. Reflection preserves the analytic order. -/
@[expose] public section
namespace Erdos462RH.ChirreHagen.Spectral
open Complex Finset
open scoped ComplexOrder
open SchoenfeldPort.PNTPort.ExplicitPsi1 (Zall Zall_eq Zall_re_lt zeros_rect_finite)
local notation "ζ" => riemannZeta

/-- The zeros of `ζ` in the open critical strip with `a < Im ρ ≤ b`. -/
def zerosBand (a b : ℝ) : Set ℂ :=
  {ρ | ζ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ a < ρ.im ∧ ρ.im ≤ b}

lemma zerosBand_finite (a b : ℝ) : (zerosBand a b).Finite := by
  apply (zeros_rect_finite 2 (|a| + |b|)).subset
  rintro ρ ⟨hz, h0, h1, ha, hb⟩
  refine ⟨?_, hz⟩
  rw [Complex.Rectangle, Complex.mem_reProdIm]
  constructor
  · simp only [Set.mem_uIcc]; left; constructor <;> linarith
  · simp only [Set.mem_uIcc]; left
    constructor <;> linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b]

/-- The finite set of zeros of `ζ` in the open critical strip with `a < Im ρ ≤ b`. -/
noncomputable def zerosBandF (a b : ℝ) : Finset ℂ := (zerosBand_finite a b).toFinset

lemma mem_zerosBandF {a b : ℝ} {ρ : ℂ} :
    ρ ∈ zerosBandF a b ↔ ζ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ a < ρ.im ∧ ρ.im ≤ b := by
  simp [zerosBandF, zerosBand]

/-- `N(a, b)`: the zeros of `ζ` in the open critical strip with `a < Im ρ ≤ b`, with
multiplicity. -/
noncomputable def Nband (a b : ℝ) : ℕ := ∑ ρ ∈ zerosBandF a b, analyticOrderNatAt ζ ρ

/-- The classical zero count `N(T)`: zeros in the open critical strip with `0 < Im ρ ≤ T`, with
multiplicity. -/
noncomputable def NT (T : ℝ) : ℕ := Nband 0 T

/-- `N(0, t) = N(0, T) + N(T, t)` for `0 ≤ T ≤ t`. -/
lemma Nband_add {T t : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t) : Nband 0 t = Nband 0 T + Nband T t := by
  unfold Nband
  rw [← Finset.sum_union]
  · congr 1; ext ρ
    simp only [Finset.mem_union, mem_zerosBandF]
    constructor
    · rintro ⟨hz, h0, h1, hp, hb⟩
      by_cases h : ρ.im ≤ T
      · exact Or.inl ⟨hz, h0, h1, hp, h⟩
      · exact Or.inr ⟨hz, h0, h1, not_le.mp h, hb⟩
    · rintro (⟨hz, h0, h1, hp, hb⟩ | ⟨hz, h0, h1, hp, hb⟩)
      · exact ⟨hz, h0, h1, hp, hb.trans hTt⟩
      · exact ⟨hz, h0, h1, by linarith [hp], hb⟩
  · rw [Finset.disjoint_left]
    intro ρ h1 h2
    rw [mem_zerosBandF] at h1 h2
    linarith [h1.2.2.2.2, h2.2.2.2.1]

lemma NT_sub {T t : ℝ} (hT : 0 ≤ T) (hTt : T ≤ t) : (NT t : ℝ) - NT T = Nband T t := by
  unfold NT; rw [Nband_add hT hTt]; push_cast; ring

/-- The defining properties of a point of `Zall`, through `Zall_eq`. -/
lemma zall_prop (ρ : Zall) : ζ (ρ : ℂ) = 0 ∧ 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1 :=
  (Set.ext_iff.mp Zall_eq (ρ : ℂ)).mp ρ.2

/-- The reflection `ρ ↦ 1 - ρ` is a bijection from the zeros of height in `[-b, -a)` onto the
zeros of height in `(a, b]`, preserving the multiplicity. -/
lemma sum_image_one_sub (a b : ℝ) :
    ∑ ρ ∈ (zerosBandF a b).image (fun ρ => 1 - ρ), analyticOrderNatAt ζ ρ
      = ∑ ρ ∈ zerosBandF a b, analyticOrderNatAt ζ ρ := by
  rw [Finset.sum_image (fun x _ y _ h => by linear_combination -h)]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [mem_zerosBandF] at hρ
  exact SchoenfeldPort.PNTPort.ZetaZeros.ord_one_sub hρ.2.1 hρ.2.2.1

/-- The two-sided zero set of heights `a < |Im ρ| ≤ b` with `0 ≤ a`, as the positive band and
its reflection; the two parts are disjoint. -/
lemma disjoint_zerosBandF_image {a b : ℝ} (ha : 0 ≤ a) :
    Disjoint (zerosBandF a b) ((zerosBandF a b).image (fun ρ => 1 - ρ)) := by
  rw [Finset.disjoint_left]
  intro ρ h1 h2
  rw [Finset.mem_image] at h2
  obtain ⟨σ, hσ, rfl⟩ := h2
  rw [mem_zerosBandF] at h1 hσ
  have : (1 - σ).im = -σ.im := by simp
  linarith [h1.2.2.2.1, hσ.2.2.2.1]

/-- **The counting bridge.** For every finite set `s` of indexed zeros and `0 ≤ a`,
`#{i ∈ s | a < |ordinate i| ≤ b} ≤ 2 · N(a, b)`. -/
theorem card_filter_le_two_mul_Nband (s : Finset ZeroIndex) {a b : ℝ} (ha : 0 ≤ a) :
    (s.filter (fun i => a < |ordinate i| ∧ |ordinate i| ≤ b)).card ≤ 2 * Nband a b := by
  classical
  set P := zerosBandF a b with hP
  set t : Finset ℂ := P ∪ P.image (fun ρ => 1 - ρ) with ht
  -- the index `i` lies over a zero of the two-sided set `t`, with its multiplicity index
  let f : ZeroIndex → Σ _ : ℂ, ℕ := fun i => ⟨(i.1 : ℂ), i.2.val⟩
  have hmaps : Set.MapsTo f (s.filter (fun i => a < |ordinate i| ∧ |ordinate i| ≤ b))
      (t.sigma (fun ρ => Finset.range (analyticOrderNatAt ζ ρ))) := by
    intro i hi
    rw [Finset.coe_filter] at hi
    obtain ⟨-, hai, hib⟩ := hi
    obtain ⟨hz, h0, h1⟩ := zall_prop i.1
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range, f]
    refine ⟨?_, i.2.2⟩
    rw [ht, Finset.mem_union]
    have hg : ordinate i = (i.1 : ℂ).im := rfl
    rw [hg] at hai hib
    have hi0 : (i.1 : ℂ).im ≠ 0 := by intro e; rw [e, abs_zero] at hai; linarith
    rcases lt_or_gt_of_ne hi0 with hneg | hpos
    · right
      rw [Finset.mem_image]
      refine ⟨1 - (i.1 : ℂ), ?_, by ring⟩
      rw [hP, mem_zerosBandF]
      refine ⟨SchoenfeldPort.PNTPort.ZetaZeros.zeta_one_sub_eq_zero h0 h1 hz, ?_, ?_, ?_, ?_⟩
      · simp; linarith
      · simp; linarith
      · simp; rw [abs_of_neg hneg] at hai; linarith
      · simp; rw [abs_of_neg hneg] at hib; linarith
    · left
      rw [hP, mem_zerosBandF]
      rw [abs_of_pos hpos] at hai hib
      exact ⟨hz, h0, h1, hai, hib⟩
  have hinj : Set.InjOn f (s.filter (fun i => a < |ordinate i| ∧ |ordinate i| ≤ b)) := by
    rintro ⟨ρ₁, k₁⟩ - ⟨ρ₂, k₂⟩ - h
    simp only [f, Sigma.mk.inj_iff, heq_eq_eq] at h
    obtain ⟨h1, h2⟩ := h
    have : ρ₁ = ρ₂ := Subtype.ext h1
    subst this
    rw [Fin.ext h2]
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_sigma] at hcard
  simp only [Finset.card_range] at hcard
  rw [ht, Finset.sum_union (disjoint_zerosBandF_image ha), sum_image_one_sub] at hcard
  unfold Nband
  omega

/-- The filter `|ordinate i| ≤ T` equals the filter `0 < |ordinate i| ≤ T`: no indexed zero has `Im ρ = 0`. -/
lemma filter_abs_le_eq (rh : RiemannHypothesis) (s : Finset ZeroIndex) (T : ℝ) :
    s.filter (fun i => |ordinate i| ≤ T) = s.filter (fun i => 0 < |ordinate i| ∧ |ordinate i| ≤ T) := by
  apply Finset.filter_congr
  intro i _
  have hne : ordinate i ≠ 0 := by
    have h := ordinate_abs_gt_fourteen rh i
    intro e; rw [e,abs_zero] at h; linarith
  exact ⟨fun h => ⟨abs_pos.mpr hne, h⟩, fun h => h.2⟩

/-- `#{i ∈ s | |ordinate i| ≤ T} ≤ 2 N(T)`. -/
theorem card_filter_abs_le_le (rh : RiemannHypothesis) (s : Finset ZeroIndex) (T : ℝ) :
    ((s.filter (fun i => |ordinate i| ≤ T)).card : ℝ) ≤ 2 * NT T := by
  rw [filter_abs_le_eq rh]
  have := card_filter_le_two_mul_Nband s (a := 0) (b := T) le_rfl
  unfold NT
  exact_mod_cast this


/-- Two-sided bounds for the classical positive-ordinate count imply both finite
inequalities used by the partial summation, including at zeros at the endpoints. -/
theorem backlund_of_positive_count (rh : RiemannHypothesis)
    (h : ∀ T : ℝ, 1000 ≤ T → |(NT T : ℝ) - ZeroCounts.Mt T| ≤ ZeroCounts.Rt T) :
    ZeroCounts.BacklundCount ordinate := by
  constructor
  · intro T hT S
    have hc := card_filter_abs_le_le rh S T
    have hc' := (abs_le.mp (h T hT)).2
    linarith
  · intro T t hT ht S
    have hb := card_filter_le_two_mul_Nband S (b := t) (show 0 ≤ T by linarith)
    have hb' : ((S.filter (fun i => T < |ordinate i| ∧ |ordinate i| ≤ t)).card : ℝ) ≤
        2 * (Nband T t : ℝ) := by exact_mod_cast hb
    rw [← NT_sub (by linarith) ht] at hb'
    linarith [(abs_le.mp (h T hT)).1, (abs_le.mp (h t (hT.trans ht))).2]

end Erdos462RH.ChirreHagen.Spectral
