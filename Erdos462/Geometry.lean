module

public import Erdos462.Problem
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Erdos462RH
open MeasureTheory Set
open scoped BigOperators

/-- The half-open endpoints are different for the two factors. -/
noncomputable def starts (x lo hi u p q : ℝ) : Set ℝ :=
  Icc lo hi ∩ Ico (p/u) p ∩ Ioc (x/q) (u*x/q)

theorem mem_starts {x lo hi u p q t : ℝ} (ht : 0 < t) (hu : 0 < u) (hq : 0 < q) :
    t ∈ starts x lo hi u p q ↔
      t ∈ Icc lo hi ∧ t < p ∧ p ≤ u*t ∧ x/t < q ∧ q ≤ u*(x/t) := by
  simp only [starts, mem_inter_iff, mem_Ico, mem_Ioc, div_le_iff₀ hu,
    div_lt_iff₀ hq, le_div_iff₀ hq, div_lt_iff₀ ht, ← mul_div_assoc, le_div_iff₀ ht]
  simp only [mul_comm t q, mul_comm t u]
  tauto

theorem measurableSet_starts (x lo hi u p q : ℝ) : MeasurableSet (starts x lo hi u p q) :=
  (measurableSet_Icc.inter measurableSet_Ico).inter measurableSet_Ioc

theorem starts_measure_le {x lo hi d p q : ℝ} (hd : 0 ≤ d) (hp : 0 ≤ p)
    (hcap : p ≤ (1+d)*hi) : volume.real (starts x lo hi (1+d) p q) ≤ d*hi := by
  have hu : 0 < 1+d := by linarith
  have hleft : p/(1+d) ≤ p := (div_le_iff₀ hu).2 (by nlinarith [mul_nonneg hp hd])
  have hsub : starts x lo hi (1+d) p q ⊆ Ico (p/(1+d)) p := fun _ h => h.1.2
  calc
    volume.real (starts x lo hi (1+d) p q) ≤ volume.real (Ico (p/(1+d)) p) :=
      measureReal_mono hsub measure_Ico_lt_top.ne
    _ = p - p/(1+d) := Real.volume_real_Ico_of_le hleft
    _ = d*(p/(1+d)) := by field_simp; ring
    _ ≤ d*hi := mul_le_mul_of_nonneg_left ((div_le_iff₀ hu).2 (by linarith [hcap])) hd

theorem finite_incidence_bound {ι : Type*} (s : Finset ι) (E : ι → Set ℝ) (H : ℝ)
    (hmeas : ∀ i ∈ s, MeasurableSet (E i)) (hfin : ∀ i ∈ s, volume (E i) ≠ ⊤)
    (hlen : ∀ i ∈ s, volume.real (E i) ≤ H) :
    (∫ t : ℝ, ∑ i ∈ s, (E i).indicator (fun _ => (1 : ℝ)) t) ≤ (s.card:ℝ)*H := by
  classical
  rw [integral_finsetSum s (fun i hi =>
    (integrable_indicator_iff (hmeas i hi)).2 (integrableOn_const (hfin i hi)))]
  calc
    _ = ∑ i ∈ s, volume.real (E i) := Finset.sum_congr rfl fun i hi =>
      integral_indicator_one (hmeas i hi)
    _ ≤ ∑ _i ∈ s, H := Finset.sum_le_sum hlen
    _ = _ := by simp

end Erdos462RH
