module

public import Erdos462.ActualZeroFormula
public import Erdos462.LowZeros.ZGrid

/-! # Bounds for the nontrivial zeros counted with multiplicity -/

@[expose] public section
namespace Erdos462RH.ChirreHagen.Spectral
open Complex

/-- Under RH the certified Euler–Maclaurin evaluation on [0,14] excludes all
nontrivial zero ordinates of absolute value at most 14. -/
theorem ordinate_abs_gt_fourteen (rh : RiemannHypothesis) (i : ZeroIndex) :
    14 < |ordinate i| := by
  by_contra! h
  have hn := SchoenfeldS1.Z.zeta_sl_ne_zero_of_le_fourteen |ordinate i| ⟨abs_nonneg _, h⟩
  have hz : riemannZeta (rho ordinate i) = 0 := by rw [rho_ordinate rh]; exact i.1.2.1
  rcases le_total 0 (ordinate i) with hs | hs
  · rw [abs_of_nonneg hs] at hn
    exact hn hz
  · rw [abs_of_nonpos hs] at hn
    have e : SchoenfeldS1.Z.sl (-ordinate i) = (starRingEnd ℂ) (rho ordinate i) := by
      apply Complex.ext <;> simp [SchoenfeldS1.Z.sl, rho]
    rw [e, riemannZeta_conj, hz, map_zero] at hn
    exact hn rfl

/-- The two remaining ordinate estimates suffice for the published local moment. -/
theorem local36_of_row_and_count (rh : RiemannHypothesis)
    (hrow : HadamardK ordinate) (hc : ZeroCounts.BacklundCount ordinate) : Local36 :=
  local36_of_ordinate_estimates rh hrow (fun i => (ordinate_abs_gt_fourteen rh i).le) hc

end Erdos462RH.ChirreHagen.Spectral
