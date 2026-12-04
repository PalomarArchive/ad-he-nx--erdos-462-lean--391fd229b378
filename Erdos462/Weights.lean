module

public import Erdos462.Problem
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Erdos462RH
open Filter
open scoped BigOperators

theorem minFac_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≤ p) :
    (p*q).minFac = q := by
  have hn : p*q ≠ 1 := by simp [hp.ne_one, hq.ne_one]
  have hm := Nat.minFac_prime hn
  have hle := Nat.minFac_le_of_dvd hq.two_le (show q ∣ p*q from ⟨p, Nat.mul_comm _ _⟩)
  rcases hm.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h | h
  · have he := (hp.dvd_iff_eq hm.ne_one).mp h
    omega
  · exact ((hq.dvd_iff_eq hm.ne_one).mp h).symm

theorem ordered_pair_unique {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hqp : q ≤ p) (hsr : s ≤ r) (he : p*q = r*s) :
    p = r ∧ q = s := by
  have heq : q = s := by
    simpa only [minFac_pair hp hq hqp, minFac_pair hr hs hsr] using (congrArg Nat.minFac he)
  subst s
  exact ⟨Nat.eq_of_mul_eq_mul_right hq.pos he, rfl⟩

theorem weight_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≤ p) :
    weight (p*q) = 1/(p : ℝ) := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  simp [weight, minFac_pair hp hq hqp, Nat.cast_mul, div_eq_mul_inv, hq',
    mul_comm, mul_left_comm]

theorem product_is_composite {x : ℝ} {n : ℕ} (hn : Balanced x n) : Composite n := by
  obtain ⟨_,p,q,hp,hq,rfl, _⟩ := hn
  exact ⟨by nlinarith [hp.two_le, hq.two_le, Nat.mul_le_mul hp.two_le hq.two_le],
    Nat.not_prime_mul hp.ne_one hq.ne_one⟩

theorem balanced_weight {x : ℝ} {n : ℕ} (hn : Balanced x n) :
    1/(3*Real.sqrt x) ≤ weight n := by
  obtain ⟨_,p,q,hp,hq,rfl,_,hqN,hNp,hp3⟩ := hn
  have hqp : q ≤ p := by exact_mod_cast (le_of_lt (hqN.trans hNp))
  rw [weight_pair hp hq hqp]
  exact one_div_le_one_div_of_le (by exact_mod_cast hp.pos) hp3.le

end Erdos462RH
