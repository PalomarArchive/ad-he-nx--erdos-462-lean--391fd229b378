module

public import Erdos462.Geometry
public import Erdos462.Weights

@[expose] public section

namespace Erdos462RH
open scoped BigOperators

/-- The set of primes in the left-open, right-closed interval. -/
noncomputable def primeWindow (a b : ℝ) : Finset ℕ := Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊

theorem mem_primeWindow {a b : ℝ} {p : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    p ∈ primeWindow a b ↔ p.Prime ∧ a < p ∧ (p : ℝ) ≤ b := by
  simp only [primeWindow, Finset.mem_sdiff, Nat.mem_primesLE, Nat.le_floor_iff ha,
    Nat.le_floor_iff hb]
  constructor
  · rintro ⟨⟨hub,hp⟩, h⟩
    exact ⟨hp, lt_of_not_ge (fun hpa => h ⟨hpa,hp⟩), hub⟩
  · rintro ⟨hp, hpa, hpb⟩
    exact ⟨⟨hpb,hp⟩, fun h => hpa.not_ge h.1⟩

theorem theta_increment {a b : ℝ} (hab : a ≤ b) :
    Chebyshev.theta b - Chebyshev.theta a = ∑ p ∈ primeWindow a b, Real.log p := by
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE, primeWindow,
    Finset.sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono hab))]

theorem theta_increment_le_count {a b B : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hB : b ≤ B) :
    Chebyshev.theta b - Chebyshev.theta a ≤ ((primeWindow a b).card : ℝ)*Real.log B := by
  rw [theta_increment hab]
  calc
    _ ≤ ∑ _p ∈ primeWindow a b, Real.log B := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hprime, _, hpb⟩ := (mem_primeWindow ha (ha.trans hab)).mp hp
      exact Real.log_le_log (by exact_mod_cast hprime.pos) (hpb.trans hB)
    _ = _ := by simp

theorem prime_supply {a b B d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hB : b ≤ B)
    (hlog : 0 < Real.log B) (hgood : d*a/2 ≤ Chebyshev.theta b - Chebyshev.theta a) :
    d*a/(2*Real.log B) ≤ ((primeWindow a b).card : ℝ) := by
  have hc := hgood.trans (theta_increment_le_count ha hab hB)
  apply (div_le_iff₀ (by positivity)).2
  linarith

/-- Converts a finite count of admissible ordered prime pairs into a count of distinct integers. -/
theorem pair_card_le_target (target : Finset ℕ) (s : Finset (ℕ × ℕ))
    (hpairs : ∀ z ∈ s, z.1.Prime ∧ z.2.Prime ∧ z.2 ≤ z.1 ∧ z.1*z.2 ∈ target) :
    s.card ≤ target.card := by
  let f : ℕ × ℕ → ℕ := fun z => z.1*z.2
  have hinj : Set.InjOn f (s : Set (ℕ × ℕ)) := by
    rintro ⟨p,q⟩ hpq ⟨r,w⟩ hrw he
    obtain ⟨hp,hq,hqp,_⟩ := hpairs (p,q) hpq
    obtain ⟨hr,hw,hwr,_⟩ := hpairs (r,w) hrw
    obtain ⟨h₁,h₂⟩ := ordered_pair_unique hp hq hr hw hqp hwr he
    exact Prod.ext h₁ h₂
  have hsub : s.image f ⊆ target := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hn
    exact (hpairs z hz).2.2.2
  simpa only [Finset.card_image_of_injOn hinj] using Finset.card_le_card hsub

theorem pair_card_le_products {x : ℝ} (s : Finset (ℕ × ℕ))
    (hpairs : ∀ z ∈ s, z.1.Prime ∧ z.2.Prime ∧ z.2 ≤ z.1 ∧ z.1*z.2 ∈ products x) :
    s.card ≤ (products x).card :=
  pair_card_le_target (products x) s hpairs

/-- The exact geometric conditions suffice for membership of the finite target. -/
theorem mem_productsAt_of_factors {C x : ℝ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlo : x < (p:ℝ)*q) (hhi : (p:ℝ)*q ≤ x + width C x)
    (hqlo : Real.sqrt x / 2 < q) (hqup : (q:ℝ) < Real.sqrt x)
    (hplo : Real.sqrt x < p) (hpup : (p:ℝ) < 3*Real.sqrt x) : p*q ∈ productsAt C x := by
  classical
  have hnatlo : x < ((p*q:ℕ):ℝ) := by exact_mod_cast hlo
  have hnathi : ((p*q:ℕ):ℝ) ≤ x + width C x := by exact_mod_cast hhi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hnatlo.le, Nat.le_floor hnathi⟩, ?_⟩
  exact ⟨hnatlo,p,q,hp,hq,rfl,hqlo,hqup,hplo,hpup⟩

theorem mem_products_of_factors {x : ℝ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlo : x < (p:ℝ)*q) (hhi : (p:ℝ)*q ≤ x + width 384 x)
    (hqlo : Real.sqrt x / 2 < q) (hqup : (q:ℝ) < Real.sqrt x)
    (hplo : Real.sqrt x < p) (hpup : (p:ℝ) < 3*Real.sqrt x) : p*q ∈ products x :=
  mem_productsAt_of_factors hp hq hlo hhi hqlo hqup hplo hpup

end Erdos462RH
