/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces

open Filter Finset Polynomial NumberField
open ArtinPrimitiveRootsConjecture

namespace Artin

noncomputable section
open scoped Classical

/-- Sum of log p over the prime factors of m is at most log m. -/
lemma CHEB.sum_log_primeFactors_le (m : ℕ) (hm : m ≠ 0) :
    ∑ p ∈ m.primeFactors, Real.log p ≤ Real.log m := by
  rw [← Real.log_prod (fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity)]
  apply Real.log_le_log
  · apply Finset.prod_pos
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  · have h := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)
    have h' : ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) ≤ m := by exact_mod_cast h
    simpa [Nat.cast_prod] using h'

/-- 2 ^ ω(m) ≤ m, in logarithmic form. -/
lemma CHEB.card_primeFactors_le (m : ℕ) (hm : m ≠ 0) :
    (#m.primeFactors : ℝ) ≤ 2 * Real.log m := by
  have h1 : 2 ^ #m.primeFactors ≤ m := by
    calc 2 ^ #m.primeFactors ≤ ∏ p ∈ m.primeFactors, p :=
          Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)
  have h2 : (#m.primeFactors : ℝ) * Real.log 2 ≤ Real.log m := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast h1
  have h3 := Real.log_two_gt_d9
  have h4 : (0 : ℝ) ≤ #m.primeFactors := by positivity
  nlinarith

/-- Two filters agreeing off R differ by at most the number of elements satisfying R. -/
lemma CHEB.card_filter_le_of_agree (s : Finset ℕ) (P Q R : ℕ → Prop)
    {_ : DecidablePred P} {_ : DecidablePred Q} {_ : DecidablePred R}
    (h : ∀ p ∈ s, ¬ R p → (P p ↔ Q p)) :
    #(s.filter P) ≤ #(s.filter Q) + #(s.filter R) := by
  calc #(s.filter P) ≤ #(s.filter Q ∪ s.filter R) := by
        apply Finset.card_le_card
        intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hR : R p
        · exact Or.inr ⟨hp.1, hR⟩
        · exact Or.inl ⟨hp.1, (h p hp.1 hR).1 hp.2⟩
    _ ≤ _ := Finset.card_union_le _ _

theorem chebotarevBridge : ChebotarevBridge := by
  intro hEC hGal hSplit hRam hDeg a ha hH
  obtain ⟨c, hc⟩ := hEC
  set c' : ℝ := max c 0 with hc'
  have hc'0 : 0 ≤ c' := le_max_right _ _
  have hcc' : c ≤ c' := le_max_left _ _
  set la : ℝ := Real.log (a.natAbs : ℝ) with hla
  have hla0 : 0 ≤ la := by
    apply Real.log_nonneg
    have : 1 ≤ a.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha)
    exact_mod_cast this
  refine ⟨2 + 4 * la + 3 * c' + 2 * c' * la, ?_⟩
  intro k hk N hN
  have hk0 : k ≠ 0 := hk.ne_zero
  have hRH : DedekindZetaRH (KummerField a k) := hH k hk
  have : IsGalois ℚ (KummerField a k) := hGal a k
  have hCheb := hc (KummerField a k) hRH N hN
  have hs1 : (1 : ℝ) ≤ √(N : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ N)
  have hlN : (1 : ℝ) / 2 ≤ Real.log N := by
    have h2 : Real.log 2 ≤ Real.log N :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have := Real.log_two_gt_d9
    linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
  have hlk : 0 ≤ Real.log k := Real.log_nonneg hk1
  have hn0 : 0 < Module.finrank ℚ (KummerField a k) := Module.finrank_pos
  have hn1 : (1 : ℝ) ≤ (Module.finrank ℚ (KummerField a k) : ℝ) := by
    exact_mod_cast hn0
  have hlogn : Real.log (Module.finrank ℚ (KummerField a k)) ≤ 2 * Real.log k := by
    have hle : Module.finrank ℚ (KummerField a k) ≤ k * k :=
      (hDeg a k hk0).trans (Nat.mul_le_mul_left _ (Nat.totient_le k))
    have hle' : (Module.finrank ℚ (KummerField a k) : ℝ) ≤ (k : ℝ) * k := by exact_mod_cast hle
    calc Real.log (Module.finrank ℚ (KummerField a k)) ≤ Real.log ((k : ℝ) * k) :=
          Real.log_le_log (by linarith) hle'
      _ = 2 * Real.log k := by
          rw [Real.log_mul (by positivity) (by positivity)]; ring
  have hlogn0 : 0 ≤ Real.log (Module.finrank ℚ (KummerField a k)) := Real.log_nonneg hn1
  set m : ℕ := k * a.natAbs with hm
  have hm0 : m ≠ 0 := Nat.mul_ne_zero hk0 (Int.natAbs_ne_zero.mpr ha)
  have hlogm : Real.log (m : ℝ) = Real.log k + la := by
    rw [hm, Nat.cast_mul, Real.log_mul (by positivity)
      (by exact_mod_cast Int.natAbs_ne_zero.mpr ha)]
  have hdvd : ∀ p : ℕ, p.Prime → ((p : ℤ) ∣ (k : ℤ) * a) → p ∈ m.primeFactors := by
    intro p hp hpd
    rw [Nat.mem_primeFactors]
    refine ⟨hp, ?_, hm0⟩
    have := Int.natCast_dvd.mp hpd
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
  have hdisc : ∑ p ∈ (NumberField.discr (KummerField a k)).natAbs.primeFactors, Real.log p
      ≤ Real.log k + la := by
    rw [← hlogm]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
      (CHEB.sum_log_primeFactors_le m hm0)
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      exact hdvd p hpp (hRam a k p ha hk0 hpp (Int.natCast_dvd.mpr hpd))
    · intro p _ _
      exact Real.log_natCast_nonneg p
  have hdisc0 : 0 ≤ ∑ p ∈ (NumberField.discr (KummerField a k)).natAbs.primeFactors,
      Real.log (p : ℝ) := Finset.sum_nonneg (fun p _ => Real.log_natCast_nonneg p)
  have hE : |(splitCount (KummerField a k) N : ℝ) -
      li N / (Module.finrank ℚ (KummerField a k) : ℝ)| ≤
      c' * √(N : ℝ) * (Real.log N + 3 * Real.log k + la) := by
    refine hCheb.trans ?_
    have hX0 : 0 ≤ Real.log N + Real.log (Module.finrank ℚ (KummerField a k)) +
        ∑ p ∈ (NumberField.discr (KummerField a k)).natAbs.primeFactors, Real.log (p : ℝ) := by
      linarith
    calc c * √(N : ℝ) * (Real.log N + Real.log (Module.finrank ℚ (KummerField a k)) +
          ∑ p ∈ (NumberField.discr (KummerField a k)).natAbs.primeFactors, Real.log (p : ℝ))
        ≤ c' * √(N : ℝ) * (Real.log N + Real.log (Module.finrank ℚ (KummerField a k)) +
          ∑ p ∈ (NumberField.discr (KummerField a k)).natAbs.primeFactors, Real.log (p : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ hX0
          exact mul_le_mul_of_nonneg_right hcc' (Real.sqrt_nonneg _)
      _ ≤ c' * √(N : ℝ) * (Real.log N + 3 * Real.log k + la) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc'0 (Real.sqrt_nonneg _))
          linarith
  have hagree : ∀ p ∈ N.primesBelow, ¬ (((p : ℕ) : ℤ) ∣ (k : ℤ) * a) →
      ((¬ ((p : ℕ) : ℤ) ∣ a ∧ k ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / k) = 1) ↔
        SplitsCompletely (KummerField a k) p) := by
    intro p hp hnd
    have hpp := Nat.prime_of_mem_primesBelow hp
    rw [hSplit a k p ha hk0 hpp hnd]
    have hna : ¬ ((p : ℕ) : ℤ) ∣ a := fun h => hnd (dvd_mul_of_dvd_right h _)
    exact ⟨fun h => h.2, fun h => ⟨hna, h⟩⟩
  have hbad : #(N.primesBelow.filter (fun p : ℕ => ((p : ℕ) : ℤ) ∣ (k : ℤ) * a)) ≤
      #m.primeFactors := by
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp
    exact hdvd p (Nat.prime_of_mem_primesBelow hp.1) hp.2
  have h1 : kummerCount a k N ≤ splitCount (KummerField a k) N +
      #(N.primesBelow.filter (fun p : ℕ => ((p : ℕ) : ℤ) ∣ (k : ℤ) * a)) := by
    unfold kummerCount splitCount
    exact CHEB.card_filter_le_of_agree _ _ _ _ (fun p hp hnd => (hagree p hp hnd))
  have h2 : splitCount (KummerField a k) N ≤ kummerCount a k N +
      #(N.primesBelow.filter (fun p : ℕ => ((p : ℕ) : ℤ) ∣ (k : ℤ) * a)) := by
    unfold kummerCount splitCount
    exact CHEB.card_filter_le_of_agree _ _ _ _ (fun p hp hnd => (hagree p hp hnd).symm)
  have hω := CHEB.card_primeFactors_le m hm0
  rw [hlogm] at hω
  have hbadR : (#(N.primesBelow.filter (fun p : ℕ => ((p : ℕ) : ℤ) ∣ (k : ℤ) * a)) : ℝ) ≤
      2 * (Real.log k + la) := le_trans (by exact_mod_cast hbad) hω
  have h1R : (kummerCount a k N : ℝ) ≤ splitCount (KummerField a k) N +
      #(N.primesBelow.filter (fun p : ℕ => ((p : ℕ) : ℤ) ∣ (k : ℤ) * a)) := by exact_mod_cast h1
  have h2R : (splitCount (KummerField a k) N : ℝ) ≤ kummerCount a k N +
      #(N.primesBelow.filter (fun p : ℕ => ((p : ℕ) : ℤ) ∣ (k : ℤ) * a)) := by exact_mod_cast h2
  have hD : |(kummerCount a k N : ℝ) - splitCount (KummerField a k) N| ≤
      2 * (Real.log k + la) := by
    rw [abs_sub_le_iff]; constructor <;> linarith
  have htri := abs_sub_le (kummerCount a k N : ℝ) (splitCount (KummerField a k) N : ℝ)
    (li N / (Module.finrank ℚ (KummerField a k) : ℝ))
  have hs0 : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
  have hlN0 : 0 ≤ Real.log N := by linarith
  have T1 : Real.log k ≤ √(N : ℝ) * (Real.log N + Real.log k) := by nlinarith
  have T2 : la ≤ 2 * la * (√(N : ℝ) * (Real.log N + Real.log k)) := by
    have : 1 ≤ 2 * (√(N : ℝ) * (Real.log N + Real.log k)) := by nlinarith
    nlinarith
  have T3 : c' * √(N : ℝ) * (Real.log N + 3 * Real.log k) ≤
      3 * c' * (√(N : ℝ) * (Real.log N + Real.log k)) := by
    have : 0 ≤ c' * √(N : ℝ) := mul_nonneg hc'0 hs0
    nlinarith
  have T4 : c' * √(N : ℝ) * la ≤ 2 * c' * la * (√(N : ℝ) * (Real.log N + Real.log k)) := by
    have h0 : 0 ≤ c' * √(N : ℝ) * la := mul_nonneg (mul_nonneg hc'0 hs0) hla0
    have : 1 ≤ 2 * (Real.log N + Real.log k) := by linarith
    nlinarith
  have hfin : (2 + 4 * la + 3 * c' + 2 * c' * la) * √(N : ℝ) * (Real.log N + Real.log k) =
      2 * (√(N : ℝ) * (Real.log N + Real.log k)) +
      2 * (2 * la * (√(N : ℝ) * (Real.log N + Real.log k))) +
      3 * c' * (√(N : ℝ) * (Real.log N + Real.log k)) +
      2 * c' * la * (√(N : ℝ) * (Real.log N + Real.log k)) := by ring
  have hEsplit : c' * √(N : ℝ) * (Real.log N + 3 * Real.log k + la) =
      c' * √(N : ℝ) * (Real.log N + 3 * Real.log k) + c' * √(N : ℝ) * la := by ring
  rw [hfin]
  linarith

end

end Artin

#print axioms Artin.chebotarevBridge
