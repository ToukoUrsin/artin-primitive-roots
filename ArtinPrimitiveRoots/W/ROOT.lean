/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces

/-!
# ROOT: decomposition of a non-square integer as `b ^ h`, `b = s c²`; `Nat.squarefreePart` spec.
-/

namespace Artin

/-- `Nat.squarefreePart` really is the squarefree part. -/
theorem squarefreePartSpec : SquarefreePartSpec := by
  intro n hn
  have hsp : n.squarefreePart =
      (Finsupp.mapRange (fun e : ℕ => e % 2) (by simp) n.factorization).prod (· ^ ·) := by
    unfold Nat.squarefreePart
    rw [Finsupp.prod_mapRange_index (by simp)]
  constructor
  · have hsupp : ∀ p ∈ (Finsupp.mapRange (fun e : ℕ => e % 2) (by simp) n.factorization).support,
        p.Prime := by
      intro p hp
      have := Finsupp.support_mapRange hp
      exact Nat.prime_of_mem_primeFactors (by simpa using this)
    have hfac := Nat.factorization_prod_pow_eq_self hsupp
    have hne : n.squarefreePart ≠ 0 := by
      rw [hsp, Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hsupp p hp).ne_zero
    rw [Nat.squarefree_iff_factorization_le_one hne, hsp, hfac]
    intro p
    simp only [Finsupp.mapRange_apply]
    have := Nat.mod_lt (n.factorization p) (show 0 < 2 by norm_num)
    omega
  · refine ⟨∏ p ∈ n.factorization.support, p ^ (n.factorization p / 2), ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    unfold Nat.squarefreePart
    rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    omega

/-- Natural-number non-perfect-powers are integer non-perfect-powers. -/
theorem int_not_perfect_power_of_nat :
    ∀ b : ℕ, (∀ u v : ℕ, 1 < u → b ≠ v ^ u) → ∀ (n : ℤ) (m : ℕ), 2 ≤ m → (b : ℤ) ≠ n ^ m := by
  intro b hb n m hm h
  apply hb m n.natAbs (by omega)
  have := congrArg Int.natAbs h
  rwa [Int.natAbs_pow, Int.natAbs_natCast] at this

/-- Every non-square `a ≠ -1` is `b ^ h` with `h` odd, `b = s c²` not a perfect power,
`s` squarefree and `s ≠ 1`. -/
theorem rootDecomposition : RootDecomposition := by
  classical
  intro a hsq hneg
  have ha0 : a ≠ 0 := by rintro rfl; exact hsq ⟨0, by simp⟩
  have ha1 : a ≠ 1 := by rintro rfl; exact hsq ⟨1, by simp⟩
  have hbound : ∀ (h : ℕ) (b : ℤ), 1 ≤ h → a = b ^ h → h ≤ a.natAbs := by
    intro h b hh hab
    have hb2 : 2 ≤ b.natAbs := by
      by_contra hlt
      push_neg at hlt
      interval_cases hb : b.natAbs
      · apply ha0
        rw [hab, Int.natAbs_eq_zero.mp hb]
        exact zero_pow (by omega)
      · rcases Int.natAbs_eq_iff.mp hb with hb' | hb'
        · apply ha1; rw [hab, hb']; simp
        · rcases neg_one_pow_eq_or ℤ h with h' | h'
          · apply ha1; rw [hab, hb']; simpa using h'
          · apply hneg; rw [hab, hb']; simpa using h'
    have h1 : a.natAbs = b.natAbs ^ h := by rw [hab, Int.natAbs_pow]
    have h2 : 2 ^ h ≤ b.natAbs ^ h := Nat.pow_le_pow_left hb2 h
    have h3 : h < 2 ^ h := Nat.lt_two_pow_self
    omega
  let P : ℕ → Prop := fun h => 1 ≤ h ∧ ∃ b : ℤ, a = b ^ h
  have hP1 : P 1 := ⟨le_rfl, a, by simp⟩
  have hN : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha0
  have hPh : P (Nat.findGreatest P a.natAbs) := Nat.findGreatest_spec hN hP1
  have hmax : ∀ k, P k → k ≤ Nat.findGreatest P a.natAbs := by
    intro k hk
    obtain ⟨hk1, b, hb⟩ := hk
    exact Nat.le_findGreatest (hbound k b hk1 hb) ⟨hk1, b, hb⟩
  generalize Nat.findGreatest P a.natAbs = h at hPh hmax
  obtain ⟨hh1, b, hab⟩ := hPh
  have hodd : Odd h := by
    rcases Nat.even_or_odd h with he | ho
    · exfalso; apply hsq; rw [hab]; exact he.isSquare_pow b
    · exact ho
  have hnp : ∀ (n : ℤ) (m : ℕ), 2 ≤ m → b ≠ n ^ m := by
    intro n m hm hbn
    have hmh : 1 ≤ m * h := by nlinarith
    have := hmax (m * h) ⟨hmh, n, by rw [hab, hbn, ← pow_mul]⟩
    nlinarith
  have hb0 : b ≠ 0 := by
    rintro rfl; apply ha0; rw [hab]; exact zero_pow (by omega)
  obtain ⟨x, y, hxy, hx⟩ := Nat.sq_mul_squarefree b.natAbs
  have hbsc : b = b.sign * (x : ℤ) * (y : ℤ) ^ 2 := by
    have := Int.sign_mul_natAbs b
    rw [← hxy] at this
    push_cast at this
    linear_combination -this
  refine ⟨b, b.sign * x, y, h, hab, hodd, hbsc, ?_, ?_, hnp⟩
  · rw [← Int.squarefree_natAbs, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hb0, one_mul,
      Int.natAbs_natCast]
    exact hx
  · intro hs1
    apply hnp y 2 le_rfl
    calc b = b.sign * (x : ℤ) * (y : ℤ) ^ 2 := hbsc
      _ = (y : ℤ) ^ 2 := by rw [hs1, one_mul]

end Artin

#print axioms Artin.rootDecomposition
#print axioms Artin.squarefreePartSpec
#print axioms Artin.int_not_perfect_power_of_nat
