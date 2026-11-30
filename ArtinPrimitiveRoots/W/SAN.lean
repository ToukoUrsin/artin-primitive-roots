/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces2
import ArtinPrimitiveRoots.W.IDX
import ArtinPrimitiveRoots.W.GAL
import ArtinPrimitiveRoots.W.EUID
import ArtinPrimitiveRoots.W.EUPOS
import ArtinPrimitiveRoots.W.SANA

/-!
# SAN: statement-fidelity sanity lemmas for our own definitions

Each lemma `Artin.SAN.<name>` checks that a definition of `Interfaces.lean` / `Interfaces2.lean`
means what it should.
-/

open Finset Polynomial NumberField
open ArtinPrimitiveRootsConjecture

namespace Artin
namespace SAN

/-! ## (1) index and primitive roots -/

/-- `index a p = 1` iff `p` lies in formal-conjectures' set `S a` (for `p` prime). -/
theorem index_eq_one_iff_mem_S (a : ℤ) (p : ℕ) (hp : p.Prime) : index a p = 1 ↔ p ∈ S a := by
  rw [index_eq_one_iff a p hp]
  exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩

/-- The same, as an equality of sets of primes. -/
theorem setOf_index_eq_one (a : ℤ) : {p : ℕ | p.Prime ∧ index a p = 1} = S a := by
  ext p
  exact ⟨fun h => (index_eq_one_iff_mem_S a p h.1).mp h.2,
    fun h => ⟨h.1, (index_eq_one_iff_mem_S a p h.1).mpr h⟩⟩

/-- `index a p = 1` iff `a` is a primitive `(p-1)`-th root of unity mod `p`, i.e. a primitive root. -/
theorem index_eq_one_iff_isPrimitiveRoot (a : ℤ) (p : ℕ) (hp : p.Prime) :
    index a p = 1 ↔ IsPrimitiveRoot (a : ZMod p) (p - 1) := by
  rw [index_eq_one_iff a p hp, IsPrimitiveRoot.iff_orderOf]

/-- `3` is a primitive root mod `7`; `2` is not (index `2`). -/
theorem index_three_seven : index 3 7 = 1 := by
  unfold index
  rw [Int.cast_ofNat, orderOf_three_zmod7]

theorem index_two_seven : index 2 7 = 2 := by
  unfold index
  rw [Int.cast_ofNat, orderOf_two_zmod7]

/-! ## (3) Kummer weights -/

theorem kummerWeight_one (h : ℕ) (s : ℤ) : kummerWeight h s 1 = 1 := by
  have hne : ¬ entangled s 1 := fun he => by
    have := Nat.le_of_dvd one_pos he.1
    omega
  unfold kummerWeight
  rw [if_neg hne]
  simp

/-- For an odd prime `q`: `kummerWeight h s q = gcd(q,h)/(q(q-1))` (`= localFactor h q`). -/
theorem kummerWeight_prime (h : ℕ) (s : ℤ) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    kummerWeight h s q = (Nat.gcd q h : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
  have hne : ¬ entangled s q := fun he =>
    hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp he.1).symm
  unfold kummerWeight
  rw [if_neg hne, Nat.totient_prime hq, Nat.cast_sub hq.one_le, Nat.cast_one, mul_one]

theorem kummerWeight_prime_eq_localFactor (h : ℕ) (s : ℤ) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    kummerWeight h s q = localFactor h q :=
  kummerWeight_prime h s q hq hq2

/-- `entangled s 2` holds only for `s = 1` (i.e. `a` a perfect square). -/
theorem entangled_two_iff (s : ℤ) : entangled s 2 ↔ s = 1 := by
  constructor
  · rintro ⟨-, h4, hd⟩
    have h1 : s ≤ 2 := Int.le_of_dvd (by norm_num) (by exact_mod_cast hd)
    have h2 : -s ≤ 2 := Int.le_of_dvd (by norm_num) (neg_dvd.mpr (by exact_mod_cast hd))
    unfold Int.ModEq at h4
    omega
  · rintro rfl
    refine ⟨dvd_rfl, Int.ModEq.refl _, ?_⟩
    exact one_dvd _

/-- `kummerWeight 1 s 2 = 1/2` for `s ≠ 1` (`[ℚ(√a) : ℚ] = 2` when `a` is not a square). -/
theorem kummerWeight_one_two (s : ℤ) (hs : s ≠ 1) : kummerWeight 1 s 2 = 1 / 2 := by
  unfold kummerWeight
  rw [if_neg (fun he => hs ((entangled_two_iff s).mp he)), Nat.totient_two]
  norm_num

/-- For `s = 1` (`a` a square) the weight at `2` is `1` (`ℚ(√a) = ℚ`), for odd `h`. -/
theorem kummerWeight_sq_two (h : ℕ) (hh : Odd h) : kummerWeight h 1 2 = 1 := by
  unfold kummerWeight
  rw [if_pos ((entangled_two_iff 1).mpr rfl), Nat.totient_two,
    (Nat.coprime_two_left.mpr hh : Nat.gcd 2 h = 1)]
  norm_num

/-! ## (4) Hooley densities -/

theorem powCorrectionFactor_one : powCorrectionFactor 1 = 1 := by
  simp [powCorrectionFactor]

theorem hooleyDensity_one_of_not_modEq (s : ℤ) (hs : ¬ s ≡ 1 [ZMOD 4]) :
    hooleyDensity 1 s = ArtinConstant := by
  rw [eulerPow 1 s odd_one hs, powCorrectionFactor_one, mul_one]

theorem hooleyDensity_one_two : hooleyDensity 1 2 = ArtinConstant :=
  hooleyDensity_one_of_not_modEq 2 (by decide)

/-- `a = 5`: density `A · (1 + 1/19)` (Hooley's entanglement correction). -/
theorem hooleyDensity_one_five : hooleyDensity 1 5 = ArtinConstant * (20 / 19) := by
  unfold hooleyDensity
  have h5 : (5 : ℤ) ≡ 1 [ZMOD 4] := by decide
  rw [EUID_tprod 1 one_ne_zero, powCorrectionFactor_one, if_pos h5]
  have hpf : (5 : ℤ).natAbs.primeFactors = {5} := Nat.Prime.primeFactors (by norm_num)
  rw [hpf, Finset.prod_singleton]
  unfold localFactor
  norm_num

theorem hooleyDensity_pos (h : ℕ) (s : ℤ) (hh : Odd h) (hs : Squarefree s) (hs1 : s ≠ 1) :
    0 < hooleyDensity h s :=
  eulerPos h s hh hs hs1

/-- `hooleyDensity h s < 1` for odd `h` (any `s`): in fact `≤ 5/6`. -/
theorem hooleyDensity_le (h : ℕ) (s : ℤ) (hh : Odd h) : hooleyDensity h s ≤ 5 / 6 := by
  unfold hooleyDensity
  have hpos : ∀ q : Nat.Primes, 0 < 1 - localFactor h q := fun q => by
    have := eupos_lf_le_half h q q.prop hh
    linarith
  have hsum : Summable (fun q : Nat.Primes => Real.log (1 - localFactor h q)) := by
    have := Real.summable_log_one_add_of_summable (eupos_summable h hh.pos).neg
    exact this.congr (fun q => by simp only [sub_eq_add_neg])
  set q2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  set q3 : Nat.Primes := ⟨3, Nat.prime_three⟩
  have h23 : q2 ≠ q3 := by
    intro h; have := congrArg Subtype.val h; simp [q2, q3] at this
  -- the Euler product is at most (1 - g 2)(1 - g 3)
  have hL : ∑' q : Nat.Primes, Real.log (1 - localFactor h q) ≤
      Real.log (1 - localFactor h 2) + Real.log (1 - localFactor h 3) := by
    have hnn : ∀ q ∉ ({q2, q3} : Finset Nat.Primes),
        0 ≤ -Real.log (1 - localFactor h q) := fun q _ => by
      have := Real.log_nonpos (hpos q).le (by linarith [eupos_lf_pos h q q.prop])
      linarith
    have := hsum.neg.sum_le_tsum ({q2, q3} : Finset Nat.Primes) hnn
    rw [Finset.sum_pair h23, tsum_neg] at this
    simp only [q2, q3] at this
    linarith
  have hP : ∏' q : Nat.Primes, (1 - localFactor h q) ≤ 5 / 12 := by
    rw [← Real.rexp_tsum_eq_tprod hpos hsum]
    have h2pos := hpos q2
    have h3pos := hpos q3
    simp only [q2, q3] at h2pos h3pos
    calc Real.exp (∑' q : Nat.Primes, Real.log (1 - localFactor h q))
        ≤ Real.exp (Real.log (1 - localFactor h 2) + Real.log (1 - localFactor h 3)) :=
          Real.exp_le_exp.mpr hL
      _ = (1 - localFactor h 2) * (1 - localFactor h 3) := by
          rw [Real.exp_add, Real.exp_log h2pos, Real.exp_log h3pos]
      _ ≤ (1 / 2) * (5 / 6) := by
          have g2 : 1 / 2 ≤ localFactor h 2 := by
            unfold localFactor
            have : (1 : ℝ) ≤ (Nat.gcd 2 h : ℝ) := by
              exact_mod_cast Nat.gcd_pos_of_pos_left h (by norm_num)
            norm_num
            linarith
          have g3 : 1 / 6 ≤ localFactor h 3 := by
            unfold localFactor
            have : (1 : ℝ) ≤ (Nat.gcd 3 h : ℝ) := by
              exact_mod_cast Nat.gcd_pos_of_pos_left h (by norm_num)
            norm_num
            linarith
          apply mul_le_mul <;> linarith
      _ = 5 / 12 := by norm_num
  have hP0 : 0 ≤ ∏' q : Nat.Primes, (1 - localFactor h q) := by
    rw [← Real.rexp_tsum_eq_tprod hpos hsum]; exact (Real.exp_pos _).le
  -- the correction factor lies in [0, 2]
  have hF : 0 ≤ (1 - if s ≡ 1 [ZMOD 4] then
      ∏ q ∈ s.natAbs.primeFactors, (-(localFactor h q) / (1 - localFactor h q)) else 0) ∧
      (1 - if s ≡ 1 [ZMOD 4] then
      ∏ q ∈ s.natAbs.primeFactors, (-(localFactor h q) / (1 - localFactor h q)) else 0) ≤ 2 := by
    split_ifs with h4
    · have hodd : ¬ 2 ∣ s.natAbs := by
        intro h2
        obtain ⟨k, hk⟩ := Int.ofNat_dvd_left.mpr h2
        unfold Int.ModEq at h4
        omega
      have habs : |∏ q ∈ s.natAbs.primeFactors, (-(localFactor h q) / (1 - localFactor h q))| ≤ 1 := by
        rw [Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun q hq => ?_)
        rw [Nat.mem_primeFactors] at hq
        have hq2 : q ≠ 2 := by rintro rfl; exact hodd hq.2.1
        have hb := eupos_t_bounds h q hq.1 hq2 hh
        unfold euposT at hb
        rw [abs_le]; constructor <;> linarith [hb.1, hb.2.1]
      have := abs_le.mp habs
      constructor <;> linarith [this.1, this.2]
    · constructor <;> norm_num
  calc (∏' q : Nat.Primes, (1 - localFactor h q)) * (1 - if s ≡ 1 [ZMOD 4] then
        ∏ q ∈ s.natAbs.primeFactors, (-(localFactor h q) / (1 - localFactor h q)) else 0)
      ≤ (5 / 12) * 2 := mul_le_mul hP hF.2 hF.1 (by norm_num)
    _ = 5 / 6 := by norm_num

theorem hooleyDensity_lt_one (h : ℕ) (s : ℤ) (hh : Odd h) : hooleyDensity h s < 1 :=
  (hooleyDensity_le h s hh).trans_lt (by norm_num)

/-! ## (5) degrees of Kummer fields -/

theorem finrank_kummerField_one (a : ℤ) : Module.finrank ℚ (KummerField a 1) = 1 :=
  kummerField_finrank_one a

/-- `[ℚ(√a) : ℚ] = 2` when `a` is not a rational square. -/
theorem finrank_kummerField_two (a : ℤ) (ha : ¬ ∃ q : ℚ, q ^ 2 = a) :
    Module.finrank ℚ (KummerField a 2) = 2 := by
  have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by norm_num⟩
  have hle := kummerDegreeLe a 2 (by norm_num)
  rw [Nat.totient_two] at hle
  have hpos : 0 < Module.finrank ℚ (KummerField a 2) := Module.finrank_pos
  have hne : Module.finrank ℚ (KummerField a 2) ≠ 1 := by
    intro h1
    have hbot := Subalgebra.bot_eq_top_iff_finrank_eq_one.mpr h1
    obtain ⟨α, hα⟩ := exists_root_kummerField a 2 ha0 (by norm_num)
    have hmem : α ∈ (⊥ : Subalgebra ℚ (KummerField a 2)) := hbot ▸ Algebra.mem_top
    obtain ⟨q, hq⟩ := Algebra.mem_bot.mp hmem
    apply ha
    refine ⟨q, (algebraMap ℚ (KummerField a 2)).injective ?_⟩
    rw [map_pow, hq, hα]
    exact (map_intCast (algebraMap ℚ (KummerField a 2)) a).symm
  omega

theorem finrank_kummerField_two_two : Module.finrank ℚ (KummerField 2 2) = 2 := by
  apply finrank_kummerField_two
  rintro ⟨q, hq⟩
  have hq' : ((q : ℝ)) ^ 2 = 2 := by exact_mod_cast hq
  apply irrational_sqrt_two
  refine ⟨|q|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hq']

/-- `ℚ(i)` has degree `2`. -/
theorem finrank_kummerField_neg_one_two : Module.finrank ℚ (KummerField (-1) 2) = 2 := by
  apply finrank_kummerField_two
  rintro ⟨q, hq⟩
  have := sq_nonneg q
  push_cast at hq
  linarith

/-- Consistency of `kummerWeight` with the true degree at `a = 2`, `k = 2`. -/
theorem kummerWeight_eq_inv_finrank_two_two :
    ((Module.finrank ℚ (KummerField 2 2) : ℝ))⁻¹ = kummerWeight 1 2 2 := by
  rw [finrank_kummerField_two_two, kummerWeight_one_two 2 (by norm_num)]
  norm_num

/-! ## (6) hypotheses -/

theorem hooleyHypothesis_iff (a : ℤ) :
    HooleyHypothesis a ↔ ∀ k : ℕ, Squarefree k → DedekindZetaRH (KummerField a k) :=
  Iff.rfl

theorem hooleyHypothesisGeThree_of_hooleyHypothesis (a : ℤ) (h : HooleyHypothesis a) :
    HooleyHypothesisGeThree a :=
  fun k hk _ => h k hk

/-- `DedekindZetaRH K` unfolded: every `Z` holomorphic on `ℂ ∖ {1}` that agrees on `Re s > 1` with
the Dirichlet series `∑ #{I ⊆ 𝓞 K : N(I) = n} n^{-s}` has all its zeros in the critical strip on
`Re s = 1/2`. -/
theorem dedekindZetaRH_iff (K : Type*) [Field K] [NumberField K] :
    DedekindZetaRH K ↔ ∀ Z : ℂ → ℂ, DifferentiableOn ℂ Z {1}ᶜ →
      (∀ s : ℂ, 1 < s.re →
        Z s = LSeries (fun n ↦ Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) s) →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2 :=
  ⟨fun h Z h1 h2 => h Z ⟨h1, h2⟩, fun h Z hZ => h Z hZ.1 hZ.2⟩

/-! ## (2), (7) splitting (proved in `W/SANA.lean`), restated here -/

theorem splitsCompletely_rat' (p : ℕ) (hp : p.Prime) : SplitsCompletely ℚ p :=
  splitsCompletely_rat p hp

theorem splitTheta_rat' (N : ℕ) : splitTheta ℚ N = ∑ p ∈ N.primesBelow, Real.log p :=
  splitTheta_rat N

end SAN
end Artin

#print axioms Artin.SAN.index_eq_one_iff_mem_S
#print axioms Artin.SAN.splitsCompletely_iff_ramificationIdx_inertiaDeg
#print axioms Artin.SAN.splitsCompletely_rat
#print axioms Artin.SAN.splitTheta_rat
#print axioms Artin.SAN.not_splitsCompletely_three_gaussian
#print axioms Artin.SAN.kummerWeight_prime
#print axioms Artin.SAN.kummerWeight_one_two
#print axioms Artin.SAN.hooleyDensity_one_five
#print axioms Artin.SAN.hooleyDensity_lt_one
#print axioms Artin.SAN.finrank_kummerField_two_two
#print axioms Artin.SAN.dedekindZetaRH_iff
