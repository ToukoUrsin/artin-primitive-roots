/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

The Dedekind zeta function of `ℚ(√a)` (and of `ℚ`) does not vanish on `Re s > 1/2`, `s ≠ 1`:
`ζ_{ℚ(√a)} = ζ · L(χ_a)` up to finitely many Euler factors, with `χ_a = (a / ·)` the Jacobi-symbol
character modulo `4|a|`, and both factors are covered by the one assumed statement of
`ArtinPrimitiveRoots.Upstream`.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces
import ArtinPrimitiveRoots.W.GAL
import ArtinPrimitiveRoots.W.SPLIT2
import ArtinPrimitiveRoots.W.STA1A
import ArtinPrimitiveRoots.W.U2D

open Filter Ideal NumberField Polynomial ArtinPrimitiveRootsConjecture

namespace Artin

noncomputable section

/-! ### The local factor at a prime of a Galois field -/

/-- In a Galois number field all primes over `p` have the same residue degree `f`, so the local
factor is `(1 - x ^ f) ^ g`, with `g` the number of primes over `p`. -/
lemma lpoly_of_isGalois (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (p : ℕ)
    (hp : p.Prime) (x : ℂ) :
    lpoly K ⟨p, hp⟩ x = (1 - x ^ (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K)) ^
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨-, hP⟩ := STA1_gal K p hp
  have h : ∀ P : primesOverNat K p, (1 - x ^ P.1.inertiaDeg ℤ : ℂ) =
      1 - x ^ (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) := fun P => by rw [(hP P).2]
  change localPoly K p x = _
  rw [localPoly, Finset.prod_congr rfl fun P _ => h P, Finset.prod_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- A Galois field of degree `1` over `ℚ`: its zeta function has the Euler factors of `ζ`. -/
theorem dedekindZeta_ne_zero_of_finrank_one (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (hn : Module.finrank ℚ K = 1) (Z : ℂ → ℂ) (hZ : IsDedekindZeta K Z) (s : ℂ)
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : Z s ≠ 0 := by
  refine dedekindZeta_ne_zero_of_local_of_dvd K (Finset.univ : Finset Unit) (fun _ => 1)
    (fun _ => (1 : DirichletCharacter ℂ 1)) 1 one_ne_zero (fun p hp _ x _ => ?_) Z hZ s hs hs1
  obtain ⟨hcard, -⟩ := STA1_gal K p hp
  rw [hn] at hcard
  have hg : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1 :=
    Nat.dvd_one.mp (Dvd.intro _ hcard)
  have hef := Nat.dvd_one.mp (Dvd.intro_left _ hcard)
  have hf : (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) = 1 :=
    Nat.dvd_one.mp (Dvd.intro_left _ hef)
  have h1 : ∀ z : ZMod 1, (1 : DirichletCharacter ℂ 1) z = 1 :=
    fun z => MulChar.one_apply (isUnit_of_subsingleton z)
  rw [lpoly_of_isGalois K p hp x, hg, hf]
  simp [h1]

/-! ### The Jacobi-symbol character modulo `4|a|` -/

lemma odd_val_unit (a : ℤ) (u : (ZMod (4 * a.natAbs))ˣ) :
    Odd (u : ZMod (4 * a.natAbs)).val := by
  have hc := ZMod.val_coe_unit_coprime u
  have h2 : Nat.Coprime (u : ZMod (4 * a.natAbs)).val 2 :=
    Nat.Coprime.coprime_dvd_right (⟨2 * a.natAbs, by ring⟩ : 2 ∣ 4 * a.natAbs) hc
  exact Nat.coprime_two_right.mp h2

/-- `u ↦ (a / u)` (Jacobi symbol of the least non-negative residue) on the units modulo `4|a|`.
It is multiplicative because the Jacobi symbol `(a / n)` depends only on `n mod 4|a|` for odd
`n` (quadratic reciprocity, `jacobiSym.mod_right`). -/
def jacobiUnitHom (a : ℤ) : (ZMod (4 * a.natAbs))ˣ →* ℂ where
  toFun u := ((jacobiSym a (u : ZMod (4 * a.natAbs)).val : ℤ) : ℂ)
  map_one' := by
    show ((jacobiSym a ((1 : (ZMod (4 * a.natAbs))ˣ) : ZMod (4 * a.natAbs)).val : ℤ) : ℂ) = 1
    rw [Units.val_one, ZMod.val_one_eq_one_mod, ← jacobiSym.mod_right a odd_one,
      jacobiSym.one_right, Int.cast_one]
  map_mul' u v := by
    have hu := odd_val_unit a u
    have hv := odd_val_unit a v
    show ((jacobiSym a ((u * v : (ZMod (4 * a.natAbs))ˣ) : ZMod (4 * a.natAbs)).val : ℤ) : ℂ) =
      ((jacobiSym a (u : ZMod (4 * a.natAbs)).val : ℤ) : ℂ) *
        ((jacobiSym a (v : ZMod (4 * a.natAbs)).val : ℤ) : ℂ)
    rw [Units.val_mul, ZMod.val_mul, ← jacobiSym.mod_right a (hu.mul hv),
      jacobiSym.mul_right' a hu.pos.ne' hv.pos.ne', Int.cast_mul]

/-- The Dirichlet character `χ_a = (a / ·)` modulo `4|a|`. -/
def jacobiChar (a : ℤ) : DirichletCharacter ℂ (4 * a.natAbs) :=
  MulChar.ofUnitHom (jacobiUnitHom a).toHomUnits

lemma isUnit_natCast_prime (a : ℤ) (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hpa : ¬ (p : ℤ) ∣ a) : IsUnit ((p : ℕ) : ZMod (4 * a.natAbs)) := by
  have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp.out Nat.prime_two).mpr hp2
  have h4 : Nat.Coprime p (2 * 2) := Nat.Coprime.mul_right h2 h2
  have ha : Nat.Coprime p a.natAbs :=
    (Nat.Prime.coprime_iff_not_dvd hp.out).mpr fun h => hpa (Int.natCast_dvd.mpr h)
  exact (ZMod.isUnit_iff_coprime p _).mpr (Nat.Coprime.mul_right h4 ha)

/-- At a prime `p ∤ 2a` the character is the Legendre symbol `(a / p)`. -/
lemma jacobiChar_natCast_prime (a : ℤ) (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hpa : ¬ (p : ℤ) ∣ a) :
    jacobiChar a ((p : ℕ) : ZMod (4 * a.natAbs)) = ((legendreSym p a : ℤ) : ℂ) := by
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have hu := isUnit_natCast_prime a p hp2 hpa
  calc jacobiChar a ((p : ℕ) : ZMod (4 * a.natAbs))
      = jacobiChar a (hu.unit : ZMod (4 * a.natAbs)) := by rw [IsUnit.unit_spec]
    _ = ((jacobiSym a ((hu.unit : ZMod (4 * a.natAbs))).val : ℤ) : ℂ) := by
        have h1 := MulChar.ofUnitHom_coe (jacobiUnitHom a).toHomUnits hu.unit
        have h2 := MonoidHom.coe_toHomUnits (jacobiUnitHom a) hu.unit
        exact h1.trans h2
    _ = ((legendreSym p a : ℤ) : ℂ) := by
        rw [IsUnit.unit_spec, ZMod.val_natCast, ← jacobiSym.mod_right a hodd,
          jacobiSym.legendreSym.to_jacobiSym]

/-! ### Splitting in `ℚ(√a)` and the Legendre symbol -/

lemma splitsCompletely_two_iff_legendreSym (a : ℤ) (ha : a ≠ 0) (p : ℕ) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hpa : ¬ (p : ℤ) ∣ a) :
    SplitsCompletely (KummerField a 2) p ↔ legendreSym p a = 1 := by
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have h2a : ¬ (p : ℤ) ∣ ((2 : ℕ) : ℤ) * a := by
    intro h
    rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd h with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast h))
    · exact hpa h
  rw [kummerSplitting a 2 p ha two_ne_zero hp.out h2a]
  have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne, CharP.intCast_eq_zero_iff (ZMod p) p]
  have hhalf : (p - 1) / 2 = p / 2 := by
    obtain ⟨m, hm⟩ := hodd
    omega
  have hpow := legendreSym.eq_pow p a
  rw [hhalf]
  constructor
  · rintro ⟨-, h⟩
    rcases legendreSym.eq_one_or_neg_one p ha0 with h1 | h1
    · exact h1
    · exfalso
      haveI : Fact (2 < p) := ⟨lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)⟩
      have h' : (-1 : ZMod p) = 1 := by
        rw [h1, h] at hpow
        exact_mod_cast hpow
      exact ZMod.neg_one_ne_one h'
  · intro h1
    refine ⟨by obtain ⟨m, hm⟩ := hodd; omega, ?_⟩
    rw [h1] at hpow
    rw [← hpow, Int.cast_one]

/-! ### `ℚ(√a)` -/

/-- **`ζ_{ℚ(√a)}(s) ≠ 0` for `Re s > 1/2`, `s ≠ 1`**, from the assumed statement on Dirichlet
L-functions. Outside the primes dividing `2 a d_K` the Euler factor of `ζ_K` is
`(1 - x)(1 - χ_a(p) x)`. -/
theorem dedekindZeta_ne_zero_kummerField_two (a : ℤ) (Z : ℂ → ℂ)
    (hZ : IsDedekindZeta (KummerField a 2) Z) (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    Z s ≠ 0 := by
  haveI : IsGalois ℚ (KummerField a 2) := kummerGalois a 2
  have hle : Module.finrank ℚ (KummerField a 2) ≤ 2 := by
    have := kummerDegreeLe a 2 two_ne_zero
    rwa [Nat.totient_two, mul_one] at this
  have hpos : 0 < Module.finrank ℚ (KummerField a 2) := Module.finrank_pos
  by_cases h1 : Module.finrank ℚ (KummerField a 2) = 1
  · exact dedekindZeta_ne_zero_of_finrank_one _ h1 Z hZ s hs hs1
  have hn : Module.finrank ℚ (KummerField a 2) = 2 := by omega
  have ha : a ≠ 0 := by
    intro h0
    rw [h0] at h1
    exact h1 (kummerField_finrank_zero 2 two_ne_zero)
  haveI : NeZero (4 * a.natAbs) := ⟨by have := Int.natAbs_pos.mpr ha; omega⟩
  let χ : Bool → DirichletCharacter ℂ (4 * a.natAbs) := fun b => if b then jacobiChar a else 1
  have hD0 : 2 * a.natAbs * (NumberField.discr (KummerField a 2)).natAbs ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero two_ne_zero (Int.natAbs_ne_zero.mpr ha))
      (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero _))
  refine dedekindZeta_ne_zero_of_local_of_dvd (KummerField a 2) (Finset.univ : Finset Bool)
    (fun _ => 4 * a.natAbs) χ _ hD0 (fun p hp hpD x _ => ?_) Z hZ s hs hs1
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at hpD
    exact hpD ((dvd_mul_right 2 _).mul_right _)
  haveI : Fact p.Prime := ⟨hp⟩
  have hpa : ¬ (p : ℤ) ∣ a := fun h =>
    hpD (((Int.natCast_dvd.mp h).mul_left 2).mul_right _)
  have hpd : p ∉ (NumberField.discr (KummerField a 2)).natAbs.primeFactors := fun h =>
    hpD ((Nat.dvd_of_mem_primeFactors h).mul_left _)
  have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne, CharP.intCast_eq_zero_iff (ZMod p) p]
  -- p is unramified, so g * f = 2
  obtain ⟨hcard, hP⟩ := STA1_gal (KummerField a 2) p hp
  have hu := STA1_discr_unram (KummerField a 2) p hp hpd
  have hne : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (KummerField a 2))).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    intro h0
    rw [h0, zero_mul, hn] at hcard
    exact absurd hcard (by norm_num)
  obtain ⟨P, hPmem⟩ := hne
  have he : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 (KummerField a 2)) = 1 :=
    ((hP ⟨P, hPmem⟩).1).symm.trans (hu ⟨P, hPmem⟩)
  rw [he, one_mul, hn] at hcard
  have hχ := jacobiChar_natCast_prime a p hp2 hpa
  have hone : (1 : DirichletCharacter ℂ (4 * a.natAbs)) ((p : ℕ) : ZMod (4 * a.natAbs)) = 1 :=
    MulChar.one_apply (isUnit_natCast_prime a p hp2 hpa)
  show lpoly (KummerField a 2) ⟨p, hp⟩ x =
    ∏ i : Bool, (1 - χ i ((p : ℕ) : ZMod (4 * a.natAbs)) * x)
  rw [Fintype.prod_bool, lpoly_of_isGalois (KummerField a 2) p hp x]
  change _ = (1 - jacobiChar a ((p : ℕ) : ZMod (4 * a.natAbs)) * x) *
    (1 - (1 : DirichletCharacter ℂ (4 * a.natAbs)) ((p : ℕ) : ZMod (4 * a.natAbs)) * x)
  rw [hχ, hone]
  by_cases hsp : SplitsCompletely (KummerField a 2) p
  · have hg : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (KummerField a 2))).ncard = 2 :=
      (show ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (KummerField a 2))).ncard =
        Module.finrank ℚ (KummerField a 2) from hsp).trans hn
    rw [hg] at hcard
    have hf : (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 (KummerField a 2)) = 1 := by omega
    rw [hg, hf, (splitsCompletely_two_iff_legendreSym a ha p hp2 hpa).mp hsp]
    push_cast
    ring
  · have hg : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (KummerField a 2))).ncard ≠ 2 := fun h =>
      hsp (show ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (KummerField a 2))).ncard =
        Module.finrank ℚ (KummerField a 2) from h.trans hn.symm)
    have hg1 : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (KummerField a 2))).ncard = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp (Dvd.intro _ hcard) with h | h
      · exact h
      · exact absurd h hg
    rw [hg1, one_mul] at hcard
    have hl : legendreSym p a = -1 := by
      rcases legendreSym.eq_one_or_neg_one p ha0 with h | h
      · exact absurd ((splitsCompletely_two_iff_legendreSym a ha p hp2 hpa).mpr h) hsp
      · exact h
    rw [hg1, hcard, hl]
    push_cast
    ring

end

end Artin

#print axioms Artin.dedekindZeta_ne_zero_kummerField_two
