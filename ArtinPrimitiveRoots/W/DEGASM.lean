/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.
-/
import Mathlib
import ArtinPrimitiveRoots.Interfaces
import ArtinPrimitiveRoots.W.DEGASMA

/-! `KummerDegreeAssembly` (= NotPowInCyclotomic → SqrtInCyclotomic → KummerDegree). -/

open Polynomial

namespace Artin

open DEGASM in
theorem kummerDegreeAssembly : KummerDegreeAssembly := by
  intro hNP hSq b s c h k hb hs hnp hh hk
  have hk0 : k ≠ 0 := hk.ne_zero
  have hb0 : b ≠ 0 := fun h0 => hnp 0 2 le_rfl (by simp [h0])
  have hs1 : s ≠ 1 := fun h1 => hnp c 2 le_rfl (by rw [hb, h1, one_mul])
  have hc0 : c ≠ 0 := fun h0 => hb0 (by rw [hb, h0]; ring)
  have hbq : ∀ q : ℕ, q.Prime → ¬ ∃ y : ℚ, y ^ q = ((b : ℤ) : ℚ) := by
    rintro q hq ⟨y, hy⟩
    obtain ⟨n, hn⟩ := rat_pow_eq_int hq.ne_zero hy
    exact hnp n q hq.two_le hn
  have hentiff : entangled s k ↔ 2 ∣ k ∧ (s ≡ 1 [ZMOD 4] ∧ s ∣ (k : ℤ)) := Iff.rfl
  -- arithmetic
  set g := Nat.gcd k h with hg
  have hgk : g ∣ k := Nat.gcd_dvd_left k h
  have hgh : g ∣ h := Nat.gcd_dvd_right k h
  obtain ⟨k', hkk⟩ : ∃ k', k' * g = k := ⟨k / g, Nat.div_mul_cancel hgk⟩
  obtain ⟨h', hhh⟩ : ∃ h', h' * g = h := ⟨h / g, Nat.div_mul_cancel hgh⟩
  have hk'0 : k' ≠ 0 := by rintro rfl; rw [zero_mul] at hkk; exact hk0 hkk.symm
  have hcop : Nat.Coprime h k' := by
    apply Nat.coprime_of_dvd
    intro p hp hph hpk'
    have hpk : p ∣ k := hkk ▸ Dvd.dvd.mul_right hpk' g
    have hpg : p ∣ g := Nat.dvd_gcd hpk hph
    have : p * p ∣ k := hkk ▸ Nat.mul_dvd_mul hpk' hpg
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hk p this))
  have hgodd : Odd g := hh.of_dvd_nat hgh
  -- the field
  set L := KummerField (b ^ h) k with hL
  have hbL0 : (b : L) ≠ 0 := Int.cast_ne_zero.mpr hb0
  have hsp : Splits (X ^ k - C ((b : L) ^ h)) := by
    have := SplittingField.splits (X ^ k - C (((b ^ h : ℤ)) : ℚ))
    simpa using this
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_splits hk0 (pow_ne_zero h hbL0) hsp
  have : NeZero k := ⟨hk0⟩
  obtain ⟨β, hβ⟩ := hsp.exists_eval_eq_zero (by
    rw [degree_X_pow_sub_C (Nat.pos_of_ne_zero hk0)]; exact_mod_cast hk0)
  have hβk : β ^ k = (b : L) ^ h := by simpa [sub_eq_zero] using hβ
  -- γ with γ ^ k' = b
  set δ := β ^ g with hδdef
  have hδ : δ ^ k' = (b : L) ^ h := by rw [hδdef, ← pow_mul, mul_comm, hkk, hβk]
  have hbez := Nat.gcd_eq_gcd_ab h k'
  rw [hcop.gcd_eq_one] at hbez
  set u := Nat.gcdA h k'
  set v := Nat.gcdB h k'
  set γ : L := δ ^ u * (b : L) ^ v with hγdef
  have hγ : γ ^ k' = (b : L) := by
    have hδ' : δ ^ (k' : ℤ) = (b : L) ^ (h : ℤ) := by exact_mod_cast hδ
    rw [← zpow_natCast, hγdef, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm u (k' : ℤ), zpow_mul,
      hδ', ← zpow_mul, ← zpow_add₀ hbL0]
    have : (h : ℤ) * u + v * k' = 1 := by push_cast at hbez; linear_combination (-1 : ℤ) * hbez
    rw [this, zpow_one]
  have hγ0 : γ ≠ 0 := by
    rintro h0; rw [h0, zero_pow hk'0] at hγ; exact hbL0 hγ.symm
  -- the cyclotomic subfield
  set K₀ : IntermediateField ℚ L := IntermediateField.adjoin ℚ {ζ} with hK₀def
  have hcyc : IsCyclotomicExtension {k} ℚ K₀ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap ℚ K₀).injective
  have hK₀ : Module.finrank ℚ K₀ = k.totient :=
    IsCyclotomicExtension.finrank K₀ (cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hk0))
  let ζ0 : K₀ := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have hγK : γ ^ k' = algebraMap K₀ L (b : K₀) := hγ.trans (map_intCast (algebraMap K₀ L) b).symm
  have hint : IsIntegral K₀ γ := isIntegral_of_pow_eq hk'0 hγK
  -- L = K₀(γ)
  have htop : IntermediateField.adjoin K₀ {γ} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin ℚ ((X ^ k - C (((b ^ h : ℤ)) : ℚ)).rootSet L) := by
      rw [SplittingField.adjoin_rootSet]; trivial
    have hle : Algebra.adjoin ℚ ((X ^ k - C (((b ^ h : ℤ)) : ℚ)).rootSet L) ≤
        ((IntermediateField.adjoin K₀ {γ}).restrictScalars ℚ).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      intro α hα
      rw [mem_rootSet] at hα
      have hαk : α ^ k = (b : L) ^ h := by simpa [sub_eq_zero] using hα.2
      have hω : (α / γ ^ h') ^ k = 1 := by
        rw [div_pow, ← pow_mul, show h' * k = k' * h by rw [← hkk, ← hhh]; ring, pow_mul, hγ,
          hαk, div_self (pow_ne_zero _ hbL0)]
      obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hω
      have hα' : α = ζ ^ j * γ ^ h' := by rw [hj, div_mul_cancel₀ _ (pow_ne_zero _ hγ0)]
      rw [SetLike.mem_coe, IntermediateField.mem_toSubalgebra,
        IntermediateField.mem_restrictScalars, hα']
      refine mul_mem (pow_mem ?_ _) (pow_mem (IntermediateField.mem_adjoin_simple_self K₀ γ) _)
      exact IntermediateField.algebraMap_mem _ ζ0
    exact hle hx
  have hfr : Module.finrank K₀ L = (minpoly K₀ γ).natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have htower := Module.finrank_mul_finrank ℚ K₀ L
  -- non-powers in K₀
  have hbK : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ y : K₀, y ^ p ≠ (b : K₀) := by
    intro p hp hp2 y hy
    exact @hNP p k hp hp2 hk0 K₀ _ _ (by convert hcyc) (b : ℚ) (hbq p hp) ⟨y, by simpa using hy⟩
  have hSqK := @hSq s k hs hs1 hk K₀ _ _ (by convert hcyc)
  have hbc : (b : K₀) = (s : K₀) * (c : K₀) ^ 2 := by
    have := congrArg (fun t : ℤ => (t : K₀)) hb
    push_cast at this
    exact this
  rw [← htower, hK₀, hfr]
  by_cases h2k : 2 ∣ k
  · have h2k' : 2 ∣ k' := by
      have : 2 ∣ k' * g := hkk ▸ h2k
      rcases (Nat.prime_two.dvd_mul).mp this with h2 | h2
      · exact h2
      · exact absurd h2 hgodd.not_two_dvd_nat
    obtain ⟨m, rfl⟩ := h2k'
    have hm : Odd m := by
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | hm
      · exfalso
        have h4 : 2 * 2 ∣ k := ⟨r * g, by rw [← hkk, hr]; ring⟩
        exact absurd (Nat.isUnit_iff.mp (hk 2 h4)) (by norm_num)
      · exact hm
    have hne2 : ∀ p : ℕ, p ∣ m → p ≠ 2 := by
      rintro p hpm rfl; exact hm.not_two_dvd_nat hpm
    by_cases hsq : ∃ y : K₀, y ^ 2 = (s : K₀)
    · obtain ⟨y, hy⟩ := hsq
      have hent : entangled s k := hentiff.mpr ⟨h2k, hSqK.mp ⟨y, hy⟩⟩
      have hbsq : (b : K₀) = (y * c) ^ 2 := by
        rw [hbc, mul_pow, hy]
      have hd : (minpoly K₀ γ).natDegree = m := by
        refine natDegree_minpoly_sq hm (δ := y * c) ?_ (hbsq ▸ hγK)
        intro p hp hpm z hz
        exact hbK p hp (hne2 p hpm) z (hz.trans hbsq.symm)
      rw [hd, if_pos hent, ← hkk]; ring
    · have hent : ¬ entangled s k := fun he => hsq (hSqK.mpr (hentiff.mp he).2)
      have hcK : (c : K₀) ≠ 0 := Int.cast_ne_zero.mpr hc0
      have hnsq : ∀ z : K₀, z ^ 2 ≠ (b : K₀) := by
        intro z hz
        apply hsq
        refine ⟨z / c, ?_⟩
        rw [div_pow, hz, hbc, mul_div_assoc, div_self (pow_ne_zero 2 hcK), mul_one]
      have hd : (minpoly K₀ γ).natDegree = 2 * m :=
        natDegree_minpoly_two_mul hm (fun p hp hpm => hbK p hp (hne2 p hpm)) hnsq hγK
      rw [hd, if_neg hent, ← hkk]; ring
  · have hent : ¬ entangled s k := fun he => h2k (hentiff.mp he).1
    have hk'odd : Odd k' := by
      rcases Nat.even_or_odd k' with ⟨r, hr⟩ | h2
      · exact absurd ⟨r * g, by rw [← hkk, hr]; ring⟩ h2k
      · exact h2
    have hd : (minpoly K₀ γ).natDegree = k' :=
      natDegree_minpoly_eq (irreducible_X_pow_sub_C_of_odd hk'odd (fun p hp hpk => hbK p hp
        (by rintro rfl; exact hk'odd.not_two_dvd_nat hpk))) hγK
    rw [hd, if_neg hent, ← hkk]; ring

end Artin

#print axioms Artin.kummerDegreeAssembly
