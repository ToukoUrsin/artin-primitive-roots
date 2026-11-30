/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Arithmetic of ideal counts in a number field.
* `idealCount K n` = number of ideals of norm `n` is multiplicative;
* the ideals of norm `p ^ e` correspond to exponent vectors `k` on the primes over `p` with
  `∑ f_P k_P = e`.
Uses Mathlib only.
-/
import Mathlib

open Ideal NumberField UniqueFactorizationMonoid

namespace Artin

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

/-- The number of integral ideals of `𝓞 K` of absolute norm `n`. -/
def idealCount (n : ℕ) : ℕ := Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

lemma idealCount_one : idealCount K 1 = 1 := by
  unfold idealCount
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext ((absNorm_eq_one_iff.mp a.2).trans
    (absNorm_eq_one_iff.mp b.2).symm)⟩, ⟨⟨⊤, by simp⟩⟩⟩

variable {K}

lemma sup_eq_top_of_coprime {A B : Ideal (𝓞 K)} {m n : ℕ} (h : m.Coprime n)
    (hm : (m : 𝓞 K) ∈ A) (hn : (n : 𝓞 K) ∈ B) : A ⊔ B = ⊤ := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
  rw [eq_top_iff_one]
  have h1 : (1 : 𝓞 K) = (u : 𝓞 K) * (m : 𝓞 K) + (v : 𝓞 K) * (n : 𝓞 K) := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) huv
    push_cast at this
    exact this.symm
  rw [h1]
  exact add_mem (mem_sup_left (mul_mem_left _ _ hm)) (mem_sup_right (mul_mem_left _ _ hn))

lemma natCast_mem_of_absNorm_eq {I : Ideal (𝓞 K)} {n : ℕ} (h : absNorm I = n) :
    (n : 𝓞 K) ∈ I := h ▸ absNorm_mem I

lemma absNorm_span_natCast (m : ℕ) :
    absNorm (span {(m : 𝓞 K)}) = m ^ Module.finrank ℤ (𝓞 K) := by
  rw [absNorm_span_singleton]
  have : (m : 𝓞 K) = algebraMap ℤ (𝓞 K) (m : ℤ) := by simp
  rw [this, Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast]

lemma mul_sup_span_eq {I J : Ideal (𝓞 K)} {m n : ℕ} (hI : absNorm I = m) (hJ : absNorm J = n)
    (h : m.Coprime n) : I * J ⊔ span {(m : 𝓞 K)} = I := by
  refine le_antisymm (sup_le mul_le_left ((span_singleton_le_iff_mem _).mpr
    (natCast_mem_of_absNorm_eq hI))) ?_
  have htop : span {(m : 𝓞 K)} ⊔ J = ⊤ :=
    sup_eq_top_of_coprime h (mem_span_singleton_self _) (natCast_mem_of_absNorm_eq hJ)
  calc I = I * (span {(m : 𝓞 K)} ⊔ J) := by rw [htop, mul_top]
    _ = I * span {(m : 𝓞 K)} ⊔ I * J := Ideal.mul_sup _ _ _
    _ ≤ I * J ⊔ span {(m : 𝓞 K)} := sup_le (le_sup_of_le_right mul_le_right) le_sup_left

lemma absNorm_sup_span_eq {L : Ideal (𝓞 K)} {m n : ℕ} (hL : absNorm L = m * n)
    (h : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0) :
    (L ⊔ span {(m : 𝓞 K)}) * (L ⊔ span {(n : 𝓞 K)}) = L ∧
      absNorm (L ⊔ span {(m : 𝓞 K)}) = m ∧ absNorm (L ⊔ span {(n : 𝓞 K)}) = n := by
  set A := L ⊔ span {(m : 𝓞 K)}
  set B := L ⊔ span {(n : 𝓞 K)}
  have hAB : A * B = L := by
    refine le_antisymm ?_ ?_
    · have h4 : span {(m : 𝓞 K)} * span {(n : 𝓞 K)} ≤ L := by
        rw [span_singleton_mul_span_singleton, span_singleton_le_iff_mem]
        have := natCast_mem_of_absNorm_eq hL
        push_cast at this
        exact this
      simp only [A, B, Ideal.sup_mul, Ideal.mul_sup]
      refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_) <;>
        first
        | exact h4
        | (rw [mul_comm]; exact h4)
        | apply Ideal.mul_le_left
        | apply Ideal.mul_le_right
    · have htop : span {(m : 𝓞 K)} ⊔ span {(n : 𝓞 K)} = ⊤ :=
        sup_eq_top_of_coprime h (mem_span_singleton_self _) (mem_span_singleton_self _)
      calc L = L * (span {(m : 𝓞 K)} ⊔ span {(n : 𝓞 K)}) := by rw [htop, mul_top]
        _ = L * span {(m : 𝓞 K)} ⊔ L * span {(n : 𝓞 K)} := Ideal.mul_sup _ _ _
        _ ≤ A * B := by
          refine sup_le ?_ (mul_mono le_sup_left le_sup_right)
          rw [mul_comm]
          exact mul_mono le_sup_right le_sup_left
  have hnorm : absNorm A * absNorm B = m * n := by rw [← map_mul, hAB, hL]
  have hAm : absNorm A ∣ m := by
    have h1 : absNorm A ∣ m ^ Module.finrank ℤ (𝓞 K) := by
      rw [← absNorm_span_natCast]; exact absNorm_dvd_absNorm_of_le le_sup_right
    have h2 : absNorm A ∣ m * n := ⟨absNorm B, hnorm.symm⟩
    exact (Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.pow_left _ h)).dvd_of_dvd_mul_right h2
  have hBn : absNorm B ∣ n := by
    have h1 : absNorm B ∣ n ^ Module.finrank ℤ (𝓞 K) := by
      rw [← absNorm_span_natCast]; exact absNorm_dvd_absNorm_of_le le_sup_right
    have h2 : absNorm B ∣ n * m := ⟨absNorm A, by rw [Nat.mul_comm n m, ← hnorm, Nat.mul_comm]⟩
    exact (Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.pow_left _ h.symm)).dvd_of_dvd_mul_right h2
  obtain ⟨c, hc⟩ := hAm
  obtain ⟨d, hd⟩ := hBn
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  have hcd : c * d = 1 := by
    have key : m * n * (c * d) = m * n * 1 := by
      have e1 : m * n = absNorm A * absNorm B * (c * d) := by
        conv_lhs => rw [hc, hd]
        ring
      rw [mul_one]
      conv_rhs => rw [e1]
      rw [hnorm]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hmn) key
  have hc1 : c = 1 := Nat.eq_one_of_mul_eq_one_right hcd
  have hd1 : d = 1 := Nat.eq_one_of_mul_eq_one_left hcd
  exact ⟨hAB, by rw [hc, hc1, mul_one], by rw [hd, hd1, mul_one]⟩

/-- For coprime nonzero `m, n`, ideals of norm `m n` are products of ideals of norms `m` and `n`. -/
def normProdEquiv {m n : ℕ} (h : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0) :
    {I : Ideal (𝓞 K) // absNorm I = m} × {J : Ideal (𝓞 K) // absNorm J = n} ≃
      {L : Ideal (𝓞 K) // absNorm L = m * n} where
  toFun x := ⟨x.1.1 * x.2.1, by rw [map_mul, x.1.2, x.2.2]⟩
  invFun L := (⟨L.1 ⊔ span {(m : 𝓞 K)}, (absNorm_sup_span_eq L.2 h hm hn).2.1⟩,
    ⟨L.1 ⊔ span {(n : 𝓞 K)}, (absNorm_sup_span_eq L.2 h hm hn).2.2⟩)
  left_inv x := by
    obtain ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩ := x
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show I * J ⊔ span {(m : 𝓞 K)} = I
      exact mul_sup_span_eq hI hJ h
    · show I * J ⊔ span {(n : 𝓞 K)} = J
      rw [mul_comm]
      exact mul_sup_span_eq hJ hI h.symm
  right_inv L := Subtype.ext (absNorm_sup_span_eq L.2 h hm hn).1

variable (K) in
lemma idealCount_mul {m n : ℕ} (h : m.Coprime n) :
    idealCount K (m * n) = idealCount K m * idealCount K n := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Nat.coprime_zero_left] at h
    subst h
    simp [idealCount_one]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.coprime_zero_right] at h
    subst h
    simp [idealCount_one]
  unfold idealCount
  rw [← Nat.card_prod]
  exact (Nat.card_congr (normProdEquiv h hm hn)).symm

/-! ### Ideals of prime power norm -/

section PrimePower

variable (p : ℕ) [hp : Fact p.Prime]

variable (K) in
/-- The primes of `𝓞 K` above the rational prime `p`. -/
abbrev primesOverNat (p : ℕ) : Set (Ideal (𝓞 K)) := (Ideal.span {((p : ℕ) : ℤ)}).primesOver (𝓞 K)

local notation "𝒫" => primesOverNat K p

lemma span_natPrime_ne_bot : Ideal.span {((p : ℕ) : ℤ)} ≠ ⊥ := by
  simp [hp.out.ne_zero]

lemma ne_bot_of_mem_primesOver (P : 𝒫) : P.1 ≠ ⊥ :=
  ne_bot_of_liesOver_of_ne_bot (span_natPrime_ne_bot p) P.1

lemma absNorm_primesOver (P : 𝒫) : absNorm P.1 = p ^ P.1.inertiaDeg ℤ :=
  (pow_inertiaDeg p P.1).symm

/-- The ideal `∏ P ^ k P`. -/
def primesOverProd (k : 𝒫 → ℕ) : Ideal (𝓞 K) := ∏ P : 𝒫, P.1 ^ k P

lemma absNorm_primesOverProd (k : 𝒫 → ℕ) :
    absNorm (primesOverProd p k) = p ^ ∑ P : 𝒫, P.1.inertiaDeg ℤ * k P := by
  simp only [primesOverProd, map_prod, map_pow, absNorm_primesOver, ← pow_mul]
  exact Finset.prod_pow_eq_pow_sum _ _ _

lemma normalizedFactors_primesOverProd (k : 𝒫 → ℕ) :
    normalizedFactors (primesOverProd p k) = ∑ P : 𝒫, k P • ({P.1} : Multiset (Ideal (𝓞 K))) := by
  have hprod : primesOverProd p k = (∑ P : 𝒫, k P • ({P.1} : Multiset (Ideal (𝓞 K)))).prod := by
    rw [Multiset.prod_sum]
    simp [primesOverProd, Multiset.prod_nsmul]
  rw [hprod]
  refine normalizedFactors_prod_of_prime fun Q hQ => ?_
  obtain ⟨P, -, hP⟩ := Multiset.mem_sum.mp hQ
  have := Multiset.mem_of_mem_nsmul hP
  rw [Multiset.mem_singleton] at this
  subst this
  exact prime_of_isPrime (ne_bot_of_mem_primesOver p P) inferInstance

lemma count_normalizedFactors_primesOverProd (k : 𝒫 → ℕ) (Q : 𝒫) :
    Multiset.count Q.1 (normalizedFactors (primesOverProd p k)) = k Q := by
  classical
  rw [normalizedFactors_primesOverProd, Multiset.count_sum']
  simp only [Multiset.count_nsmul, Multiset.count_singleton]
  have : ∀ P : 𝒫, (k P * if Q.1 = P.1 then 1 else 0) = if Q = P then k P else 0 := by
    intro P
    by_cases h : Q = P
    · subst h; simp
    · have : Q.1 ≠ P.1 := fun e => h (Subtype.ext e)
      simp [h, this]
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma mem_primesOver_of_mem_normalizedFactors {I : Ideal (𝓞 K)} {e : ℕ} (hI : absNorm I = p ^ e)
    {Q : Ideal (𝓞 K)} (hQ : Q ∈ normalizedFactors I) : Q ∈ 𝒫 := by
  have hQp : Q.IsPrime := isPrime_of_prime (prime_of_normalized_factor Q hQ)
  have hle : I ≤ Q := le_of_dvd (dvd_of_mem_normalizedFactors hQ)
  have hpe : ((p : 𝓞 K)) ^ e ∈ Q := hle (by
    have := natCast_mem_of_absNorm_eq hI
    push_cast at this
    exact this)
  have hpQ : (p : 𝓞 K) ∈ Q := hQp.mem_of_pow_mem e hpe
  refine ⟨hQp, ⟨?_⟩⟩
  refine (Int.ideal_span_isMaximal_of_prime p).eq_of_le (comap_ne_top _ hQp.ne_top) ?_
  rw [span_singleton_le_iff_mem, mem_comap]
  simpa using hpQ

/-- Ideals of norm `p ^ e` ↔ exponent vectors with `∑ f_P k_P = e`. -/
def primePowEquiv (e : ℕ) :
    {k : 𝒫 → ℕ // ∑ P : 𝒫, P.1.inertiaDeg ℤ * k P = e} ≃
      {I : Ideal (𝓞 K) // absNorm I = p ^ e} :=
  Equiv.ofBijective (fun k => ⟨primesOverProd p k.1, by rw [absNorm_primesOverProd, k.2]⟩) (by
    constructor
    · intro k k' hkk'
      have h := congrArg Subtype.val hkk'
      simp only at h
      ext Q
      rw [← count_normalizedFactors_primesOverProd p k.1 Q,
        ← count_normalizedFactors_primesOverProd p k'.1 Q, h]
    · rintro ⟨I, hI⟩
      classical
      have hI0 : I ≠ ⊥ := by
        intro h0
        rw [h0, absNorm_bot] at hI
        exact pow_ne_zero e hp.out.ne_zero hI.symm
      set k : 𝒫 → ℕ := fun Q => Multiset.count Q.1 (normalizedFactors I) with hk
      have hprod : primesOverProd p k = I := by
        conv_rhs => rw [← prod_normalizedFactors_eq_self hI0]
        rw [Finset.prod_multiset_count_of_subset (normalizedFactors I)
          (Finset.univ.map (Function.Embedding.subtype (· ∈ 𝒫)))]
        · simp [primesOverProd, hk]
        · intro Q hQ
          rw [Multiset.mem_toFinset] at hQ
          simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.subtype_apply, true_and,
            Subtype.exists, exists_prop, exists_eq_right]
          exact mem_primesOver_of_mem_normalizedFactors p hI hQ
      refine ⟨⟨k, ?_⟩, Subtype.ext hprod⟩
      have h := absNorm_primesOverProd (K := K) p k
      rw [hprod, hI] at h
      exact (Nat.pow_right_injective hp.out.two_le h).symm)

variable (K) in
lemma idealCount_prime_pow (e : ℕ) :
    idealCount K (p ^ e) = Nat.card {k : 𝒫 → ℕ // ∑ P : 𝒫, P.1.inertiaDeg ℤ * k P = e} :=
  (Nat.card_congr (primePowEquiv p e)).symm

end PrimePower

end

end Artin
