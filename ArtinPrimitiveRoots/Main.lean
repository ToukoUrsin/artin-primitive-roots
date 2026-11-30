/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Hooley's theorem (1967): composition of the pieces.

Every piece is a named `Prop` of `Interfaces.lean`.  This file proves, from the pieces, the four
`conditional_artin_primitive_roots` statements of google-deepmind/formal-conjectures.
`Final.lean` plugs in the pieces that are proved in `W/`.
-/
import ArtinPrimitiveRoots.Interfaces

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture

namespace Artin

noncomputable section
open scoped Classical

/-- All the pieces of Hooley's argument other than the analytic input `EffectiveChebotarev`. -/
structure Pieces : Prop where
  bridge : ChebotarevBridge
  galois : KummerGalois
  splitting : KummerSplitting
  ramification : KummerRamification
  degreeLe : KummerDegreeLe
  degree : KummerDegree
  indexLemmas : IndexLemmas
  orderBound : OrderBound
  kummerSieve : KummerSieve
  sieveDensity : SieveDensity
  middle : MiddleRangeSmall
  eulerLimit : EulerLimit
  eulerPos : EulerPos
  eulerPow : EulerPow
  eulerEntangled : EulerEntangled
  densityTranslation : DensityTranslation
  rootDecomposition : RootDecomposition
  squarefreePartSpec : SquarefreePartSpec

theorem two_le_abs_of_not_perfect_power {b : ℤ}
    (hnp : ∀ (n : ℤ) (m : ℕ), 2 ≤ m → b ≠ n ^ m) : 2 ≤ |b| := by
  by_contra hlt
  push_neg at hlt
  have h12 := abs_lt.mp hlt
  have h3 : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases h3 with rfl | rfl | rfl
  · exact hnp (-1) 3 (by norm_num) (by norm_num)
  · exact hnp 0 2 (by norm_num) (by norm_num)
  · exact hnp 1 2 (by norm_num) (by norm_num)

theorem two_le_abs_pow {b : ℤ} (hb : 2 ≤ |b|) {h : ℕ} (hh : h ≠ 0) : 2 ≤ |b ^ h| := by
  rw [abs_pow]
  calc (2 : ℤ) ≤ |b| := hb
    _ = |b| ^ 1 := (pow_one _).symm
    _ ≤ |b| ^ h := pow_le_pow_right₀ (by linarith) (Nat.one_le_iff_ne_zero.mpr hh)

/-- The degree formula, as the weight used by the sieve. -/
theorem weight_of_degree (hDeg : KummerDegree) {b s c : ℤ} {h : ℕ} (hb : b = s * c ^ 2)
    (hs : Squarefree s) (hnp : ∀ (n : ℤ) (m : ℕ), 2 ≤ m → b ≠ n ^ m) (hh : Odd h)
    (k : ℕ) (hk : Squarefree k) :
    ((Module.finrank ℚ (KummerField (b ^ h) k) : ℝ))⁻¹ = kummerWeight h s k := by
  have key := hDeg b s c h k hb hs hnp hh hk
  have hk0 : k ≠ 0 := hk.ne_zero
  have hφ : Nat.totient k ≠ 0 := (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hk0)).ne'
  have hkφ : ((k : ℝ) * (Nat.totient k : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hk0) (Nat.cast_ne_zero.mpr hφ)
  unfold kummerWeight
  by_cases he : entangled s k
  · rw [if_pos he] at key ⊢
    have keyR : (Module.finrank ℚ (KummerField (b ^ h) k) : ℝ) * ((Nat.gcd k h : ℝ) * 2) =
        (k : ℝ) * (Nat.totient k : ℝ) := by exact_mod_cast key
    have hn : (Module.finrank ℚ (KummerField (b ^ h) k) : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at keyR; exact hkφ keyR.symm
    rw [eq_div_iff hkφ, ← keyR, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  · rw [if_neg he] at key ⊢
    have keyR : (Module.finrank ℚ (KummerField (b ^ h) k) : ℝ) * ((Nat.gcd k h : ℝ) * 1) =
        (k : ℝ) * (Nat.totient k : ℝ) := by exact_mod_cast key
    have hn : (Module.finrank ℚ (KummerField (b ^ h) k) : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at keyR; exact hkφ keyR.symm
    rw [eq_div_iff hkφ, ← keyR, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- **Hooley's theorem, general form.**  Let `a = b ^ h` with `h` odd and `b = s c²` not a perfect
power, `s ≠ 1` squarefree.  Under Hooley's hypothesis for `a`, the primes for which `a` is a
primitive root have density `hooleyDensity h s` in the primes. -/
theorem hasDensity_hooleyDensity (hEC : EffectiveChebotarev) (P : Pieces)
    {a b s c : ℤ} {h : ℕ} (hab : a = b ^ h) (hh : Odd h) (hb : b = s * c ^ 2)
    (hs : Squarefree s) (hs1 : s ≠ 1) (hnp : ∀ (n : ℤ) (m : ℕ), 2 ≤ m → b ≠ n ^ m)
    (hH : HooleyHypothesis a) :
    (S a).HasDensity (hooleyDensity h s) {p | p.Prime} := by
  have hh0 : h ≠ 0 := by rintro rfl; simp at hh
  have hb2 := two_le_abs_of_not_perfect_power hnp
  have ha2 : 2 ≤ |a| := by rw [hab]; exact two_le_abs_pow hb2 hh0
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha2
  have hcount : KummerCountBound a :=
    P.bridge hEC P.galois P.splitting P.ramification P.degreeLe a ha0 hH
  have hw : ∀ k : ℕ, Squarefree k →
      ((Module.finrank ℚ (KummerField a k) : ℝ))⁻¹ = kummerWeight h s k := by
    intro k hk
    rw [hab]
    exact weight_of_degree P.degree hb hs hnp hh k hk
  obtain ⟨Sv, hi, hSw⟩ := P.kummerSieve P.indexLemmas P.orderBound a h s ha2 hh0 hcount hw
  obtain ⟨D, hlev, hdens⟩ := P.sieveDensity Sv P.middle
  have hlev' : Tendsto Sv.level atTop (𝓝 (hooleyDensity h s)) := by
    have e : Sv.level = fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T * kummerWeight h s (∏ q ∈ T, q) := by
      funext y; simp only [IndexSieve.level, hSw]
    rw [e]; exact P.eulerLimit h s hh hs hs1
  have hD : D = hooleyDensity h s := tendsto_nhds_unique hlev hlev'
  rw [hD, hi] at hdens
  exact (P.densityTranslation a (hooleyDensity h s)).mpr hdens

/-- `conditional_artin_primitive_roots.parts.i` of formal-conjectures, given the pieces. -/
theorem parts_i_of_pieces (hEC : EffectiveChebotarev) (P : Pieces)
    (a : ℤ) (ha : ¬IsSquare a) (ha' : a ≠ -1) (h : HooleyHypothesis a) :
    ∃ x > 0, (S a).HasDensity x {p | p.Prime} := by
  obtain ⟨b, s, c, m, hab, hm, hb, hs, hs1, hnp⟩ := P.rootDecomposition a ha ha'
  exact ⟨hooleyDensity m s, P.eulerPos m s hm hs hs1,
    hasDensity_hooleyDensity hEC P hab hm hb hs hs1 hnp h⟩

/-- `conditional_artin_primitive_roots.parts.ii` of formal-conjectures, given the pieces. -/
theorem parts_ii_of_pieces (hEC : EffectiveChebotarev) (P : Pieces)
    (a a_0 b : ℤ) (ha : a = a_0 * b ^ 2)
    (ha' : ∀ n m, m ≠ 1 → a ≠ n ^ m) (ha_0 : Squarefree a_0)
    (ha_0' : ¬a_0 ≡ 1 [ZMOD 4])
    (h : HooleyHypothesis a) :
    (S a).HasDensity ArtinConstant {p | p.Prime} := by
  have hs1 : a_0 ≠ 1 := by rintro rfl; exact ha_0' (Int.ModEq.refl 1)
  have hnp : ∀ (n : ℤ) (m : ℕ), 2 ≤ m → a ≠ n ^ m := fun n m hm => ha' n m (by omega)
  have key := hasDensity_hooleyDensity hEC P (a := a) (b := a) (h := 1) (pow_one a).symm
    odd_one ha ha_0 hs1 hnp h
  have e : hooleyDensity 1 a_0 = ArtinConstant := by
    rw [P.eulerPow 1 a_0 odd_one ha_0']; simp [powCorrectionFactor]
  rwa [e] at key

theorem nat_setup (P : Pieces) {b : ℕ} (hb : ∀ u v, 1 < u → b ≠ v ^ u) :
    ∃ c : ℤ, (b : ℤ) = (b.squarefreePart : ℤ) * c ^ 2 ∧ Squarefree (b.squarefreePart : ℤ) ∧
      (b.squarefreePart : ℤ) ≠ 1 ∧ ∀ (n : ℤ) (m : ℕ), 2 ≤ m → (b : ℤ) ≠ n ^ m := by
  have hb0 : b ≠ 0 := by rintro rfl; exact hb 2 0 (by norm_num) (by norm_num)
  obtain ⟨hsq, c, hc⟩ := P.squarefreePartSpec b hb0
  refine ⟨(c : ℤ), by exact_mod_cast hc, Int.squarefree_natCast.mpr hsq, ?_, ?_⟩
  · intro h1
    have h1' : b.squarefreePart = 1 := by exact_mod_cast h1
    rw [h1', one_mul] at hc
    exact hb 2 c (by norm_num) hc
  · intro n m hm hbn
    have h2 : b = n.natAbs ^ m := by
      have h3 := congrArg Int.natAbs hbn
      simpa [Int.natAbs_pow] using h3
    exact hb m n.natAbs (by omega) h2

/-- `conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one`. -/
theorem variant_not_modEq_one_of_pieces (hEC : EffectiveChebotarev) (P : Pieces)
    (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m)
    (hm₂ : Odd m) (hb' : ¬ b.squarefreePart ≡ 1 [MOD 4])
    (h : HooleyHypothesis a) :
    (S a).HasDensity (ArtinConstant * powCorrectionFactor m) {p | p.Prime} := by
  obtain ⟨c, hbc, hsq, hs1, hnp⟩ := nat_setup P hb
  have hab : (a : ℤ) = (b : ℤ) ^ m := by exact_mod_cast ha
  have key := hasDensity_hooleyDensity hEC P hab hm₂ hbc hsq hs1 hnp h
  have hmod : ¬ (b.squarefreePart : ℤ) ≡ 1 [ZMOD 4] := by
    intro hc; exact hb' (by exact_mod_cast hc)
  rwa [P.eulerPow m _ hm₂ hmod] at key

/-- `conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one`. -/
theorem variant_modEq_one_of_pieces (hEC : EffectiveChebotarev) (P : Pieces)
    (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m)
    (hm₂ : Odd m) (hb' : b.squarefreePart ≡ 1 [MOD 4])
    (h : HooleyHypothesis a) :
    (S a).HasDensity
      (ArtinConstant * powCorrectionFactor m * entanglementFactor b m)
      {p | p.Prime} := by
  obtain ⟨c, hbc, hsq, hs1, hnp⟩ := nat_setup P hb
  have hab : (a : ℤ) = (b : ℤ) ^ m := by exact_mod_cast ha
  have key := hasDensity_hooleyDensity hEC P hab hm₂ hbc hsq hs1 hnp h
  rwa [P.eulerEntangled m b hm₂ hb'] at key

end

end Artin

#print axioms Artin.parts_i_of_pieces
#print axioms Artin.parts_ii_of_pieces
#print axioms Artin.variant_not_modEq_one_of_pieces
#print axioms Artin.variant_modEq_one_of_pieces
