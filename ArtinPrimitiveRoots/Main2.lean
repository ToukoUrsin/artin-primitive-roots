/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the LICENSE file.

Hooley's theorem (1967), route B: composition of the pieces of `Interfaces2.lean`.

The analytic input is `SplitThetaUpper` (a Chebyshev-type upper bound for split primes, uniform in
the field) and `SplitThetaAsymp` (the prime ideal theorem for a fixed Galois field), both under RH
for the Dedekind zeta function of the field.
-/
import ArtinPrimitiveRoots.Main
import ArtinPrimitiveRoots.Interfaces2

open Filter Finset Polynomial NumberField
open scoped Topology
open ArtinPrimitiveRootsConjecture

namespace Artin

noncomputable section
open scoped Classical

/-- All the pieces of Hooley's argument (route B) other than the analytic input. -/
structure Pieces2 : Prop where
  galois : KummerGalois
  splitting : KummerSplitting
  discBound : KummerDiscBound
  degree : KummerDegree
  bridgeUpper : AnalyticBridgeUpper
  bridgeDensity : AnalyticBridgeDensity
  indexLemmas : IndexLemmas
  orderBound : OrderBound
  kummerSieve2 : KummerSieve2
  sieveDensity2 : SieveDensity2
  middle2 : MiddleRangeSmall2
  eulerLimit : EulerLimit
  eulerPos : EulerPos
  eulerPow : EulerPow
  eulerEntangled : EulerEntangled
  densityTranslation : DensityTranslation
  rootDecomposition : RootDecomposition
  squarefreePartSpec : SquarefreePartSpec

/-- **Hooley's theorem, general form.**  Let `a = b ^ h` with `h` odd and `b = s c²` not a perfect
power, `s ≠ 1` squarefree.  Under Hooley's hypothesis for `a`, the primes for which `a` is a
primitive root have density `hooleyDensity h s` in the primes. -/
theorem hasDensity_hooleyDensity2 (hU : SplitThetaUpper) (hA : SplitThetaAsymp) (P : Pieces2)
    {a b s c : ℤ} {h : ℕ} (hab : a = b ^ h) (hh : Odd h) (hb : b = s * c ^ 2)
    (hs : Squarefree s) (hs1 : s ≠ 1) (hnp : ∀ (n : ℤ) (m : ℕ), 2 ≤ m → b ≠ n ^ m)
    (hH : HooleyHypothesis a) :
    (S a).HasDensity (hooleyDensity h s) {p | p.Prime} := by
  have hh0 : h ≠ 0 := by rintro rfl; simp at hh
  have hb2 := two_le_abs_of_not_perfect_power hnp
  have ha2 : 2 ≤ |a| := by rw [hab]; exact two_le_abs_pow hb2 hh0
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha2
  have hdens : KummerDensity a := P.bridgeDensity hA P.galois P.splitting a ha0 hH
  have hsingle : KummerSingleUpper a :=
    P.bridgeUpper hU P.splitting P.discBound a ha0 hH
  have hw : ∀ k : ℕ, Squarefree k →
      ((Module.finrank ℚ (KummerField a k) : ℝ))⁻¹ = kummerWeight h s k := by
    intro k hk
    rw [hab]
    exact weight_of_degree P.degree hb hs hnp hh k hk
  obtain ⟨Sv, hi, hSw⟩ :=
    P.kummerSieve2 P.indexLemmas P.orderBound a h s ha2 hh0 hdens hsingle hw
  obtain ⟨D, hlev, hd⟩ := P.sieveDensity2 Sv P.middle2
  have hlev' : Tendsto Sv.level atTop (𝓝 (hooleyDensity h s)) := by
    have e : Sv.level = fun y : ℕ => ∑ T ∈ y.primesBelow.powerset,
        (-1 : ℝ) ^ #T * kummerWeight h s (∏ q ∈ T, q) := by
      funext y; simp only [IndexSieve2.level, hSw]
    rw [e]; exact P.eulerLimit h s hh hs hs1
  have hD : D = hooleyDensity h s := tendsto_nhds_unique hlev hlev'
  rw [hD, hi] at hd
  exact (P.densityTranslation a (hooleyDensity h s)).mpr hd

/-- `conditional_artin_primitive_roots.parts.i` of formal-conjectures, given the pieces. -/
theorem parts_i_of_pieces2 (hU : SplitThetaUpper) (hA : SplitThetaAsymp) (P : Pieces2)
    (a : ℤ) (ha : ¬IsSquare a) (ha' : a ≠ -1) (h : HooleyHypothesis a) :
    ∃ x > 0, (S a).HasDensity x {p | p.Prime} := by
  obtain ⟨b, s, c, m, hab, hm, hb, hs, hs1, hnp⟩ := P.rootDecomposition a ha ha'
  exact ⟨hooleyDensity m s, P.eulerPos m s hm hs hs1,
    hasDensity_hooleyDensity2 hU hA P hab hm hb hs hs1 hnp h⟩

/-- `conditional_artin_primitive_roots.parts.ii` of formal-conjectures, given the pieces. -/
theorem parts_ii_of_pieces2 (hU : SplitThetaUpper) (hA : SplitThetaAsymp) (P : Pieces2)
    (a a_0 b : ℤ) (ha : a = a_0 * b ^ 2)
    (ha' : ∀ n m, m ≠ 1 → a ≠ n ^ m) (ha_0 : Squarefree a_0)
    (ha_0' : ¬a_0 ≡ 1 [ZMOD 4])
    (h : HooleyHypothesis a) :
    (S a).HasDensity ArtinConstant {p | p.Prime} := by
  have hs1 : a_0 ≠ 1 := by rintro rfl; exact ha_0' (Int.ModEq.refl 1)
  have hnp : ∀ (n : ℤ) (m : ℕ), 2 ≤ m → a ≠ n ^ m := fun n m hm => ha' n m (by omega)
  have key := hasDensity_hooleyDensity2 hU hA P (a := a) (b := a) (h := 1) (pow_one a).symm
    odd_one ha ha_0 hs1 hnp h
  have e : hooleyDensity 1 a_0 = ArtinConstant := by
    rw [P.eulerPow 1 a_0 odd_one ha_0']; simp [powCorrectionFactor]
  rwa [e] at key

theorem nat_setup2 (P : Pieces2) {b : ℕ} (hb : ∀ u v, 1 < u → b ≠ v ^ u) :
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
theorem variant_not_modEq_one_of_pieces2 (hU : SplitThetaUpper) (hA : SplitThetaAsymp) (P : Pieces2)
    (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m)
    (hm₂ : Odd m) (hb' : ¬ b.squarefreePart ≡ 1 [MOD 4])
    (h : HooleyHypothesis a) :
    (S a).HasDensity (ArtinConstant * powCorrectionFactor m) {p | p.Prime} := by
  obtain ⟨c, hbc, hsq, hs1, hnp⟩ := nat_setup2 P hb
  have hab : (a : ℤ) = (b : ℤ) ^ m := by exact_mod_cast ha
  have key := hasDensity_hooleyDensity2 hU hA P hab hm₂ hbc hsq hs1 hnp h
  have hmod : ¬ (b.squarefreePart : ℤ) ≡ 1 [ZMOD 4] := by
    intro hc; exact hb' (by exact_mod_cast hc)
  rwa [P.eulerPow m _ hm₂ hmod] at key

/-- `conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one`. -/
theorem variant_modEq_one_of_pieces2 (hU : SplitThetaUpper) (hA : SplitThetaAsymp) (P : Pieces2)
    (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m)
    (hm₂ : Odd m) (hb' : b.squarefreePart ≡ 1 [MOD 4])
    (h : HooleyHypothesis a) :
    (S a).HasDensity
      (ArtinConstant * powCorrectionFactor m * entanglementFactor b m)
      {p | p.Prime} := by
  obtain ⟨c, hbc, hsq, hs1, hnp⟩ := nat_setup2 P hb
  have hab : (a : ℤ) = (b : ℤ) ^ m := by exact_mod_cast ha
  have key := hasDensity_hooleyDensity2 hU hA P hab hm₂ hbc hsq hs1 hnp h
  rwa [P.eulerEntangled m b hm₂ hb'] at key

end

end Artin

#print axioms Artin.parts_i_of_pieces2
#print axioms Artin.parts_ii_of_pieces2
#print axioms Artin.variant_not_modEq_one_of_pieces2
#print axioms Artin.variant_modEq_one_of_pieces2
