-- Step PartitionParity.bellaiche_nicolas.even.R2.H2.R1.H1: hypothesis H1 of reduction PartitionParity.bellaiche_nicolas.even.R2.H2.R1
-- Credit: @henry200803
import OMAReductions.R_PartitionParity_bellaiche_nicolas_even_R2_H2_R1
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Sqrt

open Function UpperHalfPlane ModularForm ModularFormClass SlashInvariantForm MatrixGroups
  EisensteinSeries Finset Polynomial
open scoped ModularForm Real MatrixGroups Topology Manifold


namespace NicolasSerreModEq

/-! ### Section 1: Integral q-expansion of `Δ` and its mod-2 reduction `J` -/

noncomputable def J : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if Odd n ∧ IsSquare n then 1 else 0

noncomputable def Aℤ : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (ArithmeticFunction.sigma 3 n : ℤ)

noncomputable def Bℤ : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (ArithmeticFunction.sigma 5 n : ℤ)

noncomputable def Cℤ : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    if n = 0 then 0 else ∑ d ∈ n.divisors, (5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5) / 12

noncomputable def E₄ℤ : PowerSeries ℤ := 1 + PowerSeries.C 240 * Aℤ
noncomputable def E₆ℤ : PowerSeries ℤ := 1 - PowerSeries.C 504 * Bℤ
noncomputable def Δℤ : PowerSeries ℤ :=
  Cℤ + PowerSeries.C 100 * Aℤ ^ 2 + PowerSeries.C 8000 * Aℤ ^ 3 - PowerSeries.C 147 * Bℤ ^ 2

lemma div12_ident (d : ℕ) :
    12 * ((5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5) / 12) = 5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5 ∧
      (((5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5) / 12 : ℤ) : ZMod 2) = (d : ZMod 2) := by
  set q : ℕ := d / 24
  set r : ℕ := d % 24
  have hr : r < 24 := Nat.mod_lt d (by decide)
  have hd_nat : d = 24 * q + r := (Nat.div_add_mod d 24).symm
  have hd_int : (d : ℤ) = 24 * (q : ℤ) + (r : ℤ) := by exact_mod_cast hd_nat
  set Pqr : ℤ :=
    (q : ℤ) * (15 * (r : ℤ) ^ 2 + 360 * (q : ℤ) * (r : ℤ) + 2880 * (q : ℤ) ^ 2 +
      35 * (r : ℤ) ^ 4 + 1680 * (q : ℤ) * (r : ℤ) ^ 3 + 40320 * (q : ℤ) ^ 2 * (r : ℤ) ^ 2 +
      483840 * (q : ℤ) ^ 3 * (r : ℤ) + 2322432 * (q : ℤ) ^ 4)
  have hpoly :
      5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5 =
        (5 * (r : ℤ) ^ 3 + 7 * (r : ℤ) ^ 5) + 12 * (2 * Pqr) := by
    dsimp [Pqr]; rw [hd_int]; ring
  have hdiv :
      (5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5) / 12 =
        (5 * (r : ℤ) ^ 3 + 7 * (r : ℤ) ^ 5) / 12 + 2 * Pqr := by
    rw [hpoly, Int.add_mul_ediv_left _ _ (by decide : (12 : ℤ) ≠ 0)]
  have hM_mod2 : ((2 * Pqr : ℤ) : ZMod 2) = 0 := by
    rw [Int.cast_mul]
    have h20 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [h20, zero_mul]
  have hd_mod2 : (d : ZMod 2) = (r : ZMod 2) := by
    rw [hd_nat, Nat.cast_add, Nat.cast_mul]
    have h24 : ((24 : ℕ) : ZMod 2) = 0 := by decide
    rw [h24, zero_mul, zero_add]
  rw [hdiv, hd_mod2]
  constructor
  · rw [hpoly]
    have hr_div : 12 * ((5 * (r : ℤ) ^ 3 + 7 * (r : ℤ) ^ 5) / 12) =
        5 * (r : ℤ) ^ 3 + 7 * (r : ℤ) ^ 5 := by
      interval_cases r <;> norm_num
    linarith
  · rw [Int.cast_add, hM_mod2, add_zero]
    interval_cases r <;> decide

lemma twelve_mul_Cℤ :
    PowerSeries.C 12 * Cℤ = PowerSeries.C 5 * Aℤ + PowerSeries.C 7 * Bℤ := by
  ext n
  rw [PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  simp only [Cℤ, Aℤ, Bℤ, PowerSeries.coeff_mk]
  split_ifs with hn
  · simp
  · simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => (div12_ident d).1

lemma h1728_Δℤ : PowerSeries.C 1728 * Δℤ = E₄ℤ ^ 3 - E₆ℤ ^ 2 := by
  unfold Δℤ E₄ℤ E₆ℤ
  have hL :
      PowerSeries.C 1728 *
          (Cℤ + PowerSeries.C 100 * Aℤ ^ 2 + PowerSeries.C 8000 * Aℤ ^ 3 -
            PowerSeries.C 147 * Bℤ ^ 2) =
        PowerSeries.C 144 * (PowerSeries.C 12 * Cℤ) +
          PowerSeries.C 172800 * Aℤ ^ 2 + PowerSeries.C 13824000 * Aℤ ^ 3 -
          PowerSeries.C 254016 * Bℤ ^ 2 := by
    ext n
    simp only [map_sub, map_add, PowerSeries.coeff_C_mul]
    ring
  have hR :
      PowerSeries.C 144 * (PowerSeries.C 5 * Aℤ + PowerSeries.C 7 * Bℤ) +
          PowerSeries.C 172800 * Aℤ ^ 2 + PowerSeries.C 13824000 * Aℤ ^ 3 -
          PowerSeries.C 254016 * Bℤ ^ 2 =
        (1 + PowerSeries.C 240 * Aℤ) ^ 3 - (1 - PowerSeries.C 504 * Bℤ) ^ 2 := by
    have expand_rhs :
        (1 + PowerSeries.C 240 * Aℤ) ^ 3 - (1 - PowerSeries.C 504 * Bℤ) ^ 2 =
          (3 : PowerSeries ℤ) * PowerSeries.C 240 * Aℤ +
            (3 : PowerSeries ℤ) * (PowerSeries.C 240) ^ 2 * Aℤ ^ 2 +
            (PowerSeries.C 240) ^ 3 * Aℤ ^ 3 +
            (2 : PowerSeries ℤ) * PowerSeries.C 504 * Bℤ -
            (PowerSeries.C 504) ^ 2 * Bℤ ^ 2 := by ring
    rw [expand_rhs]
    ext n
    have h3 : ∀ F : PowerSeries ℤ, ((3 : PowerSeries ℤ) * F).coeff n = 3 * F.coeff n := fun F => by
      rw [show (3 : PowerSeries ℤ) = PowerSeries.C 3 by simp, PowerSeries.coeff_C_mul]
    have h2 : ∀ F : PowerSeries ℤ, ((2 : PowerSeries ℤ) * F).coeff n = 2 * F.coeff n := fun F => by
      rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 by simp, PowerSeries.coeff_C_mul]
    simp only [← map_pow, mul_assoc, map_sub, map_add, h3, h2, PowerSeries.coeff_C_mul]
    ring
  rw [hL, twelve_mul_Cℤ, hR]

lemma E₄ℤ_map_complex : E₄ℤ.map (Int.castRingHom ℂ) = qExpansion 1 E₄ := by
  have hc1 : -(2 * (4 : ℕ) / _root_.bernoulli 4 : ℂ) = 240 := by
    have h := E₄_qExpansion_coeff_one
    rw [E_qExpansion_coeff (by decide : 3 ≤ 4) ⟨2, rfl⟩ 1] at h
    have hs1 : ArithmeticFunction.sigma 3 1 = 1 := by decide
    simpa [hs1] using h
  ext m
  unfold E₄ℤ Aℤ
  rw [map_add, map_one, map_mul, PowerSeries.map_C, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  simp only [eq_intCast]
  rw [E_qExpansion_coeff (by decide : 3 ≤ 4) ⟨2, rfl⟩ m]
  split_ifs with hm
  · simp
  · rw [hc1]; simp

lemma E₆ℤ_map_complex : E₆ℤ.map (Int.castRingHom ℂ) = qExpansion 1 E₆ := by
  have hc1 : -(2 * (6 : ℕ) / _root_.bernoulli 6 : ℂ) = -504 := by
    have h := E₆_qExpansion_coeff_one
    rw [E_qExpansion_coeff (by decide : 3 ≤ 6) ⟨3, rfl⟩ 1] at h
    have hs1 : ArithmeticFunction.sigma 5 1 = 1 := by decide
    simpa [hs1] using h
  ext m
  unfold E₆ℤ Bℤ
  rw [map_sub, map_one, map_mul, PowerSeries.map_C, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  simp only [eq_intCast]
  rw [E_qExpansion_coeff (by decide : 3 ≤ 6) ⟨3, rfl⟩ m]
  split_ifs with hm
  · simp
  · rw [hc1]; simp

lemma Δℤ_map_complex : Δℤ.map (Int.castRingHom ℂ) = qExpansion 1 discriminant := by
  let F12 : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (by decide) (E₄.pow 3) - ModularForm.mcast (by decide) (E₆.pow 2)
  have hF12_eq : ((1728 : ℂ) • CuspForm.discriminant : ℍ → ℂ) = (F12 : ℍ → ℂ) := by
    ext z
    simp only [Pi.smul_apply, smul_eq_mul, CuspForm.coe_discriminant, F12, FunLike.coe_sub,
      coe_mcast, ModularForm.coe_pow, Pi.sub_apply, Pi.pow_apply]
    have hz := discriminant_eq_E₄_cube_sub_E₆_sq z
    linear_combination 1728 * hz
  have hq1728 :
      (1728 : ℂ) • qExpansion 1 discriminant =
        (qExpansion 1 E₄) ^ 3 - (qExpansion 1 E₆) ^ 2 := by
    have h1 := congrArg (qExpansion 1) hF12_eq
    rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (1728 : ℂ)
      CuspForm.discriminant, CuspForm.coe_discriminant] at h1
    rw [h1]
    simp only [F12, FunLike.coe_sub, coe_mcast,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hmap := congrArg (PowerSeries.map (Int.castRingHom ℂ)) h1728_Δℤ
  rw [map_mul, PowerSeries.map_C, map_sub, map_pow, map_pow, E₄ℤ_map_complex, E₆ℤ_map_complex] at hmap
  ext m
  have hm := congrArg (PowerSeries.coeff m) (hmap.trans hq1728.symm)
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul] at hm
  simp only [eq_intCast, Int.cast_ofNat] at hm
  exact mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) hm

lemma odd_divisors_card_mod2 {n : ℕ} (hn : Odd n) :
    (n.divisors.card : ZMod 2) = if IsSquare n then 1 else 0 := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  let S_lt := n.divisors.filter fun d => d < n / d
  let S_gt := n.divisors.filter fun d => n / d < d
  let S_eq := n.divisors.filter fun d => d = n / d
  have hpart1 : n.divisors = S_lt ∪ (S_gt ∪ S_eq) := by
    ext d
    simp only [S_lt, S_gt, S_eq, mem_union, mem_filter]
    constructor
    · intro hd
      rcases lt_trichotomy d (n / d) with hlt | heq | hgt
      · exact Or.inl ⟨hd, hlt⟩
      · exact Or.inr (Or.inr ⟨hd, heq⟩)
      · exact Or.inr (Or.inl ⟨hd, hgt⟩)
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
  have hdisj1 : Disjoint S_lt (S_gt ∪ S_eq) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [S_lt, S_gt, S_eq, mem_union, mem_filter] at hd1 hd2
    rcases hd2 with ⟨_, hgt⟩ | ⟨_, heq⟩ <;> omega
  have hdisj2 : Disjoint S_gt S_eq := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [S_gt, S_eq, mem_filter] at hd1 hd2
    omega
  have hcard_bij : S_lt.card = S_gt.card := by
    refine Finset.card_bij (fun d _ => n / d) ?_ ?_ ?_
    · intro d hd
      simp only [S_lt, S_gt, mem_filter, Nat.mem_divisors] at hd ⊢
      have hd_dvd : d ∣ n := hd.1.1
      have hdiv_div : n / (n / d) = d := Nat.div_div_self hd_dvd hn0
      exact ⟨⟨Nat.div_dvd_of_dvd hd_dvd, hn0⟩, by omega⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [S_lt, mem_filter, Nat.mem_divisors] at hd₁ hd₂
      calc d₁ = n / (n / d₁) := (Nat.div_div_self hd₁.1.1 hn0).symm
        _ = n / (n / d₂) := by rw [heq]
        _ = d₂ := Nat.div_div_self hd₂.1.1 hn0
    · intro b hb
      simp only [S_gt, S_lt, mem_filter, Nat.mem_divisors] at hb ⊢
      have hb_dvd : b ∣ n := hb.1.1
      have hbb : n / (n / b) = b := Nat.div_div_self hb_dvd hn0
      exact ⟨n / b, ⟨⟨Nat.div_dvd_of_dvd hb_dvd, hn0⟩, by omega⟩, hbb⟩
  have hcard_eq : S_eq.card = if IsSquare n then 1 else 0 := by
    split_ifs with hsq
    · obtain ⟨s, hs⟩ := hsq
      have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact hn0 hs
      have hS_single : S_eq = {s} := by
        ext d
        simp only [S_eq, mem_filter, Nat.mem_divisors, mem_singleton]
        constructor
        · rintro ⟨⟨hd_dvd, _⟩, hd_eq⟩
          have hmul : d * d = s * s := by
            calc d * d = d * (n / d) := by rw [← hd_eq]
              _ = n := Nat.mul_div_cancel' hd_dvd
              _ = s * s := hs
          exact Nat.mul_self_inj.mp hmul
        · intro hd_eq
          rw [hd_eq]
          exact ⟨⟨⟨s, hs⟩, hn0⟩, by rw [hs]; exact (Nat.mul_div_cancel_left s (Nat.pos_of_ne_zero hs0)).symm⟩
      rw [hS_single, card_singleton]
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro d hd
      simp only [S_eq, mem_filter, Nat.mem_divisors] at hd
      apply hsq
      refine ⟨d, ?_⟩
      calc n = d * (n / d) := (Nat.mul_div_cancel' hd.1.1).symm
        _ = d * d := by rw [← hd.2]
  rw [hpart1, card_union_of_disjoint hdisj1, card_union_of_disjoint hdisj2, ← hcard_bij, hcard_eq]
  have h20 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [← add_assoc, ← two_mul, Nat.cast_add, Nat.cast_mul, h20, zero_mul, zero_add]
  split_ifs <;> simp

lemma Δℤ_map_mod2 : Δℤ.map (Int.castRingHom (ZMod 2)) = J := by
  let S : PowerSeries (ZMod 2) := PowerSeries.mk fun n => ∑ d ∈ n.divisors, (d : ZMod 2)
  have hpow5 : ∀ x : ZMod 2, x ^ 5 = x := by decide
  have hsub2 : ∀ x y : ZMod 2, x - y = x + y := by decide
  have hadd2 : ∀ x : ZMod 2, x + x = 0 := by decide
  have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
  have hC_mod2 : Cℤ.map (Int.castRingHom (ZMod 2)) = S := by
    ext n
    simp only [Cℤ, S, PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast]
    split_ifs with hn
    · subst hn; simp
    · rw [Int.cast_sum]
      exact Finset.sum_congr rfl fun d _ => (div12_ident d).2
  have hB_mod2 : Bℤ.map (Int.castRingHom (ZMod 2)) = S := by
    ext n
    simp only [Bℤ, S, PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast]
    split_ifs with hn
    · subst hn; simp
    · simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Int.cast_sum, Nat.cast_pow]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Int.cast_pow, Int.cast_natCast]
      exact hpow5 (d : ZMod 2)
  have hΔ_S : Δℤ.map (Int.castRingHom (ZMod 2)) = S + S ^ 2 := by
    unfold Δℤ
    rw [map_sub, map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
      PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_C, hC_mod2, hB_mod2]
    simp only [eq_intCast]
    have hc100 : ((100 : ℤ) : ZMod 2) = 0 := by decide
    have hc8000 : ((8000 : ℤ) : ZMod 2) = 0 := by decide
    have hc147 : ((147 : ℤ) : ZMod 2) = 1 := by decide
    rw [hc100, hc8000, hc147, map_zero, map_one, zero_mul, zero_mul, add_zero, add_zero, one_mul]
    ext m
    rw [map_sub, map_add]
    exact hsub2 _ _
  rw [hΔ_S]
  have hsq : S.expand 2 (by decide) = S ^ 2 := by
    have sq := MvPowerSeries.map_frobenius_expand 2 (by decide) (f := S)
    rwa [ZMod.frobenius_zmod, MvPowerSeries.map_id] at sq
  rw [← hsq]
  ext n
  rw [map_add]
  by_cases hn0 : n = 0
  · subst hn0
    simp [S, J]
  · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
    · have hm0 : m ≠ 0 := by omega
      have hexp : (S.expand 2 (by decide)).coeff (m + m) = S.coeff m := by
        rw [← two_mul, PowerSeries.coeff_expand_mul]
      have hodd_cast : ∀ d : ℕ, (d : ZMod 2) = if Odd d then 1 else 0 := fun d => by
        rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hno : ¬Odd (k + k) := by rintro ⟨l, hl⟩; omega
          rw [if_neg hno, ← two_mul, Nat.cast_mul, h2z, zero_mul]
        · have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
          rw [if_pos ho, Nat.cast_add, Nat.cast_mul, h2z, zero_mul, zero_add, Nat.cast_one]
      have hS2m : S.coeff (m + m) = S.coeff m := by
        simp only [S, PowerSeries.coeff_mk, ← two_mul]
        simp_rw [hodd_cast, ← Finset.sum_filter]
        congr 1
        ext d
        simp only [mem_filter, Nat.mem_divisors]
        refine ⟨fun ⟨⟨hd_dvd, _⟩, hd_odd⟩ => ⟨⟨?_, hm0⟩, hd_odd⟩,
          fun ⟨⟨hd_dvd, _⟩, hd_odd⟩ => ⟨⟨dvd_mul_of_dvd_right hd_dvd 2, by omega⟩, hd_odd⟩⟩
        have hnd2 : ¬(2 ∣ d) := by
          obtain ⟨k, rfl⟩ := hd_odd
          omega
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr hnd2).symm.dvd_of_dvd_mul_left hd_dvd
      rw [hexp, hS2m, hadd2]
      simp only [J, PowerSeries.coeff_mk]
      rw [if_neg]
      rintro ⟨⟨k, hk⟩, _⟩
      omega
    · have hndvd : ¬(2 ∣ n) := by obtain ⟨k, rfl⟩ := hodd; omega
      rw [PowerSeries.coeff_expand_of_not_dvd 2 (by decide) S hndvd, add_zero]
      simp only [S, J, PowerSeries.coeff_mk]
      have hdiv_odd : ∑ d ∈ n.divisors, (d : ZMod 2) = (n.divisors.card : ZMod 2) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨k, rfl⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
        rw [Nat.cast_add, Nat.cast_mul, h2z, zero_mul, zero_add, Nat.cast_one]
      rw [hdiv_odd, odd_divisors_card_mod2 hodd]
      simp [hodd]

/-! ### Section 2: Integral Miller expansion on `ModularForm 𝒮ℒ (12 * r)` -/

lemma div_Δ_integral {Gℤ : PowerSeries ℤ} {h : PowerSeries ℂ}
    (heq : Gℤ.map (Int.castRingHom ℂ) = qExpansion 1 discriminant * h) :
    ∃ Hℤ : PowerSeries ℤ, Hℤ.map (Int.castRingHom ℂ) = h := by
  have hΔ0 : (qExpansion 1 discriminant).coeff 0 = 0 := by
    simpa using CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL
  have hΔ1 : (qExpansion 1 discriminant).coeff 1 = 1 := discriminant_qExpansion_coeff_one
  have hn_int : ∀ n : ℕ, ∃ z : ℤ, h.coeff n = (z : ℂ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hc := congrArg (PowerSeries.coeff (n + 1)) heq
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mul] at hc
      simp only [eq_intCast] at hc
      have hsplit :
          ∑ p ∈ Finset.antidiagonal (n + 1),
              (qExpansion 1 discriminant).coeff p.1 * h.coeff p.2 =
            h.coeff n +
              ∑ p ∈ (Finset.antidiagonal (n + 1)).filter (fun p => 2 ≤ p.1),
                (Δℤ.coeff p.1 : ℂ) * h.coeff p.2 := by
        have hpart :
            Finset.antidiagonal (n + 1) =
              insert (0, n + 1) (insert (1, n)
                ((Finset.antidiagonal (n + 1)).filter (fun p => 2 ≤ p.1))) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_antidiagonal, mem_insert, mem_filter, Prod.mk.injEq]
          omega
        conv_lhs => rw [hpart]
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [hΔ0, zero_mul, zero_add, hΔ1, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Δℤ_map_complex, PowerSeries.coeff_map]
        simp only [eq_intCast]
      rw [hsplit] at hc
      have hsum_int :
          ∃ s : ℤ,
            (∑ p ∈ (Finset.antidiagonal (n + 1)).filter (fun p => 2 ≤ p.1),
              (Δℤ.coeff p.1 : ℂ) * h.coeff p.2) = (s : ℂ) := by
        have hterm : ∀ p ∈ (Finset.antidiagonal (n + 1)).filter (fun p => 2 ≤ p.1),
            ∃ z : ℤ, (Δℤ.coeff p.1 : ℂ) * h.coeff p.2 = (z : ℂ) := by
          intro p hp
          simp only [mem_filter, Finset.mem_antidiagonal] at hp
          obtain ⟨z, hz⟩ := ih p.2 (by omega)
          exact ⟨Δℤ.coeff p.1 * z, by rw [hz]; push_cast; ring⟩
        choose zf hzf using hterm
        refine ⟨∑ p ∈ ((Finset.antidiagonal (n + 1)).filter (fun p => 2 ≤ p.1)).attach,
          zf p.1 p.2, ?_⟩
        rw [← Finset.sum_attach, Int.cast_sum]
        exact Finset.sum_congr rfl fun p _ => hzf p.1 p.2
      obtain ⟨s, hs⟩ := hsum_int
      rw [hs] at hc
      refine ⟨Gℤ.coeff (n + 1) - s, ?_⟩
      push_cast
      linear_combination -hc
  choose zf hzf using hn_int
  refine ⟨PowerSeries.mk zf, ?_⟩
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hzf n]
  simp only [eq_intCast]

lemma E₄ℤ_map_mod2 : E₄ℤ.map (Int.castRingHom (ZMod 2)) = 1 := by
  unfold E₄ℤ
  rw [map_add, map_one, map_mul, PowerSeries.map_C]
  simp only [eq_intCast]
  have hc240 : ((240 : ℤ) : ZMod 2) = 0 := by decide
  rw [hc240, map_zero, zero_mul, add_zero]

lemma integral_miller_mod2 :
    ∀ (r : ℕ) (f : ModularForm 𝒮ℒ (12 * (r : ℤ))) (Fℤ : PowerSeries ℤ),
      Fℤ.map (Int.castRingHom ℂ) = qExpansion 1 f →
        ∃ Q : Polynomial (ZMod 2),
          Fℤ.map (Int.castRingHom (ZMod 2)) = Polynomial.aeval J Q := by
  intro r
  induction r with
  | zero =>
    intro f Fℤ hF
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const f
    have hfeq : (f : ℍ → ℂ) = c • (1 : ModularForm 𝒮ℒ 0) := by
      ext z; simp [hc]
    have hqf : qExpansion 1 f = c • 1 := by
      rw [hfeq, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c
        (1 : ModularForm 𝒮ℒ 0), ModularForm.qExpansion_one]
    have hc_int : c = (Fℤ.coeff 0 : ℂ) := by
      have h0 := congrArg (PowerSeries.coeff 0) (hF.trans hqf)
      simpa using h0.symm
    have hFℤ_eq : Fℤ = PowerSeries.C (Fℤ.coeff 0) := by
      ext m
      apply Int.cast_injective (α := ℂ)
      have hm := congrArg (PowerSeries.coeff m) (hF.trans hqf)
      rw [PowerSeries.coeff_map, PowerSeries.coeff_smul, smul_eq_mul, hc_int,
        PowerSeries.coeff_one] at hm
      simp only [eq_intCast] at hm
      rw [hm, PowerSeries.coeff_C]
      split_ifs <;> simp
    refine ⟨Polynomial.C (Fℤ.coeff 0 : ZMod 2), ?_⟩
    conv_lhs => rw [hFℤ_eq]
    rw [PowerSeries.map_C, Polynomial.aeval_C, PowerSeries.C_eq_algebraMap]
    simp only [eq_intCast]
  | succ r ih =>
    intro f Fℤ hF
    let z0 : ℤ := Fℤ.coeff 0
    let ePow : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ)) :=
      ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * (r + 1)))
    let g : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ)) := f - (z0 : ℂ) • ePow
    let Gℤ : PowerSeries ℤ := Fℤ - PowerSeries.C z0 * E₄ℤ ^ (3 * (r + 1))
    have hG_map : Gℤ.map (Int.castRingHom ℂ) = qExpansion 1 g := by
      dsimp [Gℤ, g, ePow]
      rw [map_sub, map_mul, PowerSeries.map_C, map_pow, hF, E₄ℤ_map_complex,
        FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        ModularForm.qExpansion_mcast,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
      simp [Algebra.smul_def]
    have hG0 : (qExpansion 1 g).coeff 0 = 0 := by
      rw [← hG_map, PowerSeries.coeff_map]
      simp only [eq_intCast]
      dsimp [Gℤ, z0]
      have hE0 : (E₄ℤ ^ (3 * (r + 1))).coeff 0 = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
        have hc0 : PowerSeries.constantCoeff E₄ℤ = 1 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff]
          simp [E₄ℤ, Aℤ]
        rw [hc0, one_pow]
      rw [map_sub, PowerSeries.coeff_C_mul, hE0, mul_one, sub_self, Int.cast_zero]
    let h' : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ) - 12) :=
      CuspForm.discriminantEquiv (toCuspForm g hG0)
    let h : ModularForm 𝒮ℒ (12 * (r : ℤ)) := ModularForm.mcast (by push_cast; ring) h'
    have hq_fac : qExpansion 1 g = qExpansion 1 discriminant * qExpansion 1 h := by
      rw [show qExpansion 1 h = qExpansion 1 h' from rfl]
      exact qExpansion_eq_qExpansion_discriminant_mul g hG0
    obtain ⟨Hℤ, hH_map⟩ := div_Δ_integral (hG_map.trans hq_fac)
    obtain ⟨Q', hQ'⟩ := ih h Hℤ hH_map
    have hGℤ_eq : Gℤ = Δℤ * Hℤ := by
      ext m
      apply Int.cast_injective (α := ℂ)
      have hm := congrArg (PowerSeries.coeff m) (hG_map.trans hq_fac)
      rw [← Δℤ_map_complex, ← hH_map, ← map_mul, PowerSeries.coeff_map, PowerSeries.coeff_map] at hm
      simpa only [eq_intCast] using hm
    have hFℤ_eq : Fℤ = PowerSeries.C z0 * E₄ℤ ^ (3 * (r + 1)) + Δℤ * Hℤ := by
      rw [← hGℤ_eq]
      dsimp [Gℤ]
      ring
    refine ⟨Polynomial.C (z0 : ZMod 2) + Polynomial.X * Q', ?_⟩
    rw [hFℤ_eq, map_add, map_mul, map_mul, PowerSeries.map_C, map_pow,
      E₄ℤ_map_mod2, one_pow, mul_one, Δℤ_map_mod2, hQ', map_add, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X, PowerSeries.C_eq_algebraMap]
    simp only [eq_intCast]

end NicolasSerreModEq

  EisensteinSeries Finset Polynomial
open scoped ModularForm Real MatrixGroups Topology Manifold

namespace NicolasSerreModEq

/-! ### Section 3: The `p + 1` functions `f_p` and their `SL(2, ℤ)` permutation action -/

noncomputable def uMat (a b d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) : GL (Fin 2) ℝ where
  val := !![a, b; 0, d]
  inv := !![a⁻¹, -b * (a * d)⁻¹; 0, d⁻¹]
  val_inv := by
    rw [Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j
    all_goals (simp; try field_simp; try ring)
  inv_val := by
    rw [Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j
    all_goals (simp; try field_simp; try ring)

lemma uMat_det (a b d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) :
    (uMat a b d ha hd).det.val = a * d := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  simp [uMat, Matrix.det_fin_two_of]

noncomputable def M_p (p : ℕ) (hp : p.Prime) : Option (ZMod p) → GL (Fin 2) ℝ
  | none => uMat (p : ℝ) 0 1 (Nat.cast_ne_zero.mpr hp.ne_zero) one_ne_zero
  | some b => uMat 1 (b.val : ℝ) (p : ℝ) one_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)

lemma M_p_det (p : ℕ) (hp : p.Prime) (i : Option (ZMod p)) :
    (M_p p hp i).det.val = (p : ℝ) := by
  cases i <;> (rw [M_p, uMat_det]; simp)

lemma sl_coe_gl_apply (γ : SL(2, ℤ)) (r c : Fin 2) :
    ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) r c =
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) r c : ℝ) := rfl

noncomputable def f_p (p : ℕ) (hp : p.Prime) (i : Option (ZMod p)) : ℍ → ℂ :=
  (p : ℂ) • (ModularForm.discriminant ∣[(12 : ℤ)] M_p p hp i)

lemma f_p_holo (p : ℕ) (hp : p.Prime) (i : Option (ZMod p)) : MDiff (f_p p hp i) :=
  mdifferentiable_const.mul (CuspForm.discriminant.holo'.slash 12 (M_p p hp i))

lemma im_add_nat_div_nat (τ : ℍ) (k p : ℕ) (_hp : p ≠ 0) :
    (((τ : ℂ) + (k : ℂ)) / (p : ℂ)).im = τ.im / (p : ℝ) := by
  rw [div_eq_mul_inv, ← Complex.ofReal_natCast p, ← Complex.ofReal_inv]
  simp [Complex.mul_im]
  ring

lemma f_p_none_apply (p : ℕ) (hp : p.Prime) (τ : ℍ) :
    f_p p hp none τ =
      (p : ℂ) ^ 12 *
        ModularForm.discriminant
          ⟨(p : ℂ) * (τ : ℂ), by
            have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
            simpa using mul_pos hp0 τ.im_pos⟩ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  unfold f_p
  rw [Pi.smul_apply, smul_eq_mul, ModularForm.slash_apply]
  have hdet : (M_p p hp none).det.val = (p : ℝ) := M_p_det p hp none
  have hdet_pos : 0 < (M_p p hp none).det.val := by rw [hdet]; exact hp_pos
  have hσ : UpperHalfPlane.σ (M_p p hp none) = .refl ℝ ℂ := by
    unfold UpperHalfPlane.σ
    rw [if_pos hdet_pos]
  have hdenom : UpperHalfPlane.denom (M_p p hp none) τ = 1 := by
    simp [UpperHalfPlane.denom, M_p, uMat]
  have hsmul :
      M_p p hp none • τ =
        ⟨(p : ℂ) * (τ : ℂ), by simpa using mul_pos hp_pos τ.im_pos⟩ := by
    ext
    change UpperHalfPlane.σ (M_p p hp none)
        (UpperHalfPlane.num (M_p p hp none) τ / UpperHalfPlane.denom (M_p p hp none) τ) = _
    rw [hσ, hdenom]
    simp [UpperHalfPlane.num, M_p, uMat]
  rw [hσ, hsmul, hdet, abs_of_pos hp_pos, hdenom]
  change (p : ℂ) * (ModularForm.discriminant _ * ((p : ℝ) : ℂ) ^ ((12 : ℤ) - 1) * 1 ^ (-(12 : ℤ))) = _
  simp only [Complex.ofReal_natCast, one_zpow, mul_one]
  norm_num
  ring

lemma f_p_some_apply (p : ℕ) (hp : p.Prime) (b : ZMod p) (τ : ℍ) :
    f_p p hp (some b) τ =
      ModularForm.discriminant
        ⟨((τ : ℂ) + (b.val : ℂ)) / (p : ℂ), by
          rw [im_add_nat_div_nat τ b.val p hp.ne_zero]
          exact div_pos τ.im_pos (Nat.cast_pos.mpr hp.pos)⟩ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_c0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  unfold f_p
  rw [Pi.smul_apply, smul_eq_mul, ModularForm.slash_apply]
  have hdet : (M_p p hp (some b)).det.val = (p : ℝ) := M_p_det p hp (some b)
  have hdet_pos : 0 < (M_p p hp (some b)).det.val := by rw [hdet]; exact hp_pos
  have hσ : UpperHalfPlane.σ (M_p p hp (some b)) = .refl ℝ ℂ := by
    unfold UpperHalfPlane.σ
    rw [if_pos hdet_pos]
  have hdenom : UpperHalfPlane.denom (M_p p hp (some b)) τ = (p : ℂ) := by
    simp [UpperHalfPlane.denom, M_p, uMat]
  have hsmul :
      M_p p hp (some b) • τ =
        ⟨((τ : ℂ) + (b.val : ℂ)) / (p : ℂ), by
          rw [im_add_nat_div_nat τ b.val p hp.ne_zero]
          exact div_pos τ.im_pos hp_pos⟩ := by
    ext
    change UpperHalfPlane.σ (M_p p hp (some b))
        (UpperHalfPlane.num (M_p p hp (some b)) τ / UpperHalfPlane.denom (M_p p hp (some b)) τ) = _
    rw [hσ, hdenom]
    simp [UpperHalfPlane.num, M_p, uMat]
  rw [hσ, hsmul, hdet, abs_of_pos hp_pos, hdenom]
  change (p : ℂ) * (ModularForm.discriminant _ * ((p : ℝ) : ℂ) ^ ((12 : ℤ) - 1) * (p : ℂ) ^ (-(12 : ℤ))) = _
  simp only [Complex.ofReal_natCast]
  have hpz : (p : ℂ) ^ ((12 : ℤ) - 1) * (p : ℂ) ^ (-(12 : ℤ)) = (p : ℂ)⁻¹ := by
    rw [← zpow_add₀ hp_c0]
    norm_num
  rw [mul_assoc (ModularForm.discriminant _), hpz]
  field_simp [hp_c0]

def permT (p : ℕ) : Equiv.Perm (Option (ZMod p)) :=
  Equiv.optionCongr (Equiv.addRight (1 : ZMod p))

lemma f_p_slash_of_mat_eq (p : ℕ) (hp : p.Prime) (i j : Option (ZMod p))
    (γ γ' : SL(2, ℤ))
    (hmat : M_p p hp i * (γ : GL (Fin 2) ℝ) = (γ' : GL (Fin 2) ℝ) * M_p p hp j) :
    f_p p hp i ∣[(12 : ℤ)] γ = f_p p hp j := by
  unfold f_p
  rw [ModularForm.SL_smul_slash, ModularForm.SL_slash, ← SlashAction.slash_mul, hmat,
    SlashAction.slash_mul]
  have hΔ : ModularForm.discriminant ∣[(12 : ℤ)] (γ' : GL (Fin 2) ℝ) = ModularForm.discriminant :=
    CuspForm.discriminant.slash_action_eq' _ ⟨γ', rfl⟩
  rw [hΔ]

lemma f_p_slash_T (p : ℕ) (hp : p.Prime) (i : Option (ZMod p)) :
    f_p p hp i ∣[(12 : ℤ)] ModularGroup.T = f_p p hp (permT p i) := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rcases i with _ | b
  · refine f_p_slash_of_mat_eq p hp none none ModularGroup.T (ModularGroup.T ^ (p : ℤ)) ?_
    apply Units.ext
    have hTp : ((ModularGroup.T ^ (p : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, (p : ℤ); 0, 1] := ModularGroup.coe_T_zpow p
    ext r c
    fin_cases r <;> fin_cases c <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        M_p, uMat, sl_coe_gl_apply, ModularGroup.coe_T, hTp, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  · have hb_lt : b.val < p := ZMod.val_lt b
    have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one p
    by_cases hlt : b.val + 1 < p
    · have hval_succ : (b + 1).val = b.val + 1 := by
        rw [ZMod.val_add, hval1, Nat.mod_eq_of_lt hlt]
      refine f_p_slash_of_mat_eq p hp (some b) (some (b + 1)) ModularGroup.T 1 ?_
      apply Units.ext
      ext r c
      fin_cases r <;> fin_cases c <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Units.val_mul, Matrix.mul_apply,
          Fin.sum_univ_two, M_p, uMat, sl_coe_gl_apply, ModularGroup.coe_T,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, hval_succ,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Nat.cast_add, Nat.cast_one]; norm_num; try ring)
    · have heq_p : (b.val : ℝ) + 1 = (p : ℝ) := by exact_mod_cast (show b.val + 1 = p by omega)
      have hval_succ : (b + 1).val = 0 := by
        rw [ZMod.val_add, hval1, show b.val + 1 = p by omega, Nat.mod_self]
      refine f_p_slash_of_mat_eq p hp (some b) (some (b + 1)) ModularGroup.T ModularGroup.T ?_
      apply Units.ext
      ext r c
      fin_cases r <;> fin_cases c <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
          M_p, uMat, sl_coe_gl_apply, ModularGroup.coe_T, hval_succ, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero]; push_cast; linarith)

noncomputable def permSFun (p : ℕ) : Option (ZMod p) → Option (ZMod p)
  | none => some 0
  | some b => if b = 0 then none else some (-b⁻¹)

lemma permSFun_involutive (p : ℕ) [Fact p.Prime] : Function.Involutive (permSFun p) := by
  intro i
  rcases i with _ | b
  · simp [permSFun]
  · by_cases hb : b = 0
    · subst hb; simp [permSFun]
    · have hnb : -b⁻¹ ≠ (0 : ZMod p) := neg_ne_zero.mpr (inv_ne_zero hb)
      simp [permSFun, hb, hnb]

noncomputable def permS (p : ℕ) [Fact p.Prime] : Equiv.Perm (Option (ZMod p)) :=
  (permSFun_involutive p).toPerm (permSFun p)

lemma f_p_slash_S (p : ℕ) (hp : p.Prime) [Fact p.Prime] (i : Option (ZMod p)) :
    f_p p hp i ∣[(12 : ℤ)] ModularGroup.S = f_p p hp (permS p i) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hperm_apply : ∀ x, permS p x = permSFun p x := fun _ => rfl
  rw [hperm_apply]
  rcases i with _ | b
  · refine f_p_slash_of_mat_eq p hp none (some 0) ModularGroup.S ModularGroup.S ?_
    apply Units.ext
    ext r c
    fin_cases r <;> fin_cases c <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
        M_p, uMat, sl_coe_gl_apply, ModularGroup.coe_S, ZMod.val_zero, Nat.cast_zero,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  · by_cases hb : b = 0
    · subst hb
      simp only [permSFun, ↓reduceIte]
      refine f_p_slash_of_mat_eq p hp (some 0) none ModularGroup.S ModularGroup.S ?_
      apply Units.ext
      ext r c
      fin_cases r <;> fin_cases c <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
          M_p, uMat, sl_coe_gl_apply, ModularGroup.coe_S, ZMod.val_zero, Nat.cast_zero,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    · simp only [permSFun, if_neg hb]
      set b' : ZMod p := -b⁻¹
      have hmul_zmod : ((b.val * b'.val + 1 : ℕ) : ZMod p) = 0 := by
        push_cast
        simp [b', mul_neg, mul_inv_cancel₀ hb]
      have hdvd : p ∣ b.val * b'.val + 1 := (ZMod.natCast_eq_zero_iff _ p).mp hmul_zmod
      obtain ⟨m, hm⟩ := hdvd
      have hdet :
          Matrix.det !![(b.val : ℤ), -(m : ℤ); (p : ℤ), -(b'.val : ℤ)] = 1 := by
        rw [Matrix.det_fin_two_of]
        have hm_int : (b.val : ℤ) * (b'.val : ℤ) + 1 = (p : ℤ) * (m : ℤ) := by exact_mod_cast hm
        linarith
      let γ' : SL(2, ℤ) := ⟨!![(b.val : ℤ), -(m : ℤ); (p : ℤ), -(b'.val : ℤ)], hdet⟩
      have hγ' : (γ' : Matrix (Fin 2) (Fin 2) ℤ) =
          !![(b.val : ℤ), -(m : ℤ); (p : ℤ), -(b'.val : ℤ)] := rfl
      refine f_p_slash_of_mat_eq p hp (some b) (some b') ModularGroup.S γ' ?_
      have hm_real : (b.val : ℝ) * (b'.val : ℝ) + 1 = (p : ℝ) * (m : ℝ) := by exact_mod_cast hm
      apply Units.ext
      ext r c
      fin_cases r <;> fin_cases c <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
          M_p, uMat, sl_coe_gl_apply, ModularGroup.coe_S, hγ', Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; linarith)

/-! ### Section 4: Periodicity, `HasSum`, `qExpansion p`, and `ℤ[ZMod p]` integrality -/

lemma f_p_periodic (p : ℕ) (hp : p.Prime) (i : Option (ZMod p)) :
    Function.Periodic (f_p p hp i ∘ UpperHalfPlane.ofComplex) (p : ℝ) := by
  have hiter_slash : ∀ (k : ℕ) (j : Option (ZMod p)),
      f_p p hp j ∣[(12 : ℤ)] (ModularGroup.T ^ k) = f_p p hp ((permT p)^[k] j) := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      rw [pow_succ', SlashAction.slash_mul, f_p_slash_T, ih, Function.iterate_succ_apply]
  have hperm_pow : ∀ (k : ℕ) (b : ZMod p),
      (permT p)^[k] (some b) = some (b + (k : ZMod p)) := by
    intro k
    induction k with
    | zero => intro b; simp
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply', ih]
      simp [permT, add_assoc, Nat.cast_add, Nat.cast_one]
  have hperm_p : (permT p)^[p] i = i := by
    rcases i with _ | b
    · have hnone : ∀ k : ℕ, (permT p)^[k] none = none := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
      exact hnone p
    · rw [hperm_pow p b, ZMod.natCast_self, add_zero]
  have hTp_inv : f_p p hp i ∣[(12 : ℤ)] (ModularGroup.T ^ p) = f_p p hp i := by
    rw [hiter_slash p i, hperm_p]
  intro w
  by_cases hw : 0 < w.im
  · have hwp : 0 < (w + (p : ℝ)).im := by simp [hw]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hwp,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    let τ : ℍ := ⟨w, hw⟩
    have hval := congrFun hTp_inv τ
    rw [ModularForm.SL_slash_apply] at hval
    have hTp_mat : ((ModularGroup.T ^ p : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, (p : ℤ); 0, 1] := by
      simpa using ModularGroup.coe_T_zpow (p : ℤ)
    have hdenom : UpperHalfPlane.denom ((ModularGroup.T ^ p : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = 1 := by
      rw [UpperHalfPlane.denom, sl_coe_gl_apply, sl_coe_gl_apply, hTp_mat]
      simp
    have hsmul : (ModularGroup.T ^ p : SL(2, ℤ)) • τ = ⟨w + (p : ℝ), hwp⟩ := by
      ext
      have hdet_one : (((ModularGroup.T ^ p : SL(2, ℤ)) : GL (Fin 2) ℝ).det.val) = 1 := by
        have hmem : ((ModularGroup.T ^ p : SL(2, ℤ)) : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨_, rfl⟩
        exact congrArg Units.val (Subgroup.HasDetOne.det_eq hmem)
      have hσ : UpperHalfPlane.σ ((ModularGroup.T ^ p : SL(2, ℤ)) : GL (Fin 2) ℝ) = .refl ℝ ℂ := by
        unfold UpperHalfPlane.σ
        rw [if_pos (by rw [hdet_one]; exact one_pos)]
      change UpperHalfPlane.σ ((ModularGroup.T ^ p : SL(2, ℤ)) : GL (Fin 2) ℝ)
        (UpperHalfPlane.num ((ModularGroup.T ^ p : SL(2, ℤ)) : GL (Fin 2) ℝ) τ /
          UpperHalfPlane.denom ((ModularGroup.T ^ p : SL(2, ℤ)) : GL (Fin 2) ℝ) τ) = _
      rw [hσ, hdenom]
      change UpperHalfPlane.num ((ModularGroup.T ^ p : SL(2, ℤ)) : GL (Fin 2) ℝ) τ / 1 = _
      rw [UpperHalfPlane.num, sl_coe_gl_apply, sl_coe_gl_apply, hTp_mat]
      simp [τ]
    rw [hdenom, one_zpow, mul_one, hsmul] at hval
    exact hval
  · have hwp : (w + (p : ℝ)).im ≤ 0 := by simpa using le_of_not_gt hw
    rw [Function.comp_apply, Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_of_im_nonpos hwp,
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (le_of_not_gt hw)]

noncomputable def ζ_p (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

lemma ζ_p_pow_self {p : ℕ} (hp : p.Prime) : ζ_p p ^ p = 1 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  unfold ζ_p
  rw [← Complex.exp_nat_mul]
  have hexp : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hp0]
  rw [hexp, Complex.exp_two_pi_mul_I]

lemma ζ_p_pow_mod {p : ℕ} (hp : p.Prime) (k : ℕ) : ζ_p p ^ (k % p) = ζ_p p ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k p]
  rw [pow_add, pow_mul, ζ_p_pow_self hp, one_pow, one_mul]

lemma ζ_p_ne_one {p : ℕ} (hp : p.Prime) : ζ_p p ≠ 1 := by
  intro h1
  unfold ζ_p at h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hdiv : (1 : ℂ) / (p : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc (2 * Real.pi * Complex.I : ℂ) * (1 / (p : ℂ))
        = 2 * Real.pi * Complex.I / (p : ℂ) := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
  have hkp : (k : ℂ) * (p : ℂ) = 1 := by
    rw [← hdiv]; field_simp [hp0]
  have hkp_int : k * (p : ℤ) = 1 := by exact_mod_cast hkp
  have hp_ge2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  rcases le_or_gt k 0 with hk0 | hk0
  · nlinarith
  · have hk1 : (1 : ℤ) ≤ k := hk0
    nlinarith

noncomputable def τℤ (n : ℕ) : ℤ := Classical.choose (⟨Δℤ.coeff n, rfl⟩ : ∃ z : ℤ, z = Δℤ.coeff n)

lemma τℤ_eq (n : ℕ) : τℤ n = Δℤ.coeff n := Classical.choose_spec (⟨Δℤ.coeff n, rfl⟩ : ∃ z : ℤ, z = Δℤ.coeff n)

noncomputable def coeffFp (p : ℕ) (i : Option (ZMod p)) (N : ℕ) : ℂ :=
  match i with
  | none => if p ^ 2 ∣ N then (p : ℂ) ^ 12 * (τℤ (N / p ^ 2) : ℂ) else 0
  | some b => (τℤ N : ℂ) * ζ_p p ^ (b.val * N)

lemma f_p_hasSum (p : ℕ) (hp : p.Prime) (i : Option (ZMod p)) (τ : ℍ) :
    HasSum (fun N : ℕ => coeffFp p i N • Periodic.qParam (p : ℝ) τ ^ N) (f_p p hp i τ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_c0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hΔ_sum : ∀ τ' : ℍ,
      HasSum (fun m : ℕ => (τℤ m : ℂ) * Periodic.qParam 1 τ' ^ m) (ModularForm.discriminant τ') := by
    intro τ'
    have hs := ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL τ'
    simpa [τℤ_eq, ← Δℤ_map_complex, PowerSeries.coeff_map, eq_intCast] using hs
  rcases i with _ | b
  · rw [f_p_none_apply p hp τ]
    let τ' : ℍ := ⟨(p : ℂ) * (τ : ℂ), by simpa using mul_pos hp_pos τ.im_pos⟩
    have hq_rel : Periodic.qParam 1 τ' = Periodic.qParam (p : ℝ) τ ^ (p ^ 2) := by
      simp only [Periodic.qParam, ← Complex.exp_nat_mul, τ', Complex.ofReal_one, div_one,
        Complex.ofReal_natCast]
      congr 1
      field_simp [hp_c0]
      push_cast
      ring
    have hs1 := (hΔ_sum τ').mul_left ((p : ℂ) ^ 12)
    have hinj : Function.Injective (fun m : ℕ => p ^ 2 * m) :=
      mul_right_injective₀ (pow_ne_zero 2 hp.ne_zero)
    have hcomp :
        (fun N : ℕ => coeffFp p none N • Periodic.qParam (p : ℝ) τ ^ N) ∘ (fun m : ℕ => p ^ 2 * m) =
          fun m : ℕ => (p : ℂ) ^ 12 * ((τℤ m : ℂ) * Periodic.qParam 1 τ' ^ m) := by
      ext m
      simp only [Function.comp_apply, coeffFp, dvd_mul_right, ↓reduceIte,
        Nat.mul_div_cancel_left m (pow_pos hp.pos 2), smul_eq_mul, hq_rel, ← pow_mul]
      ring
    rw [← hinj.hasSum_iff]
    · rwa [hcomp]
    · intro N hN
      have hndvd : ¬(p ^ 2 ∣ N) := by
        rintro ⟨m, rfl⟩
        exact hN ⟨m, rfl⟩
      simp [coeffFp, hndvd]
  · rw [f_p_some_apply p hp b τ]
    let τ' : ℍ :=
      ⟨((τ : ℂ) + (b.val : ℂ)) / (p : ℂ), by
        rw [im_add_nat_div_nat τ b.val p hp.ne_zero]
        exact div_pos τ.im_pos hp_pos⟩
    have hq_rel : Periodic.qParam 1 τ' = ζ_p p ^ b.val * Periodic.qParam (p : ℝ) τ := by
      simp only [Periodic.qParam, ζ_p, ← Complex.exp_nat_mul, ← Complex.exp_add, τ',
        Complex.ofReal_one, div_one, Complex.ofReal_natCast]
      congr 1
      field_simp [hp_c0]
      ring
    refine (hΔ_sum τ').congr_fun fun N => ?_
    simp only [coeffFp, smul_eq_mul, hq_rel, mul_pow, ← pow_mul]
    ring

lemma f_p_bddAtImInfty (p : ℕ) (hp : p.Prime) (i : Option (ZMod p)) :
    IsBoundedAtImInfty (f_p p hp i) :=
  UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion (Nat.cast_pos.mpr hp.pos)
    (f_p_hasSum p hp i)

lemma f_p_analyticAt_cusp (p : ℕ) (hp : p.Prime) (i : Option (ZMod p)) :
    AnalyticAt ℂ (cuspFunction (p : ℝ) (f_p p hp i)) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero (Nat.cast_pos.mpr hp.pos)
    (f_p_periodic p hp i) (f_p_holo p hp i) (f_p_bddAtImInfty p hp i)

lemma qExpansion_p_f_p (p : ℕ) (hp : p.Prime) (i : Option (ZMod p)) :
    qExpansion (p : ℝ) (f_p p hp i) = PowerSeries.mk (coeffFp p i) := by
  let F : SlashInvariantForm ⊥ 0 :=
    { toFun := f_p p hp i
      slash_action_eq' := by
        intro γ hγ
        rw [Subgroup.mem_bot.mp hγ, SlashAction.slash_one] }
  ext N
  rw [PowerSeries.coeff_mk]
  exact (UpperHalfPlane.qExpansion_coeff_unique F (Nat.cast_pos.mpr hp.pos)
    (f_p_analyticAt_cusp p hp i) (f_p_hasSum p hp i) N).symm

lemma isBoundedAtImInfty_finset_prod {ι : Type*} (s : Finset ι) (g : ι → ℍ → ℂ)
    (hg : ∀ i ∈ s, IsBoundedAtImInfty (g i)) :
    IsBoundedAtImInfty (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    change (1 : ℍ → ℂ) =O[atImInfty] (1 : ℍ → ℝ)
    refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun _ => by simp⟩
  | insert i t hi ih =>
    rw [Finset.prod_insert hi]
    obtain ⟨c₁, hc₁⟩ := Asymptotics.isBigO_iff.mp (hg i (Finset.mem_insert_self i t))
    obtain ⟨c₂, hc₂⟩ := Asymptotics.isBigO_iff.mp
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))
    refine Asymptotics.isBigO_iff.mpr ⟨c₁ * c₂, ?_⟩
    filter_upwards [hc₁, hc₂] with x hx1 hx2
    simp only [Pi.mul_apply, Pi.one_apply, norm_mul, Real.norm_eq_abs, abs_one, mul_one] at hx1 hx2 ⊢
    exact mul_le_mul hx1 hx2 (norm_nonneg _) (le_trans (norm_nonneg _) hx1)

lemma isBoundedAtImInfty_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℍ → ℂ)
    (hg : ∀ i ∈ s, IsBoundedAtImInfty (g i)) :
    IsBoundedAtImInfty (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change (0 : ℍ → ℂ) =O[atImInfty] (1 : ℍ → ℝ)
    refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun _ => by simp⟩
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    have h1 : g i =O[atImInfty] (1 : ℍ → ℝ) := hg i (Finset.mem_insert_self i t)
    have h2 : (∑ j ∈ t, g j) =O[atImInfty] (1 : ℍ → ℝ) :=
      ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    exact h1.add h2

noncomputable def esymmFun (p : ℕ) (hp : p.Prime) [Fact p.Prime] (r : ℕ) : ℍ → ℂ :=
  ∑ s ∈ (Finset.univ : Finset (Option (ZMod p))).powersetCard r, ∏ i ∈ s, f_p p hp i

lemma esymmFun_slash_of_perm (p : ℕ) (hp : p.Prime) [Fact p.Prime] (r : ℕ)
    (γ : SL(2, ℤ)) (perm : Equiv.Perm (Option (ZMod p)))
    (hperm : ∀ i, f_p p hp i ∣[(12 : ℤ)] γ = f_p p hp (perm i)) :
    esymmFun p hp r ∣[(12 * (r : ℤ))] γ = esymmFun p hp r := by
  unfold esymmFun
  rw [SlashAction.sum_slash]
  have hterm :
      ∀ s ∈ (Finset.univ : Finset (Option (ZMod p))).powersetCard r,
        (∏ i ∈ s, f_p p hp i) ∣[(12 * (r : ℤ))] γ =
          ∏ j ∈ s.map perm.toEmbedding, f_p p hp j := by
    intro s hs
    have hcard : s.card = r := (Finset.mem_powersetCard.mp hs).2
    rw [← hcard, ModularForm.SL_slash, ModularForm.prod_slash]
    have hdet1 : |((γ : GL (Fin 2) ℝ).det.val)| = 1 := by
      have hmem : ((γ : GL (Fin 2) ℝ)) ∈ 𝒮ℒ := ⟨γ, rfl⟩
      rw [congrArg Units.val (Subgroup.HasDetOne.det_eq hmem)]
      norm_num
    rw [hdet1, one_zpow, one_smul, Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ => hperm i
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_bij (fun s _ => s.map perm.toEmbedding) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_map] at hs ⊢
    exact hs
  · intro s₁ _ s₂ _ heq
    exact Finset.map_injective perm.toEmbedding heq
  · intro t ht
    refine ⟨t.map perm.symm.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_map] at ht ⊢
      exact ht
    · ext x; simp
  · intro _ _; rfl

noncomputable def E_symm (p : ℕ) (hp : p.Prime) [Fact p.Prime] (r : ℕ) :
    ModularForm 𝒮ℒ (12 * (r : ℤ)) where
  toFun := esymmFun p hp r
  slash_action_eq' := by
    intro g hg
    obtain ⟨γ, rfl⟩ := hg
    exact slash_action_generators_SL2Z
      (esymmFun_slash_of_perm p hp r ModularGroup.S (permS p) (f_p_slash_S p hp))
      (esymmFun_slash_of_perm p hp r ModularGroup.T (permT p) (f_p_slash_T p hp)) γ
  holo' := .sum fun s _ => .prod fun i _ => f_p_holo p hp i
  bdd_at_cusps' := by
    have hγ := slash_action_generators_SL2Z
      (esymmFun_slash_of_perm p hp r ModularGroup.S (permS p) (f_p_slash_S p hp))
      (esymmFun_slash_of_perm p hp r ModularGroup.T (permT p) (f_p_slash_T p hp))
    intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [hγ γ]
    exact isBoundedAtImInfty_finset_sum _ _ fun s _ =>
      isBoundedAtImInfty_finset_prod s _ fun i _ => f_p_bddAtImInfty p hp i

lemma qExpansion_p_levelOne {k : ℤ} (p : ℕ) (hp : p.Prime) (g : ModularForm 𝒮ℒ k) :
    qExpansion (p : ℝ) g = (qExpansion 1 g).expand p hp.ne_zero := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_c0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_per : (p : ℝ) ∈ (𝒮ℒ).strictPeriods := by
    have hm := AddSubgroup.nsmul_mem (𝒮ℒ).strictPeriods one_mem_strictPeriods_SL p
    rwa [nsmul_one] at hm
  have hsum : ∀ τ : ℍ,
      HasSum (fun N : ℕ => ((qExpansion 1 g).expand p hp.ne_zero).coeff N • Periodic.qParam (p : ℝ) τ ^ N)
        (g τ) := by
    intro τ
    have hs := ModularForm.hasSum_qExpansion g one_pos one_mem_strictPeriods_SL τ
    have hq_rel : Periodic.qParam 1 τ = Periodic.qParam (p : ℝ) τ ^ p := by
      simp only [Periodic.qParam, ← Complex.exp_nat_mul, Complex.ofReal_one, div_one,
        Complex.ofReal_natCast]
      congr 1
      field_simp [hp_c0]
    have hinj : Function.Injective (fun m : ℕ => p * m) := mul_right_injective₀ hp.ne_zero
    rw [← hinj.hasSum_iff]
    · refine hs.congr_fun fun m => ?_
      simp only [Function.comp_apply, PowerSeries.coeff_expand_mul, smul_eq_mul, hq_rel, ← pow_mul]
    · intro N hN
      have hndvd : ¬(p ∣ N) := by rintro ⟨m, rfl⟩; exact hN ⟨m, rfl⟩
      simp [PowerSeries.coeff_expand_of_not_dvd p hp.ne_zero _ hndvd]
  ext N
  exact (ModularFormClass.qExpansion_coeff_unique hp_pos hp_per hsum N).symm

lemma qExpansion_finset_prod {ι : Type*} (h : ℝ) (s : Finset ι) (g : ι → ℍ → ℂ)
    (hg : ∀ i ∈ s, AnalyticAt ℂ (cuspFunction h (g i)) 0) :
    AnalyticAt ℂ (cuspFunction h (∏ i ∈ s, g i)) 0 ∧
      qExpansion h (∏ i ∈ s, g i) = ∏ i ∈ s, qExpansion h (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    have hcusp1 : cuspFunction h (1 : ℍ → ℂ) = 1 := by
      ext q
      rcases eq_or_ne q 0 with rfl | hq
      · simpa [cuspFunction, Function.Periodic.cuspFunction] using!
          (tendsto_const_nhds (x := (1 : ℂ))).limUnder_eq
      · simp [cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero h _ hq]
    exact ⟨hcusp1 ▸ analyticAt_const, UpperHalfPlane.qExpansion_one h⟩
  | insert i t hi ih =>
    have ha_i := hg i (Finset.mem_insert_self i t)
    obtain ⟨ha_t, hq_t⟩ := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hcmul := UpperHalfPlane.cuspFunction_mul (h := h) ha_i.continuousAt ha_t.continuousAt
    exact ⟨hcmul ▸ (ha_i.mul ha_t),
      (UpperHalfPlane.qExpansion_mul ha_i ha_t).trans (by rw [hq_t])⟩

lemma qExpansion_finset_sum {ι : Type*} (h : ℝ) (s : Finset ι) (g : ι → ℍ → ℂ)
    (hg : ∀ i ∈ s, AnalyticAt ℂ (cuspFunction h (g i)) 0) :
    AnalyticAt ℂ (cuspFunction h (∑ i ∈ s, g i)) 0 ∧
      qExpansion h (∑ i ∈ s, g i) = ∑ i ∈ s, qExpansion h (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have hcusp0 : cuspFunction h (0 : ℍ → ℂ) = 0 := by
      ext q
      rcases eq_or_ne q 0 with rfl | hq
      · simpa [cuspFunction, Function.Periodic.cuspFunction] using!
          ((tendsto_const_nhds (x := (0 : ℂ))).mono_left nhdsWithin_le_nhds).limUnder_eq
      · simp [cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero h _ hq]
    exact ⟨hcusp0 ▸ analyticAt_const, UpperHalfPlane.qExpansion_zero h⟩
  | insert i t hi ih =>
    have ha_i := hg i (Finset.mem_insert_self i t)
    obtain ⟨ha_t, hq_t⟩ := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hcadd := UpperHalfPlane.cuspFunction_add (h := h) ha_i.continuousAt ha_t.continuousAt
    exact ⟨hcadd ▸ (ha_i.add ha_t),
      (UpperHalfPlane.qExpansion_add ha_i ha_t).trans (by rw [hq_t])⟩

abbrev Ap (p : ℕ) := AddMonoidAlgebra ℤ (ZMod p)

noncomputable def F_alg (p : ℕ) (hp : p.Prime) : Option (ZMod p) → PowerSeries (Ap p)
  | none =>
      PowerSeries.C (AddMonoidAlgebra.single 0 ((p : ℤ) ^ 12)) *
        ((PowerSeries.mk τℤ).map AddMonoidAlgebra.singleZeroRingHom).expand (p ^ 2)
          (pow_ne_zero 2 hp.ne_zero)
  | some b =>
      PowerSeries.mk fun N => AddMonoidAlgebra.single (b * (N : ZMod p)) (τℤ N)

noncomputable def ζMulHom (p : ℕ) (hp : p.Prime) [Fact p.Prime] : Multiplicative (ZMod p) →* ℂ where
  toFun x := ζ_p p ^ (Multiplicative.toAdd x).val
  map_one' := by
    change ζ_p p ^ (0 : ZMod p).val = 1
    simp
  map_mul' x y := by
    change ζ_p p ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
      ζ_p p ^ (Multiplicative.toAdd x).val * ζ_p p ^ (Multiplicative.toAdd y).val
    rw [ZMod.val_add, ζ_p_pow_mod hp, pow_add]

noncomputable def evalζ (p : ℕ) (hp : p.Prime) [Fact p.Prime] : Ap p →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom ℂ) (ζMulHom p hp) (fun _ _ => Commute.all _ _)

lemma evalζ_single (p : ℕ) (hp : p.Prime) [Fact p.Prime] (k : ZMod p) (c : ℤ) :
    evalζ p hp (AddMonoidAlgebra.single k c) = (c : ℂ) * ζ_p p ^ k.val := by
  unfold evalζ
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  rfl

lemma F_alg_map_evalζ (p : ℕ) (hp : p.Prime) [Fact p.Prime] (i : Option (ZMod p)) :
    (F_alg p hp i).map (evalζ p hp) = qExpansion (p : ℝ) (f_p p hp i) := by
  rw [qExpansion_p_f_p p hp i]
  ext N
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  rcases i with _ | b
  · simp only [F_alg, coeffFp, PowerSeries.coeff_C_mul, PowerSeries.coeff_expand, map_mul]
    split_ifs with hdvd
    · rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, evalζ_single]
      have hs0 : AddMonoidAlgebra.singleZeroRingHom (τℤ (N / p ^ 2)) =
          (AddMonoidAlgebra.single (0 : ZMod p) (τℤ (N / p ^ 2)) : Ap p) := rfl
      rw [hs0, evalζ_single]
      simp
    · simp
  · simp only [F_alg, coeffFp, PowerSeries.coeff_mk, evalζ_single]
    congr 1
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod, ζ_p_pow_mod hp]

def mulAddEquiv {p : ℕ} [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : ZMod p ≃+ ZMod p where
  toFun x := a * x
  invFun x := a⁻¹ * x
  left_inv x := inv_mul_cancel_left₀ ha x
  right_inv x := mul_inv_cancel_left₀ ha x
  map_add' x y := mul_add a x y

noncomputable def galAut {p : ℕ} [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) : Ap p →+* Ap p :=
  (AddMonoidAlgebra.domCongr ℤ ℤ (mulAddEquiv a ha)).toRingHom

lemma F_alg_map_galAut (p : ℕ) (hp : p.Prime) [Fact p.Prime]
    (a : ZMod p) (ha : a ≠ 0) (i : Option (ZMod p)) :
    (F_alg p hp i).map (galAut a ha) =
      F_alg p hp (Equiv.optionCongr (mulAddEquiv a ha).toEquiv i) := by
  have hsingle : ∀ (k : ZMod p) (c : ℤ),
      galAut a ha (AddMonoidAlgebra.single k c) = AddMonoidAlgebra.single (a * k) c := by
    intro k c
    exact AddMonoidAlgebra.domCongr_single (R := ℤ) (A := ℤ) (mulAddEquiv a ha) k c
  ext N
  rw [PowerSeries.coeff_map]
  rcases i with _ | b
  · simp only [F_alg, Equiv.optionCongr_apply, Option.map_none, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_expand, map_mul]
    split_ifs with hdvd
    · rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hsingle]
      have hs0 : AddMonoidAlgebra.singleZeroRingHom (τℤ (N / p ^ 2)) =
          (AddMonoidAlgebra.single (0 : ZMod p) (τℤ (N / p ^ 2)) : Ap p) := rfl
      rw [hs0, hsingle, mul_zero]
    · simp
  · simp only [F_alg, Equiv.optionCongr_apply, Option.map_some, PowerSeries.coeff_mk, hsingle]
    have hma : (mulAddEquiv a ha).toEquiv b = a * b := rfl
    rw [hma, mul_assoc]

lemma evalζ_int_of_const_nonzero {p : ℕ} (hp : p.Prime) [Fact p.Prime] (x : Ap p)
    (hx : ∀ a : ZMod p, a ≠ 0 → x.coeff a = x.coeff 1) :
    evalζ p hp x = ((x.coeff 0 - x.coeff 1 : ℤ) : ℂ) := by
  have hx_sum : x = ∑ k : ZMod p, AddMonoidAlgebra.single k (x.coeff k) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single x]
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  conv_lhs => rw [hx_sum]
  rw [map_sum]
  simp only [evalζ_single]
  have hdecomp : ∀ k : ZMod p,
      (x.coeff k : ℂ) * ζ_p p ^ k.val =
        (if k = 0 then ((x.coeff 0 - x.coeff 1 : ℤ) : ℂ) * ζ_p p ^ k.val else 0) +
          (x.coeff 1 : ℂ) * ζ_p p ^ k.val := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte]; push_cast; ring
    · rw [if_neg hk, zero_add, hx k hk]
  simp_rw [hdecomp]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hfirst :
      (∑ k : ZMod p, if k = 0 then ((x.coeff 0 - x.coeff 1 : ℤ) : ℂ) * ζ_p p ^ k.val else 0) =
        ((x.coeff 0 - x.coeff 1 : ℤ) : ℂ) := by
    rw [Finset.sum_ite_eq' Finset.univ 0]
    simp
  have hgeom : (∑ k : ZMod p, ζ_p p ^ k.val) = 0 := by
    have hbij : (∑ k : ZMod p, ζ_p p ^ k.val) = ∑ j ∈ Finset.range p, ζ_p p ^ j := by
      refine Finset.sum_bij (fun (k : ZMod p) _ => k.val) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_range.mpr (ZMod.val_lt k)
      · intro k₁ _ k₂ _ h; exact ZMod.val_injective p h
      · intro j hj
        exact ⟨(j : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
      · intro _ _; rfl
    rw [hbij, geom_sum_eq (ζ_p_ne_one hp), ζ_p_pow_self hp, sub_self, zero_div]
  rw [hfirst, hgeom, mul_zero, add_zero]

noncomputable def esymmAlg (p : ℕ) (hp : p.Prime) [Fact p.Prime] (r : ℕ) : PowerSeries (Ap p) :=
  ∑ s ∈ (Finset.univ : Finset (Option (ZMod p))).powersetCard r, ∏ i ∈ s, F_alg p hp i

lemma esymmAlg_gal_fixed (p : ℕ) (hp : p.Prime) [Fact p.Prime] (r : ℕ)
    (a : ZMod p) (ha : a ≠ 0) :
    (esymmAlg p hp r).map (galAut a ha) = esymmAlg p hp r := by
  let permA : Equiv.Perm (Option (ZMod p)) := Equiv.optionCongr (mulAddEquiv a ha).toEquiv
  unfold esymmAlg
  rw [map_sum]
  have hterm :
      ∀ s ∈ (Finset.univ : Finset (Option (ZMod p))).powersetCard r,
        (∏ i ∈ s, F_alg p hp i).map (galAut a ha) =
          ∏ j ∈ s.map permA.toEmbedding, F_alg p hp j := by
    intro s _
    rw [map_prod, Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ => F_alg_map_galAut p hp a ha i
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_bij (fun s _ => s.map permA.toEmbedding) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_map] at hs ⊢
    exact hs
  · intro s₁ _ s₂ _ heq
    exact Finset.map_injective permA.toEmbedding heq
  · intro t ht
    refine ⟨t.map permA.symm.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_map] at ht ⊢
      exact ht
    · ext x; simp
  · intro _ _; rfl

lemma E_symm_integral (p : ℕ) (hp : p.Prime) [Fact p.Prime] (r : ℕ) :
    ∃ Gℤ : PowerSeries ℤ, Gℤ.map (Int.castRingHom ℂ) = qExpansion 1 (E_symm p hp r) := by
  have hqp_eq :
      qExpansion (p : ℝ) (E_symm p hp r) = (esymmAlg p hp r).map (evalζ p hp) := by
    change qExpansion (p : ℝ) (esymmFun p hp r) = _
    unfold esymmFun esymmAlg
    have hsum := (qExpansion_finset_sum (p : ℝ)
      ((Finset.univ : Finset (Option (ZMod p))).powersetCard r)
      (fun s => ∏ i ∈ s, f_p p hp i)
      (fun s _ => (qExpansion_finset_prod (p : ℝ) s (f_p p hp)
        (fun i _ => f_p_analyticAt_cusp p hp i)).1)).2
    rw [hsum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [(qExpansion_finset_prod (p : ℝ) s (f_p p hp)
      (fun i _ => f_p_analyticAt_cusp p hp i)).2, map_prod]
    exact Finset.prod_congr rfl fun i _ => (F_alg_map_evalζ p hp i).symm
  let zCoeff : ℕ → ℤ := fun m =>
    let x := (esymmAlg p hp r).coeff (p * m)
    x.coeff 0 - x.coeff 1
  refine ⟨PowerSeries.mk zCoeff, ?_⟩
  ext m
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  simp only [eq_intCast]
  have hexp := congrArg (PowerSeries.coeff (p * m)) (qExpansion_p_levelOne p hp (E_symm p hp r))
  rw [PowerSeries.coeff_expand_mul] at hexp
  rw [← hexp, hqp_eq, PowerSeries.coeff_map]
  symm
  refine evalζ_int_of_const_nonzero hp ((esymmAlg p hp r).coeff (p * m)) ?_
  intro a ha
  have hfix := congrArg (PowerSeries.coeff (p * m)) (esymmAlg_gal_fixed p hp r a ha)
  rw [PowerSeries.coeff_map] at hfix
  have hca := congrArg (fun y : Ap p => y.coeff a) hfix
  change (AddMonoidAlgebra.domCongr ℤ ℤ (mulAddEquiv a ha)
    ((esymmAlg p hp r).coeff (p * m))).coeff a = _ at hca
  rw [AddMonoidAlgebra.coeff_domCongr] at hca
  have hsymm : (mulAddEquiv a ha).symm a = 1 := by
    change a⁻¹ * a = 1
    exact inv_mul_cancel₀ ha
  rw [hsymm] at hca
  exact hca.symm

/-! ### Section 5: Vieta expansion and monic equation for `J.expand p` -/

lemma prod_sub_eq_sum_powersetCard {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (a : ι → R) (x : R) :
    ∏ i ∈ s, (x - a i) =
      ∑ r ∈ Finset.range (s.card + 1),
        (-1 : R) ^ r * (∑ t ∈ s.powersetCard r, ∏ i ∈ t, a i) * x ^ (s.card - r) := by
  have hconv : (∏ i ∈ s, (x - a i)) = ∏ i ∈ s, ((-a i) + x) :=
    Finset.prod_congr rfl fun i _ => by ring
  rw [hconv, Finset.prod_add, Finset.sum_powerset]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨ht_sub, ht_card⟩ := Finset.mem_powersetCard.mp ht
  have hsdiff : (s \ t).card = s.card - r := by
    rw [Finset.card_sdiff_of_subset ht_sub, ht_card]
  have hneg : (∏ i ∈ t, -a i) = (-1 : R) ^ r * ∏ i ∈ t, a i := by
    rw [Finset.prod_neg, ht_card]
  have hconst : (∏ _i ∈ s \ t, x) = x ^ (s.card - r) := by
    rw [Finset.prod_const, hsdiff]
  rw [hneg, hconst, mul_assoc]

end NicolasSerreModEq

namespace NicolasSerreNilpotence

/-! ### Section A1: Base-4 code `(n3, n5, hk)` with opaque definitions + computable fuel mirrors -/

def codeAFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, m => 2 * codeAFuel fuel (m / 4) + m % 2

def codeBFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, m => 2 * codeBFuel fuel (m / 4) + (m / 2) % 2

lemma codeAFuel_stable : ∀ (m f1 f2 : ℕ), m ≤ f1 → m ≤ f2 →
    codeAFuel f1 m = codeAFuel f2 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro f1 f2 hf1 hf2
    rcases m with _ | m
    · rcases f1 with _ | f1 <;> rcases f2 with _ | f2 <;> rfl
    · rcases f1 with _ | f1; · omega
      rcases f2 with _ | f2; · omega
      simp only [codeAFuel]
      rw [ih ((m + 1) / 4) (by omega) f1 f2 (by omega) (by omega)]

lemma codeBFuel_stable : ∀ (m f1 f2 : ℕ), m ≤ f1 → m ≤ f2 →
    codeBFuel f1 m = codeBFuel f2 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro f1 f2 hf1 hf2
    rcases m with _ | m
    · rcases f1 with _ | f1 <;> rcases f2 with _ | f2 <;> rfl
    · rcases f1 with _ | f1; · omega
      rcases f2 with _ | f2; · omega
      simp only [codeBFuel]
      rw [ih ((m + 1) / 4) (by omega) f1 f2 (by omega) (by omega)]

def codeADec (m : ℕ) : ℕ := codeAFuel m m
def codeBDec (m : ℕ) : ℕ := codeBFuel m m
def codeHDec (m : ℕ) : ℕ := codeADec m + codeBDec m

noncomputable def codeA (m : ℕ) : ℕ :=
  Classical.choose (⟨codeADec m, rfl⟩ : ∃ v : ℕ, v = codeADec m)

noncomputable def codeB (m : ℕ) : ℕ :=
  Classical.choose (⟨codeBDec m, rfl⟩ : ∃ v : ℕ, v = codeBDec m)

noncomputable def codeH (m : ℕ) : ℕ := codeA m + codeB m

lemma codeA_dec (m : ℕ) : codeA m = codeADec m :=
  Classical.choose_spec (⟨codeADec m, rfl⟩ : ∃ v : ℕ, v = codeADec m)

lemma codeB_dec (m : ℕ) : codeB m = codeBDec m :=
  Classical.choose_spec (⟨codeBDec m, rfl⟩ : ∃ v : ℕ, v = codeBDec m)

lemma codeH_dec (m : ℕ) : codeH m = codeHDec m := by
  unfold codeH codeHDec; rw [codeA_dec, codeB_dec]

lemma codeA_eq (m : ℕ) : codeA m = 2 * codeA (m / 4) + m % 2 := by
  rw [codeA_dec m, codeA_dec (m / 4)]
  rcases m with _ | m
  · rfl
  · unfold codeADec
    conv_lhs => simp only [codeAFuel]
    rw [codeAFuel_stable ((m + 1) / 4) m ((m + 1) / 4) (by omega) (le_refl _)]

lemma codeB_eq (m : ℕ) : codeB m = 2 * codeB (m / 4) + (m / 2) % 2 := by
  rw [codeB_dec m, codeB_dec (m / 4)]
  rcases m with _ | m
  · rfl
  · unfold codeBDec
    conv_lhs => simp only [codeBFuel]
    rw [codeBFuel_stable ((m + 1) / 4) m ((m + 1) / 4) (by omega) (le_refl _)]

lemma codeH_eq (m : ℕ) : codeH m = 2 * codeH (m / 4) + m % 2 + (m / 2) % 2 := by
  unfold codeH
  rw [codeA_eq, codeB_eq]
  omega

lemma code_four_mul_add (x c : ℕ) (hc : c < 4) :
    codeA (4 * x + c) = 2 * codeA x + c % 2 ∧
      codeB (4 * x + c) = 2 * codeB x + c / 2 ∧
      codeH (4 * x + c) = 2 * codeH x + c % 2 + c / 2 := by
  have hd : (4 * x + c) / 4 = x := by omega
  have hm1 : (4 * x + c) % 2 = c % 2 := by omega
  have hm2 : ((4 * x + c) / 2) % 2 = c / 2 := by omega
  rw [codeA_eq, codeB_eq, codeH_eq, hd, hm1, hm2]
  exact ⟨rfl, rfl, rfl⟩

lemma code_four_mul (x : ℕ) :
    codeA (4 * x) = 2 * codeA x ∧ codeB (4 * x) = 2 * codeB x ∧ codeH (4 * x) = 2 * codeH x := by
  simpa using code_four_mul_add x 0 (by decide)

lemma code_mul2 : ∀ m : ℕ,
    codeA (2 * m) = 2 * codeB m ∧
      codeB (2 * m) = codeA m ∧
      codeA (2 * m + 1) = 2 * codeB m + 1 ∧
      codeB (2 * m + 1) = codeA m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | m
    · simp only [codeA_dec, codeB_dec]; decide
    · set n := m + 1
      set q := n / 2
      have h1 : (2 * n) / 4 = q := by omega
      have h2 : (2 * n) % 2 = 0 := by omega
      have h3 : ((2 * n) / 2) % 2 = n % 2 := by omega
      have h4 : (2 * n + 1) / 4 = q := by omega
      have h5 : (2 * n + 1) % 2 = 1 := by omega
      have h6 : ((2 * n + 1) / 2) % 2 = n % 2 := by omega
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih q (by omega)
      rw [codeA_eq (2 * n), codeB_eq (2 * n), codeA_eq (2 * n + 1), codeB_eq (2 * n + 1),
        h1, h2, h3, h4, h5, h6]
      rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
      · have heq : n = 2 * q := by omega
        have hcA : codeA n = 2 * codeB q := by rw [heq, ih1]
        have hcB : codeB n = codeA q := by rw [heq, ih2]
        rw [hcA, hcB]; omega
      · have heq : n = 2 * q + 1 := by omega
        have hcA : codeA n = 2 * codeB q + 1 := by rw [heq, ih3]
        have hcB : codeB n = codeA q := by rw [heq, ih4]
        rw [hcA, hcB]; omega

def mInvFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, a, b =>
      if a + b = 0 then 0
      else 4 * mInvFuel fuel (a / 2) (b / 2) + a % 2 + 2 * (b % 2)

lemma mInvFuel_stable : ∀ (s a b f1 f2 : ℕ), a + b = s → s ≤ f1 → s ≤ f2 →
    mInvFuel f1 a b = mInvFuel f2 a b := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b f1 f2 hs hf1 hf2
    by_cases h0 : a + b = 0
    · rcases f1 with _ | f1 <;> rcases f2 with _ | f2 <;> simp [mInvFuel, h0]
    · rcases f1 with _ | f1; · omega
      rcases f2 with _ | f2; · omega
      simp only [mInvFuel, h0, ↓reduceIte]
      rw [ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) f1 f2 rfl (by omega) (by omega)]

def mInvDec (a b : ℕ) : ℕ := mInvFuel (a + b) a b

noncomputable def mInv (a b : ℕ) : ℕ :=
  Classical.choose (⟨mInvDec a b, rfl⟩ : ∃ v : ℕ, v = mInvDec a b)

lemma mInv_dec (a b : ℕ) : mInv a b = mInvDec a b :=
  Classical.choose_spec (⟨mInvDec a b, rfl⟩ : ∃ v : ℕ, v = mInvDec a b)

lemma mInv_eq (a b : ℕ) :
    mInv a b = if a + b = 0 then 0 else 4 * mInv (a / 2) (b / 2) + a % 2 + 2 * (b % 2) := by
  rw [mInv_dec a b, mInv_dec (a / 2) (b / 2)]
  by_cases h0 : a + b = 0
  · rw [if_pos h0]; unfold mInvDec; rw [h0]; rfl
  · rw [if_neg h0]
    obtain ⟨k, hk⟩ : ∃ k, a + b = k + 1 := ⟨a + b - 1, by omega⟩
    unfold mInvDec
    conv_lhs => rw [hk]; simp only [mInvFuel, ← hk, h0, ↓reduceIte]
    rw [mInvFuel_stable (a / 2 + b / 2) (a / 2) (b / 2) k (a / 2 + b / 2) rfl (by omega) (le_refl _)]

lemma code_mInv : ∀ s : ℕ, ∀ a b : ℕ, a + b = s →
    codeA (mInv a b) = a ∧ codeB (mInv a b) = b := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b hs
    rw [mInv_eq]
    by_cases h0 : a + b = 0
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      simp only [codeA_dec, codeB_dec]; decide
    · rw [if_neg h0]
      obtain ⟨ha, hb⟩ := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      set u := mInv (a / 2) (b / 2)
      have hd1 : (4 * u + a % 2 + 2 * (b % 2)) / 4 = u := by omega
      have hd2 : (4 * u + a % 2 + 2 * (b % 2)) % 2 = a % 2 := by omega
      have hd3 : ((4 * u + a % 2 + 2 * (b % 2)) / 2) % 2 = b % 2 := by omega
      rw [codeA_eq, codeB_eq, hd1, hd2, hd3, ha, hb]
      omega

lemma mInv_code : ∀ m : ℕ, mInv (codeA m) (codeB m) = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | m
    · simp only [mInv_dec, codeA_dec, codeB_dec]; decide
    · set n := m + 1
      rw [mInv_eq, codeA_eq n, codeB_eq n]
      by_cases h0 : 2 * codeA (n / 4) + n % 2 + (2 * codeB (n / 4) + n / 2 % 2) = 0
      · have hn4 : n / 4 = 0 := by
          by_contra hne
          have hsub := ih (n / 4) (by omega)
          have hsum0 : codeA (n / 4) + codeB (n / 4) = 0 := by omega
          have hm0 : mInv (codeA (n / 4)) (codeB (n / 4)) = 0 := by rw [mInv_eq]; simp [hsum0]
          omega
        rw [if_pos h0]; omega
      · rw [if_neg h0]
        have ha2 : (2 * codeA (n / 4) + n % 2) / 2 = codeA (n / 4) := by omega
        have hb2 : (2 * codeB (n / 4) + n / 2 % 2) / 2 = codeB (n / 4) := by omega
        have ham : (2 * codeA (n / 4) + n % 2) % 2 = n % 2 := by omega
        have hbm : (2 * codeB (n / 4) + n / 2 % 2) % 2 = n / 2 % 2 := by omega
        rw [ha2, hb2, ham, hbm, ih (n / 4) (by omega)]
        omega

noncomputable def n3 (k : ℕ) : ℕ := codeA (k / 2)
noncomputable def n5 (k : ℕ) : ℕ := codeB (k / 2)
noncomputable def hk (k : ℕ) : ℕ := codeH (k / 2)

def n3Dec (k : ℕ) : ℕ := codeADec (k / 2)
def n5Dec (k : ℕ) : ℕ := codeBDec (k / 2)
def hkDec (k : ℕ) : ℕ := codeHDec (k / 2)

lemma n3_dec (k : ℕ) : n3 k = n3Dec k := codeA_dec (k / 2)
lemma n5_dec (k : ℕ) : n5 k = n5Dec k := codeB_dec (k / 2)
lemma hk_dec (k : ℕ) : hk k = hkDec k := codeH_dec (k / 2)

lemma hk_eq_n3_add_n5 (k : ℕ) : hk k = n3 k + n5 k := rfl

lemma hk_mod2_eq (k : ℕ) : hk k % 2 = ((k / 2) % 2 + (k / 4) % 2) % 2 := by
  unfold hk
  rw [codeH_eq (k / 2)]
  have hd : k / 2 / 2 = k / 4 := by omega
  rw [hd]
  omega

lemma code_same_parity_inj {k l : ℕ} (hp : k % 2 = l % 2)
    (h3 : n3 k = n3 l) (h5 : n5 k = n5 l) : k = l := by
  have hdiv : k / 2 = l / 2 := by
    rw [← mInv_code (k / 2), ← mInv_code (l / 2)]
    exact congrArg₂ mInv h3 h5
  omega

noncomputable def kOfCode (par a b : ℕ) : ℕ :=
  Classical.choose (⟨2 * mInv a b + par % 2, rfl⟩ : ∃ v : ℕ, v = 2 * mInv a b + par % 2)

lemma kOfCode_eq (par a b : ℕ) : kOfCode par a b = 2 * mInv a b + par % 2 :=
  Classical.choose_spec (⟨2 * mInv a b + par % 2, rfl⟩ : ∃ v : ℕ, v = 2 * mInv a b + par % 2)

lemma kOfCode_spec (par a b : ℕ) :
    kOfCode par a b % 2 = par % 2 ∧
      n3 (kOfCode par a b) = a ∧
      n5 (kOfCode par a b) = b ∧
      hk (kOfCode par a b) = a + b := by
  obtain ⟨ha, hb⟩ := code_mInv (a + b) a b rfl
  have hd : kOfCode par a b / 2 = mInv a b := by rw [kOfCode_eq]; omega
  refine ⟨by rw [kOfCode_eq]; omega, ?_, ?_, ?_⟩
  · unfold n3; rw [hd, ha]
  · unfold n5; rw [hd, hb]
  · unfold hk codeH; rw [hd, ha, hb]

def domLt (k l : ℕ) : Prop :=
  hk k < hk l ∨ (hk k = hk l ∧ n5 k < n5 l)

def domLe (k l : ℕ) : Prop :=
  domLt k l ∨ k = l

lemma domLt_irrefl (k : ℕ) : ¬domLt k k := by
  unfold domLt; omega

lemma domLt_trans {a b c : ℕ} (h1 : domLt a b) (h2 : domLt b c) : domLt a c := by
  unfold domLt at *; omega

lemma domLe_trans {a b c : ℕ} (h1 : domLe a b) (h2 : domLe b c) : domLe a c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (domLt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

lemma domLt_of_domLe_of_domLt {a b c : ℕ} (h1 : domLe a b) (h2 : domLt b c) : domLt a c := by
  rcases h1 with h1 | rfl
  · exact domLt_trans h1 h2
  · exact h2

lemma domLt_trichotomy {k l : ℕ} (hp : k % 2 = l % 2) :
    domLt k l ∨ k = l ∨ domLt l k := by
  rcases lt_trichotomy (hk k) (hk l) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy (n5 k) (n5 l) with h5lt | h5eq | h5gt
    · exact Or.inl (Or.inr ⟨heq, h5lt⟩)
    · have h3eq : n3 k = n3 l := by
        have hk1 := hk_eq_n3_add_n5 k
        have hk2 := hk_eq_n3_add_n5 l
        omega
      exact Or.inr (Or.inl (code_same_parity_inj hp h3eq h5eq))
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h5gt⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-! ### Section A2: Base-4 subadditivity (`code_add_props`) -/

set_option maxHeartbeats 400000 in
lemma code_add_props :
    ∀ s : ℕ, ∀ x y : ℕ, x + y = s →
      (codeH (x + y) ≤ codeH x + codeH y ∧
        (codeH (x + y) = codeH x + codeH y → codeB (x + y) ≤ codeB x + codeB y)) ∧
      (codeH (x + y + 1) ≤ codeH x + codeH y + 1 ∧
        (codeH (x + y + 1) = codeH x + codeH y + 1 →
          x % 2 = 0 ∧ y % 2 = 0 ∧ codeB (x + y + 1) ≤ codeB x + codeB y)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro x y hs
    by_cases hs0 : s = 0
    · subst hs0
      have hx0 : x = 0 := by omega
      have hy0 : y = 0 := by omega
      subst hx0; subst hy0
      simp only [codeH_dec, codeB_dec]; decide
    · set x' := x / 4
      set y' := y / 4
      set r1 := x % 4
      set r2 := y % 4
      have hr1 : r1 < 4 := Nat.mod_lt x (by decide)
      have hr2 : r2 < 4 := Nat.mod_lt y (by decide)
      have hx_eq : x = 4 * x' + r1 := (Nat.div_add_mod x 4).symm
      have hy_eq : y = 4 * y' + r2 := (Nat.div_add_mod y 4).symm
      have hlt : x' + y' < s := by omega
      obtain ⟨⟨ih0_h, ih0_b⟩, ⟨ih1_h, ih1_b⟩⟩ := ih (x' + y') hlt x' y' rfl
      rw [codeH_eq x, codeB_eq x, codeH_eq y, codeB_eq y]
      have hdx : x / 4 = x' := rfl
      have hdy : y / 4 = y' := rfl
      rw [hdx, hdy]
      set q0 := (r1 + r2) / 4
      set s0 := (r1 + r2) % 4
      have hxy0 : x + y = 4 * (x' + y' + q0) + s0 := by omega
      set q1 := (r1 + r2 + 1) / 4
      set s1 := (r1 + r2 + 1) % 4
      have hxy1 : x + y + 1 = 4 * (x' + y' + q1) + s1 := by omega
      rw [hxy1, hxy0, codeH_eq (4 * (x' + y' + q0) + s0), codeB_eq (4 * (x' + y' + q0) + s0),
        codeH_eq (4 * (x' + y' + q1) + s1), codeB_eq (4 * (x' + y' + q1) + s1)]
      have hd0 : (4 * (x' + y' + q0) + s0) / 4 = x' + y' + q0 := by omega
      have hd1 : (4 * (x' + y' + q1) + s1) / 4 = x' + y' + q1 := by omega
      have hm0a : (4 * (x' + y' + q0) + s0) % 2 = s0 % 2 := by omega
      have hm0b : ((4 * (x' + y' + q0) + s0) / 2) % 2 = (s0 / 2) % 2 := by omega
      have hm1a : (4 * (x' + y' + q1) + s1) % 2 = s1 % 2 := by omega
      have hm1b : ((4 * (x' + y' + q1) + s1) / 2) % 2 = (s1 / 2) % 2 := by omega
      have hxm : x % 2 = r1 % 2 ∧ (x / 2) % 2 = (r1 / 2) % 2 := by omega
      have hym : y % 2 = r2 % 2 ∧ (y / 2) % 2 = (r2 / 2) % 2 := by omega
      rw [hd0, hd1, hm0a, hm0b, hm1a, hm1b, hxm.1, hxm.2, hym.1, hym.2]
      have hq0_cases : q0 = 0 ∨ q0 = 1 := by omega
      have hq1_cases : q1 = 0 ∨ q1 = 1 := by omega
      rcases hq0_cases with hq0 | hq0 <;> rcases hq1_cases with hq1 | hq1
      · simp only [hq0, hq1, add_zero]
        have hs0_eq : s0 = r1 + r2 := by omega
        have hs1_eq : s1 = r1 + r2 + 1 := by omega
        rw [hs0_eq, hs1_eq]
        interval_cases r1 <;> interval_cases r2 <;> omega
      · simp only [hq0, hq1, add_zero]
        have hs0_eq : s0 = r1 + r2 := by omega
        have hs1_eq : s1 = r1 + r2 + 1 - 4 := by omega
        rw [hs0_eq, hs1_eq]
        interval_cases r1 <;> interval_cases r2 <;> omega
      · omega
      · simp only [hq0, hq1]
        have hs0_eq : s0 = r1 + r2 - 4 := by omega
        have hs1_eq : s1 = r1 + r2 + 1 - 4 := by omega
        rw [hs0_eq, hs1_eq]
        interval_cases r1 <;> interval_cases r2 <;> omega

lemma hk_add_not_both_odd {k l : ℕ} (h : k % 2 = 0 ∨ l % 2 = 0) :
    hk (k + l) ≤ hk k + hk l ∧
      (hk (k + l) = hk k + hk l → n5 (k + l) ≤ n5 k + n5 l) := by
  have hdiv : (k + l) / 2 = k / 2 + l / 2 := by omega
  unfold hk n5
  rw [hdiv]
  exact (code_add_props (k / 2 + l / 2) (k / 2) (l / 2) rfl).1

lemma hk_add_both_odd {k l : ℕ} (hk1 : k % 2 = 1) (hl1 : l % 2 = 1) :
    hk (k + l) ≤ hk k + hk l + 1 ∧
      (hk (k + l) = hk k + hk l + 1 →
        k % 4 = 1 ∧ l % 4 = 1 ∧ n5 (k + l) ≤ n5 k + n5 l) := by
  have hdiv : (k + l) / 2 = k / 2 + l / 2 + 1 := by omega
  unfold hk n5
  rw [hdiv]
  obtain ⟨hle, heq⟩ := (code_add_props (k / 2 + l / 2) (k / 2) (l / 2) rfl).2
  refine ⟨hle, fun h => ?_⟩
  obtain ⟨hx2, hy2, hb⟩ := heq h
  exact ⟨by omega, by omega, hb⟩

lemma hk_shifts (k : ℕ) :
    (k % 2 = 0 → n3 (k + 1) = n3 k ∧ n5 (k + 1) = n5 k ∧ hk (k + 1) = hk k) ∧
    (k % 2 = 1 → hk (k + 1) ≤ hk k + 1) ∧
    (k % 4 = 1 → n3 (k + 1) = n3 k + 1 ∧ n5 (k + 1) = n5 k ∧ hk (k + 1) = hk k + 1) ∧
    (k % 4 < 2 → n3 (k + 2) = n3 k + 1 ∧ n5 (k + 2) = n5 k ∧ hk (k + 2) = hk k + 1) ∧
    (2 ≤ k % 4 → hk (k + 2) ≤ hk k) ∧
    hk (k + 3) ≤ hk k + 1 ∧
    hk (k + 4) ≤ hk k + 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    have hd : (k + 1) / 2 = k / 2 := by omega
    simp [n3, n5, hk, hd]
  · intro ho
    have h := (hk_add_both_odd ho (show 1 % 2 = 1 by decide)).1
    have h1 : hk 1 = 0 := by rw [hk_dec]; decide
    omega
  · intro hm4
    have hd1 : (k + 1) / 2 = k / 2 + 1 := by omega
    have hd4 : (k / 2 + 1) / 4 = (k / 2) / 4 := by omega
    have hm1 : (k / 2) % 2 = 0 := by omega
    have hm2 : (k / 2 + 1) % 2 = 1 := by omega
    have hm3 : ((k / 2 + 1) / 2) % 2 = ((k / 2) / 2) % 2 := by omega
    unfold n3 n5 hk codeH
    rw [hd1, codeA_eq (k / 2 + 1), codeB_eq (k / 2 + 1), codeA_eq (k / 2), codeB_eq (k / 2),
      hd4, hm1, hm2, hm3]
    omega
  · intro hm4
    have hd1 : (k + 2) / 2 = k / 2 + 1 := by omega
    have hd4 : (k / 2 + 1) / 4 = (k / 2) / 4 := by omega
    have hm1 : (k / 2) % 2 = 0 := by omega
    have hm2 : (k / 2 + 1) % 2 = 1 := by omega
    have hm3 : ((k / 2 + 1) / 2) % 2 = ((k / 2) / 2) % 2 := by omega
    unfold n3 n5 hk codeH
    rw [hd1, codeA_eq (k / 2 + 1), codeB_eq (k / 2 + 1), codeA_eq (k / 2), codeB_eq (k / 2),
      hd4, hm1, hm2, hm3]
    omega
  · intro hm4
    have hd1 : (k + 2) / 2 = k / 2 + 1 := by omega
    unfold hk
    rw [hd1]
    set m := k / 2
    by_cases hm_mod4 : m % 4 = 1
    · have hd4 : (m + 1) / 4 = m / 4 := by omega
      rw [codeH_eq (m + 1), codeH_eq m, hd4]
      omega
    · have hm3 : m % 4 = 3 := by omega
      have hd4 : (m + 1) / 4 = m / 4 + 1 := by omega
      have hc0 : codeH 0 = 0 := by rw [codeH_dec]; decide
      have hsub := (code_add_props (m / 4) (m / 4) 0 rfl).2.1
      rw [add_zero, hc0, add_zero] at hsub
      rw [codeH_eq (m + 1), codeH_eq m, hd4]
      omega
  · rcases Nat.mod_two_eq_zero_or_one k with he | ho
    · have h := (hk_add_not_both_odd (k := k) (l := 3) (Or.inl he)).1
      have h3 : hk 3 = 1 := by rw [hk_dec]; decide
      omega
    · have hd : (k + 3) / 2 = k / 2 + 2 := by omega
      unfold hk
      rw [hd]
      have hsub := (code_add_props (k / 2 + 2) (k / 2) 2 rfl).1.1
      have hc2 : codeH 2 = 1 := by rw [codeH_dec]; decide
      omega
  · have h := (hk_add_not_both_odd (k := k) (l := 4) (Or.inr (by decide))).1
    have h4 : hk 4 = 1 := by rw [hk_dec]; decide
    omega

lemma hk_add4_no_bit2 {k : ℕ} (h : (k / 2) % 4 < 2) :
    n3 (k + 4) = n3 k ∧ n5 (k + 4) = n5 k + 1 ∧ hk (k + 4) = hk k + 1 := by
  have hd1 : (k + 4) / 2 = k / 2 + 2 := by omega
  have hd4 : (k / 2 + 2) / 4 = (k / 2) / 4 := by omega
  have hm1 : (k / 2 + 2) % 2 = (k / 2) % 2 := by omega
  have hm2 : ((k / 2) / 2) % 2 = 0 := by omega
  have hm3 : ((k / 2 + 2) / 2) % 2 = 1 := by omega
  unfold n3 n5 hk codeH
  rw [hd1, codeA_eq (k / 2 + 2), codeB_eq (k / 2 + 2), codeA_eq (k / 2), codeB_eq (k / 2),
    hd4, hm1, hm2, hm3]
  omega

lemma hk_add4_with_bit2 {k : ℕ} (h : 2 ≤ (k / 2) % 4) (heq : hk (k + 4) = hk k + 1) :
    n5 (k + 4) < n5 k := by
  have hd1 : (k + 4) / 2 = k / 2 + 2 := by omega
  set m := k / 2
  have hd4 : (m + 2) / 4 = m / 4 + 1 := by omega
  unfold hk at heq
  unfold n5
  rw [hd1] at heq ⊢
  rw [codeH_eq (m + 2), codeH_eq m, hd4] at heq
  rw [codeB_eq (m + 2), codeB_eq m, hd4]
  obtain ⟨sub_le, sub_eq⟩ := (code_add_props (m / 4) (m / 4) 0 rfl).2
  have hcH0 : codeH 0 = 0 := by rw [codeH_dec]; decide
  have hcB0 : codeB 0 = 0 := by rw [codeB_dec]; decide
  rw [add_zero, hcH0, add_zero] at sub_le
  rw [add_zero, hcH0, hcB0, add_zero, add_zero] at sub_eq
  have hd2 : ((m + 2) / 2) % 2 = 0 ∧ (m / 2) % 2 = 1 ∧ (m + 2) % 2 = m % 2 := by omega
  rw [hd2.1, hd2.2.1, hd2.2.2] at heq
  rw [hd2.1, hd2.2.1]
  have hH : codeH (m / 4 + 1) = codeH (m / 4) + 1 := by omega
  have hb := (sub_eq hH).2.2
  omega

/-! ### Section A3: Special sequences `aSeq n`, `4^n`, `2 * 4^n` and code formulas -/

def aSeq : ℕ → ℕ
  | 0 => 0
  | n + 1 => 4 * aSeq n + 1

lemma three_mul_aSeq (n : ℕ) : 3 * aSeq n + 1 = 4 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [aSeq, pow_succ]
    omega

lemma aSeq_eq_div (n : ℕ) : aSeq n = (4 ^ n - 1) / 3 := by
  have h := three_mul_aSeq n
  omega

lemma aSeq_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ aSeq n ∧ aSeq n % 4 = 1 ∧ aSeq n < 4 ^ n := by
  rcases n with _ | n
  · omega
  · have h := three_mul_aSeq (n + 1)
    simp only [aSeq] at h ⊢
    omega

lemma code_pow4_add {n m : ℕ} (hn : 1 ≤ n) (hm : m < 4 ^ n) :
    n3 (4 ^ n + m) = n3 m ∧ n5 (4 ^ n + m) = 2 ^ (n - 1) + n5 m ∧
      hk (4 ^ n + m) = 2 ^ (n - 1) + hk m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  simp only [Nat.add_sub_cancel]
  induction k generalizing m with
  | zero =>
    simp only [n3_dec, n5_dec, hk_dec]
    interval_cases m <;> decide
  | succ k ih =>
    set u := m / 2
    have hu : u < 2 * 4 ^ (k + 1) := by
      have : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
      omega
    have hdiv : (4 ^ (k + 2) + m) / 2 = 2 * 4 ^ (k + 1) + u := by
      have : 4 ^ (k + 2) = 2 * (2 * 4 ^ (k + 1)) := by ring
      omega
    have hdiv' : (2 * 4 ^ (k + 1) + u) / 4 = 2 * 4 ^ k + u / 4 := by
      have : 2 * 4 ^ (k + 1) = 4 * (2 * 4 ^ k) := by ring
      omega
    have hm1 : (2 * 4 ^ (k + 1) + u) % 2 = u % 2 := by omega
    have hm2 : ((2 * 4 ^ (k + 1) + u) / 2) % 2 = (u / 2) % 2 := by
      have : 2 * 4 ^ (k + 1) = 4 * (2 * 4 ^ k) := by ring
      omega
    have hu4 : 2 * (u / 4) < 4 ^ (k + 1) := by omega
    obtain ⟨ih3, ih5, ihh⟩ := ih hu4
    have hprev : (4 ^ (k + 1) + 2 * (u / 4)) / 2 = 2 * 4 ^ k + u / 4 := by
      have : 4 ^ (k + 1) = 2 * (2 * 4 ^ k) := by ring
      omega
    have hu_div : 2 * (u / 4) / 2 = u / 4 := by omega
    unfold n3 at ih3 ⊢
    unfold n5 at ih5 ⊢
    unfold hk at ihh ⊢
    rw [hprev, hu_div] at ih3 ih5 ihh
    rw [hdiv, codeA_eq (2 * 4 ^ (k + 1) + u), codeB_eq (2 * 4 ^ (k + 1) + u),
      codeH_eq (2 * 4 ^ (k + 1) + u), hdiv', hm1, hm2, ih3, ih5, ihh,
      codeA_eq u, codeB_eq u, codeH_eq u]
    have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

lemma code_two_pow4_add {n m : ℕ} (hn : 1 ≤ n) (hm : m < 2 * 4 ^ n) :
    n3 (2 * 4 ^ n + m) = 2 ^ n + n3 m ∧ n5 (2 * 4 ^ n + m) = n5 m ∧
      hk (2 * 4 ^ n + m) = 2 ^ n + hk m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction k generalizing m with
  | zero =>
    simp only [n3_dec, n5_dec, hk_dec]
    interval_cases m <;> decide
  | succ k ih =>
    set u := m / 2
    have hdiv : (2 * 4 ^ (k + 2) + m) / 2 = 4 ^ (k + 2) + u := by omega
    have hdiv' : (4 ^ (k + 2) + u) / 4 = 4 ^ (k + 1) + u / 4 := by
      have : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
      omega
    have hm1 : (4 ^ (k + 2) + u) % 2 = u % 2 := by
      have : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
      omega
    have hm2 : ((4 ^ (k + 2) + u) / 2) % 2 = (u / 2) % 2 := by
      have : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
      omega
    have hu4 : 2 * (u / 4) < 2 * 4 ^ (k + 1) := by
      have : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
      omega
    obtain ⟨ih3, ih5, ihh⟩ := ih hu4
    have hprev : (2 * 4 ^ (k + 1) + 2 * (u / 4)) / 2 = 4 ^ (k + 1) + u / 4 := by omega
    have hu_div : 2 * (u / 4) / 2 = u / 4 := by omega
    unfold n3 at ih3 ⊢
    unfold n5 at ih5 ⊢
    unfold hk at ihh ⊢
    rw [hprev, hu_div] at ih3 ih5 ihh
    rw [hdiv, codeA_eq (4 ^ (k + 2) + u), codeB_eq (4 ^ (k + 2) + u),
      codeH_eq (4 ^ (k + 2) + u), hdiv', hm1, hm2, ih3, ih5, ihh,
      codeA_eq u, codeB_eq u, codeH_eq u]
    have hp2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    omega

lemma code_aSeq_props (n : ℕ) (hn : 1 ≤ n) :
    n3 (aSeq n) = 0 ∧ n5 (aSeq n) = 2 ^ (n - 1) - 1 ∧ hk (aSeq n) = 2 ^ (n - 1) - 1 ∧
      n3 (aSeq n - 1) = 0 ∧ n5 (aSeq n - 1) = 2 ^ (n - 1) - 1 ∧
      hk (aSeq n - 1) = 2 ^ (n - 1) - 1 ∧
      n3 (2 * aSeq n) = 2 ^ n - 1 ∧ n5 (2 * aSeq n) = 0 ∧ hk (2 * aSeq n) = 2 ^ n - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero =>
    simp only [n3_dec, n5_dec, hk_dec]; decide
  | succ k ih =>
    have hdiv1 : aSeq (k + 2) / 2 = 4 * (aSeq (k + 1) / 2) + 2 := by
      simp only [aSeq]; omega
    have hdiv2 : (aSeq (k + 2) - 1) / 2 = aSeq (k + 2) / 2 := by
      simp only [aSeq]; omega
    have hdiv3 : (2 * aSeq (k + 2)) / 2 = 4 * aSeq (k + 1) + 1 := by
      simp only [aSeq]; omega
    have hd_prev : (2 * aSeq (k + 1)) / 2 = aSeq (k + 1) := by omega
    unfold n3 n5 hk at ih ⊢
    rw [hd_prev] at ih
    rw [hdiv2, hdiv1, hdiv3, codeA_eq (4 * (aSeq (k + 1) / 2) + 2),
      codeB_eq (4 * (aSeq (k + 1) / 2) + 2), codeH_eq (4 * (aSeq (k + 1) / 2) + 2),
      codeA_eq (4 * aSeq (k + 1) + 1), codeB_eq (4 * aSeq (k + 1) + 1),
      codeH_eq (4 * aSeq (k + 1) + 1)]
    have hq1 : (4 * (aSeq (k + 1) / 2) + 2) / 4 = aSeq (k + 1) / 2 := by omega
    have hq2 : (4 * aSeq (k + 1) + 1) / 4 = aSeq (k + 1) := by omega
    rw [hq1, hq2]
    have hp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hp2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    have hp_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega

set_option maxHeartbeats 1200000 in
lemma aSeq_half_add : ∀ n y : ℕ, 1 ≤ n → y < 2 * 4 ^ (n - 1) →
    (codeB y = 0 →
      codeA (aSeq n / 2 + y) = codeA y ∧ codeB (aSeq n / 2 + y) = 2 ^ (n - 1) - 1 ∧
        (y % 2 = 0 →
          codeA (aSeq n / 2 + y + 1) = codeA y + 1 ∧
            codeB (aSeq n / 2 + y + 1) = 2 ^ (n - 1) - 1)) ∧
    (1 ≤ codeB y →
      (codeH (aSeq n / 2 + y) = 2 ^ (n - 1) - 1 + codeH y →
        codeB (aSeq n / 2 + y) < 2 ^ (n - 1) - 1 + codeB y) ∧
      (codeH (aSeq n / 2 + y + 1) = 2 ^ (n - 1) + codeH y →
        codeB (aSeq n / 2 + y + 1) < 2 ^ (n - 1) - 1 + codeB y)) := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ k ih =>
    rcases k with _ | k
    · intro y _ hy
      have hy2 : y < 2 := by simpa using hy
      simp only [aSeq, codeA_dec, codeB_dec, codeH_dec]
      interval_cases y <;> decide
    · intro y _ hy
      simp only [Nat.add_sub_cancel] at hy ⊢
      have hu : aSeq (k + 2) / 2 = 4 * (aSeq (k + 1) / 2) + 2 := by
        simp only [aSeq]; omega
      set u := aSeq (k + 1) / 2
      obtain ⟨y', r, hr, rfl⟩ : ∃ y' r, r < 4 ∧ y = 4 * y' + r :=
        ⟨y / 4, y % 4, Nat.mod_lt y (by decide), (Nat.div_add_mod y 4).symm⟩
      have hy_mod2 : (4 * y' + r) % 2 = r % 2 := by omega
      have hy' : y' < 2 * 4 ^ k := by
        have : 2 * 4 ^ (k + 1) = 4 * (2 * 4 ^ k) := by ring
        omega
      obtain ⟨ih0, ih1⟩ := ih y' (by omega) hy'
      simp only [Nat.add_sub_cancel] at ih0 ih1
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hp_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have hu_code := code_aSeq_props (k + 1) (by omega)
      unfold n3 n5 hk at hu_code
      simp only [Nat.add_sub_cancel] at hu_code
      have hu_b : codeB u = 2 ^ k - 1 := hu_code.2.1
      have hu_h : codeH u = 2 ^ k - 1 := hu_code.2.2.1
      clear hu_code ih hy hy'
      rw [hu, hp]
      generalize (u : ℕ) = u0 at hu_b hu_h ih0 ih1 ⊢
      generalize (2 ^ k : ℕ) = p2 at hp_pos hu_b hu_h ih0 ih1 ⊢
      clear u hu hp
      have hy_expand := code_four_mul_add y' r hr
      constructor
      · clear ih1
        intro hby0
        rw [hy_expand.2.1] at hby0
        have hby'0 : codeB y' = 0 := by omega
        have hr_lt2 : r < 2 := by omega
        obtain ⟨iha, ihb, _⟩ := ih0 hby'0
        clear ih0
        have hs0 : 4 * u0 + 2 + (4 * y' + r) = 4 * (u0 + y') + (2 + r) := by omega
        have hc0 := code_four_mul_add (u0 + y') (2 + r) (by omega)
        rw [hs0, hc0.1, hc0.2.1, hy_expand.1, iha, ihb]
        refine ⟨by interval_cases r <;> omega, by interval_cases r <;> omega, fun hy2 => ?_⟩
        rw [hy_mod2] at hy2
        have hr0 : r = 0 := by omega
        have hs1 : 4 * (u0 + y') + (2 + r) + 1 = 4 * (u0 + y') + 3 := by omega
        have hc1 := code_four_mul_add (u0 + y') 3 (by decide)
        rw [hs1, hc1.1, hc1.2.1, iha, ihb]
        omega
      · clear ih0
        intro hby1
        rw [hy_expand.2.1] at hby1 ⊢
        by_cases hr2 : 2 ≤ r
        · clear ih1
          obtain ⟨sub_le, sub_eq⟩ := (code_add_props (u0 + y') u0 y' rfl).2
          interval_cases r
          · have hs0 : 4 * u0 + 2 + (4 * y' + 2) = 4 * (u0 + y' + 1) := by omega
            have hs1 : 4 * u0 + 2 + (4 * y' + 2) + 1 = 4 * (u0 + y' + 1) + 1 := by omega
            have hc0 := code_four_mul (u0 + y' + 1)
            have hc1 := code_four_mul_add (u0 + y' + 1) 1 (by decide)
            constructor <;> intro hH
            · rw [hy_expand.2.2, hs0, hc0.2.2] at hH
              rw [hs0, hc0.2.1]
              have hb_le := (sub_eq (by omega)).2.2
              omega
            · rw [hy_expand.2.2, hs1, hc1.2.2] at hH
              rw [hs1, hc1.2.1]
              have hb_le := (sub_eq (by omega)).2.2
              omega
          · have hs0 : 4 * u0 + 2 + (4 * y' + 3) = 4 * (u0 + y' + 1) + 1 := by omega
            have hs1 : 4 * u0 + 2 + (4 * y' + 3) + 1 = 4 * (u0 + y' + 1) + 2 := by omega
            have hc0 := code_four_mul_add (u0 + y' + 1) 1 (by decide)
            have hc1 := code_four_mul_add (u0 + y' + 1) 2 (by decide)
            constructor <;> intro hH
            · rw [hy_expand.2.2, hs0, hc0.2.2] at hH
              rw [hs0, hc0.2.1]
              have hb_le := (sub_eq (by omega)).2.2
              omega
            · rw [hy_expand.2.2, hs1, hc1.2.2] at hH
              omega
        · have hby'1 : 1 ≤ codeB y' := by interval_cases r <;> omega
          obtain ⟨ihb0, _⟩ := ih1 hby'1
          clear ih1
          obtain ⟨sub0_le, _⟩ := (code_add_props (u0 + y') u0 y' rfl).1
          obtain ⟨sub1_le, _⟩ := (code_add_props (u0 + y') u0 y' rfl).2
          interval_cases r
          · have hs0 : 4 * u0 + 2 + (4 * y' + 0) = 4 * (u0 + y') + 2 := by omega
            have hs1 : 4 * u0 + 2 + (4 * y' + 0) + 1 = 4 * (u0 + y') + 3 := by omega
            have hc0 := code_four_mul_add (u0 + y') 2 (by decide)
            have hc1 := code_four_mul_add (u0 + y') 3 (by decide)
            constructor <;> intro hH
            · rw [hy_expand.2.2, hs0, hc0.2.2] at hH
              rw [hs0, hc0.2.1]
              have hlt := ihb0 (by omega)
              omega
            · rw [hy_expand.2.2, hs1, hc1.2.2] at hH
              rw [hs1, hc1.2.1]
              have hlt := ihb0 (by omega)
              omega
          · have hs0 : 4 * u0 + 2 + (4 * y' + 1) = 4 * (u0 + y') + 3 := by omega
            have hs1 : 4 * u0 + 2 + (4 * y' + 1) + 1 = 4 * (u0 + y' + 1) := by omega
            have hc0 := code_four_mul_add (u0 + y') 3 (by decide)
            have hc1 := code_four_mul (u0 + y' + 1)
            constructor <;> intro hH
            · rw [hy_expand.2.2, hs0, hc0.2.2] at hH
              rw [hs0, hc0.2.1]
              have hlt := ihb0 (by omega)
              omega
            · rw [hy_expand.2.2, hs1, hc1.2.2] at hH
              omega

lemma aSeq_add_collision : ∀ n y : ℕ, 1 ≤ n → y < 4 ^ n →
    (codeA y = 0 →
      codeA (aSeq n + y) = 2 ^ n - 1 ∧ codeB (aSeq n + y) = codeB y) ∧
    (1 ≤ codeA y →
      codeH (aSeq n + y) = 2 ^ n - 1 + codeH y →
        codeB (aSeq n + y) < codeB y) := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ k ih =>
    rcases k with _ | k
    · intro y _ hy
      simp only [aSeq, codeA_dec, codeB_dec, codeH_dec]
      interval_cases y <;> decide
    · intro y _ hy
      have ha_rec : aSeq (k + 2) = 4 * aSeq (k + 1) + 1 := rfl
      set a := aSeq (k + 1)
      set y' := y / 4
      set r := y % 4
      have hr : r < 4 := Nat.mod_lt y (by decide)
      have hy_rel : y = 4 * y' + r ∧ y % 2 = r % 2 ∧ (y / 2) % 2 = (r / 2) % 2 := by omega
      have hdy : y / 4 = y' := rfl
      have hy' : y' < 4 ^ (k + 1) := by
        have : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
        omega
      obtain ⟨ih0, ih1⟩ := ih y' (by omega) hy'
      have hp : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      have hp_pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
      have ha_code := code_aSeq_props (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at ha_code
      have hd2a : (2 * a) / 2 = a := by omega
      unfold n3 n5 hk at ha_code
      rw [hd2a] at ha_code
      obtain ⟨_, _, _, _, _, _, ha_a, ha_b, ha_h⟩ := ha_code
      rw [ha_rec]
      constructor
      · intro hay0
        rw [codeA_eq y, hdy, hy_rel.2.1] at hay0
        have hay'0 : codeA y' = 0 := by omega
        have hr_even : r = 0 ∨ r = 2 := by omega
        obtain ⟨iha, ihb⟩ := ih0 hay'0
        rcases hr_even with hr0 | hr2
        · have hs : 4 * a + 1 + y = 4 * (a + y') + 1 := by omega
          rw [hs, codeA_eq (4 * (a + y') + 1), codeB_eq (4 * (a + y') + 1), codeB_eq y,
            hdy, hy_rel.2.2]
          have hd : (4 * (a + y') + 1) / 4 = a + y' := by omega
          rw [hd, iha, ihb]
          omega
        · have hs : 4 * a + 1 + y = 4 * (a + y') + 3 := by omega
          rw [hs, codeA_eq (4 * (a + y') + 3), codeB_eq (4 * (a + y') + 3), codeB_eq y,
            hdy, hy_rel.2.2]
          have hd : (4 * (a + y') + 3) / 4 = a + y' := by omega
          rw [hd, iha, ihb]
          omega
      · intro hay1 hH
        rw [codeA_eq y, hdy, hy_rel.2.1] at hay1
        rw [codeH_eq y, hdy, hy_rel.2.1, hy_rel.2.2] at hH
        rw [codeB_eq y, hdy, hy_rel.2.2]
        obtain ⟨sub0_le, _⟩ := (code_add_props (a + y') a y' rfl).1
        obtain ⟨sub1_le, _⟩ := (code_add_props (a + y') a y' rfl).2
        interval_cases r
        · have hay'1 : 1 ≤ codeA y' := by omega
          have hs : 4 * a + 1 + y = 4 * (a + y') + 1 := by omega
          rw [hs, codeH_eq (4 * (a + y') + 1)] at hH
          rw [hs, codeB_eq (4 * (a + y') + 1)]
          have hd : (4 * (a + y') + 1) / 4 = a + y' := by omega
          rw [hd] at hH ⊢
          have heq : codeH (a + y') = 2 ^ (k + 1) - 1 + codeH y' := by omega
          have hlt := ih1 hay'1 heq
          omega
        · have hs : 4 * a + 1 + y = 4 * (a + y') + 2 := by omega
          rw [hs, codeH_eq (4 * (a + y') + 2)] at hH
          have hd : (4 * (a + y') + 2) / 4 = a + y' := by omega
          rw [hd] at hH
          omega
        · have hay'1 : 1 ≤ codeA y' := by omega
          have hs : 4 * a + 1 + y = 4 * (a + y') + 3 := by omega
          rw [hs, codeH_eq (4 * (a + y') + 3)] at hH
          rw [hs, codeB_eq (4 * (a + y') + 3)]
          have hd : (4 * (a + y') + 3) / 4 = a + y' := by omega
          rw [hd] at hH ⊢
          have heq : codeH (a + y') = 2 ^ (k + 1) - 1 + codeH y' := by omega
          have hlt := ih1 hay'1 heq
          omega
        · have hs : 4 * a + 1 + y = 4 * (a + y' + 1) := by omega
          rw [hs, codeH_eq (4 * (a + y' + 1))] at hH
          have hd : 4 * (a + y' + 1) / 4 = a + y' + 1 := by omega
          rw [hd] at hH
          omega

end NicolasSerreNilpotence

namespace NicolasSerreNilpotence

/-! ### Section B1: Characteristic-2 polynomials, `HBound`, `HasDom`, and `lemPQ` -/

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  revert x y; decide

lemma zmod2_sq (x : ZMod 2) : x ^ 2 = x := by
  revert x; decide

lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  revert x hx; decide

lemma poly2_add_self (P : Polynomial (ZMod 2)) : P + P = 0 := by
  ext d
  simp [zmod2_add_self]

lemma poly2_two_eq_zero : (2 : Polynomial (ZMod 2)) = 0 := by
  ext d
  rw [show (2 : Polynomial (ZMod 2)) = 1 + 1 by norm_num, coeff_add, zmod2_add_self, coeff_zero]

lemma polyR_add_self (A : Polynomial (Polynomial (ZMod 2))) : A + A = 0 := by
  ext d
  simp [poly2_add_self]

lemma polyR_sq_add (A B : Polynomial (Polynomial (ZMod 2))) :
    (A + B) ^ 2 = A ^ 2 + B ^ 2 := by
  have h : (A + B) ^ 2 = A ^ 2 + (A * B + A * B) + B ^ 2 := by ring
  rw [h, polyR_add_self, add_zero]

lemma polyR_pow4_add (A B : Polynomial (Polynomial (ZMod 2))) :
    (A + B) ^ 4 = A ^ 4 + B ^ 4 := by
  have h4 : ∀ U : Polynomial (Polynomial (ZMod 2)), U ^ 4 = (U ^ 2) ^ 2 := fun U => by ring
  rw [h4, polyR_sq_add, polyR_sq_add, ← h4, ← h4]

lemma poly2_sq_add (P Q : Polynomial (ZMod 2)) : (P + Q) ^ 2 = P ^ 2 + Q ^ 2 := by
  have h : (P + Q) ^ 2 = P ^ 2 + (P * Q + P * Q) + Q ^ 2 := by ring
  rw [h, poly2_add_self, add_zero]

lemma coeff_sq_mul2_and_odd (P : Polynomial (ZMod 2)) :
    (∀ d : ℕ, (P ^ 2).coeff (2 * d) = P.coeff d) ∧
      (∀ j : ℕ, j % 2 = 1 → (P ^ 2).coeff j = 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [poly2_sq_add]
    refine ⟨fun d => ?_, fun j hj => ?_⟩
    · rw [coeff_add, coeff_add, hp.1 d, hq.1 d]
    · rw [coeff_add, hp.2 j hj, hq.2 j hj, add_zero]
  | monomial n a =>
    have hsq : (Polynomial.monomial n a) ^ 2 = Polynomial.monomial (2 * n) a := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, ← Polynomial.C_pow, zmod2_sq,
        ← pow_mul, mul_comm n 2, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hsq]
    refine ⟨fun d => ?_, fun j hj => ?_⟩
    · rw [Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rfl
    · rw [Polynomial.coeff_monomial, if_neg (by omega)]

lemma coeff_sq_mul2 (P : Polynomial (ZMod 2)) (d : ℕ) :
    (P ^ 2).coeff (2 * d) = P.coeff d :=
  (coeff_sq_mul2_and_odd P).1 d

lemma coeff_sq_odd (P : Polynomial (ZMod 2)) {j : ℕ} (hj : j % 2 = 1) :
    (P ^ 2).coeff j = 0 :=
  (coeff_sq_mul2_and_odd P).2 j hj

lemma mem_support_sq {P : Polynomial (ZMod 2)} {j : ℕ} :
    j ∈ (P ^ 2).support ↔ ∃ d ∈ P.support, j = 2 * d := by
  rw [Polynomial.mem_support_iff]
  constructor
  · intro hj
    rcases Nat.mod_two_eq_zero_or_one j with he | ho
    · refine ⟨j / 2, ?_, by omega⟩
      rw [Polynomial.mem_support_iff]
      have heq : j = 2 * (j / 2) := by omega
      rw [heq, coeff_sq_mul2] at hj
      exact hj
    · exfalso; exact hj (coeff_sq_odd P ho)
  · rintro ⟨d, hd, rfl⟩
    rw [coeff_sq_mul2]
    exact Polynomial.mem_support_iff.mp hd

lemma mem_support_pow4 {P : Polynomial (ZMod 2)} {j : ℕ} :
    j ∈ (P ^ 4).support ↔ ∃ d ∈ P.support, j = 4 * d := by
  have h4 : P ^ 4 = (P ^ 2) ^ 2 := by ring
  rw [h4, mem_support_sq]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨d, hd, rfl⟩ := mem_support_sq.mp hu
    exact ⟨d, hd, by ring⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨2 * d, mem_support_sq.mpr ⟨d, hd, rfl⟩, by ring⟩

def IsEvenPoly (P : Polynomial (ZMod 2)) : Prop :=
  ∀ j ∈ P.support, j % 2 = 0

def IsOddPoly (P : Polynomial (ZMod 2)) : Prop :=
  ∀ j ∈ P.support, j % 2 = 1

def HBound (b : ℤ) (P : Polynomial (ZMod 2)) : Prop :=
  ∀ j ∈ P.support, (hk j : ℤ) ≤ b

def HasDom (M : ℕ) (P : Polynomial (ZMod 2)) : Prop :=
  M ∈ P.support ∧ ∀ j ∈ P.support, domLe j M

lemma HBound_zero (b : ℤ) : HBound b 0 := by
  intro j hj; simp at hj

lemma HBound_mono {b1 b2 : ℤ} {P : Polynomial (ZMod 2)} (h : HBound b1 P) (hle : b1 ≤ b2) :
    HBound b2 P :=
  fun j hj => le_trans (h j hj) hle

lemma HBound_add {b : ℤ} {P Q : Polynomial (ZMod 2)} (hP : HBound b P) (hQ : HBound b Q) :
    HBound b (P + Q) := by
  intro j hj
  rcases Finset.mem_union.mp (Polynomial.support_add hj) with hjP | hjQ
  · exact hP j hjP
  · exact hQ j hjQ

lemma HBound_X_pow (k : ℕ) : HBound (hk k : ℤ) (X ^ k : Polynomial (ZMod 2)) := by
  intro j hj
  rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow] at hj
  split_ifs at hj with heq
  · subst heq; exact le_refl _
  · exact absurd rfl hj

lemma HBound_mul_not_both_odd {b1 b2 : ℤ} {P Q : Polynomial (ZMod 2)}
    (hpar : IsEvenPoly P ∨ IsEvenPoly Q) (hP : HBound b1 P) (hQ : HBound b2 Q) :
    HBound (b1 + b2) (P * Q) := by
  intro m hm
  rw [Polynomial.mem_support_iff, Polynomial.coeff_mul] at hm
  obtain ⟨⟨d, e⟩, hde_mem, hde_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Finset.mem_antidiagonal] at hde_mem
  dsimp only at hde_mem hde_ne
  have hd : d ∈ P.support := Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul hde_ne)
  have he : e ∈ Q.support := Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hde_ne)
  have hpar_de : d % 2 = 0 ∨ e % 2 = 0 := by
    rcases hpar with heP | heQ
    · exact Or.inl (heP d hd)
    · exact Or.inr (heQ e he)
  have hsub := (hk_add_not_both_odd hpar_de).1
  have hbP := hP d hd
  have hbQ := hQ e he
  subst hde_mem
  omega

lemma HBound_mul_both_odd {b1 b2 : ℤ} {P Q : Polynomial (ZMod 2)}
    (hP_odd : IsOddPoly P) (hQ_odd : IsOddPoly Q) (hP : HBound b1 P) (hQ : HBound b2 Q) :
    HBound (b1 + b2 + 1) (P * Q) := by
  intro m hm
  rw [Polynomial.mem_support_iff, Polynomial.coeff_mul] at hm
  obtain ⟨⟨d, e⟩, hde_mem, hde_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Finset.mem_antidiagonal] at hde_mem
  dsimp only at hde_mem hde_ne
  have hd : d ∈ P.support := Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul hde_ne)
  have he : e ∈ Q.support := Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hde_ne)
  have hsub := (hk_add_both_odd (hP_odd d hd) (hQ_odd e he)).1
  have hbP := hP d hd
  have hbQ := hQ e he
  subst hde_mem
  omega

lemma hk_mul2_even {d : ℕ} (hd : d % 2 = 0) :
    n3 (2 * d) = 2 * n5 d ∧ n5 (2 * d) = n3 d ∧ hk (2 * d) = hk d + n5 d := by
  have hd2 : (2 * d) / 2 = 2 * (d / 2) := by omega
  obtain ⟨h1, h2, _, _⟩ := code_mul2 (d / 2)
  unfold n3 n5 hk codeH
  rw [hd2, h1, h2]
  omega

lemma hk_mul4_even {d : ℕ} (hd : d % 2 = 0) :
    n3 (4 * d) = 2 * n3 d ∧ n5 (4 * d) = 2 * n5 d ∧ hk (4 * d) = 2 * hk d := by
  have hd4 : (4 * d) / 2 = 4 * (d / 2) := by omega
  unfold n3 n5 hk codeH
  rw [hd4, codeA_eq (4 * (d / 2)), codeB_eq (4 * (d / 2))]
  have hq : 4 * (d / 2) / 4 = d / 2 := by omega
  rw [hq]
  omega

lemma hk_mul4_odd {d : ℕ} (hd : d % 2 = 1) :
    n3 (4 * d) = 2 * n3 d ∧ n5 (4 * d) = 2 * n5 d + 1 ∧ hk (4 * d) = 2 * hk d + 1 := by
  have hd4 : (4 * d) / 2 = 4 * (d / 2) + 2 := by omega
  unfold n3 n5 hk codeH
  rw [hd4, codeA_eq (4 * (d / 2) + 2), codeB_eq (4 * (d / 2) + 2)]
  have hq : (4 * (d / 2) + 2) / 4 = d / 2 := by omega
  rw [hq]
  omega

lemma HBound_sq_even {b : ℤ} {P : Polynomial (ZMod 2)} (heP : IsEvenPoly P) (hP : HBound b P) :
    HBound (2 * b) (P ^ 2) := by
  intro j hj
  obtain ⟨d, hd, rfl⟩ := mem_support_sq.mp hj
  obtain ⟨_, _, hh⟩ := hk_mul2_even (heP d hd)
  have h5le : n5 d ≤ hk d := by rw [hk_eq_n3_add_n5]; omega
  have hbd := hP d hd
  omega

lemma HBound_pow4_even {b : ℤ} {P : Polynomial (ZMod 2)} (heP : IsEvenPoly P) (hP : HBound b P) :
    HBound (2 * b) (P ^ 4) := by
  intro j hj
  obtain ⟨d, hd, rfl⟩ := mem_support_pow4.mp hj
  obtain ⟨_, _, hh⟩ := hk_mul4_even (heP d hd)
  have hbd := hP d hd
  omega

lemma HBound_pow4_odd {b : ℤ} {P : Polynomial (ZMod 2)} (hoP : IsOddPoly P) (hP : HBound b P) :
    HBound (2 * b + 1) (P ^ 4) := by
  intro j hj
  obtain ⟨d, hd, rfl⟩ := mem_support_pow4.mp hj
  obtain ⟨_, _, hh⟩ := hk_mul4_odd (hoP d hd)
  have hbd := hP d hd
  omega

lemma exists_HasDom_of_ne_zero {P : Polynomial (ZMod 2)} (hP : P ≠ 0)
    (hpar : ∀ i ∈ P.support, ∀ j ∈ P.support, i % 2 = j % 2) :
    ∃ M : ℕ, HasDom M P := by
  have hne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP
  have hsub : ∀ s : Finset ℕ, s ⊆ P.support → s.Nonempty → ∃ M ∈ s, ∀ j ∈ s, domLe j M := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ h; exact absurd h Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro hs _
      rcases s.eq_empty_or_nonempty with rfl | hs_ne
      · refine ⟨a, Finset.mem_insert_self a ∅, fun j hj => ?_⟩
        rw [Finset.mem_singleton.mp hj]
        exact Or.inr rfl
      · obtain ⟨M, hMs, hMdom⟩ := ih (Finset.Subset.trans (Finset.subset_insert a s) hs) hs_ne
        have hp_aM : a % 2 = M % 2 :=
          hpar a (hs (Finset.mem_insert_self a s)) M (hs (Finset.mem_insert_of_mem hMs))
        rcases domLt_trichotomy hp_aM with hlt | heq | hgt
        · refine ⟨M, Finset.mem_insert_of_mem hMs, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact Or.inl hlt
          · exact hMdom j hjs
        · subst heq
          exact ⟨a, Finset.mem_insert_self a s, fun j hj => by
            rcases Finset.mem_insert.mp hj with rfl | hjs
            · exact Or.inr rfl
            · exact hMdom j hjs⟩
        · refine ⟨a, Finset.mem_insert_self a s, fun j hj => ?_⟩
          rcases Finset.mem_insert.mp hj with rfl | hjs
          · exact Or.inr rfl
          · exact Or.inl (domLt_of_domLe_of_domLt (hMdom j hjs) hgt)
  obtain ⟨M, hM1, hM2⟩ := hsub P.support (Finset.Subset.refl _) hne
  exact ⟨M, hM1, hM2⟩

lemma HasDom_unique {M1 M2 : ℕ} {P : Polynomial (ZMod 2)}
    (h1 : HasDom M1 P) (h2 : HasDom M2 P) (hp : M1 % 2 = M2 % 2) : M1 = M2 := by
  have hle1 := h2.2 M1 h1.1
  have hle2 := h1.2 M2 h2.1
  rcases hle1 with hlt1 | heq
  · rcases hle2 with hlt2 | rfl
    · exact absurd (domLt_trans hlt1 hlt2) (domLt_irrefl _)
    · exact absurd hlt1 (domLt_irrefl _)
  · exact heq

lemma HBound_of_HasDom {M : ℕ} {P : Polynomial (ZMod 2)} (h : HasDom M P) :
    HBound (hk M : ℤ) P := by
  intro j hj
  rcases h.2 j hj with (hlt | ⟨heq, _⟩) | rfl <;> omega

lemma HasDom_add_left {M : ℕ} {P Q : Polynomial (ZMod 2)}
    (hP : HasDom M P) (hQ : ∀ j ∈ Q.support, domLt j M) :
    HasDom M (P + Q) := by
  have hMQ : M ∉ Q.support := fun hm => domLt_irrefl M (hQ M hm)
  have hcoeffQ : Q.coeff M = 0 := Polynomial.notMem_support_iff.mp hMQ
  have hcoeffP : P.coeff M ≠ 0 := Polynomial.mem_support_iff.mp hP.1
  refine ⟨Polynomial.mem_support_iff.mpr ?_, fun j hj => ?_⟩
  · rw [coeff_add, hcoeffQ, add_zero]; exact hcoeffP
  · rcases Finset.mem_union.mp (Polynomial.support_add hj) with hjP | hjQ
    · exact hP.2 j hjP
    · exact Or.inl (hQ j hjQ)

lemma HasDom_add_right {M : ℕ} {P Q : Polynomial (ZMod 2)}
    (hP : ∀ j ∈ P.support, domLt j M) (hQ : HasDom M Q) :
    HasDom M (P + Q) := by
  rw [add_comm]
  exact HasDom_add_left hQ hP

lemma domLt_of_HBound_lt {b : ℤ} {M : ℕ} {P : Polynomial (ZMod 2)}
    (hP : HBound b P) (hlt : b < (hk M : ℤ)) :
    ∀ j ∈ P.support, domLt j M := by
  intro j hj
  have hle := hP j hj
  exact Or.inl (by omega)

lemma HasDom_pow4_even {M : ℕ} {P : Polynomial (ZMod 2)}
    (heP : IsEvenPoly P) (hP : HasDom M P) :
    HasDom (4 * M) (P ^ 4) := by
  refine ⟨mem_support_pow4.mpr ⟨M, hP.1, rfl⟩, fun j hj => ?_⟩
  obtain ⟨d, hd, rfl⟩ := mem_support_pow4.mp hj
  obtain ⟨_, h5d, hhd⟩ := hk_mul4_even (heP d hd)
  obtain ⟨_, h5M, hhM⟩ := hk_mul4_even (heP M hP.1)
  rcases hP.2 d hd with (hlt | ⟨heq, h5lt⟩) | rfl
  · exact Or.inl (Or.inl (by omega))
  · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr rfl

lemma HasDom_of_HBound_zero_n3 {M : ℕ} {P : Polynomial (ZMod 2)}
    (hM_mem : M ∈ P.support) (hn3 : n3 M = 0)
    (hpar : ∀ j ∈ P.support, j % 2 = M % 2) (hb : HBound (hk M : ℤ) P) :
    HasDom M P := by
  refine ⟨hM_mem, fun j hj => ?_⟩
  have hle : hk j ≤ hk M := by have := hb j hj; omega
  have hM_5 : hk M = n5 M := by rw [hk_eq_n3_add_n5, hn3, zero_add]
  have hj_5 : n5 j ≤ hk j := by rw [hk_eq_n3_add_n5]; omega
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl (Or.inl hlt)
  · rcases lt_or_eq_of_le (hj_5.trans (heq.trans hM_5).le) with h5lt | h5eq
    · exact Or.inl (Or.inr ⟨heq, h5lt⟩)
    · have hj3 : n3 j = 0 := by
        have := hk_eq_n3_add_n5 j
        omega
      exact Or.inr (code_same_parity_inj (hpar j hj) (hj3.trans hn3.symm) h5eq)

lemma lemPQ_core {d1 e1 : ℕ} {P Q : Polynomial (ZMod 2)}
    (hP : HasDom d1 P) (hQ : HasDom e1 Q)
    (hparP : ∀ j ∈ P.support, j % 2 = d1 % 2)
    (hparQ : ∀ j ∈ Q.support, j % 2 = e1 % 2) :
    let eps := if d1 % 2 = 1 ∧ e1 % 2 = 1 then 1 else 0
    let w' := kOfCode (d1 + e1) (n3 d1 + n3 e1 + eps) (n5 d1 + n5 e1)
    (∀ d ∈ P.support, ∀ e ∈ Q.support, (d, e) ≠ (d1, e1) → domLt (d + e) w') ∧
      domLe (d1 + e1) w' ∧
      (∀ m ∈ (P * Q).support, domLe m w') ∧
      (d1 + e1 ≠ w' → ∀ m ∈ (P * Q).support, domLt m w') ∧
      (d1 + e1 = w' → HasDom (d1 + e1) (P * Q)) := by
  intro eps w'
  obtain ⟨hw_par, hw_3, hw_5, hw_h⟩ :=
    kOfCode_spec (d1 + e1) (n3 d1 + n3 e1 + eps) (n5 d1 + n5 e1)
  have hw_3' : n3 w' = n3 d1 + n3 e1 + eps := hw_3
  have hw_5' : n5 w' = n5 d1 + n5 e1 := hw_5
  have hw_hk : hk w' = hk d1 + hk e1 + eps := by
    change hk (kOfCode _ _ _) = _
    rw [hw_h, hk_eq_n3_add_n5 d1, hk_eq_n3_add_n5 e1]; omega
  have hpair : ∀ d ∈ P.support, ∀ e ∈ Q.support,
      hk (d + e) ≤ hk d + hk e + eps ∧
        (hk (d + e) = hk d + hk e + eps → n5 (d + e) ≤ n5 d + n5 e) := by
    intro d hd e he
    have hpd := hparP d hd
    have hpe := hparQ e he
    by_cases hboth : d1 % 2 = 1 ∧ e1 % 2 = 1
    · have heps : eps = 1 := if_pos hboth
      rw [heps]
      obtain ⟨hle, heq⟩ := hk_add_both_odd (hpd.trans hboth.1) (hpe.trans hboth.2)
      exact ⟨hle, fun h => (heq h).2.2⟩
    · have heps : eps = 0 := if_neg hboth
      rw [heps, add_zero]
      have hnot : d % 2 = 0 ∨ e % 2 = 0 := by omega
      exact hk_add_not_both_odd hnot
  have hother : ∀ d ∈ P.support, ∀ e ∈ Q.support, (d, e) ≠ (d1, e1) → domLt (d + e) w' := by
    intro d hd e he hne
    obtain ⟨hle_de, heq_de⟩ := hpair d hd e he
    have hd_dom := hP.2 d hd
    have he_dom := hQ.2 e he
    have hd_hle : hk d ≤ hk d1 := by rcases hd_dom with (h | ⟨h, _⟩) | rfl <;> omega
    have he_hle : hk e ≤ hk e1 := by rcases he_dom with (h | ⟨h, _⟩) | rfl <;> omega
    by_cases hstrict : hk d < hk d1 ∨ hk e < hk e1
    · exact Or.inl (by omega)
    · have hd_heq : hk d = hk d1 := by omega
      have he_heq : hk e = hk e1 := by omega
      have h5_strict : n5 d < n5 d1 ∨ n5 e < n5 e1 := by
        rcases hd_dom with (h | ⟨_, h5⟩) | rfl
        · omega
        · exact Or.inl h5
        · rcases he_dom with (h | ⟨_, h5⟩) | rfl
          · omega
          · exact Or.inr h5
          · exact absurd rfl hne
      have hd_5le : n5 d ≤ n5 d1 := by
        rcases hd_dom with (h | ⟨_, h5⟩) | rfl <;> omega
      have he_5le : n5 e ≤ n5 e1 := by
        rcases he_dom with (h | ⟨_, h5⟩) | rfl <;> omega
      rcases lt_or_eq_of_le (show hk (d + e) ≤ hk w' by omega) with hlt_w | heq_w
      · exact Or.inl hlt_w
      · refine Or.inr ⟨heq_w, ?_⟩
        have hde_eq : hk (d + e) = hk d + hk e + eps := by omega
        have h5_de := heq_de hde_eq
        omega
  have htop : domLe (d1 + e1) w' := by
    obtain ⟨hle_de, heq_de⟩ := hpair d1 hP.1 e1 hQ.1
    rcases lt_or_eq_of_le (show hk (d1 + e1) ≤ hk w' by omega) with hlt_w | heq_w
    · exact Or.inl (Or.inl hlt_w)
    · have hde_eq : hk (d1 + e1) = hk d1 + hk e1 + eps := by omega
      have h5_de := heq_de hde_eq
      rcases lt_or_eq_of_le (show n5 (d1 + e1) ≤ n5 w' by omega) with h5lt | h5eq
      · exact Or.inl (Or.inr ⟨heq_w, h5lt⟩)
      · have h3eq : n3 (d1 + e1) = n3 w' := by
          have := hk_eq_n3_add_n5 (d1 + e1)
          have := hk_eq_n3_add_n5 w'
          omega
        exact Or.inr (code_same_parity_inj hw_par.symm h3eq h5eq)
  have hall_le : ∀ m ∈ (P * Q).support, domLe m w' := by
    intro m hm
    rw [Polynomial.mem_support_iff, Polynomial.coeff_mul] at hm
    obtain ⟨⟨d, e⟩, hde_mem, hde_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [Finset.mem_antidiagonal] at hde_mem
    dsimp only at hde_mem hde_ne
    have hd : d ∈ P.support := Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul hde_ne)
    have he : e ∈ Q.support := Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hde_ne)
    subst hde_mem
    by_cases heq_pair : (d, e) = (d1, e1)
    · rw [(Prod.mk.inj heq_pair).1, (Prod.mk.inj heq_pair).2]; exact htop
    · exact Or.inl (hother d hd e he heq_pair)
  refine ⟨hother, htop, hall_le, fun hne_top m hm => ?_, fun heq_top => ?_⟩
  · rw [Polynomial.mem_support_iff, Polynomial.coeff_mul] at hm
    obtain ⟨⟨d, e⟩, hde_mem, hde_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [Finset.mem_antidiagonal] at hde_mem
    dsimp only at hde_mem hde_ne
    have hd : d ∈ P.support := Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul hde_ne)
    have he : e ∈ Q.support := Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hde_ne)
    subst hde_mem
    by_cases heq_pair : (d, e) = (d1, e1)
    · rw [(Prod.mk.inj heq_pair).1, (Prod.mk.inj heq_pair).2]
      rcases htop with hlt | heq
      · exact hlt
      · exact absurd heq hne_top
    · exact hother d hd e he heq_pair
  · refine ⟨Polynomial.mem_support_iff.mpr ?_, fun m hm => heq_top ▸ hall_le m hm⟩
    rw [Polynomial.coeff_mul]
    have hsingle :
        ∑ p ∈ Finset.antidiagonal (d1 + e1), P.coeff p.1 * Q.coeff p.2 =
          P.coeff d1 * Q.coeff e1 := by
      refine Finset.sum_eq_single (d1, e1) ?_ ?_
      · rintro ⟨d, e⟩ hde_mem hne_pair
        dsimp only at hde_mem ⊢
        rw [Finset.mem_antidiagonal] at hde_mem
        by_contra hmul_ne
        have hd : d ∈ P.support := Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul hmul_ne)
        have he : e ∈ Q.support := Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hmul_ne)
        have hlt := hother d hd e he hne_pair
        rw [hde_mem, heq_top] at hlt
        exact domLt_irrefl w' hlt
      · intro hnot
        have hmem_self : (d1, e1) ∈ Finset.antidiagonal (d1 + e1) :=
          Finset.mem_antidiagonal.mpr rfl
        exact absurd hmem_self hnot
    rw [hsingle, zmod2_eq_one_of_ne_zero (Polynomial.mem_support_iff.mp hP.1),
      zmod2_eq_one_of_ne_zero (Polynomial.mem_support_iff.mp hQ.1)]
    decide

/-! ### Section B2: Sequences `P3` and `P5`, computable bit-tables, and `4^n` recurrences -/

noncomputable def P3 : ℕ → Polynomial (ZMod 2)
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => X
  | k + 4 => X * P3 (k + 1) + X ^ 4 * P3 k

noncomputable def P5 : ℕ → Polynomial (ZMod 2)
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => X
  | k + 6 => X ^ 2 * P5 (k + 4) + X ^ 4 * P5 (k + 2) + X * P5 (k + 1) + X ^ 6 * P5 k

def p3Coeff : ℕ → ℕ → Bool
  | 0, _ => false
  | 1, _ => false
  | 2, _ => false
  | 3, j => j == 1
  | k + 4, j =>
      xor (if 1 ≤ j then p3Coeff (k + 1) (j - 1) else false)
        (if 4 ≤ j then p3Coeff k (j - 4) else false)

def p5Coeff : ℕ → ℕ → Bool
  | 0, _ => false
  | 1, _ => false
  | 2, _ => false
  | 3, _ => false
  | 4, _ => false
  | 5, j => j == 1
  | k + 6, j =>
      xor (xor (if 2 ≤ j then p5Coeff (k + 4) (j - 2) else false)
            (if 4 ≤ j then p5Coeff (k + 2) (j - 4) else false))
        (xor (if 1 ≤ j then p5Coeff (k + 1) (j - 1) else false)
            (if 6 ≤ j then p5Coeff k (j - 6) else false))

lemma zmod2_ite_xor (b1 b2 : Bool) :
    ((if b1 then (1 : ZMod 2) else 0) + (if b2 then (1 : ZMod 2) else 0)) =
      if xor b1 b2 then 1 else 0 := by
  cases b1 <;> cases b2 <;> decide

lemma zmod2_ite_xor4 (b1 b2 b3 b4 : Bool) :
    ((if b1 then (1 : ZMod 2) else 0) +
      ((if b2 then 1 else 0) + ((if b3 then 1 else 0) + (if b4 then 1 else 0)))) =
      if xor (xor b1 b2) (xor b3 b4) then 1 else 0 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

lemma coeff_X_pow_mul_shift (r : ℕ) (P : Polynomial (ZMod 2)) (j : ℕ) :
    (X ^ r * P).coeff j = if r ≤ j then P.coeff (j - r) else 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, coeff_add, hp, hq]
    by_cases hr : r ≤ j
    · simp [hr, coeff_add]
    · simp [hr]
  | monomial n a =>
    have hlhs : X ^ r * Polynomial.monomial n a = Polynomial.C a * X ^ (r + n) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial]; ring
    have hrhs : Polynomial.monomial n a = Polynomial.C a * X ^ n :=
      Polynomial.C_mul_X_pow_eq_monomial.symm
    rw [hlhs, hrhs, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hr : r ≤ j
    · rw [if_pos hr, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hjn : j = r + n
      · rw [if_pos hjn, if_pos (by omega)]
      · rw [if_neg hjn, if_neg (by omega)]
    · rw [if_neg hr, if_neg (by omega), mul_zero]

lemma P3_coeff_eq : ∀ k j : ℕ, (P3 k).coeff j = if p3Coeff k j then 1 else 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro j
    rcases k with _ | _ | _ | _ | k
    · simp [P3, p3Coeff]
    · simp [P3, p3Coeff]
    · simp [P3, p3Coeff]
    · simp only [P3, p3Coeff, coeff_X]
      by_cases hj : j = 1
      · subst hj; rfl
      · simp [hj, Ne.symm hj]
    · have hrec : P3 (k + 4) = X * P3 (k + 1) + X ^ 4 * P3 k := rfl
      have hpc : p3Coeff (k + 4) j =
          xor (if 1 ≤ j then p3Coeff (k + 1) (j - 1) else false)
            (if 4 ≤ j then p3Coeff k (j - 4) else false) := rfl
      rw [hrec, hpc, coeff_add]
      have h1 : (X * P3 (k + 1)).coeff j =
          if (if 1 ≤ j then p3Coeff (k + 1) (j - 1) else false) then 1 else 0 := by
        rw [show X * P3 (k + 1) = X ^ 1 * P3 (k + 1) by rw [pow_one],
          coeff_X_pow_mul_shift, ih (k + 1) (by omega)]
        by_cases hj1 : 1 ≤ j <;> simp [hj1]
      have h4 : (X ^ 4 * P3 k).coeff j =
          if (if 4 ≤ j then p3Coeff k (j - 4) else false) then 1 else 0 := by
        rw [coeff_X_pow_mul_shift, ih k (by omega)]
        by_cases hj4 : 4 ≤ j <;> simp [hj4]
      rw [h1, h4, zmod2_ite_xor]

lemma P5_coeff_eq : ∀ k j : ℕ, (P5 k).coeff j = if p5Coeff k j then 1 else 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro j
    rcases k with _ | _ | _ | _ | _ | _ | k
    · simp [P5, p5Coeff]
    · simp [P5, p5Coeff]
    · simp [P5, p5Coeff]
    · simp [P5, p5Coeff]
    · simp [P5, p5Coeff]
    · simp only [P5, p5Coeff, coeff_X]
      by_cases hj : j = 1
      · subst hj; rfl
      · simp [hj, Ne.symm hj]
    · have hrec : P5 (k + 6) =
          X ^ 2 * P5 (k + 4) + (X ^ 4 * P5 (k + 2) + (X * P5 (k + 1) + X ^ 6 * P5 k)) := by
        change X ^ 2 * P5 (k + 4) + X ^ 4 * P5 (k + 2) + X * P5 (k + 1) + X ^ 6 * P5 k = _
        ring
      have hpc : p5Coeff (k + 6) j =
          xor (xor (if 2 ≤ j then p5Coeff (k + 4) (j - 2) else false)
                (if 4 ≤ j then p5Coeff (k + 2) (j - 4) else false))
            (xor (if 1 ≤ j then p5Coeff (k + 1) (j - 1) else false)
                (if 6 ≤ j then p5Coeff k (j - 6) else false)) := rfl
      rw [hrec, hpc, coeff_add, coeff_add, coeff_add]
      have hs : ∀ (r m : ℕ), m < k + 6 →
          (X ^ r * P5 m).coeff j =
            if (if r ≤ j then p5Coeff m (j - r) else false) then 1 else 0 := by
        intro r m hm
        rw [coeff_X_pow_mul_shift, ih m hm]
        by_cases hjr : r ≤ j <;> simp [hjr]
      rw [show X * P5 (k + 1) = X ^ 1 * P5 (k + 1) by rw [pow_one],
        hs 2 (k + 4) (by omega), hs 4 (k + 2) (by omega),
        hs 1 (k + 1) (by omega), hs 6 k (by omega), zmod2_ite_xor4]

lemma p3Coeff_false_of_gt : ∀ k j : ℕ, k < j → p3Coeff k j = false := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro j hj
    rcases k with _ | _ | _ | _ | k
    · rfl
    · rfl
    · rfl
    · simp only [p3Coeff, beq_eq_false_iff_ne]; omega
    · simp only [p3Coeff]
      have h1 : (if 1 ≤ j then p3Coeff (k + 1) (j - 1) else false) = false := by
        split_ifs with h
        · exact ih (k + 1) (by omega) (j - 1) (by omega)
        · rfl
      have h4 : (if 4 ≤ j then p3Coeff k (j - 4) else false) = false := by
        split_ifs with h
        · exact ih k (by omega) (j - 4) (by omega)
        · rfl
      rw [h1, h4]; rfl

lemma p5Coeff_false_of_gt : ∀ k j : ℕ, k < j → p5Coeff k j = false := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro j hj
    rcases k with _ | _ | _ | _ | _ | _ | k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [p5Coeff, beq_eq_false_iff_ne]; omega
    · simp only [p5Coeff]
      have hs : ∀ (r m : ℕ), m < k + 6 → m + r ≤ k + 6 →
          (if r ≤ j then p5Coeff m (j - r) else false) = false := by
        intro r m hm hmr
        split_ifs with h
        · exact ih m hm (j - r) (by omega)
        · rfl
      rw [hs 2 (k + 4) (by omega) (by omega), hs 4 (k + 2) (by omega) (by omega),
        hs 1 (k + 1) (by omega) (by omega), hs 6 k (by omega) (by omega)]
      rfl

lemma mem_support_P3 {k j : ℕ} :
    j ∈ (P3 k).support ↔ j ∈ Finset.range (k + 1) ∧ p3Coeff k j = true := by
  rw [Polynomial.mem_support_iff, P3_coeff_eq, Finset.mem_range]
  constructor
  · intro h
    cases hb : p3Coeff k j
    · rw [hb] at h; simp at h
    · refine ⟨?_, rfl⟩
      by_contra hgt
      have hf := p3Coeff_false_of_gt k j (by omega)
      rw [hb] at hf; contradiction
  · rintro ⟨_, hb⟩
    rw [hb]; decide

lemma mem_support_P5 {k j : ℕ} :
    j ∈ (P5 k).support ↔ j ∈ Finset.range (k + 1) ∧ p5Coeff k j = true := by
  rw [Polynomial.mem_support_iff, P5_coeff_eq, Finset.mem_range]
  constructor
  · intro h
    cases hb : p5Coeff k j
    · rw [hb] at h; simp at h
    · refine ⟨?_, rfl⟩
      by_contra hgt
      have hf := p5Coeff_false_of_gt k j (by omega)
      rw [hb] at hf; contradiction
  · rintro ⟨_, hb⟩
    rw [hb]; decide

lemma P3_mod8_deg : ∀ k : ℕ, ∀ j ∈ (P3 k).support, j % 8 = (3 * k) % 8 ∧ j + 2 ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_or_ge k 4 with hk4 | hk4
    · intro j hj
      rw [mem_support_P3] at hj
      suffices ∀ u ∈ Finset.range (k + 1), p3Coeff k u = true → u % 8 = (3 * k) % 8 ∧ u + 2 ≤ k from
        this j hj.1 hj.2
      interval_cases k <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
      intro j hj
      simp only [P3] at hj
      rcases Finset.mem_union.mp (Polynomial.support_add hj) with hj1 | hj4
      · rw [Polynomial.mem_support_iff, show X * P3 (m + 1) = X ^ 1 * P3 (m + 1) by rw [pow_one],
          coeff_X_pow_mul_shift] at hj1
        split_ifs at hj1 with h1
        · obtain ⟨hm8, hdeg⟩ := ih (m + 1) (by omega) (j - 1) (Polynomial.mem_support_iff.mpr hj1)
          omega
        · exact absurd rfl hj1
      · rw [Polynomial.mem_support_iff, coeff_X_pow_mul_shift] at hj4
        split_ifs at hj4 with h4
        · obtain ⟨hm8, hdeg⟩ := ih m (by omega) (j - 4) (Polynomial.mem_support_iff.mpr hj4)
          omega
        · exact absurd rfl hj4

lemma P5_mod8_deg : ∀ k : ℕ, ∀ j ∈ (P5 k).support, j % 8 = (5 * k) % 8 ∧ j + 4 ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_or_ge k 6 with hk6 | hk6
    · intro j hj
      rw [mem_support_P5] at hj
      suffices ∀ u ∈ Finset.range (k + 1), p5Coeff k u = true → u % 8 = (5 * k) % 8 ∧ u + 4 ≤ k from
        this j hj.1 hj.2
      interval_cases k <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 6 := ⟨k - 6, by omega⟩
      intro j hj
      simp only [P5, add_assoc] at hj
      have step : ∀ {r u : ℕ}, u < m + 6 → j ∈ (X ^ r * P5 u).support →
          (5 * u + r) % 8 = (5 * (m + 6)) % 8 → u + r ≤ m + 6 →
          j % 8 = (5 * (m + 6)) % 8 ∧ j + 4 ≤ m + 6 := by
        intro r u hu hju hmod hle
        rw [Polynomial.mem_support_iff, coeff_X_pow_mul_shift] at hju
        split_ifs at hju with hr
        · obtain ⟨hm8, hdeg⟩ := ih u hu (j - r) (Polynomial.mem_support_iff.mpr hju)
          omega
        · exact absurd rfl hju
      rcases Finset.mem_union.mp (Polynomial.support_add hj) with hj2 | hj_rest1
      · exact step (by omega) hj2 (by omega) (by omega)
      · rcases Finset.mem_union.mp (Polynomial.support_add hj_rest1) with hj4 | hj_rest2
        · exact step (by omega) hj4 (by omega) (by omega)
        · rcases Finset.mem_union.mp (Polynomial.support_add hj_rest2) with hj1 | hj6
          · rw [show X * P5 (m + 1) = X ^ 1 * P5 (m + 1) by rw [pow_one]] at hj1
            exact step (by omega) hj1 (by omega) (by omega)
          · exact step (by omega) hj6 (by omega) (by omega)

lemma P3_parity (k : ℕ) :
    (k % 2 = 0 → IsEvenPoly (P3 k)) ∧ (k % 2 = 1 → IsOddPoly (P3 k)) := by
  refine ⟨fun he j hj => ?_, fun ho j hj => ?_⟩
  · have h := (P3_mod8_deg k j hj).1; omega
  · have h := (P3_mod8_deg k j hj).1; omega

lemma P5_parity (k : ℕ) :
    (k % 2 = 0 → IsEvenPoly (P5 k)) ∧ (k % 2 = 1 → IsOddPoly (P5 k)) := by
  refine ⟨fun he j hj => ?_, fun ho j hj => ?_⟩
  · have h := (P5_mod8_deg k j hj).1; omega
  · have h := (P5_mod8_deg k j hj).1; omega

/-! ### Section B3: Trace functionals `tr3`, `tr5` and `4^n` / `2 * 4^n` identities -/

noncomputable def tr3 (G : Polynomial (Polynomial (ZMod 2))) : Polynomial (ZMod 2) :=
  G.sum fun k c => c * P3 k

lemma tr3_add (A B : Polynomial (Polynomial (ZMod 2))) : tr3 (A + B) = tr3 A + tr3 B := by
  unfold tr3
  exact Polynomial.sum_add_index A B _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma tr3_zero : tr3 0 = 0 := by
  simp [tr3]

lemma tr3_monomial (k : ℕ) (c : Polynomial (ZMod 2)) :
    tr3 (Polynomial.monomial k c) = c * P3 k := by
  simp [tr3]

lemma tr3_C_mul_X_pow (c : Polynomial (ZMod 2)) (k : ℕ) :
    tr3 (Polynomial.C c * Polynomial.X ^ k) = c * P3 k := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, tr3_monomial]

lemma tr3_X_pow (k : ℕ) : tr3 (Polynomial.X ^ k) = P3 k := by
  simpa using tr3_C_mul_X_pow 1 k

noncomputable def M3_poly : Polynomial (Polynomial (ZMod 2)) :=
  Polynomial.X ^ 4 + Polynomial.C X * Polynomial.X + Polynomial.C (X ^ 4)

lemma tr3_mul_M3 (K : Polynomial (Polynomial (ZMod 2))) : tr3 (K * M3_poly) = 0 := by
  induction K using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, tr3_add, hp, hq, add_zero]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    have hexp : Polynomial.C c * Polynomial.X ^ k * M3_poly =
        Polynomial.C c * Polynomial.X ^ (k + 4) +
          Polynomial.C (c * X) * Polynomial.X ^ (k + 1) +
          Polynomial.C (c * X ^ 4) * Polynomial.X ^ k := by
      unfold M3_poly
      simp only [map_mul]
      ring
    rw [hexp, tr3_add, tr3_add, tr3_C_mul_X_pow, tr3_C_mul_X_pow, tr3_C_mul_X_pow]
    have hrec : P3 (k + 4) = X * P3 (k + 1) + X ^ 4 * P3 k := rfl
    rw [hrec]
    have hlin : c * (X * P3 (k + 1) + X ^ 4 * P3 k) + c * X * P3 (k + 1) + c * X ^ 4 * P3 k =
        (c * X * P3 (k + 1) + c * X ^ 4 * P3 k) +
          (c * X * P3 (k + 1) + c * X ^ 4 * P3 k) := by ring
    rw [hlin, poly2_add_self]

noncomputable def Q3 : ℕ → Polynomial (ZMod 2)
  | 0 => 0
  | n + 1 => (Q3 n) ^ 4 + X ^ (4 * aSeq n + 4)

lemma Y_pow_four_pow_mod_M3 (n : ℕ) :
    ∃ K : Polynomial (Polynomial (ZMod 2)),
      (Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (4 ^ n) =
        Polynomial.C (X ^ aSeq n) * Polynomial.X + Polynomial.C (Q3 n) + K * M3_poly := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    simp [aSeq, Q3]
  | succ n ih =>
    obtain ⟨K, hK⟩ := ih
    have hp4 : (Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (4 ^ (n + 1)) =
        ((Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (4 ^ n)) ^ 4 := by
      rw [← pow_mul, pow_succ]
    rw [hp4, hK, polyR_pow4_add, polyR_pow4_add]
    have hY4 : (Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ 4 =
        M3_poly + Polynomial.C X * Polynomial.X + Polynomial.C (X ^ 4) := by
      unfold M3_poly
      have h1 := polyR_add_self (Polynomial.C X * Polynomial.X + Polynomial.C (X ^ 4))
      -- Direct: X^4 + (C X * X + C X^4) + (C X * X + C X^4) = X^4
      calc (Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ 4
          = Polynomial.X ^ 4 + ((Polynomial.C X * Polynomial.X + Polynomial.C (X ^ 4)) +
              (Polynomial.C X * Polynomial.X + Polynomial.C (X ^ 4))) := by
              rw [h1, add_zero]
        _ = (Polynomial.X ^ 4 + Polynomial.C X * Polynomial.X + Polynomial.C (X ^ 4)) +
              Polynomial.C X * Polynomial.X + Polynomial.C (X ^ 4) := by ring
    refine ⟨Polynomial.C (X ^ (4 * aSeq n)) + K ^ 4 * M3_poly ^ 3, ?_⟩
    simp only [mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm (aSeq n) 4, hY4, aSeq, Q3,
      map_add, map_mul, pow_add, pow_one]
    ring

lemma lemP31 (n k : ℕ) :
    P3 (4 ^ n + k) = Q3 n * P3 k + X ^ aSeq n * P3 (k + 1) ∧
      P3 (2 * 4 ^ n + k) = (Q3 n) ^ 2 * P3 k + X ^ (2 * aSeq n) * P3 (k + 2) := by
  obtain ⟨K, hK⟩ := Y_pow_four_pow_mod_M3 n
  constructor
  · have hmul := congrArg (fun G => tr3 (G * Polynomial.X ^ k)) hK
    have hlhs : tr3 ((Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (4 ^ n) *
        Polynomial.X ^ k) = P3 (4 ^ n + k) := by
      rw [← pow_add, tr3_X_pow]
    have hrhs : tr3 ((Polynomial.C (X ^ aSeq n) * Polynomial.X + Polynomial.C (Q3 n) +
        K * M3_poly) * Polynomial.X ^ k) =
        X ^ aSeq n * P3 (k + 1) + Q3 n * P3 k := by
      have hexp : (Polynomial.C (X ^ aSeq n) * Polynomial.X + Polynomial.C (Q3 n) +
          K * M3_poly) * Polynomial.X ^ k =
          Polynomial.C (X ^ aSeq n) * Polynomial.X ^ (k + 1) +
            Polynomial.C (Q3 n) * Polynomial.X ^ k + (K * Polynomial.X ^ k) * M3_poly := by
        simp only [pow_add, pow_one]; ring
      rw [hexp, tr3_add, tr3_add, tr3_C_mul_X_pow, tr3_C_mul_X_pow, tr3_mul_M3, add_zero]
    rw [hlhs, hrhs, add_comm (X ^ aSeq n * P3 (k + 1))] at hmul
    exact hmul
  · have hsq : (Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (2 * 4 ^ n) =
        ((Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (4 ^ n)) ^ 2 := by
      rw [← pow_mul, mul_comm 2 (4 ^ n)]
    have hK2 := congrArg (fun G => G ^ 2) hK
    rw [← hsq, polyR_sq_add, polyR_sq_add] at hK2
    have hmul := congrArg (fun G => tr3 (G * Polynomial.X ^ k)) hK2
    have hlhs : tr3 ((Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (2 * 4 ^ n) *
        Polynomial.X ^ k) = P3 (2 * 4 ^ n + k) := by
      rw [← pow_add, tr3_X_pow]
    have hrhs : tr3 (((Polynomial.C (X ^ aSeq n) * Polynomial.X) ^ 2 +
        (Polynomial.C (Q3 n)) ^ 2 + (K * M3_poly) ^ 2) * Polynomial.X ^ k) =
        X ^ (2 * aSeq n) * P3 (k + 2) + (Q3 n) ^ 2 * P3 k := by
      have hexp : ((Polynomial.C (X ^ aSeq n) * Polynomial.X) ^ 2 +
          (Polynomial.C (Q3 n)) ^ 2 + (K * M3_poly) ^ 2) * Polynomial.X ^ k =
          Polynomial.C (X ^ (2 * aSeq n)) * Polynomial.X ^ (k + 2) +
            Polynomial.C ((Q3 n) ^ 2) * Polynomial.X ^ k +
            (K ^ 2 * M3_poly * Polynomial.X ^ k) * M3_poly := by
        simp only [mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm (aSeq n) 2, pow_add]
        ring
      rw [hexp, tr3_add, tr3_add, tr3_C_mul_X_pow, tr3_C_mul_X_pow, tr3_mul_M3, add_zero]
    rw [hlhs, hrhs, add_comm (X ^ (2 * aSeq n) * P3 (k + 2))] at hmul
    exact hmul

lemma lemP30 (n : ℕ) (hn : 1 ≤ n) :
    IsEvenPoly (Q3 n) ∧ IsEvenPoly ((Q3 n) ^ 2) ∧
      HasDom (4 ^ n) (Q3 n) ∧ HasDom (2 * 4 ^ n) ((Q3 n) ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero =>
    have hQ1 : Q3 1 = X ^ 4 := by simp [Q3, aSeq]
    have hQ1_sq : (Q3 1) ^ 2 = X ^ 8 := by rw [hQ1]; ring
    rw [hQ1_sq, hQ1]
    have hsup : ∀ r : ℕ, (X ^ r : Polynomial (ZMod 2)).support = {r} := by
      intro r; ext j
      rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow, Finset.mem_singleton]
      split_ifs with h <;> simp [h]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj; rw [hsup] at hj; rw [Finset.mem_singleton.mp hj]
    · intro j hj; rw [hsup] at hj; rw [Finset.mem_singleton.mp hj]
    · refine ⟨by rw [hsup]; simp, fun j hj => ?_⟩
      rw [hsup] at hj; rw [Finset.mem_singleton.mp hj]; exact Or.inr rfl
    · refine ⟨by rw [hsup]; simp, fun j hj => ?_⟩
      rw [hsup] at hj; rw [Finset.mem_singleton.mp hj]; exact Or.inr rfl
  | succ k ih =>
    obtain ⟨heQ, heQ2, hdomQ, hdomQ2⟩ := ih (by omega)
    have hrec : Q3 (k + 2) = (Q3 (k + 1)) ^ 4 + X ^ (4 * aSeq (k + 1) + 4) := rfl
    have hrec2 : (Q3 (k + 2)) ^ 2 = ((Q3 (k + 1)) ^ 2) ^ 4 + X ^ (8 * aSeq (k + 1) + 8) := by
      have hmon_sq : (X ^ (4 * aSeq (k + 1) + 4) : Polynomial (ZMod 2)) ^ 2 =
          X ^ (8 * aSeq (k + 1) + 8) := by ring
      have hpow_sq : ((Q3 (k + 1)) ^ 4) ^ 2 = ((Q3 (k + 1)) ^ 2) ^ 4 := by ring
      rw [hrec, poly2_sq_add, hpow_sq, hmon_sq]
    have hsup_mon : ∀ r : ℕ, ∀ j ∈ (X ^ r : Polynomial (ZMod 2)).support, j = r := by
      intro r j hj
      rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow] at hj
      split_ifs at hj with heq
      · exact heq
      · exact absurd rfl hj
    have he_next : IsEvenPoly (Q3 (k + 2)) := by
      rw [hrec]; intro j hj
      rcases Finset.mem_union.mp (Polynomial.support_add hj) with h1 | h2
      · obtain ⟨d, _, rfl⟩ := mem_support_pow4.mp h1; omega
      · rw [hsup_mon _ j h2]; omega
    have he2_next : IsEvenPoly ((Q3 (k + 2)) ^ 2) := by
      intro j hj
      obtain ⟨d, _, rfl⟩ := mem_support_sq.mp hj; omega
    have hdom1 : HasDom (4 ^ (k + 2)) ((Q3 (k + 1)) ^ 4) := by
      have hd := HasDom_pow4_even heQ hdomQ
      rwa [show 4 * 4 ^ (k + 1) = 4 ^ (k + 2) by ring] at hd
    have hdom2 : HasDom (2 * 4 ^ (k + 2)) (((Q3 (k + 1)) ^ 2) ^ 4) := by
      have hd := HasDom_pow4_even heQ2 hdomQ2
      rwa [show 4 * (2 * 4 ^ (k + 1)) = 2 * 4 ^ (k + 2) by ring] at hd
    have hlt_mon1 : domLt (4 * aSeq (k + 1) + 4) (4 ^ (k + 2)) := by
      rcases k with _ | k'
      · simp only [aSeq, domLt, hk_dec, n5_dec]; decide
      · have ha_c := code_aSeq_props (k' + 1) (by omega)
        simp only [Nat.add_sub_cancel] at ha_c
        have hd2a : (2 * aSeq (k' + 1)) / 2 = aSeq (k' + 1) := by omega
        unfold n3 n5 hk at ha_c
        rw [hd2a] at ha_c
        obtain ⟨_, _, _, _, _, _, ha_a, ha_b, _⟩ := ha_c
        have hm_eq : (4 * aSeq (k' + 2) + 4) / 2 = 4 * (2 * aSeq (k' + 1) + 1) := by
          simp only [aSeq]; omega
        obtain ⟨_, _, hm2a, hm2b⟩ := code_mul2 (aSeq (k' + 1))
        have hc4 := code_four_mul (2 * aSeq (k' + 1) + 1)
        have hp1 : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by ring
        have hp_pos : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_pow (k' + 1) 2 (by decide)
        have hn5_lhs : n5 (4 * aSeq (k' + 2) + 4) = 2 ^ (k' + 2) - 2 := by
          unfold n5
          rw [hm_eq, hc4.2.1, hm2b, ha_a]; omega
        have hhk_lhs : hk (4 * aSeq (k' + 2) + 4) = 2 ^ (k' + 2) := by
          unfold hk codeH
          rw [hm_eq, hc4.1, hc4.2.1, hm2a, hm2b, ha_a, ha_b]; omega
        have hc_rhs := code_pow4_add (n := k' + 3) (m := 0) (by omega) (by positivity)
        have h0_5 : n5 0 = 0 := by rw [n5_dec]; decide
        have h0_h : hk 0 = 0 := by rw [hk_dec]; decide
        simp only [add_zero, h0_5, h0_h] at hc_rhs
        exact Or.inr ⟨by rw [hhk_lhs, hc_rhs.2.2]; rfl,
          by rw [hn5_lhs, hc_rhs.2.1]; change 2 ^ (k' + 2) - 2 < 2 ^ (k' + 2); omega⟩
    have hlt_mon2 : domLt (8 * aSeq (k + 1) + 8) (2 * 4 ^ (k + 2)) := by
      rcases k with _ | k'
      · simp only [aSeq, domLt, hk_dec, n5_dec]; decide
      · have ha_c := code_aSeq_props (k' + 1) (by omega)
        simp only [Nat.add_sub_cancel] at ha_c
        have hd2a : (2 * aSeq (k' + 1)) / 2 = aSeq (k' + 1) := by omega
        unfold n3 n5 hk at ha_c
        rw [hd2a] at ha_c
        obtain ⟨_, _, _, _, _, _, ha_a, ha_b, _⟩ := ha_c
        have hm_eq : (8 * aSeq (k' + 2) + 8) / 2 = 4 * (4 * aSeq (k' + 1) + 2) := by
          simp only [aSeq]; omega
        have hc_in := code_four_mul_add (aSeq (k' + 1)) 2 (by decide)
        have hc_out := code_four_mul (4 * aSeq (k' + 1) + 2)
        have hp1 : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by ring
        have hp2 : 2 ^ (k' + 3) = 2 * 2 ^ (k' + 2) := by ring
        have hp_pos : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_pow (k' + 1) 2 (by decide)
        have hhk_lhs : hk (8 * aSeq (k' + 2) + 8) = 2 ^ (k' + 3) - 2 := by
          unfold hk codeH
          rw [hm_eq, hc_out.1, hc_out.2.1, hc_in.1, hc_in.2.1, ha_a, ha_b]; omega
        have hc_rhs := code_two_pow4_add (n := k' + 3) (m := 0) (by omega) (by positivity)
        have h0_h : hk 0 = 0 := by rw [hk_dec]; decide
        simp only [add_zero, h0_h] at hc_rhs
        exact Or.inl (by rw [hhk_lhs, hc_rhs.2.2]; omega)
    refine ⟨he_next, he2_next, ?_, ?_⟩
    · rw [hrec]
      exact HasDom_add_left hdom1 (fun j hj => hsup_mon _ j hj ▸ hlt_mon1)
    · rw [hrec2]
      exact HasDom_add_left hdom2 (fun j hj => hsup_mon _ j hj ▸ hlt_mon2)

lemma P3_sq : ∀ k : ℕ, P3 (2 * k) = (P3 k) ^ 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_or_ge k 4 with hk4 | hk4
    · interval_cases k
      · simp [P3]
      · simp [P3]
      · have h4 : P3 4 = 0 := by simp [P3]
        rw [h4]; simp [P3]
      · have h6 : P3 6 = X ^ 2 := by
          change X * P3 3 + X ^ 4 * P3 2 = X ^ 2
          simp [P3]; ring
        rw [h6]; simp [P3]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
      have hM3_sq : M3_poly ^ 2 =
          Polynomial.X ^ 8 + Polynomial.C (X ^ 2) * Polynomial.X ^ 2 + Polynomial.C (X ^ 8) := by
        unfold M3_poly
        rw [polyR_sq_add, polyR_sq_add]
        simp only [mul_pow, ← Polynomial.C_pow, ← pow_mul]
      have h0 : tr3 ((Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (2 * m) *
          M3_poly ^ 2) = 0 := by
        rw [show (Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (2 * m) * M3_poly ^ 2 =
          (Polynomial.X ^ (2 * m) * M3_poly) * M3_poly by ring]
        exact tr3_mul_M3 _
      have hexp : (Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (2 * m) * M3_poly ^ 2 =
          Polynomial.C 1 * Polynomial.X ^ (2 * (m + 4)) +
            Polynomial.C (X ^ 2) * Polynomial.X ^ (2 * (m + 1)) +
            Polynomial.C (X ^ 8) * Polynomial.X ^ (2 * m) := by
        rw [hM3_sq]
        simp only [Nat.mul_add, pow_add, map_one]
        ring
      rw [hexp, tr3_add, tr3_add, tr3_C_mul_X_pow, tr3_C_mul_X_pow, tr3_C_mul_X_pow, one_mul] at h0
      have heq_p : P3 (2 * (m + 4)) =
          X ^ 2 * P3 (2 * (m + 1)) + X ^ 8 * P3 (2 * m) := by
        calc P3 (2 * (m + 4))
            = P3 (2 * (m + 4)) + ((X ^ 2 * P3 (2 * (m + 1)) + X ^ 8 * P3 (2 * m)) +
                (X ^ 2 * P3 (2 * (m + 1)) + X ^ 8 * P3 (2 * m))) := by
                rw [poly2_add_self, add_zero]
          _ = (P3 (2 * (m + 4)) + X ^ 2 * P3 (2 * (m + 1)) + X ^ 8 * P3 (2 * m)) +
                (X ^ 2 * P3 (2 * (m + 1)) + X ^ 8 * P3 (2 * m)) := by ring
          _ = X ^ 2 * P3 (2 * (m + 1)) + X ^ 8 * P3 (2 * m) := by rw [h0, zero_add]
      rw [heq_p, ih (m + 1) (by omega), ih m (by omega)]
      have hrec : P3 (m + 4) = X * P3 (m + 1) + X ^ 4 * P3 m := rfl
      rw [hrec, poly2_sq_add]
      ring

/-! ### Section B4: `tr5`, `UVW5`, `lemP51`, `lemP50`, and `P5_sq` -/

noncomputable def tr5 (G : Polynomial (Polynomial (ZMod 2))) : Polynomial (ZMod 2) :=
  G.sum fun k c => c * P5 k

lemma tr5_add (A B : Polynomial (Polynomial (ZMod 2))) : tr5 (A + B) = tr5 A + tr5 B := by
  unfold tr5
  exact Polynomial.sum_add_index A B _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma tr5_monomial (k : ℕ) (c : Polynomial (ZMod 2)) :
    tr5 (Polynomial.monomial k c) = c * P5 k := by
  simp [tr5]

lemma tr5_C_mul_X_pow (c : Polynomial (ZMod 2)) (k : ℕ) :
    tr5 (Polynomial.C c * Polynomial.X ^ k) = c * P5 k := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, tr5_monomial]

lemma tr5_X_pow (k : ℕ) : tr5 (Polynomial.X ^ k) = P5 k := by
  simpa using tr5_C_mul_X_pow 1 k

noncomputable def M5_poly : Polynomial (Polynomial (ZMod 2)) :=
  Polynomial.X ^ 6 + Polynomial.C (X ^ 2) * Polynomial.X ^ 4 +
    Polynomial.C (X ^ 4) * Polynomial.X ^ 2 + Polynomial.C X * Polynomial.X +
    Polynomial.C (X ^ 6)

lemma tr5_mul_M5 (K : Polynomial (Polynomial (ZMod 2))) : tr5 (K * M5_poly) = 0 := by
  induction K using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, tr5_add, hp, hq, add_zero]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    have hexp : Polynomial.C c * Polynomial.X ^ k * M5_poly =
        Polynomial.C c * Polynomial.X ^ (k + 6) +
          Polynomial.C (c * X ^ 2) * Polynomial.X ^ (k + 4) +
          Polynomial.C (c * X ^ 4) * Polynomial.X ^ (k + 2) +
          Polynomial.C (c * X) * Polynomial.X ^ (k + 1) +
          Polynomial.C (c * X ^ 6) * Polynomial.X ^ k := by
      unfold M5_poly
      simp only [map_mul]
      ring
    rw [hexp, tr5_add, tr5_add, tr5_add, tr5_add,
      tr5_C_mul_X_pow, tr5_C_mul_X_pow, tr5_C_mul_X_pow, tr5_C_mul_X_pow, tr5_C_mul_X_pow]
    have hrec : P5 (k + 6) =
        X ^ 2 * P5 (k + 4) + X ^ 4 * P5 (k + 2) + X * P5 (k + 1) + X ^ 6 * P5 k := rfl
    rw [hrec]
    set S := c * X ^ 2 * P5 (k + 4) + c * X ^ 4 * P5 (k + 2) +
        c * X * P5 (k + 1) + c * X ^ 6 * P5 k
    have hlin : c * (X ^ 2 * P5 (k + 4) + X ^ 4 * P5 (k + 2) + X * P5 (k + 1) + X ^ 6 * P5 k) +
        c * X ^ 2 * P5 (k + 4) + c * X ^ 4 * P5 (k + 2) + c * X * P5 (k + 1) + c * X ^ 6 * P5 k =
        S + S := by dsimp [S]; ring
    rw [hlin, poly2_add_self]

lemma P5_sq : ∀ k : ℕ, P5 (2 * k) = (P5 k) ^ 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_or_ge k 6 with hk6 | hk6
    · interval_cases k
      · simp [P5]
      · simp [P5]
      · simp [P5]
      · have h6 : P5 6 = 0 := by
          change X ^ 2 * P5 4 + X ^ 4 * P5 2 + X * P5 1 + X ^ 6 * P5 0 = 0
          simp [P5]
        rw [h6]; simp [P5]
      · have h6 : P5 6 = 0 := by
          change X ^ 2 * P5 4 + X ^ 4 * P5 2 + X * P5 1 + X ^ 6 * P5 0 = 0
          simp [P5]
        have h8 : P5 8 = 0 := by
          change X ^ 2 * P5 6 + X ^ 4 * P5 4 + X * P5 3 + X ^ 6 * P5 2 = 0
          rw [h6]; simp [P5]
        rw [h8]; simp [P5]
      · have h6 : P5 6 = 0 := by
          change X ^ 2 * P5 4 + X ^ 4 * P5 2 + X * P5 1 + X ^ 6 * P5 0 = 0
          simp [P5]
        have h8 : P5 8 = 0 := by
          change X ^ 2 * P5 6 + X ^ 4 * P5 4 + X * P5 3 + X ^ 6 * P5 2 = 0
          rw [h6]; simp [P5]
        have h10 : P5 10 = X ^ 2 := by
          change X ^ 2 * P5 8 + X ^ 4 * P5 6 + X * P5 5 + X ^ 6 * P5 4 = X ^ 2
          rw [h6, h8]; simp [P5]; ring
        rw [h10]; simp [P5]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 6 := ⟨k - 6, by omega⟩
      have hM5_sq : M5_poly ^ 2 =
          Polynomial.X ^ 12 + Polynomial.C (X ^ 4) * Polynomial.X ^ 8 +
            Polynomial.C (X ^ 8) * Polynomial.X ^ 4 +
            Polynomial.C (X ^ 2) * Polynomial.X ^ 2 + Polynomial.C (X ^ 12) := by
        unfold M5_poly
        rw [polyR_sq_add, polyR_sq_add, polyR_sq_add, polyR_sq_add]
        simp only [mul_pow, ← Polynomial.C_pow, ← pow_mul]
      have h0 : tr5 ((Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (2 * m) *
          M5_poly ^ 2) = 0 := by
        rw [show (Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (2 * m) * M5_poly ^ 2 =
          (Polynomial.X ^ (2 * m) * M5_poly) * M5_poly by ring]
        exact tr5_mul_M5 _
      have hexp : (Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (2 * m) * M5_poly ^ 2 =
          Polynomial.C 1 * Polynomial.X ^ (2 * (m + 6)) +
            Polynomial.C (X ^ 4) * Polynomial.X ^ (2 * (m + 4)) +
            Polynomial.C (X ^ 8) * Polynomial.X ^ (2 * (m + 2)) +
            Polynomial.C (X ^ 2) * Polynomial.X ^ (2 * (m + 1)) +
            Polynomial.C (X ^ 12) * Polynomial.X ^ (2 * m) := by
        rw [hM5_sq]
        simp only [Nat.mul_add, pow_add, map_one]
        ring
      rw [hexp, tr5_add, tr5_add, tr5_add, tr5_add,
        tr5_C_mul_X_pow, tr5_C_mul_X_pow, tr5_C_mul_X_pow, tr5_C_mul_X_pow, tr5_C_mul_X_pow,
        one_mul] at h0
      set R := X ^ 4 * P5 (2 * (m + 4)) + X ^ 8 * P5 (2 * (m + 2)) +
          X ^ 2 * P5 (2 * (m + 1)) + X ^ 12 * P5 (2 * m)
      have h0' : P5 (2 * (m + 6)) + R = 0 := by dsimp [R]; exact ( by convert h0 using 1; ring )
      have heq_p : P5 (2 * (m + 6)) = R := by
        calc P5 (2 * (m + 6))
            = P5 (2 * (m + 6)) + (R + R) := by rw [poly2_add_self, add_zero]
          _ = (P5 (2 * (m + 6)) + R) + R := by ring
          _ = R := by rw [h0', zero_add]
      rw [heq_p]
      dsimp [R]
      rw [ih (m + 4) (by omega), ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
      have hrec : P5 (m + 6) =
          X ^ 2 * P5 (m + 4) + X ^ 4 * P5 (m + 2) + X * P5 (m + 1) + X ^ 6 * P5 m := rfl
      rw [hrec, poly2_sq_add, poly2_sq_add, poly2_sq_add]
      ring

noncomputable def UVW5 : ℕ → Polynomial (ZMod 2) × Polynomial (ZMod 2) × Polynomial (ZMod 2)
  | 0 => (0, 1, 0)
  | n + 1 =>
      let p := UVW5 n
      (X ^ 4 * p.1 ^ 4 + p.2.1 ^ 4, X ^ 3 * p.1 ^ 4, (X ^ 8 + X ^ 16) * p.1 ^ 4 + p.2.2 ^ 4)

noncomputable def U5 (n : ℕ) : Polynomial (ZMod 2) := (UVW5 n).1
noncomputable def V5 (n : ℕ) : Polynomial (ZMod 2) := (UVW5 n).2.1
noncomputable def W5 (n : ℕ) : Polynomial (ZMod 2) := (UVW5 n).2.2
noncomputable def Y5 (n : ℕ) : Polynomial (ZMod 2) := X ^ 8 * (U5 n) ^ 2 + (W5 n) ^ 2

lemma UVW5_succ (n : ℕ) :
    U5 (n + 1) = X ^ 4 * (U5 n) ^ 4 + (V5 n) ^ 4 ∧
      V5 (n + 1) = X ^ 3 * (U5 n) ^ 4 ∧
      W5 (n + 1) = (X ^ 8 + X ^ 16) * (U5 n) ^ 4 + (W5 n) ^ 4 :=
  ⟨rfl, rfl, rfl⟩

lemma Y8_and_Y16_mod_M5 :
    let Y : Polynomial (Polynomial (ZMod 2)) := Polynomial.X
    (∃ Q8, Y ^ 8 = Polynomial.C X * Y ^ 3 + Polynomial.C (X ^ 3) * Y +
        Polynomial.C (X ^ 8) + Q8 * M5_poly) ∧
      (∃ Q16, Y ^ 16 = Polynomial.C (X ^ 4) * Y ^ 4 + Polynomial.C (X ^ 3) * Y +
        Polynomial.C (X ^ 8 + X ^ 16) + Q16 * M5_poly) := by
  intro Y
  have h8 : Y ^ 8 = Polynomial.C X * Y ^ 3 + Polynomial.C (X ^ 3) * Y +
      Polynomial.C (X ^ 8) + (Y ^ 2 + Polynomial.C (X ^ 2)) * M5_poly := by
    dsimp [Y, M5_poly]
    set cancel : Polynomial (Polynomial (ZMod 2)) :=
        Polynomial.C (X ^ 2) * Polynomial.X ^ 6 +
        Polynomial.C (X ^ 4) * Polynomial.X ^ 4 + Polynomial.C (X ^ 6) * Polynomial.X ^ 2 +
        (Polynomial.C X * Polynomial.X ^ 3 + Polynomial.C (X ^ 3) * Polynomial.X +
          Polynomial.C (X ^ 8))
    have hc := polyR_add_self cancel
    calc (Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ 8
        = Polynomial.X ^ 8 + (cancel + cancel) := by rw [hc, add_zero]
      _ = _ := by dsimp [cancel]; simp only [map_pow]; ring
  refine ⟨⟨Y ^ 2 + Polynomial.C (X ^ 2), h8⟩, ?_⟩
  have h16_sq := congrArg (fun G => G ^ 2) h8
  rw [show (Y ^ 8) ^ 2 = Y ^ 16 by dsimp [Y]; ring,
    polyR_sq_add, polyR_sq_add, polyR_sq_add] at h16_sq
  have hM_shift : Polynomial.C (X ^ 2) * Y ^ 6 + Polynomial.C (X ^ 6) * Y ^ 2 =
      Polynomial.C (X ^ 4) * Y ^ 4 + Polynomial.C (X ^ 3) * Y + Polynomial.C (X ^ 8) +
        Polynomial.C (X ^ 2) * M5_poly := by
    dsimp [Y, M5_poly]
    set c2 : Polynomial (Polynomial (ZMod 2)) :=
        Polynomial.C (X ^ 4) * Polynomial.X ^ 4 +
        Polynomial.C (X ^ 3) * Polynomial.X + Polynomial.C (X ^ 8)
    have hc2 := polyR_add_self c2
    calc Polynomial.C (X ^ 2) * Polynomial.X ^ 6 + Polynomial.C (X ^ 6) * Polynomial.X ^ 2
        = (Polynomial.C (X ^ 2) * Polynomial.X ^ 6 + Polynomial.C (X ^ 6) * Polynomial.X ^ 2) +
            (c2 + c2) := by rw [hc2, add_zero]
      _ = _ := by dsimp [c2]; simp only [map_pow]; ring
  refine ⟨(Y ^ 2 + Polynomial.C (X ^ 2)) ^ 2 * M5_poly + Polynomial.C (X ^ 2), ?_⟩
  rw [h16_sq]
  simp only [mul_pow, ← Polynomial.C_pow, ← pow_mul]
  have h16_lhs :
      Polynomial.C (X ^ 2) * Y ^ 6 + Polynomial.C (X ^ 6) * Y ^ 2 +
        Polynomial.C (X ^ 16) + (Y ^ 2 + Polynomial.C (X ^ 2)) ^ 2 * M5_poly ^ 2 =
      (Polynomial.C (X ^ 2) * Y ^ 6 + Polynomial.C (X ^ 6) * Y ^ 2) +
        Polynomial.C (X ^ 16) + (Y ^ 2 + Polynomial.C (X ^ 2)) ^ 2 * M5_poly ^ 2 := by ring
  rw [h16_lhs, hM_shift, map_add]
  ring

lemma Y_pow_four_pow_mod_M5 (n : ℕ) :
    ∃ K : Polynomial (Polynomial (ZMod 2)),
      (Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (4 ^ n) =
        Polynomial.C (U5 n) * Polynomial.X ^ 4 + Polynomial.C (V5 n) * Polynomial.X +
          Polynomial.C (W5 n) + K * M5_poly := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    simp [U5, V5, W5, UVW5]
  | succ n ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨_, ⟨Q16, h16⟩⟩ := Y8_and_Y16_mod_M5
    obtain ⟨hU, hV, hW⟩ := UVW5_succ n
    have hp4 : (Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (4 ^ (n + 1)) =
        ((Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (4 ^ n)) ^ 4 := by
      rw [← pow_mul, pow_succ]
    rw [hp4, hK, polyR_pow4_add, polyR_pow4_add, polyR_pow4_add]
    refine ⟨Polynomial.C ((U5 n) ^ 4) * Q16 + K ^ 4 * M5_poly ^ 3, ?_⟩
    simp only [mul_pow, ← Polynomial.C_pow, ← pow_mul]
    rw [h16, hU, hV, hW]
    simp only [map_add, map_mul]
    ring

lemma lemP51 (n k : ℕ) :
    P5 (4 ^ n + k) = W5 n * P5 k + V5 n * P5 (k + 1) + U5 n * P5 (k + 4) ∧
      P5 (2 * 4 ^ n + k) =
        Y5 n * P5 k + X ^ 3 * (U5 n) ^ 2 * P5 (k + 1) +
          (V5 n) ^ 2 * P5 (k + 2) + X * (U5 n) ^ 2 * P5 (k + 3) := by
  obtain ⟨K, hK⟩ := Y_pow_four_pow_mod_M5 n
  constructor
  · have hmul := congrArg (fun G => tr5 (G * Polynomial.X ^ k)) hK
    have hlhs : tr5 ((Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (4 ^ n) *
        Polynomial.X ^ k) = P5 (4 ^ n + k) := by
      rw [← pow_add, tr5_X_pow]
    have hrhs : tr5 ((Polynomial.C (U5 n) * Polynomial.X ^ 4 +
        Polynomial.C (V5 n) * Polynomial.X + Polynomial.C (W5 n) + K * M5_poly) *
        Polynomial.X ^ k) =
        W5 n * P5 k + V5 n * P5 (k + 1) + U5 n * P5 (k + 4) := by
      have hexp : (Polynomial.C (U5 n) * Polynomial.X ^ 4 +
          Polynomial.C (V5 n) * Polynomial.X + Polynomial.C (W5 n) + K * M5_poly) *
          Polynomial.X ^ k =
          Polynomial.C (W5 n) * Polynomial.X ^ k +
            Polynomial.C (V5 n) * Polynomial.X ^ (k + 1) +
            Polynomial.C (U5 n) * Polynomial.X ^ (k + 4) +
            (K * Polynomial.X ^ k) * M5_poly := by
        simp only [pow_add, pow_one]; ring
      rw [hexp, tr5_add, tr5_add, tr5_add,
        tr5_C_mul_X_pow, tr5_C_mul_X_pow, tr5_C_mul_X_pow, tr5_mul_M5, add_zero]
    rw [hlhs, hrhs] at hmul
    exact hmul
  · obtain ⟨⟨Q8, h8⟩, _⟩ := Y8_and_Y16_mod_M5
    have hsq := congrArg (fun G => G ^ 2) hK
    rw [show ((Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (4 ^ n)) ^ 2 =
      Polynomial.X ^ (2 * 4 ^ n) by rw [← pow_mul, mul_comm 2 (4 ^ n)],
      polyR_sq_add, polyR_sq_add, polyR_sq_add] at hsq
    simp only [mul_pow, ← Polynomial.C_pow, ← pow_mul] at hsq
    rw [h8] at hsq
    have hmul := congrArg (fun G => tr5 (G * Polynomial.X ^ k)) hsq
    have hlhs : tr5 ((Polynomial.X : Polynomial (Polynomial (ZMod 2))) ^ (2 * 4 ^ n) *
        Polynomial.X ^ k) = P5 (2 * 4 ^ n + k) := by
      rw [← pow_add, tr5_X_pow]
    have hrhs : tr5 ((Polynomial.C ((U5 n) ^ 2) *
          (Polynomial.C X * Polynomial.X ^ 3 + Polynomial.C (X ^ 3) * Polynomial.X +
            Polynomial.C (X ^ 8) + Q8 * M5_poly) +
        Polynomial.C ((V5 n) ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C ((W5 n) ^ 2) + K ^ 2 * M5_poly ^ 2) * Polynomial.X ^ k) =
        Y5 n * P5 k + X ^ 3 * (U5 n) ^ 2 * P5 (k + 1) +
          (V5 n) ^ 2 * P5 (k + 2) + X * (U5 n) ^ 2 * P5 (k + 3) := by
      have hexp : (Polynomial.C ((U5 n) ^ 2) *
            (Polynomial.C X * Polynomial.X ^ 3 + Polynomial.C (X ^ 3) * Polynomial.X +
              Polynomial.C (X ^ 8) + Q8 * M5_poly) +
          Polynomial.C ((V5 n) ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C ((W5 n) ^ 2) + K ^ 2 * M5_poly ^ 2) * Polynomial.X ^ k =
          Polynomial.C (Y5 n) * Polynomial.X ^ k +
            Polynomial.C (X ^ 3 * (U5 n) ^ 2) * Polynomial.X ^ (k + 1) +
            Polynomial.C ((V5 n) ^ 2) * Polynomial.X ^ (k + 2) +
            Polynomial.C (X * (U5 n) ^ 2) * Polynomial.X ^ (k + 3) +
            ((Polynomial.C ((U5 n) ^ 2) * Q8 + K ^ 2 * M5_poly) * Polynomial.X ^ k) *
              M5_poly := by
        unfold Y5
        simp only [map_add, map_mul, pow_add, pow_one]
        ring
      rw [hexp, tr5_add, tr5_add, tr5_add, tr5_add,
        tr5_C_mul_X_pow, tr5_C_mul_X_pow, tr5_C_mul_X_pow, tr5_C_mul_X_pow, tr5_mul_M5, add_zero]
    rw [hlhs, hrhs] at hmul
    exact hmul

lemma UVW5_core : ∀ k : ℕ,
    let n := k + 2
    (IsEvenPoly (U5 n) ∧ (aSeq n - 1) ∈ (U5 n).support ∧
      (∀ j ∈ (U5 n).support, j ≤ aSeq n - 1) ∧ HBound (2 ^ (k + 1) - 1) (U5 n)) ∧
    (IsOddPoly (V5 n) ∧ HBound (2 ^ (k + 1) - 1) (V5 n) ∧
      HBound (2 ^ (k + 2) - 2) ((V5 n) ^ 2)) ∧
    (IsEvenPoly (W5 n) ∧ 4 ^ n ∈ (W5 n).support ∧
      (∀ j ∈ (W5 n).support, j ≤ 4 ^ n) ∧ HBound (2 ^ (k + 1)) (W5 n)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hsup_mon : ∀ r : ℕ, (X ^ r : Polynomial (ZMod 2)).support = {r} := by
      intro r; ext j
      rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow, Finset.mem_singleton]
      split_ifs with h <;> simp [h]
    rcases k with _ | k'
    · dsimp only
      have hU2 : U5 2 = X ^ 4 := by
        change X ^ 4 * (X ^ 4 * 0 ^ 4 + 1 ^ 4) ^ 4 + (X ^ 3 * 0 ^ 4) ^ 4 = X ^ 4
        ring
      have hV2 : V5 2 = X ^ 3 := by
        change X ^ 3 * (X ^ 4 * 0 ^ 4 + 1 ^ 4) ^ 4 = X ^ 3
        ring
      have hV2_sq : (V5 2) ^ 2 = X ^ 6 := by rw [hV2]; ring
      have hW2 : W5 2 = X ^ 8 + X ^ 16 := by
        change (X ^ 8 + X ^ 16) * (X ^ 4 * 0 ^ 4 + 1 ^ 4) ^ 4 +
            ((X ^ 8 + X ^ 16) * 0 ^ 4 + 0 ^ 4) ^ 4 = X ^ 8 + X ^ 16
        ring
      have ha2 : aSeq 2 - 1 = 4 := by decide
      rw [hV2_sq, hU2, hV2, hW2, ha2]
      have hW_sup : ∀ j ∈ (X ^ 8 + X ^ 16 : Polynomial (ZMod 2)).support, j = 8 ∨ j = 16 := by
        intro j hj
        rcases Finset.mem_union.mp (Polynomial.support_add hj) with h8 | h16
        · rw [hsup_mon] at h8; exact Or.inl (Finset.mem_singleton.mp h8)
        · rw [hsup_mon] at h16; exact Or.inr (Finset.mem_singleton.mp h16)
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
      · intro j hj; rw [hsup_mon] at hj; rw [Finset.mem_singleton.mp hj]
      · rw [hsup_mon]; simp
      · intro j hj; rw [hsup_mon] at hj; rw [Finset.mem_singleton.mp hj]
      · intro j hj; rw [hsup_mon] at hj; rw [Finset.mem_singleton.mp hj]
        rw [hk_dec]; decide
      · intro j hj; rw [hsup_mon] at hj; rw [Finset.mem_singleton.mp hj]
      · intro j hj; rw [hsup_mon] at hj; rw [Finset.mem_singleton.mp hj]
        rw [hk_dec]; decide
      · intro j hj; rw [hsup_mon] at hj; rw [Finset.mem_singleton.mp hj]
        rw [hk_dec]; decide
      · intro j hj; rcases hW_sup j hj with rfl | rfl <;> decide
      · rw [Polynomial.mem_support_iff, coeff_add, coeff_X_pow, coeff_X_pow]; decide
      · intro j hj; rcases hW_sup j hj with rfl | rfl <;> decide
      · intro j hj; rcases hW_sup j hj with rfl | rfl <;> (rw [hk_dec]; decide)
    · dsimp only
      change (IsEvenPoly (U5 (k' + 3)) ∧ (aSeq (k' + 3) - 1) ∈ (U5 (k' + 3)).support ∧
        (∀ j ∈ (U5 (k' + 3)).support, j ≤ aSeq (k' + 3) - 1) ∧
        HBound ((2 : ℤ) ^ (k' + 2) - 1) (U5 (k' + 3))) ∧
        (IsOddPoly (V5 (k' + 3)) ∧ HBound ((2 : ℤ) ^ (k' + 2) - 1) (V5 (k' + 3)) ∧
          HBound ((2 : ℤ) ^ (k' + 3) - 2) ((V5 (k' + 3)) ^ 2)) ∧
        (IsEvenPoly (W5 (k' + 3)) ∧ 4 ^ (k' + 3) ∈ (W5 (k' + 3)).support ∧
          (∀ j ∈ (W5 (k' + 3)).support, j ≤ 4 ^ (k' + 3)) ∧
          HBound ((2 : ℤ) ^ (k' + 2)) (W5 (k' + 3)))
      obtain ⟨⟨heU, hmemU, hdegU, hbU⟩, ⟨hoV, hbV, hbV2⟩, ⟨heW, hmemW, hdegW, hbW⟩⟩ :=
        ih k' (by omega)
      obtain ⟨hU_rec, hV_rec, hW_rec⟩ := UVW5_succ (k' + 2)
      have han_prev := aSeq_pos (n := k' + 2) (by omega)
      have ha_next : aSeq (k' + 3) - 1 = 4 * (aSeq (k' + 2) - 1) + 4 := by
        simp only [aSeq]; omega
      have hU4_even : IsEvenPoly ((U5 (k' + 2)) ^ 4) := by
        intro j hj; obtain ⟨d, _, rfl⟩ := mem_support_pow4.mp hj; omega
      have hU4_hb : HBound (2 * (2 ^ (k' + 1) - 1)) ((U5 (k' + 2)) ^ 4) :=
        HBound_pow4_even heU hbU
      have hX4_even : IsEvenPoly (X ^ 4) := by
        intro j hj; rw [hsup_mon] at hj; rw [Finset.mem_singleton.mp hj]
      have hX4_hb : HBound 1 (X ^ 4) := by
        intro j hj; rw [hsup_mon] at hj; rw [Finset.mem_singleton.mp hj]; rw [hk_dec]; decide
      have hX3_hb : HBound 1 (X ^ 3) := by
        intro j hj; rw [hsup_mon] at hj; rw [Finset.mem_singleton.mp hj]; rw [hk_dec]; decide
      have hX6_even : IsEvenPoly (X ^ 6) := by
        intro j hj; rw [hsup_mon] at hj; rw [Finset.mem_singleton.mp hj]
      have hX6_hb : HBound 2 (X ^ 6) := by
        intro j hj; rw [hsup_mon] at hj; rw [Finset.mem_singleton.mp hj]; rw [hk_dec]; decide
      have hX8_16_even : IsEvenPoly (X ^ 8 + X ^ 16) := by
        intro j hj
        rcases Finset.mem_union.mp (Polynomial.support_add hj) with h8 | h16
        · rw [hsup_mon] at h8; rw [Finset.mem_singleton.mp h8]
        · rw [hsup_mon] at h16; rw [Finset.mem_singleton.mp h16]
      have hX8_16_hb : HBound 2 (X ^ 8 + X ^ 16) := by
        intro j hj
        rcases Finset.mem_union.mp (Polynomial.support_add hj) with h8 | h16
        · rw [hsup_mon] at h8; rw [Finset.mem_singleton.mp h8]; rw [hk_dec]; decide
        · rw [hsup_mon] at h16; rw [Finset.mem_singleton.mp h16]; rw [hk_dec]; decide
      have hp0_pos : (1 : ℤ) ≤ (2 : ℤ) ^ k' := one_le_pow₀ (by norm_num)
      have hp0 : (2 : ℤ) ^ (k' + 1) = 2 * (2 : ℤ) ^ k' := by ring
      have hp1 : (2 : ℤ) ^ (k' + 2) = 2 * (2 : ℤ) ^ (k' + 1) := by ring
      have hp2 : (2 : ℤ) ^ (k' + 3) = 2 * (2 : ℤ) ^ (k' + 2) := by ring
      -- Bound and degree of V5(k'+2)^4:
      have hV4_even : IsEvenPoly ((V5 (k' + 2)) ^ 4) := by
        intro j hj; obtain ⟨d, _, rfl⟩ := mem_support_pow4.mp hj; omega
      have hV4_deg : ∀ j ∈ ((V5 (k' + 2)) ^ 4).support, j < aSeq (k' + 3) - 1 := by
        rcases k' with _ | k''
        · -- k' = 0: V5 2 = X^3, (V5 2)^4 = X^12, aSeq 3 - 1 = 20
          intro j hj
          have hV2 : V5 2 = X ^ 3 := by
            change X ^ 3 * (X ^ 4 * 0 ^ 4 + 1 ^ 4) ^ 4 = X ^ 3; ring
          rw [hV2, show (X ^ 3 : Polynomial (ZMod 2)) ^ 4 = X ^ 12 by ring, hsup_mon] at hj
          rw [Finset.mem_singleton.mp hj]; decide
        · intro j hj
          obtain ⟨_, _, hdegU_prev, _⟩ := (ih k'' (by omega)).1
          have hV_prev : V5 (k'' + 3) = X ^ 3 * (U5 (k'' + 2)) ^ 4 := rfl
          obtain ⟨d, hd, rfl⟩ := mem_support_pow4.mp hj
          rw [hV_prev, Polynomial.mem_support_iff, coeff_X_pow_mul_shift] at hd
          split_ifs at hd with hd3
          · obtain ⟨e, he, heq_e⟩ := mem_support_pow4.mp (Polynomial.mem_support_iff.mpr hd)
            have he_le := hdegU_prev e he
            have ha_p1 := aSeq_pos (n := k'' + 2) (by omega)
            have ha_step1 : aSeq (k'' + 3) = 4 * aSeq (k'' + 2) + 1 := rfl
            have ha_step2 : aSeq (k'' + 4) = 4 * aSeq (k'' + 3) + 1 := rfl
            change 4 * d < aSeq (k'' + 4) - 1
            omega
          · exact absurd rfl hd
      have hV4_hb : HBound (2 ^ (k' + 2) - 1) ((V5 (k' + 2)) ^ 4) :=
        HBound_mono (HBound_pow4_odd hoV hbV) (by omega)
      -- U5 (k' + 3) part:
      have hU_part1_hb : HBound (2 ^ (k' + 2) - 1) (X ^ 4 * (U5 (k' + 2)) ^ 4) :=
        HBound_mono (HBound_mul_not_both_odd (Or.inl hX4_even) hX4_hb hU4_hb) (by omega)
      have hU_part1_deg : ∀ j ∈ (X ^ 4 * (U5 (k' + 2)) ^ 4).support, j ≤ aSeq (k' + 3) - 1 := by
        intro j hj
        rw [Polynomial.mem_support_iff, coeff_X_pow_mul_shift] at hj
        split_ifs at hj with hj4
        · obtain ⟨d, hd, heq_d⟩ := mem_support_pow4.mp (Polynomial.mem_support_iff.mpr hj)
          have := hdegU d hd
          omega
        · exact absurd rfl hj
      have hU_next_mem : aSeq (k' + 3) - 1 ∈ (U5 (k' + 3)).support := by
        rw [hU_rec, Polynomial.mem_support_iff, coeff_add]
        have hc2 : ((V5 (k' + 2)) ^ 4).coeff (aSeq (k' + 3) - 1) = 0 := by
          rw [← Polynomial.notMem_support_iff]
          intro hbad
          exact (lt_irrefl _) (hV4_deg _ hbad)
        have hc1 : (X ^ 4 * (U5 (k' + 2)) ^ 4).coeff (aSeq (k' + 3) - 1) ≠ 0 := by
          rw [ha_next, coeff_X_pow_mul]
          rw [← Polynomial.mem_support_iff]
          exact mem_support_pow4.mpr ⟨aSeq (k' + 2) - 1, hmemU, rfl⟩
        rw [hc2, add_zero]; exact hc1
      -- W5 (k' + 3) part:
      have hW_part1_deg :
          ∀ j ∈ ((X ^ 8 + X ^ 16) * (U5 (k' + 2)) ^ 4).support, j < 4 ^ (k' + 3) := by
        intro j hj
        rw [add_mul] at hj
        have hbound_a := three_mul_aSeq (k' + 2)
        have h4_ge : 16 ≤ 4 ^ (k' + 2) := by
          calc 16 = 4 ^ 2 := by decide
            _ ≤ 4 ^ (k' + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow_step : 4 ^ (k' + 3) = 4 * 4 ^ (k' + 2) := by ring
        rcases Finset.mem_union.mp (Polynomial.support_add hj) with hj8 | hj16
        · rw [Polynomial.mem_support_iff, coeff_X_pow_mul_shift] at hj8
          split_ifs at hj8 with h8
          · obtain ⟨d, hd, heq_d⟩ := mem_support_pow4.mp (Polynomial.mem_support_iff.mpr hj8)
            have := hdegU d hd; omega
          · exact absurd rfl hj8
        · rw [Polynomial.mem_support_iff, coeff_X_pow_mul_shift] at hj16
          split_ifs at hj16 with h16
          · obtain ⟨d, hd, heq_d⟩ := mem_support_pow4.mp (Polynomial.mem_support_iff.mpr hj16)
            have := hdegU d hd; omega
          · exact absurd rfl hj16
      have hW_next_mem : 4 ^ (k' + 3) ∈ (W5 (k' + 3)).support := by
        rw [hW_rec, Polynomial.mem_support_iff, coeff_add]
        have hc1 : ((X ^ 8 + X ^ 16) * (U5 (k' + 2)) ^ 4).coeff (4 ^ (k' + 3)) = 0 := by
          rw [← Polynomial.notMem_support_iff]
          intro hbad; exact (lt_irrefl _) (hW_part1_deg _ hbad)
        have hc2 : ((W5 (k' + 2)) ^ 4).coeff (4 ^ (k' + 3)) ≠ 0 := by
          rw [← Polynomial.mem_support_iff]
          exact mem_support_pow4.mpr ⟨4 ^ (k' + 2), hmemW, by ring⟩
        rw [hc1, zero_add]; exact hc2
      refine ⟨⟨?_, hU_next_mem, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, hW_next_mem, ?_, ?_⟩⟩
      · rw [hU_rec]; intro j hj
        rcases Finset.mem_union.mp (Polynomial.support_add hj) with h1 | h2
        · rw [Polynomial.mem_support_iff, coeff_X_pow_mul_shift] at h1
          split_ifs at h1 with hj4
          · have := hU4_even (j - 4) (Polynomial.mem_support_iff.mpr h1); omega
          · exact absurd rfl h1
        · exact hV4_even j h2
      · rw [hU_rec]; intro j hj
        rcases Finset.mem_union.mp (Polynomial.support_add hj) with h1 | h2
        · exact hU_part1_deg j h1
        · exact le_of_lt (hV4_deg j h2)
      · rw [hU_rec]; exact HBound_add hU_part1_hb hV4_hb
      · rw [hV_rec]; intro j hj
        rw [Polynomial.mem_support_iff, coeff_X_pow_mul_shift] at hj
        split_ifs at hj with hj3
        · have := hU4_even (j - 3) (Polynomial.mem_support_iff.mpr hj); omega
        · exact absurd rfl hj
      · rw [hV_rec]
        exact HBound_mono (HBound_mul_not_both_odd (Or.inr hU4_even) hX3_hb hU4_hb) (by omega)
      · have hV_sq : (V5 (k' + 3)) ^ 2 = X ^ 6 * ((U5 (k' + 2)) ^ 2) ^ 4 := by
          rw [hV_rec]; ring
        rw [hV_sq]
        have hU2_even : IsEvenPoly ((U5 (k' + 2)) ^ 2) := by
          intro j hj; obtain ⟨d, _, rfl⟩ := mem_support_sq.mp hj; omega
        have hU2_hb : HBound (2 ^ (k' + 2) - 2) ((U5 (k' + 2)) ^ 2) :=
          HBound_mono (HBound_sq_even heU hbU) (by omega)
        have hU24_even : IsEvenPoly (((U5 (k' + 2)) ^ 2) ^ 4) := by
          intro j hj; obtain ⟨d, _, rfl⟩ := mem_support_pow4.mp hj; omega
        have hU24_hb : HBound (2 * (2 ^ (k' + 2) - 2)) (((U5 (k' + 2)) ^ 2) ^ 4) :=
          HBound_pow4_even hU2_even hU2_hb
        exact HBound_mono (HBound_mul_not_both_odd (Or.inl hX6_even) hX6_hb hU24_hb) (by omega)
      · rw [hW_rec]; intro j hj
        rcases Finset.mem_union.mp (Polynomial.support_add hj) with h1 | h2
        · rw [add_mul] at h1
          rcases Finset.mem_union.mp (Polynomial.support_add h1) with h8 | h16
          · rw [Polynomial.mem_support_iff, coeff_X_pow_mul_shift] at h8
            split_ifs at h8 with hle
            · have := hU4_even (j - 8) (Polynomial.mem_support_iff.mpr h8); omega
            · exact absurd rfl h8
          · rw [Polynomial.mem_support_iff, coeff_X_pow_mul_shift] at h16
            split_ifs at h16 with hle
            · have := hU4_even (j - 16) (Polynomial.mem_support_iff.mpr h16); omega
            · exact absurd rfl h16
        · obtain ⟨d, _, rfl⟩ := mem_support_pow4.mp h2; omega
      · rw [hW_rec]; intro j hj
        rcases Finset.mem_union.mp (Polynomial.support_add hj) with h1 | h2
        · exact le_of_lt (hW_part1_deg j h1)
        · obtain ⟨d, hd, rfl⟩ := mem_support_pow4.mp h2
          have := hdegW d hd
          have hp4 : 4 ^ (k' + 3) = 4 * 4 ^ (k' + 2) := by ring
          omega
      · rw [hW_rec]
        have hW1 : HBound ((2 : ℤ) ^ (k' + 2)) ((X ^ 8 + X ^ 16) * (U5 (k' + 2)) ^ 4) :=
          HBound_mono
            (HBound_mul_not_both_odd (Or.inl hX8_16_even) hX8_16_hb hU4_hb) (by omega)
        have hW2 : HBound ((2 : ℤ) ^ (k' + 2)) ((W5 (k' + 2)) ^ 4) :=
          HBound_mono (HBound_pow4_even heW hbW) (by omega)
        exact HBound_add hW1 hW2

set_option maxHeartbeats 800000 in
lemma lemP50 (n : ℕ) (hn : 2 ≤ n) :
    IsEvenPoly (U5 n) ∧ IsEvenPoly ((U5 n) ^ 2) ∧
      HasDom (aSeq n - 1) (U5 n) ∧ HBound (2 ^ (n - 1) - 1) (U5 n) ∧
      HBound (2 ^ n - 2) ((U5 n) ^ 2) ∧ HBound (2 ^ n - 2) (X * (U5 n) ^ 2) ∧
      HBound (2 ^ n - 1) (X ^ 3 * (U5 n) ^ 2) ∧
      IsOddPoly (V5 n) ∧ IsEvenPoly ((V5 n) ^ 2) ∧
      HBound (2 ^ (n - 1) - 1) (V5 n) ∧ HBound (2 ^ n - 2) ((V5 n) ^ 2) ∧
      IsEvenPoly (W5 n) ∧ HasDom (4 ^ n) (W5 n) ∧ HBound (2 ^ (n - 1)) (W5 n) ∧
      IsEvenPoly (Y5 n) ∧ HasDom (2 * 4 ^ n) (Y5 n) ∧ HBound (2 ^ n) (Y5 n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [show k + 2 - 1 = k + 1 by omega]
  obtain ⟨⟨heU, hmemU, _, hbU⟩, ⟨hoV, hbV, hbV2⟩, ⟨heW, hmemW, _, hbW⟩⟩ := UVW5_core k
  have hsup_mon : ∀ r : ℕ, (X ^ r : Polynomial (ZMod 2)).support = {r} := by
    intro r; ext j
    rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow, Finset.mem_singleton]
    split_ifs with h <;> simp [h]
  have heU2 : IsEvenPoly ((U5 (k + 2)) ^ 2) := by
    intro j hj; obtain ⟨d, _, rfl⟩ := mem_support_sq.mp hj; omega
  have heV2 : IsEvenPoly ((V5 (k + 2)) ^ 2) := by
    intro j hj; obtain ⟨d, _, rfl⟩ := mem_support_sq.mp hj; omega
  have heW2 : IsEvenPoly ((W5 (k + 2)) ^ 2) := by
    intro j hj; obtain ⟨d, _, rfl⟩ := mem_support_sq.mp hj; omega
  have hp1 : (2 : ℤ) ^ (k + 2) = 2 * (2 : ℤ) ^ (k + 1) := by ring
  have hbU2 : HBound (2 ^ (k + 2) - 2) ((U5 (k + 2)) ^ 2) :=
    HBound_mono (HBound_sq_even heU hbU) (by omega)
  have hX1_hb : HBound 0 (X : Polynomial (ZMod 2)) := by
    rw [← pow_one X]; intro j hj; rw [hsup_mon] at hj; rw [Finset.mem_singleton.mp hj]
    rw [hk_dec]; decide
  have hX3_hb : HBound 1 (X ^ 3 : Polynomial (ZMod 2)) := by
    intro j hj; rw [hsup_mon] at hj; rw [Finset.mem_singleton.mp hj]; rw [hk_dec]; decide
  have hbXU2 : HBound (2 ^ (k + 2) - 2) (X * (U5 (k + 2)) ^ 2) :=
    HBound_mono (HBound_mul_not_both_odd (Or.inr heU2) hX1_hb hbU2) (by omega)
  have hbX3U2 : HBound (2 ^ (k + 2) - 1) (X ^ 3 * (U5 (k + 2)) ^ 2) :=
    HBound_mono (HBound_mul_not_both_odd (Or.inr heU2) hX3_hb hbU2) (by omega)
  -- Dominant exponent of U5 (k + 2):
  have ha_c := code_aSeq_props (k + 2) (by omega)
  simp only [show k + 2 - 1 = k + 1 by omega] at ha_c
  have han_p := aSeq_pos (n := k + 2) (by omega)
  have ha_even : (aSeq (k + 2) - 1) % 2 = 0 := by omega
  have hdomU : HasDom (aSeq (k + 2) - 1) (U5 (k + 2)) := by
    apply HasDom_of_HBound_zero_n3 hmemU ha_c.2.2.2.1
    · intro j hj; rw [heU j hj, ha_even]
    · rw [ha_c.2.2.2.2.2.1]
      have hp_pos : (1 : ℕ) ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
      have hcast : ((2 ^ (k + 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (k + 1) - 1 := by
        rw [Nat.cast_sub hp_pos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      rw [hcast]
      exact hbU
  -- Dominant exponent of W5 (k + 2):
  have hc_pow4 := code_pow4_add (n := k + 2) (m := 0) (by omega) (by positivity)
  simp only [show k + 2 - 1 = k + 1 by omega, add_zero] at hc_pow4
  have h0_3 : n3 0 = 0 := by rw [n3_dec]; decide
  have h0_h : hk 0 = 0 := by rw [hk_dec]; decide
  rw [h0_3, h0_h, add_zero] at hc_pow4
  have hpow4_even : 4 ^ (k + 2) % 2 = 0 := by
    have : 4 ^ (k + 2) = 2 * (2 * 4 ^ (k + 1)) := by ring
    omega
  have hdomW : HasDom (4 ^ (k + 2)) (W5 (k + 2)) := by
    apply HasDom_of_HBound_zero_n3 hmemW hc_pow4.1
    · intro j hj; rw [heW j hj, hpow4_even]
    · rw [hc_pow4.2.2]; exact hbW
  -- Dominant exponent of Y5 (k + 2) = X ^ 8 * (U5 (k + 2)) ^ 2 + (W5 (k + 2)) ^ 2:
  have hb_X8U2 : HBound (2 ^ (k + 2) - 2) (X ^ 8 * (U5 (k + 2)) ^ 2) := by
    rcases k with _ | k'
    · have hU2 : U5 2 = X ^ 4 := by
        change X ^ 4 * (X ^ 4 * 0 ^ 4 + 1 ^ 4) ^ 4 + (X ^ 3 * 0 ^ 4) ^ 4 = X ^ 4; ring
      rw [hU2, show (X ^ 8 * (X ^ 4) ^ 2 : Polynomial (ZMod 2)) = X ^ 16 by ring]
      intro j hj; rw [hsup_mon] at hj; rw [Finset.mem_singleton.mp hj]; rw [hk_dec]; decide
    · obtain ⟨⟨heU_p, _, _, hbU_p⟩, ⟨_, _, hbV2_p⟩, _⟩ := UVW5_core k'
      have hU_rec : (U5 (k' + 3)) ^ 2 =
          X ^ 8 * ((U5 (k' + 2)) ^ 2) ^ 4 + ((V5 (k' + 2)) ^ 2) ^ 4 := by
        have ht1 : (X ^ 4 * (U5 (k' + 2)) ^ 4) ^ 2 = X ^ 8 * ((U5 (k' + 2)) ^ 2) ^ 4 := by ring
        have ht2 : ((V5 (k' + 2)) ^ 4) ^ 2 = ((V5 (k' + 2)) ^ 2) ^ 4 := by ring
        rw [(UVW5_succ (k' + 2)).1, poly2_sq_add, ht1, ht2]
      have hmul8 : X ^ 8 * (U5 (k' + 3)) ^ 2 =
          X ^ 16 * ((U5 (k' + 2)) ^ 2) ^ 4 + X ^ 8 * ((V5 (k' + 2)) ^ 2) ^ 4 := by
        rw [hU_rec]; ring
      rw [hmul8]
      have heU2_p : IsEvenPoly ((U5 (k' + 2)) ^ 2) := by
        intro j hj; obtain ⟨d, _, rfl⟩ := mem_support_sq.mp hj; omega
      have heV2_p : IsEvenPoly ((V5 (k' + 2)) ^ 2) := by
        intro j hj; obtain ⟨d, _, rfl⟩ := mem_support_sq.mp hj; omega
      have hbU2_p : HBound (2 ^ (k' + 2) - 2) ((U5 (k' + 2)) ^ 2) :=
        HBound_mono (HBound_sq_even heU_p (by exact hbU_p)) (by ring_nf; omega)
      have hU24_even : IsEvenPoly (((U5 (k' + 2)) ^ 2) ^ 4) := by
        intro j hj; obtain ⟨d, _, rfl⟩ := mem_support_pow4.mp hj; omega
      have hV24_even : IsEvenPoly (((V5 (k' + 2)) ^ 2) ^ 4) := by
        intro j hj; obtain ⟨d, _, rfl⟩ := mem_support_pow4.mp hj; omega
      have hX16_even : IsEvenPoly (X ^ 16) := by
        intro j hj; rw [hsup_mon] at hj; rw [Finset.mem_singleton.mp hj]
      have hX8_even : IsEvenPoly (X ^ 8) := by
        intro j hj; rw [hsup_mon] at hj; rw [Finset.mem_singleton.mp hj]
      have hX16_hb : HBound 2 (X ^ 16) := by
        intro j hj; rw [hsup_mon] at hj; rw [Finset.mem_singleton.mp hj]; rw [hk_dec]; decide
      have hX8_hb : HBound 2 (X ^ 8) := by
        intro j hj; rw [hsup_mon] at hj; rw [Finset.mem_singleton.mp hj]; rw [hk_dec]; decide
      have hp0_s : (1 : ℤ) ≤ (2 : ℤ) ^ k' := one_le_pow₀ (by norm_num)
      have hp1_s : (2 : ℤ) ^ (k' + 2) = 4 * (2 : ℤ) ^ k' := by ring
      have hp_step : (2 : ℤ) ^ (k' + 3) = 2 * (2 : ℤ) ^ (k' + 2) := by ring
      have hb1 : HBound ((2 : ℤ) ^ (k' + 3) - 2) (X ^ 16 * ((U5 (k' + 2)) ^ 2) ^ 4) :=
        HBound_mono (HBound_mul_not_both_odd (Or.inl hX16_even) hX16_hb
          (HBound_pow4_even heU2_p hbU2_p)) (by omega)
      have hb2 : HBound ((2 : ℤ) ^ (k' + 3) - 2) (X ^ 8 * ((V5 (k' + 2)) ^ 2) ^ 4) :=
        HBound_mono (HBound_mul_not_both_odd (Or.inl hX8_even) hX8_hb
          (HBound_pow4_even heV2_p hbV2_p)) (by omega)
      exact HBound_add hb1 hb2
  have hc_2pow4 := code_two_pow4_add (n := k + 2) (m := 0) (by omega) (by positivity)
  rw [add_zero, h0_h, add_zero] at hc_2pow4
  have hdomW2 : HasDom (2 * 4 ^ (k + 2)) ((W5 (k + 2)) ^ 2) := by
    refine ⟨mem_support_sq.mpr ⟨4 ^ (k + 2), hmemW, rfl⟩, fun j hj => ?_⟩
    obtain ⟨d, hd, rfl⟩ := mem_support_sq.mp hj
    obtain ⟨_, _, hhd⟩ := hk_mul2_even (heW d hd)
    have hd_hb : hk d ≤ 2 ^ (k + 1) := by exact_mod_cast hbW d hd
    have hd_5 : n5 d ≤ hk d := by rw [hk_eq_n3_add_n5]; omega
    have h2_pow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    rcases lt_or_eq_of_le (show hk (2 * d) ≤ 2 ^ (k + 2) by omega) with hlt | heq
    · exact Or.inl (Or.inl (by rw [hc_2pow4.2.2]; exact hlt))
    · have hd_5eq : n5 d = 2 ^ (k + 1) := by omega
      have hd_3eq : n3 d = 0 := by have := hk_eq_n3_add_n5 d; omega
      have h0_5 : n5 0 = 0 := by rw [n5_dec]; decide
      have hc4_full := code_pow4_add (n := k + 2) (m := 0) (by omega) (by positivity)
      simp only [show k + 2 - 1 = k + 1 by omega, add_zero, h0_3, h0_5] at hc4_full
      have hd_eq : d = 4 ^ (k + 2) :=
        code_same_parity_inj ((heW d hd).trans hpow4_even.symm)
          (hd_3eq.trans hc4_full.1.symm) (hd_5eq.trans hc4_full.2.1.symm)
      subst hd_eq; exact Or.inr rfl
  have heY : IsEvenPoly (Y5 (k + 2)) := by
    unfold Y5; intro j hj
    rcases Finset.mem_union.mp (Polynomial.support_add hj) with h1 | h2
    · rw [Polynomial.mem_support_iff, coeff_X_pow_mul_shift] at h1
      split_ifs at h1 with hle
      · have := heU2 (j - 8) (Polynomial.mem_support_iff.mpr h1); omega
      · exact absurd rfl h1
    · exact heW2 j h2
  have hdomY : HasDom (2 * 4 ^ (k + 2)) (Y5 (k + 2)) := by
    unfold Y5
    apply HasDom_add_right _ hdomW2
    apply domLt_of_HBound_lt hb_X8U2
    rw [hc_2pow4.2.2]
    push_cast
    have hp_zpos : (1 : ℤ) ≤ (2 : ℤ) ^ (k + 2) := one_le_pow₀ (by norm_num)
    omega
  have hbY : HBound (2 ^ (k + 2)) (Y5 (k + 2)) := by
    have h := HBound_of_HasDom hdomY
    rwa [hc_2pow4.2.2] at h
  exact ⟨heU, heU2, hdomU, hbU, hbU2, hbXU2, hbX3U2, hoV, heV2, hbV, hbV2,
    heW, hdomW, hbW, heY, hdomY, hbY⟩

end NicolasSerreNilpotence

namespace NicolasSerreNilpotence

/-! ### Section C1: Interval lemma and mod-2 `hk` congruences -/

lemma exists_four_pow_interval : ∀ k : ℕ, 4 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ 4 ^ n ≤ k ∧ k < 4 ^ (n + 1) := by
  intro k hk4
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 4 := ⟨k - 4, by omega⟩
  clear hk4
  induction d with
  | zero => exact ⟨1, by decide, by decide, by decide⟩
  | succ d ih =>
    obtain ⟨n, hn1, hle, hlt⟩ := ih
    by_cases hlt' : d + 1 + 4 < 4 ^ (n + 1)
    · exact ⟨n, hn1, by omega, hlt'⟩
    · have heq : d + 1 + 4 = 4 ^ (n + 1) := by omega
      refine ⟨n + 1, by omega, by omega, ?_⟩
      have h4 : 4 ^ (n + 2) = 4 * 4 ^ (n + 1) := by ring
      have hp : 1 ≤ 4 ^ (n + 1) := Nat.one_le_pow (n + 1) 4 (by decide)
      omega

lemma hk_mod2_mod8 (k : ℕ) :
    hk k % 2 = (((k % 8) / 2) % 2 + ((k % 8) / 4) % 2) % 2 := by
  rw [hk_mod2_eq]
  omega

lemma P3_hk_mod2_div4 {k j : ℕ} (hk4 : k % 4 = 0) (hj : j ∈ (P3 k).support) :
    hk j % 2 = hk k % 2 := by
  have hj8 := (P3_mod8_deg k j hj).1
  have heq8 : j % 8 = k % 8 := by omega
  rw [hk_mod2_mod8 j, hk_mod2_mod8 k, heq8]

lemma P5_hk_mod2 {k j : ℕ} (hj : j ∈ (P5 k).support) :
    hk j % 2 = (hk k + k) % 2 := by
  have hj8 := (P5_mod8_deg k j hj).1
  obtain ⟨q8, c, hc, rfl⟩ : ∃ q8 c, c < 8 ∧ k = 8 * q8 + c :=
    ⟨k / 8, k % 8, Nat.mod_lt k (by decide), (Nat.div_add_mod k 8).symm⟩
  have hjc : j % 8 = (5 * c) % 8 := by omega
  have hkc8 : (8 * q8 + c) % 8 = c := by omega
  have hkc2 : (8 * q8 + c) % 2 = c % 2 := by omega
  rw [hk_mod2_mod8 j, hjc, Nat.add_mod (hk (8 * q8 + c)), hk_mod2_mod8 (8 * q8 + c), hkc8, hkc2]
  interval_cases c <;> decide

/-! ### Section C2: `propP32`, `propP32i`, and `propP32ii` for `T_3` -/

lemma propP32 : ∀ k : ℕ, HBound ((hk k : ℤ) - 1) (P3 k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_or_ge k 4 with hk4 | hk4
    · intro j hj
      rw [mem_support_P3] at hj
      rw [hk_dec j, hk_dec k]
      suffices ∀ u ∈ Finset.range (k + 1), p3Coeff k u = true →
          (hkDec u : ℤ) ≤ (hkDec k : ℤ) - 1 from this j hj.1 hj.2
      interval_cases k <;> decide
    · obtain ⟨n, hn1, hlo, hhi⟩ := exists_four_pow_interval k hk4
      have h4n_ge : 4 ≤ 4 ^ n := by
        calc 4 = 4 ^ 1 := by decide
          _ ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) hn1
      obtain ⟨heQ, heQ2, hdomQ, hdomQ2⟩ := lemP30 n hn1
      have hc4 := code_pow4_add (n := n) (m := 0) hn1 (by positivity)
      have hc24 := code_two_pow4_add (n := n) (m := 0) hn1 (by positivity)
      have h0_h : hk 0 = 0 := by rw [hk_dec]; decide
      rw [add_zero, h0_h, add_zero] at hc4 hc24
      have hbQ : HBound (2 ^ (n - 1) : ℤ) (Q3 n) := by
        have h := HBound_of_HasDom hdomQ; rwa [hc4.2.2, Nat.cast_pow, Nat.cast_ofNat] at h
      have hbQ2 : HBound (2 ^ n : ℤ) ((Q3 n) ^ 2) := by
        have h := HBound_of_HasDom hdomQ2; rwa [hc24.2.2, Nat.cast_pow, Nat.cast_ofNat] at h
      have ha_c := code_aSeq_props n hn1
      have hp_pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
      have hp2_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      have hcast1 : ((2 ^ (n - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (n - 1) := by push_cast; rfl
      have hcast2 : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
      by_cases hmid : k < 2 * 4 ^ n
      · set r := k - 4 ^ n
        have hk_eq : k = 4 ^ n + r := by omega
        have hr_lt : r < 4 ^ n := by omega
        have hkr_h : hk k = 2 ^ (n - 1) + hk r := by
          rw [hk_eq]; exact (code_pow4_add hn1 hr_lt).2.2
        have hP3_eq : P3 k = Q3 n * P3 r + X ^ aSeq n * P3 (r + 1) := by
          rw [hk_eq, (lemP31 n r).1]
        rw [hP3_eq]
        have hb1 : HBound ((hk k : ℤ) - 1) (Q3 n * P3 r) := by
          have := HBound_mul_not_both_odd (Or.inl heQ) hbQ (ih r (by omega))
          exact HBound_mono this (by omega)
        have hb2 : HBound ((hk k : ℤ) - 1) (X ^ aSeq n * P3 (r + 1)) := by
          have hb_xa : HBound ((2 ^ (n - 1) : ℤ) - 1) (X ^ aSeq n) := by
            have := HBound_X_pow (aSeq n)
            rw [ha_c.2.2.1] at this
            exact HBound_mono this (by omega)
          have hb_pr1 := ih (r + 1) (by omega)
          rcases Nat.mod_two_eq_zero_or_one r with hre | hro
          · have han_odd : IsOddPoly (X ^ aSeq n) := by
              intro j hj
              rw [Polynomial.mem_support_iff, coeff_X_pow] at hj
              split_ifs at hj with heq
              · subst heq; have := (aSeq_pos hn1).2.1; omega
              · exact absurd rfl hj
            have hpr1_odd : IsOddPoly (P3 (r + 1)) := (P3_parity (r + 1)).2 (by omega)
            have hr1_eq := ((hk_shifts r).1 hre).2.2
            exact HBound_mono (HBound_mul_both_odd han_odd hpr1_odd hb_xa hb_pr1) (by omega)
          · have hpr1_even : IsEvenPoly (P3 (r + 1)) := (P3_parity (r + 1)).1 (by omega)
            have hr1_le := (hk_shifts r).2.1 hro
            exact HBound_mono (HBound_mul_not_both_odd (Or.inr hpr1_even) hb_xa hb_pr1) (by omega)
        exact HBound_add hb1 hb2
      · set s := k - 2 * 4 ^ n
        have hk_eq : k = 2 * 4 ^ n + s := by omega
        have hs_lt : s < 2 * 4 ^ n := by
          have : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
          omega
        have hks_h : hk k = 2 ^ n + hk s := by
          rw [hk_eq]; exact (code_two_pow4_add hn1 hs_lt).2.2
        have hP3_eq : P3 k = (Q3 n) ^ 2 * P3 s + X ^ (2 * aSeq n) * P3 (s + 2) := by
          rw [hk_eq, (lemP31 n s).2]
        rw [hP3_eq]
        have hb1 : HBound ((hk k : ℤ) - 1) ((Q3 n) ^ 2 * P3 s) :=
          HBound_mono (HBound_mul_not_both_odd (Or.inl heQ2) hbQ2 (ih s (by omega))) (by omega)
        have he_x2a : IsEvenPoly (X ^ (2 * aSeq n)) := by
          intro j hj
          rw [Polynomial.mem_support_iff, coeff_X_pow] at hj
          split_ifs at hj with heq
          · subst heq; omega
          · exact absurd rfl hj
        have hb_x2a : HBound ((2 ^ n : ℤ) - 1) (X ^ (2 * aSeq n)) := by
          have := HBound_X_pow (2 * aSeq n)
          rw [ha_c.2.2.2.2.2.2.2.2] at this
          exact HBound_mono this (by omega)
        have hs2_le : hk (s + 2) ≤ hk s + 1 := by
          by_cases hm4 : s % 4 < 2
          · have := ((hk_shifts s).2.2.2.1 hm4).2.2; omega
          · have := (hk_shifts s).2.2.2.2.1 (by omega); omega
        have hb2 : HBound ((hk k : ℤ) - 1) (X ^ (2 * aSeq n) * P3 (s + 2)) :=
          HBound_mono (HBound_mul_not_both_odd (Or.inl he_x2a) hb_x2a (ih (s + 2) (by omega)))
            (by omega)
        exact HBound_add hb1 hb2

lemma propP32i_div4 {k : ℕ} (hk4 : k % 4 = 0) : HBound ((hk k : ℤ) - 2) (P3 k) := by
  intro j hj
  have hle := propP32 k j hj
  have hmod := P3_hk_mod2_div4 hk4 hj
  omega

lemma propP32i_mod2_n5_zero : ∀ k : ℕ, k % 4 = 2 → n5 k = 0 →
    HBound ((hk k : ℤ) - 3) (P3 k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk2 hn5_0
    rcases lt_or_ge k 4 with hk4 | hk4
    · have hk_eq2 : k = 2 := by omega
      subst hk_eq2
      intro j hj; simp [P3] at hj
    · obtain ⟨n, hn1, hlo, hhi⟩ := exists_four_pow_interval k hk4
      have h4n_ge : 4 ≤ 4 ^ n := by
        calc 4 = 4 ^ 1 := by decide
          _ ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) hn1
      have hp_pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
      have hge_2pow4 : 2 * 4 ^ n ≤ k := by
        by_contra hlt
        set r := k - 4 ^ n
        have hk_eq : k = 4 ^ n + r := by omega
        have hc := code_pow4_add hn1 (show r < 4 ^ n by omega)
        rw [← hk_eq] at hc
        omega
      set s := k - 2 * 4 ^ n
      have hk_eq : k = 2 * 4 ^ n + s := by omega
      have hs_lt : s < 2 * 4 ^ n := by
        have : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
        omega
      have hs_mod4 : s % 4 = 2 := by
        have h4_div : 4 ∣ 2 * 4 ^ n := by
          obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
          exact ⟨2 * 4 ^ u, by ring⟩
        omega
      obtain ⟨_, hcs5, hcsh⟩ := code_two_pow4_add hn1 hs_lt
      rw [← hk_eq] at hcs5 hcsh
      have hs_n5 : n5 s = 0 := by omega
      obtain ⟨_, heQ2, _, hdomQ2⟩ := lemP30 n hn1
      have hc24 := code_two_pow4_add (n := n) (m := 0) hn1 (by positivity)
      have h0_h : hk 0 = 0 := by rw [hk_dec]; decide
      rw [add_zero, h0_h, add_zero] at hc24
      have hbQ2 : HBound (2 ^ n : ℤ) ((Q3 n) ^ 2) := by
        have h := HBound_of_HasDom hdomQ2; rwa [hc24.2.2, Nat.cast_pow, Nat.cast_ofNat] at h
      have hcast2 : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
      have hP3_eq : P3 k = (Q3 n) ^ 2 * P3 s + X ^ (2 * aSeq n) * P3 (s + 2) := by
        rw [hk_eq, (lemP31 n s).2]
      rw [hP3_eq]
      have hb1 : HBound ((hk k : ℤ) - 3) ((Q3 n) ^ 2 * P3 s) := by
        have ih_s := ih s (by omega) hs_mod4 hs_n5
        exact HBound_mono (HBound_mul_not_both_odd (Or.inl heQ2) hbQ2 ih_s) (by omega)
      have ha_c := code_aSeq_props n hn1
      have hp2_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      have he_x2a : IsEvenPoly (X ^ (2 * aSeq n)) := by
        intro j hj
        rw [Polynomial.mem_support_iff, coeff_X_pow] at hj
        split_ifs at hj with heq
        · subst heq; omega
        · exact absurd rfl hj
      have hb_x2a : HBound ((2 ^ n : ℤ) - 1) (X ^ (2 * aSeq n)) := by
        have := HBound_X_pow (2 * aSeq n)
        rw [ha_c.2.2.2.2.2.2.2.2] at this
        exact HBound_mono this (by omega)
      have hs2_div4 : (s + 2) % 4 = 0 := by omega
      have hs2_hle : hk (s + 2) ≤ hk s := (hk_shifts s).2.2.2.2.1 (by omega)
      have hb_ps2 := propP32i_div4 hs2_div4
      have hb2 : HBound ((hk k : ℤ) - 3) (X ^ (2 * aSeq n) * P3 (s + 2)) :=
        HBound_mono (HBound_mul_not_both_odd (Or.inl he_x2a) hb_x2a hb_ps2) (by omega)
      exact HBound_add hb1 hb2

lemma HasDom_monomial (r : ℕ) : HasDom r (X ^ r : Polynomial (ZMod 2)) := by
  refine ⟨Polynomial.mem_support_iff.mpr (by simp), fun j hj => ?_⟩
  rw [Polynomial.mem_support_iff, coeff_X_pow] at hj
  split_ifs at hj with heq
  · subst heq; exact Or.inr rfl
  · exact absurd rfl hj

lemma mem_support_X_pow_mod2 (a j : ℕ) (hj : j ∈ (X ^ a : Polynomial (ZMod 2)).support) :
    j % 2 = a % 2 := by
  rw [Polynomial.mem_support_iff, coeff_X_pow] at hj
  split_ifs at hj with heq
  · subst heq; rfl
  · exact absurd rfl hj

def P32iiProp (m : ℕ) : Prop :=
  (m % 2 = 1 → 1 ≤ n3 m → HasDom (kOfCode 1 (n3 m - 1) (n5 m)) (P3 m)) ∧
  (m % 4 = 2 → 1 ≤ n5 m → HasDom (kOfCode 0 (n3 m) (n5 m - 1)) (P3 m))

lemma propP32ii_1a_sub1 {n r M : ℕ} (hn1 : 1 ≤ n)
    (hr_odd : r % 2 = 1) (hr_n3 : 1 ≤ n3 r)
    (hM_h : hk M = 2 ^ (n - 1) + (n3 r - 1 + n5 r))
    (hsub : r % 4 = 3 ∨ (r % 4 = 1 ∧ n5 (r + 1) = 0)) :
    ∀ j ∈ (X ^ aSeq n * P3 (r + 1)).support, domLt j M := by
  have ha_c := code_aSeq_props n hn1
  have hp_pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
  have hcast1 : ((2 ^ (n - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (n - 1) := by push_cast; rfl
  have hb_pr1 : HBound ((hk r : ℤ) - 1) (P3 (r + 1)) := by
    rcases hsub with hr3 | ⟨hr1, hr5_0⟩
    · have hd4 : (r + 1) % 4 = 0 := by omega
      have hr_le : hk (r + 1) ≤ hk r := by
        have h2 := (hk_shifts (r - 1)).2.2.2.2.1 (by omega)
        have he1 : hk (r - 1) = hk r := by
          have := ((hk_shifts (r - 1)).1 (by omega)).2.2
          simpa [show r - 1 + 1 = r by omega] using this.symm
        simpa [show r - 1 + 2 = r + 1 by omega, he1] using h2
      exact HBound_mono (propP32i_div4 hd4) (by omega)
    · have hd2 : (r + 1) % 4 = 2 := by omega
      have hr_eq := ((hk_shifts r).2.2.1 hr1).2.2
      exact HBound_mono (propP32i_mod2_n5_zero (r + 1) hd2 hr5_0) (by omega)
  have he_pr1 : IsEvenPoly (P3 (r + 1)) := (P3_parity (r + 1)).1 (by omega)
  have hb_xa : HBound ((2 ^ (n - 1) : ℤ) - 1) (X ^ aSeq n) := by
    have := HBound_X_pow (aSeq n)
    rw [ha_c.2.2.1] at this; exact HBound_mono this (by omega)
  have hb_prod := HBound_mul_not_both_odd (Or.inr he_pr1) hb_xa hb_pr1
  apply domLt_of_HBound_lt hb_prod
  have hk_r_eq := hk_eq_n3_add_n5 r
  omega

lemma propP32ii_1a_sub2 {k n r M : ℕ} (ih : ∀ m < k, P32iiProp m)
    (hn1 : 1 ≤ n) (hk_eq : k = 4 ^ n + r) (h4n_ge : 4 ≤ 4 ^ n)
    (hr_n3 : 1 ≤ n3 r) (hr1 : r % 4 = 1) (hr5_ge1 : 1 ≤ n5 (r + 1))
    (hM_5 : n5 M = 2 ^ (n - 1) + n5 r)
    (hM_h : hk M = 2 ^ (n - 1) + (n3 r - 1 + n5 r)) :
    ∀ j ∈ (X ^ aSeq n * P3 (r + 1)).support, domLt j M := by
  have ha_c := code_aSeq_props n hn1
  have hp_pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
  obtain ⟨hr1_3, hr1_5, hr1_h⟩ := (hk_shifts r).2.2.1 hr1
  have hdom_Pr1 := (ih (r + 1) (by omega)).2 (by omega) hr5_ge1
  obtain ⟨hm'_par, hm'_3, hm'_5, hm'_h⟩ := kOfCode_spec 0 (n3 (r + 1)) (n5 (r + 1) - 1)
  set m' := kOfCode 0 (n3 (r + 1)) (n5 (r + 1) - 1)
  have hpar_Pr1 : ∀ j ∈ (P3 (r + 1)).support, j % 2 = m' % 2 := by
    intro j hj; rw [(P3_parity (r + 1)).1 (by omega) j hj, hm'_par]
  have hall_le := (lemPQ_core (HasDom_monomial (aSeq n)) hdom_Pr1
    (mem_support_X_pow_mod2 (aSeq n)) hpar_Pr1).2.2.1
  obtain ⟨_, hw'_3, hw'_5, hw'_h⟩ := kOfCode_spec (aSeq n + m')
    (n3 (aSeq n) + n3 m' + if aSeq n % 2 = 1 ∧ m' % 2 = 1 then 1 else 0)
    (n5 (aSeq n) + n5 m')
  set w' := kOfCode (aSeq n + m')
    (n3 (aSeq n) + n3 m' + if aSeq n % 2 = 1 ∧ m' % 2 = 1 then 1 else 0)
    (n5 (aSeq n) + n5 m')
  have hif : (if aSeq n % 2 = 1 ∧ m' % 2 = 1 then 1 else 0) = 0 :=
    if_neg (by omega)
  have hw'_lt_M : domLt w' M := by
    refine Or.inr ⟨?_, ?_⟩
    · rw [hw'_h, hif, add_zero]; omega
    · omega
  intro j hj
  exact domLt_of_domLe_of_domLt (hall_le j hj) hw'_lt_M

lemma propP32ii_1a {k n r : ℕ} (ih : ∀ m < k, P32iiProp m)
    (hn1 : 1 ≤ n) (hk_eq : k = 4 ^ n + r) (hr_lt : r < 4 ^ n)
    (hk_odd : k % 2 = 1) (hn3_ge1 : 1 ≤ n3 k) :
    HasDom (kOfCode 1 (n3 k - 1) (n5 k)) (P3 k) := by
  have h4n_ge : 4 ≤ 4 ^ n := by
    calc 4 = 4 ^ 1 := by decide
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) hn1
  have h4n_div4 : 4 ^ n % 4 = 0 := by
    obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
    have : 4 ^ (u + 1) = 4 * 4 ^ u := by ring
    omega
  obtain ⟨heQ, _, hdomQ, _⟩ := lemP30 n hn1
  have hc4 := code_pow4_add (n := n) (m := 0) hn1 (by positivity)
  have h0_3 : n3 0 = 0 := by rw [n3_dec]; decide
  have h0_5 : n5 0 = 0 := by rw [n5_dec]; decide
  simp only [add_zero, h0_3, h0_5] at hc4
  obtain ⟨hkr_3, hkr_5, _⟩ := code_pow4_add hn1 hr_lt
  rw [← hk_eq] at hkr_3 hkr_5
  have hr_odd : r % 2 = 1 := by omega
  have hr_n3 : 1 ≤ n3 r := by omega
  have hdom_Pr := (ih r (by omega)).1 hr_odd hr_n3
  obtain ⟨hm_par, hm_3, hm_5, hm_h⟩ := kOfCode_spec 1 (n3 r - 1) (n5 r)
  set m := kOfCode 1 (n3 r - 1) (n5 r)
  have hm_lt : m < 4 ^ n := by
    have := (P3_mod8_deg r m hdom_Pr.1).2; omega
  obtain ⟨hM_3, hM_5, hM_h⟩ := code_pow4_add hn1 hm_lt
  set M := 4 ^ n + m
  have hM_eq_kOfCode : M = kOfCode 1 (n3 k - 1) (n5 k) := by
    obtain ⟨hpar', h3', h5', _⟩ := kOfCode_spec 1 (n3 k - 1) (n5 k)
    exact code_same_parity_inj (by omega) (by omega) (by omega)
  rw [← hM_eq_kOfCode, hk_eq, (lemP31 n r).1]
  have hparQ : ∀ j ∈ (Q3 n).support, j % 2 = 4 ^ n % 2 := by
    intro j hj; rw [heQ j hj]; omega
  have hparPr : ∀ j ∈ (P3 r).support, j % 2 = m % 2 := by
    intro j hj; rw [(P3_parity r).2 hr_odd j hj, hm_par]
  have hPQ_eq := (lemPQ_core hdomQ hdom_Pr hparQ hparPr).2.2.2.2
  have hw'_QPr : kOfCode (4 ^ n + m)
      (n3 (4 ^ n) + n3 m + if 4 ^ n % 2 = 1 ∧ m % 2 = 1 then 1 else 0)
      (n5 (4 ^ n) + n5 m) = M := by
    have hif : (if 4 ^ n % 2 = 1 ∧ m % 2 = 1 then 1 else 0) = 0 := if_neg (by omega)
    rw [hif, add_zero]
    obtain ⟨hp_w, h3_w, h5_w, _⟩ :=
      kOfCode_spec (4 ^ n + m) (n3 (4 ^ n) + n3 m) (n5 (4 ^ n) + n5 m)
    exact code_same_parity_inj hp_w (by omega) (by omega)
  apply HasDom_add_left (hPQ_eq hw'_QPr.symm)
  have hM_h' : hk M = 2 ^ (n - 1) + (n3 r - 1 + n5 r) := by rw [hM_h, hm_h]
  have hM_5' : n5 M = 2 ^ (n - 1) + n5 r := by rw [hM_5, hm_5]
  by_cases hsub : r % 4 = 3 ∨ (r % 4 = 1 ∧ n5 (r + 1) = 0)
  · exact propP32ii_1a_sub1 hn1 hr_odd hr_n3 hM_h' hsub
  · exact propP32ii_1a_sub2 ih hn1 hk_eq h4n_ge hr_n3 (by omega) (by omega) hM_5' hM_h'

lemma propP32ii_1b_sub {k n r M : ℕ} (ih : ∀ m < k, P32iiProp m)
    (hn1 : 1 ≤ n) (hk_eq : k = 4 ^ n + r) (hr_lt : r < 4 ^ n)
    (hr_mod4 : r % 4 = 2) (hr5_pos : 1 ≤ n5 r)
    (hM_even : M % 2 = 0)
    (hM_3 : n3 M = n3 r)
    (hM_5 : n5 M = 2 ^ (n - 1) + (n5 r - 1))
    (hM_h : hk M = 2 ^ (n - 1) + (n3 r + (n5 r - 1))) :
    ∀ j ∈ (X ^ aSeq n * P3 (r + 1)).support, domLt j M := by
  have h4n_div4 : 4 ^ n % 4 = 0 := by
    obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
    have : 4 ^ (u + 1) = 4 * 4 ^ u := by ring
    omega
  have ha_3 : n3 (aSeq n) = 0 := (code_aSeq_props n hn1).1
  have ha_5 : n5 (aSeq n) = 2 ^ (n - 1) - 1 := (code_aSeq_props n hn1).2.1
  have han_mod4 : aSeq n % 4 = 1 := (aSeq_pos hn1).2.1
  have hp_pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
  have hr1_odd : (r + 1) % 2 = 1 := by clear ih; omega
  have hr_n3_ge1 : 1 ≤ n3 r := by
    clear ih
    have hm2 : (r / 2) % 2 = 1 := by omega
    unfold n3; rw [codeA_eq (r / 2)]; omega
  have hr1_3 : n3 (r + 1) = n3 r := ((hk_shifts r).1 (by clear ih; omega)).1
  have hr1_5 : n5 (r + 1) = n5 r := ((hk_shifts r).1 (by clear ih; omega)).2.1
  have hdom_Pr1 := (ih (r + 1) (by clear ih; omega)).1 hr1_odd (by clear ih; omega)
  obtain ⟨hm'_par, hm'_3, hm'_5, hm'_h⟩ := kOfCode_spec 1 (n3 (r + 1) - 1) (n5 (r + 1))
  set m' := kOfCode 1 (n3 (r + 1) - 1) (n5 (r + 1))
  have hm'_lt : m' < 4 ^ n := by
    have := (P3_mod8_deg (r + 1) m' hdom_Pr1.1).2
    clear ih hdom_Pr1; omega
  have hif_1 : (if aSeq n % 2 = 1 ∧ m' % 2 = 1 then 1 else 0) = 1 :=
    if_pos ⟨by clear ih hdom_Pr1; omega, hm'_par⟩
  obtain ⟨hw'_par, hw'_3, hw'_5, _⟩ := kOfCode_spec (aSeq n + m')
    (n3 (aSeq n) + n3 m' + if aSeq n % 2 = 1 ∧ m' % 2 = 1 then 1 else 0)
    (n5 (aSeq n) + n5 m')
  set w' := kOfCode (aSeq n + m')
    (n3 (aSeq n) + n3 m' + if aSeq n % 2 = 1 ∧ m' % 2 = 1 then 1 else 0)
    (n5 (aSeq n) + n5 m')
  have hw'_eq_M : w' = M := by
    clear ih hdom_Pr1
    exact code_same_parity_inj (by omega) (by rw [hw'_3, hif_1]; omega) (by omega)
  have hne_top : aSeq n + m' ≠ w' := by
    clear ih hdom_Pr1
    intro heq_bad
    have hm'_div_lt : m' / 2 < 2 * 4 ^ (n - 1) := by
      obtain ⟨u, hu⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
      have : 4 ^ n = 4 * 4 ^ (n - 1) := by rw [hu]; simp only [Nat.add_sub_cancel]; ring
      omega
    have hm'_b : 1 ≤ codeB (m' / 2) := by change 1 ≤ n5 m'; omega
    have hcoll := ((aSeq_half_add n (m' / 2) hn1 hm'_div_lt).2 hm'_b).2
    have hdiv_sum : (aSeq n + m') / 2 = aSeq n / 2 + m' / 2 + 1 := by omega
    have hH_sum : codeH (aSeq n / 2 + m' / 2 + 1) = 2 ^ (n - 1) + codeH (m' / 2) := by
      have hhk : hk (aSeq n + m') = 2 ^ (n - 1) + hk m' := by
        rw [heq_bad, hw'_eq_M, hM_h]; omega
      simpa only [hk, hdiv_sum] using hhk
    have hB_lt := hcoll hH_sum
    have hB_eq : n5 (aSeq n + m') = 2 ^ (n - 1) + (n5 m' - 1) := by
      rw [heq_bad, hw'_eq_M, hM_5]; omega
    have hB_eq' : codeB (aSeq n / 2 + m' / 2 + 1) = 2 ^ (n - 1) + (n5 m' - 1) := by
      simpa only [n5, hdiv_sum] using hB_eq
    change codeB (aSeq n / 2 + m' / 2 + 1) < 2 ^ (n - 1) - 1 + n5 m' at hB_lt
    omega
  have hpar_Pr1 : ∀ j ∈ (P3 (r + 1)).support, j % 2 = m' % 2 := by
    intro j hj; rw [(P3_parity (r + 1)).2 hr1_odd j hj, hm'_par]
  have hPQ_lt := (lemPQ_core (HasDom_monomial (aSeq n)) hdom_Pr1
    (mem_support_X_pow_mod2 (aSeq n)) hpar_Pr1).2.2.2.1
  intro j hj
  have hlt_j := hPQ_lt hne_top j hj
  change domLt j w' at hlt_j
  rwa [hw'_eq_M] at hlt_j

lemma propP32ii_1b {k n r : ℕ} (ih : ∀ m < k, P32iiProp m)
    (hn1 : 1 ≤ n) (hk_eq : k = 4 ^ n + r) (hr_lt : r < 4 ^ n)
    (hk_mod4 : k % 4 = 2) (hr5_pos : 1 ≤ n5 r) :
    HasDom (kOfCode 0 (n3 k) (n5 k - 1)) (P3 k) := by
  have h4n_div4 : 4 ^ n % 4 = 0 := by
    clear ih
    obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
    have : 4 ^ (u + 1) = 4 * 4 ^ u := by ring
    omega
  obtain ⟨heQ, _, hdomQ, _⟩ := lemP30 n hn1
  have hc4_3 : n3 (4 ^ n) = 0 := by
    have h := (code_pow4_add (n := n) (m := 0) hn1 (by positivity)).1
    have h0 : n3 0 = 0 := by rw [n3_dec]; decide
    rwa [add_zero, h0] at h
  have hc4_5 : n5 (4 ^ n) = 2 ^ (n - 1) := by
    have h := (code_pow4_add (n := n) (m := 0) hn1 (by positivity)).2.1
    have h0 : n5 0 = 0 := by rw [n5_dec]; decide
    rwa [add_zero, h0, add_zero] at h
  obtain ⟨hkr_3, hkr_5, _⟩ := code_pow4_add hn1 hr_lt
  rw [← hk_eq] at hkr_3 hkr_5
  have hr_mod4 : r % 4 = 2 := by clear ih heQ hdomQ; omega
  have hdom_Pr := (ih r (by clear ih heQ hdomQ; omega)).2 hr_mod4 hr5_pos
  obtain ⟨hm_par, hm_3, hm_5, hm_h⟩ := kOfCode_spec 0 (n3 r) (n5 r - 1)
  set m := kOfCode 0 (n3 r) (n5 r - 1)
  have hm_lt : m < 4 ^ n := by
    have := (P3_mod8_deg r m hdom_Pr.1).2
    clear ih heQ hdomQ hdom_Pr; omega
  obtain ⟨hM_3, hM_5, hM_h⟩ := code_pow4_add hn1 hm_lt
  set M := 4 ^ n + m
  have hM_eq : M = kOfCode 0 (n3 k) (n5 k - 1) := by
    clear ih heQ hdomQ hdom_Pr
    obtain ⟨hp', h3', h5', _⟩ := kOfCode_spec 0 (n3 k) (n5 k - 1)
    exact code_same_parity_inj (by omega) (by omega) (by omega)
  rw [← hM_eq, hk_eq, (lemP31 n r).1]
  have hparQ : ∀ j ∈ (Q3 n).support, j % 2 = 4 ^ n % 2 := by
    intro j hj; rw [heQ j hj]; clear ih heQ hdomQ hdom_Pr; omega
  have hparPr : ∀ j ∈ (P3 r).support, j % 2 = m % 2 := by
    intro j hj; rw [(P3_parity r).1 (by clear ih heQ hdomQ hdom_Pr; omega) j hj, hm_par]
  have hPQ_eq := (lemPQ_core hdomQ hdom_Pr hparQ hparPr).2.2.2.2
  have hw'_QPr : kOfCode (4 ^ n + m)
      (n3 (4 ^ n) + n3 m + if 4 ^ n % 2 = 1 ∧ m % 2 = 1 then 1 else 0)
      (n5 (4 ^ n) + n5 m) = M := by
    clear ih heQ hdomQ hdom_Pr hparQ hparPr hPQ_eq
    have hif0 : (if 4 ^ n % 2 = 1 ∧ m % 2 = 1 then 1 else 0) = 0 := if_neg (by omega)
    rw [hif0, add_zero]
    obtain ⟨hp_w, h3_w, h5_w, _⟩ :=
      kOfCode_spec (4 ^ n + m) (n3 (4 ^ n) + n3 m) (n5 (4 ^ n) + n5 m)
    exact code_same_parity_inj hp_w (by omega) (by omega)
  apply HasDom_add_left (hPQ_eq hw'_QPr.symm)
  exact propP32ii_1b_sub ih hn1 hk_eq hr_lt hr_mod4 hr5_pos
    (by clear ih heQ hdomQ hdom_Pr hparQ hparPr hPQ_eq; omega)
    (by rw [hM_3, hm_3]) (by rw [hM_5, hm_5]) (by rw [hM_h, hm_h])

set_option maxHeartbeats 800000 in
lemma propP32ii_1c {k n r : ℕ} (ih : ∀ m < k, P32iiProp m)
    (hn1 : 1 ≤ n) (hk_eq : k = 4 ^ n + r) (hr_lt : r < 4 ^ n)
    (hk_mod4 : k % 4 = 2) (hr5_0 : n5 r = 0) :
    HasDom (kOfCode 0 (n3 k) (n5 k - 1)) (P3 k) := by
  have h4n_ge : 4 ≤ 4 ^ n := by
    calc 4 = 4 ^ 1 := by decide
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) hn1
  have h4n_div4 : 4 ^ n % 4 = 0 := by
    obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
    have : 4 ^ (u + 1) = 4 * 4 ^ u := by ring
    omega
  obtain ⟨heQ, _, hdomQ, _⟩ := lemP30 n hn1
  have hc4 := code_pow4_add (n := n) (m := 0) hn1 (by positivity)
  have h0_h : hk 0 = 0 := by rw [hk_dec]; decide
  simp only [add_zero, h0_h] at hc4
  have hbQ : HBound (2 ^ (n - 1) : ℤ) (Q3 n) := by
    have h := HBound_of_HasDom hdomQ; rwa [hc4.2.2, Nat.cast_pow, Nat.cast_ofNat] at h
  have ha_c := code_aSeq_props n hn1
  have han_p := aSeq_pos hn1
  have hp_pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
  have hcast1 : ((2 ^ (n - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (n - 1) := by push_cast; rfl
  obtain ⟨hkr_3, hkr_5, _⟩ := code_pow4_add hn1 hr_lt
  rw [← hk_eq] at hkr_3 hkr_5
  have hr_mod4 : r % 4 = 2 := by omega
  have hr1_odd : (r + 1) % 2 = 1 := by omega
  have hr_n3_ge1 : 1 ≤ n3 r := by
    have hm2 : (r / 2) % 2 = 1 := by omega
    unfold n3; rw [codeA_eq (r / 2)]; omega
  have hr1_eq := (hk_shifts r).1 (by omega)
  have hdom_Pr1 := (ih (r + 1) (by omega)).1 hr1_odd (by omega)
  obtain ⟨hm'_par, hm'_3, hm'_5, hm'_h⟩ := kOfCode_spec 1 (n3 (r + 1) - 1) (n5 (r + 1))
  set m' := kOfCode 1 (n3 (r + 1) - 1) (n5 (r + 1))
  have hm'_lt : m' < 4 ^ n := by
    have := (P3_mod8_deg (r + 1) m' hdom_Pr1.1).2; omega
  have hpar_Pr1 : ∀ j ∈ (P3 (r + 1)).support, j % 2 = m' % 2 := by
    intro j hj; rw [(P3_parity (r + 1)).2 hr1_odd j hj, hm'_par]
  have hPQ_eq := (lemPQ_core (HasDom_monomial (aSeq n)) hdom_Pr1
    (mem_support_X_pow_mod2 (aSeq n)) hpar_Pr1).2.2.2.2
  have hif_1 : (if aSeq n % 2 = 1 ∧ m' % 2 = 1 then 1 else 0) = 1 :=
    if_pos ⟨by omega, hm'_par⟩
  obtain ⟨hw'_par, hw'_3, hw'_5, hw'_h⟩ := kOfCode_spec (aSeq n + m')
    (n3 (aSeq n) + n3 m' + if aSeq n % 2 = 1 ∧ m' % 2 = 1 then 1 else 0)
    (n5 (aSeq n) + n5 m')
  set w' := kOfCode (aSeq n + m')
    (n3 (aSeq n) + n3 m' + if aSeq n % 2 = 1 ∧ m' % 2 = 1 then 1 else 0)
    (n5 (aSeq n) + n5 m')
  have hm'_mod4 : m' % 4 = 1 := by
    have hm8 := (P3_mod8_deg (r + 1) m' hdom_Pr1.1).1; omega
  have hm'_div_lt : m' / 2 < 2 * 4 ^ (n - 1) := by
    obtain ⟨u, hu⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
    have : 4 ^ n = 4 * 4 ^ (n - 1) := by rw [hu]; simp only [Nat.add_sub_cancel]; ring
    omega
  have hm'_b0 : codeB (m' / 2) = 0 := by change n5 m' = 0; omega
  obtain ⟨hsumA, hsumB⟩ :=
    ((aSeq_half_add n (m' / 2) hn1 hm'_div_lt).1 hm'_b0).2.2 (by omega)
  have hdiv_sum : (aSeq n + m') / 2 = aSeq n / 2 + m' / 2 + 1 := by omega
  have htop_eq_w' : aSeq n + m' = w' := by
    apply code_same_parity_inj hw'_par.symm
    · rw [hw'_3, hif_1, ha_c.1, zero_add]
      change codeA ((aSeq n + m') / 2) = codeA (m' / 2) + 1
      rw [hdiv_sum, hsumA]
    · rw [hw'_5, hm'_5, hr1_eq.2.1, hr5_0, add_zero, ha_c.2.1]
      change codeB ((aSeq n + m') / 2) = 2 ^ (n - 1) - 1
      rw [hdiv_sum, hsumB]
  have hw'_eq_target : w' = kOfCode 0 (n3 k) (n5 k - 1) := by
    obtain ⟨hp_t, h3_t, h5_t, _⟩ := kOfCode_spec 0 (n3 k) (n5 k - 1)
    exact code_same_parity_inj (by omega) (by rw [hw'_3, hif_1]; omega) (by omega)
  rw [← hw'_eq_target, ← htop_eq_w', hk_eq, (lemP31 n r).1]
  apply HasDom_add_right _ (hPQ_eq htop_eq_w')
  have hb_Pr := propP32i_mod2_n5_zero r hr_mod4 hr5_0
  have hb_QPr := HBound_mul_not_both_odd (Or.inl heQ) hbQ hb_Pr
  apply domLt_of_HBound_lt hb_QPr
  rw [htop_eq_w', hw'_h, hif_1]
  have hkr_eq := hk_eq_n3_add_n5 r
  omega

lemma propP32ii_2a_sub {k n s M : ℕ} (ih : ∀ m < k, P32iiProp m)
    (hn1 : 1 ≤ n) (hk_eq : k = 2 * 4 ^ n + s) (hs_lt : s < 2 * 4 ^ n)
    (hs_odd : s % 2 = 1) (hs3_pos : 1 ≤ n3 s) (hs_nmod4 : ¬s % 4 = 3)
    (hM_odd : M % 2 = 1)
    (hM_3 : n3 M = 2 ^ n + (n3 s - 1))
    (hM_5 : n5 M = n5 s)
    (hM_h : hk M = 2 ^ n + (n3 s - 1 + n5 s)) :
    ∀ j ∈ (X ^ (2 * aSeq n) * P3 (s + 2)).support, domLt j M := by
  have h4n_ge : 4 ≤ 4 ^ n := by
    calc 4 = 4 ^ 1 := by decide
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) hn1
  have ha2_3 : n3 (2 * aSeq n) = 2 ^ n - 1 := (code_aSeq_props n hn1).2.2.2.2.2.2.1
  have ha2_5 : n5 (2 * aSeq n) = 0 := (code_aSeq_props n hn1).2.2.2.2.2.2.2.1
  have hp2_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  obtain ⟨hs2_3, hs2_5, _⟩ := (hk_shifts s).2.2.2.1 (by clear ih; omega)
  have hs2_odd : (s + 2) % 2 = 1 := by clear ih; omega
  have hdom_Ps2 := (ih (s + 2) (by clear ih; omega)).1 hs2_odd (by clear ih; omega)
  obtain ⟨hm'_par, hm'_3, hm'_5, hm'_h⟩ := kOfCode_spec 1 (n3 (s + 2) - 1) (n5 (s + 2))
  set m' := kOfCode 1 (n3 (s + 2) - 1) (n5 (s + 2))
  have hm'_eq_s : m' = s := by
    clear ih hdom_Ps2
    exact code_same_parity_inj (hm'_par.trans hs_odd.symm) (by omega) (by omega)
  have hif0 : (if (2 * aSeq n) % 2 = 1 ∧ m' % 2 = 1 then 1 else 0) = 0 :=
    if_neg (by clear ih hdom_Ps2; omega)
  obtain ⟨hw'_par, hw'_3, hw'_5, _⟩ := kOfCode_spec (2 * aSeq n + m')
    (n3 (2 * aSeq n) + n3 m' + if (2 * aSeq n) % 2 = 1 ∧ m' % 2 = 1 then 1 else 0)
    (n5 (2 * aSeq n) + n5 m')
  set w' := kOfCode (2 * aSeq n + m')
    (n3 (2 * aSeq n) + n3 m' + if (2 * aSeq n) % 2 = 1 ∧ m' % 2 = 1 then 1 else 0)
    (n5 (2 * aSeq n) + n5 m')
  have hw'_eq_M : w' = M := by
    clear ih hdom_Ps2
    exact code_same_parity_inj (by omega) (by rw [hw'_3, hif0, add_zero]; omega) (by omega)
  have hne_top : 2 * aSeq n + m' ≠ w' := by
    clear ih hdom_Ps2
    intro heq_bad
    have hm'_div_lt : m' / 2 < 4 ^ n := by omega
    have hm'_a : 1 ≤ codeA (m' / 2) := by change 1 ≤ n3 m'; omega
    have hcoll := (aSeq_add_collision n (m' / 2) hn1 hm'_div_lt).2 hm'_a
    have hdiv_sum : (2 * aSeq n + m') / 2 = aSeq n + m' / 2 := by omega
    have hH_sum : codeH (aSeq n + m' / 2) = 2 ^ n - 1 + codeH (m' / 2) := by
      have hhk : hk (2 * aSeq n + m') = 2 ^ n - 1 + hk m' := by
        rw [heq_bad, hw'_eq_M, hM_h]; omega
      simpa only [hk, hdiv_sum] using hhk
    have hB_lt := hcoll hH_sum
    have hB_eq : n5 (2 * aSeq n + m') = n5 m' := by
      rw [heq_bad, hw'_eq_M, hM_5]; omega
    have hB_eq' : codeB (aSeq n + m' / 2) = n5 m' := by
      simpa only [n5, hdiv_sum] using hB_eq
    change codeB (aSeq n + m' / 2) < n5 m' at hB_lt
    omega
  have hpar_Ps2 : ∀ j ∈ (P3 (s + 2)).support, j % 2 = m' % 2 := by
    intro j hj; rw [(P3_parity (s + 2)).2 hs2_odd j hj, hm'_par]
  have hPQ_lt := (lemPQ_core (HasDom_monomial (2 * aSeq n)) hdom_Ps2
    (mem_support_X_pow_mod2 (2 * aSeq n)) hpar_Ps2).2.2.2.1
  intro j hj
  have hlt_j := hPQ_lt hne_top j hj
  change domLt j w' at hlt_j
  rwa [hw'_eq_M] at hlt_j

lemma propP32ii_2a {k n s : ℕ} (ih : ∀ m < k, P32iiProp m)
    (hn1 : 1 ≤ n) (hk_eq : k = 2 * 4 ^ n + s) (hs_lt : s < 2 * 4 ^ n)
    (hk_odd : k % 2 = 1) (hs3_pos : 1 ≤ n3 s) :
    HasDom (kOfCode 1 (n3 k - 1) (n5 k)) (P3 k) := by
  have h24n_div4 : (2 * 4 ^ n) % 4 = 0 := by
    clear ih
    obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
    have : 2 * 4 ^ (u + 1) = 4 * (2 * 4 ^ u) := by ring
    omega
  obtain ⟨_, heQ2, _, hdomQ2⟩ := lemP30 n hn1
  have hc24_3 : n3 (2 * 4 ^ n) = 2 ^ n := by
    have h := (code_two_pow4_add (n := n) (m := 0) hn1 (by positivity)).1
    have h0 : n3 0 = 0 := by rw [n3_dec]; decide
    rwa [add_zero, h0, add_zero] at h
  have hc24_5 : n5 (2 * 4 ^ n) = 0 := by
    have h := (code_two_pow4_add (n := n) (m := 0) hn1 (by positivity)).2.1
    have h0 : n5 0 = 0 := by rw [n5_dec]; decide
    rwa [add_zero, h0] at h
  have ha2_h : hk (2 * aSeq n) = 2 ^ n - 1 := (code_aSeq_props n hn1).2.2.2.2.2.2.2.2
  have hp2_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hcast2 : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
  obtain ⟨hks_3, hks_5, _⟩ := code_two_pow4_add hn1 hs_lt
  rw [← hk_eq] at hks_3 hks_5
  have hs_odd : s % 2 = 1 := by clear ih heQ2 hdomQ2; omega
  have hdom_Ps := (ih s (by clear ih heQ2 hdomQ2; omega)).1 hs_odd hs3_pos
  obtain ⟨hm_par, hm_3, hm_5, hm_h⟩ := kOfCode_spec 1 (n3 s - 1) (n5 s)
  set m := kOfCode 1 (n3 s - 1) (n5 s)
  have hm_lt : m < 2 * 4 ^ n := by
    have := (P3_mod8_deg s m hdom_Ps.1).2
    clear ih heQ2 hdomQ2 hdom_Ps; omega
  obtain ⟨hM_3, hM_5, hM_h⟩ := code_two_pow4_add hn1 hm_lt
  set M := 2 * 4 ^ n + m
  have hM_eq : M = kOfCode 1 (n3 k - 1) (n5 k) := by
    clear ih heQ2 hdomQ2 hdom_Ps
    obtain ⟨hp_t, h3_t, h5_t, _⟩ := kOfCode_spec 1 (n3 k - 1) (n5 k)
    exact code_same_parity_inj (by omega) (by omega) (by omega)
  rw [← hM_eq, hk_eq, (lemP31 n s).2]
  have hparQ2 : ∀ j ∈ ((Q3 n) ^ 2).support, j % 2 = (2 * 4 ^ n) % 2 := by
    intro j hj; rw [heQ2 j hj]; clear ih heQ2 hdomQ2 hdom_Ps; omega
  have hparPs : ∀ j ∈ (P3 s).support, j % 2 = m % 2 := by
    intro j hj; rw [(P3_parity s).2 hs_odd j hj, hm_par]
  have hPQ_eq := (lemPQ_core hdomQ2 hdom_Ps hparQ2 hparPs).2.2.2.2
  have hw'_Q2Ps : kOfCode (2 * 4 ^ n + m)
      (n3 (2 * 4 ^ n) + n3 m + if (2 * 4 ^ n) % 2 = 1 ∧ m % 2 = 1 then 1 else 0)
      (n5 (2 * 4 ^ n) + n5 m) = M := by
    clear ih heQ2 hdomQ2 hdom_Ps hparQ2 hparPs hPQ_eq
    have hif0 : (if (2 * 4 ^ n) % 2 = 1 ∧ m % 2 = 1 then 1 else 0) = 0 := if_neg (by omega)
    rw [hif0, add_zero]
    obtain ⟨hp_w, h3_w, h5_w, _⟩ :=
      kOfCode_spec (2 * 4 ^ n + m) (n3 (2 * 4 ^ n) + n3 m) (n5 (2 * 4 ^ n) + n5 m)
    exact code_same_parity_inj hp_w (by omega) (by omega)
  apply HasDom_add_left (hPQ_eq hw'_Q2Ps.symm)
  intro j hj
  change domLt j M
  by_cases hs_mod4 : s % 4 = 3
  · have he_x2a : IsEvenPoly (X ^ (2 * aSeq n)) := by
      intro u hu; rw [mem_support_X_pow_mod2 _ u hu]
      clear ih heQ2 hdomQ2 hdom_Ps hparQ2 hparPs hPQ_eq hj; omega
    have hb_x2a : HBound ((2 ^ n : ℤ) - 1) (X ^ (2 * aSeq n)) := by
      have := HBound_X_pow (2 * aSeq n)
      rw [ha2_h] at this
      exact HBound_mono this (by clear ih heQ2 hdomQ2 hdom_Ps hparQ2 hparPs hPQ_eq hj he_x2a; omega)
    have hs2_hle := (hk_shifts s).2.2.2.2.1 (by clear ih heQ2 hdomQ2 hdom_Ps hparQ2 hparPs hPQ_eq hj; omega)
    have hb_prod := HBound_mul_not_both_odd (Or.inl he_x2a) hb_x2a (propP32 (s + 2))
    refine domLt_of_HBound_lt hb_prod ?_ j hj
    clear ih heQ2 hdomQ2 hdom_Ps hparQ2 hparPs hPQ_eq hj he_x2a hb_x2a hb_prod
    have hks_eq := hk_eq_n3_add_n5 s
    omega
  · exact propP32ii_2a_sub ih hn1 hk_eq hs_lt hs_odd hs3_pos hs_mod4
      (by clear ih heQ2 hdomQ2 hdom_Ps hparQ2 hparPs hPQ_eq hj; omega)
      (by rw [hM_3, hm_3]) (by rw [hM_5, hm_5]) (by rw [hM_h, hm_h]) j hj

set_option maxHeartbeats 800000 in
lemma propP32ii_2b {k n s : ℕ} (ih : ∀ m < k, P32iiProp m)
    (hn1 : 1 ≤ n) (hk_eq : k = 2 * 4 ^ n + s) (hs_lt : s < 2 * 4 ^ n)
    (hk_odd : k % 2 = 1) (hs3_0 : n3 s = 0) :
    HasDom (kOfCode 1 (n3 k - 1) (n5 k)) (P3 k) := by
  have h4n_ge : 4 ≤ 4 ^ n := by
    calc 4 = 4 ^ 1 := by decide
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) hn1
  have h24n_div4 : (2 * 4 ^ n) % 4 = 0 := by
    obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
    have : 2 * 4 ^ (u + 1) = 4 * (2 * 4 ^ u) := by ring
    omega
  obtain ⟨_, heQ2, _, hdomQ2⟩ := lemP30 n hn1
  have hc24 := code_two_pow4_add (n := n) (m := 0) hn1 (by positivity)
  have h0_3 : n3 0 = 0 := by rw [n3_dec]; decide
  have h0_5 : n5 0 = 0 := by rw [n5_dec]; decide
  have h0_h : hk 0 = 0 := by rw [hk_dec]; decide
  simp only [add_zero, h0_3, h0_5, h0_h] at hc24
  have hbQ2 : HBound (2 ^ n : ℤ) ((Q3 n) ^ 2) := by
    have h := HBound_of_HasDom hdomQ2; rwa [hc24.2.2, Nat.cast_pow, Nat.cast_ofNat] at h
  have ha_c := code_aSeq_props n hn1
  have hp2_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hcast2 : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
  obtain ⟨hks_3, hks_5, _⟩ := code_two_pow4_add hn1 hs_lt
  rw [← hk_eq] at hks_3 hks_5
  have hs_odd : s % 2 = 1 := by omega
  have hs_mod4 : s % 4 = 1 := by
    by_contra hne
    have hm2 : (s / 2) % 2 = 1 := by omega
    unfold n3 at hs3_0
    rw [codeA_eq (s / 2)] at hs3_0
    omega
  obtain ⟨hs2_3, hs2_5, _⟩ := (hk_shifts s).2.2.2.1 (by omega)
  have hs2_odd : (s + 2) % 2 = 1 := by omega
  have hdom_Ps2 := (ih (s + 2) (by omega)).1 hs2_odd (by omega)
  obtain ⟨hm'_par, hm'_3, hm'_5, hm'_h⟩ := kOfCode_spec 1 (n3 (s + 2) - 1) (n5 (s + 2))
  set m' := kOfCode 1 (n3 (s + 2) - 1) (n5 (s + 2))
  have hm'_lt : m' < 2 * 4 ^ n := by
    have := (P3_mod8_deg (s + 2) m' hdom_Ps2.1).2; omega
  have hpar_Ps2 : ∀ j ∈ (P3 (s + 2)).support, j % 2 = m' % 2 := by
    intro j hj; rw [(P3_parity (s + 2)).2 hs2_odd j hj, hm'_par]
  have hPQ_eq := (lemPQ_core (HasDom_monomial (2 * aSeq n)) hdom_Ps2
    (mem_support_X_pow_mod2 (2 * aSeq n)) hpar_Ps2).2.2.2.2
  obtain ⟨hw'_par, hw'_3, hw'_5, hw'_h⟩ := kOfCode_spec (2 * aSeq n + m')
    (n3 (2 * aSeq n) + n3 m' + if (2 * aSeq n) % 2 = 1 ∧ m' % 2 = 1 then 1 else 0)
    (n5 (2 * aSeq n) + n5 m')
  set w' := kOfCode (2 * aSeq n + m')
    (n3 (2 * aSeq n) + n3 m' + if (2 * aSeq n) % 2 = 1 ∧ m' % 2 = 1 then 1 else 0)
    (n5 (2 * aSeq n) + n5 m')
  have hif0 : (if (2 * aSeq n) % 2 = 1 ∧ m' % 2 = 1 then 1 else 0) = 0 :=
    if_neg (by omega)
  have hm'_div_lt : m' / 2 < 4 ^ n := by omega
  have hm'_a0 : codeA (m' / 2) = 0 := by change n3 m' = 0; omega
  obtain ⟨hsumA, hsumB⟩ := (aSeq_add_collision n (m' / 2) hn1 hm'_div_lt).1 hm'_a0
  have hdiv_sum : (2 * aSeq n + m') / 2 = aSeq n + m' / 2 := by omega
  have htop_eq_w' : 2 * aSeq n + m' = w' := by
    apply code_same_parity_inj hw'_par.symm
    · rw [hw'_3, hif0, add_zero, ha_c.2.2.2.2.2.2.1]
      change codeA ((2 * aSeq n + m') / 2) = 2 ^ n - 1 + codeA (m' / 2)
      rw [hdiv_sum, hsumA, hm'_a0, add_zero]
    · rw [hw'_5, ha_c.2.2.2.2.2.2.2.1, zero_add]
      change codeB ((2 * aSeq n + m') / 2) = codeB (m' / 2)
      rw [hdiv_sum, hsumB]
  have hw'_eq_target : w' = kOfCode 1 (n3 k - 1) (n5 k) := by
    obtain ⟨hp_t, h3_t, h5_t, _⟩ := kOfCode_spec 1 (n3 k - 1) (n5 k)
    exact code_same_parity_inj (by omega) (by rw [hw'_3, hif0, add_zero]; omega) (by omega)
  rw [← hw'_eq_target, ← htop_eq_w', hk_eq, (lemP31 n s).2]
  apply HasDom_add_right _ (hPQ_eq htop_eq_w')
  intro j hj
  rw [Polynomial.mem_support_iff, coeff_mul] at hj
  obtain ⟨⟨d, e⟩, hde_mem, hde_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  rw [Finset.mem_antidiagonal] at hde_mem
  dsimp only at hde_mem hde_ne
  have hd : d ∈ ((Q3 n) ^ 2).support :=
    Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul hde_ne)
  have he : e ∈ (P3 s).support :=
    Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hde_ne)
  have hd_hb := hbQ2 d hd
  have he_hb := propP32 s e he
  have hde_sub := hk_add_not_both_odd (k := d) (l := e) (Or.inl (heQ2 d hd))
  have hks_5eq : hk s = n5 s := by rw [hk_eq_n3_add_n5, hs3_0, zero_add]
  have he_5lt : n5 e < n5 s := by have := hk_eq_n3_add_n5 e; omega
  have hd_5le : n5 d = 0 ∨ hk d < 2 ^ n := by
    rcases hdomQ2.2 d hd with (hlt | ⟨_, h5lt⟩) | rfl
    · exact Or.inr (by rw [hc24.2.2] at hlt; exact hlt)
    · rw [hc24.2.1] at h5lt; omega
    · exact Or.inl hc24.2.1
  rw [← hde_mem, htop_eq_w']
  have hw'_hk_val : hk w' = 2 ^ n - 1 + n5 s := by rw [hw'_h, hif0, add_zero]; omega
  rcases lt_or_eq_of_le (show hk (d + e) ≤ hk w' by omega) with hlt_w | heq_w
  · exact Or.inl hlt_w
  · refine Or.inr ⟨heq_w, ?_⟩
    have hde_heq : hk (d + e) = hk d + hk e := by omega
    have h5_le := hde_sub.2 hde_heq
    rcases hd_5le with hd5_0 | hd_lt <;> omega

set_option maxHeartbeats 800000 in
lemma propP32ii_2c {k n s : ℕ} (ih : ∀ m < k, P32iiProp m)
    (hn1 : 1 ≤ n) (hk_eq : k = 2 * 4 ^ n + s) (hs_lt : s < 2 * 4 ^ n)
    (hk_mod4 : k % 4 = 2) (hn5_ge1 : 1 ≤ n5 k) :
    HasDom (kOfCode 0 (n3 k) (n5 k - 1)) (P3 k) := by
  have h4n_ge : 4 ≤ 4 ^ n := by
    calc 4 = 4 ^ 1 := by decide
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) hn1
  have h24n_div4 : (2 * 4 ^ n) % 4 = 0 := by
    obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
    have : 2 * 4 ^ (u + 1) = 4 * (2 * 4 ^ u) := by ring
    omega
  obtain ⟨_, heQ2, _, hdomQ2⟩ := lemP30 n hn1
  have hc24 := code_two_pow4_add (n := n) (m := 0) hn1 (by positivity)
  have h0_3 : n3 0 = 0 := by rw [n3_dec]; decide
  have h0_5 : n5 0 = 0 := by rw [n5_dec]; decide
  simp only [add_zero, h0_3, h0_5] at hc24
  have ha_c := code_aSeq_props n hn1
  have hp2_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hcast2 : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
  obtain ⟨hks_3, hks_5, _⟩ := code_two_pow4_add hn1 hs_lt
  rw [← hk_eq] at hks_3 hks_5
  have hs_mod4 : s % 4 = 2 := by omega
  have hs_n5 : 1 ≤ n5 s := by omega
  have hdom_Ps := (ih s (by omega)).2 hs_mod4 hs_n5
  obtain ⟨hm_par, hm_3, hm_5, hm_h⟩ := kOfCode_spec 0 (n3 s) (n5 s - 1)
  set m := kOfCode 0 (n3 s) (n5 s - 1)
  have hm_lt : m < 2 * 4 ^ n := by
    have := (P3_mod8_deg s m hdom_Ps.1).2; omega
  obtain ⟨hM_3, hM_5, hM_h⟩ := code_two_pow4_add hn1 hm_lt
  set M := 2 * 4 ^ n + m
  have hM_eq : M = kOfCode 0 (n3 k) (n5 k - 1) := by
    obtain ⟨hp_t, h3_t, h5_t, _⟩ := kOfCode_spec 0 (n3 k) (n5 k - 1)
    exact code_same_parity_inj (by omega) (by omega) (by omega)
  rw [← hM_eq, hk_eq, (lemP31 n s).2]
  have hparQ2 : ∀ j ∈ ((Q3 n) ^ 2).support, j % 2 = (2 * 4 ^ n) % 2 := by
    intro j hj; rw [heQ2 j hj]; omega
  have hparPs : ∀ j ∈ (P3 s).support, j % 2 = m % 2 := by
    intro j hj; rw [(P3_parity s).1 (by omega) j hj, hm_par]
  have hPQ_eq := (lemPQ_core hdomQ2 hdom_Ps hparQ2 hparPs).2.2.2.2
  have hw'_Q2Ps : kOfCode (2 * 4 ^ n + m)
      (n3 (2 * 4 ^ n) + n3 m + if (2 * 4 ^ n) % 2 = 1 ∧ m % 2 = 1 then 1 else 0)
      (n5 (2 * 4 ^ n) + n5 m) = M := by
    have hif0 : (if (2 * 4 ^ n) % 2 = 1 ∧ m % 2 = 1 then 1 else 0) = 0 := if_neg (by omega)
    rw [hif0, add_zero]
    obtain ⟨hp_w, h3_w, h5_w, _⟩ :=
      kOfCode_spec (2 * 4 ^ n + m) (n3 (2 * 4 ^ n) + n3 m) (n5 (2 * 4 ^ n) + n5 m)
    exact code_same_parity_inj hp_w (by omega) (by omega)
  apply HasDom_add_left (hPQ_eq hw'_Q2Ps.symm)
  have he_x2a : IsEvenPoly (X ^ (2 * aSeq n)) := by
    intro j hj; rw [mem_support_X_pow_mod2 _ j hj]
    clear ih heQ2 hdomQ2 hdom_Ps hparQ2 hparPs hPQ_eq; omega
  have hb_x2a : HBound ((2 ^ n : ℤ) - 1) (X ^ (2 * aSeq n)) := by
    have := HBound_X_pow (2 * aSeq n)
    rw [ha_c.2.2.2.2.2.2.2.2] at this
    exact HBound_mono this (by clear ih heQ2 hdomQ2 hdom_Ps hparQ2 hparPs hPQ_eq he_x2a; omega)
  have hs2_div4 : (s + 2) % 4 = 0 := by
    clear ih heQ2 hdomQ2 hdom_Ps hparQ2 hparPs hPQ_eq he_x2a hb_x2a; omega
  have hs2_hle := (hk_shifts s).2.2.2.2.1 (by
    clear ih heQ2 hdomQ2 hdom_Ps hparQ2 hparPs hPQ_eq he_x2a hb_x2a; omega)
  have hb_prod := HBound_mul_not_both_odd (Or.inl he_x2a) hb_x2a (propP32i_div4 hs2_div4)
  intro j hj
  change domLt j M
  refine domLt_of_HBound_lt hb_prod ?_ j hj
  clear ih heQ2 hdomQ2 hdom_Ps hparQ2 hparPs hPQ_eq he_x2a hb_x2a hb_prod hj
  have hks_eq := hk_eq_n3_add_n5 s
  omega

lemma propP32ii : ∀ k : ℕ,
    (k % 2 = 1 → 1 ≤ n3 k → HasDom (kOfCode 1 (n3 k - 1) (n5 k)) (P3 k)) ∧
    (k % 4 = 2 → 1 ≤ n5 k → HasDom (kOfCode 0 (n3 k) (n5 k - 1)) (P3 k)) := by
  change ∀ k : ℕ, P32iiProp k
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_or_ge k 4 with hk4 | hk4
    · interval_cases k
      · exact ⟨fun h => by omega, fun h => by omega⟩
      · refine ⟨fun _ h3 => ?_, fun h => by omega⟩
        rw [n3_dec] at h3; exact absurd h3 (by decide)
      · refine ⟨fun h => by omega, fun _ h5 => ?_⟩
        rw [n5_dec] at h5; exact absurd h5 (by decide)
      · refine ⟨fun _ _ => ?_, fun h => by omega⟩
        have hc : kOfCode 1 (n3 3 - 1) (n5 3) = 1 := by
          rw [kOfCode_eq]; simp only [n3_dec, n5_dec, mInv_dec]; decide
        rw [hc]
        simpa [P3] using HasDom_monomial 1
    · obtain ⟨n, hn1, hlo, hhi⟩ := exists_four_pow_interval k hk4
      by_cases hmid : k < 2 * 4 ^ n
      · have hr_lt : k - 4 ^ n < 4 ^ n := by omega
        refine ⟨fun hk_odd hn3_ge1 =>
            propP32ii_1a ih hn1 (by omega) hr_lt hk_odd hn3_ge1,
          fun hk_mod4 _ => ?_⟩
        by_cases hr5 : 1 ≤ n5 (k - 4 ^ n)
        · exact propP32ii_1b ih hn1 (by omega) hr_lt hk_mod4 hr5
        · exact propP32ii_1c ih hn1 (by omega) hr_lt hk_mod4 (by omega)
      · have hs_lt : k - 2 * 4 ^ n < 2 * 4 ^ n := by
          have : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
          omega
        refine ⟨fun hk_odd _ => ?_,
          fun hk_mod4 hn5_ge1 => propP32ii_2c ih hn1 (by omega) hs_lt hk_mod4 hn5_ge1⟩
        by_cases hs3 : 1 ≤ n3 (k - 2 * 4 ^ n)
        · exact propP32ii_2a ih hn1 (by omega) hs_lt hk_odd hs3
        · exact propP32ii_2b ih hn1 (by omega) hs_lt hk_odd (by omega)

end NicolasSerreNilpotence

namespace NicolasSerreNilpotence

/-! ### Section C3: `propP52` for `T_5` -/

lemma HasDom_P5_dec {k M : ℕ}
    (hd : (M ∈ Finset.range (k + 1) ∧ p5Coeff k M = true) ∧
      ∀ j ∈ Finset.range (k + 1), p5Coeff k j = true →
        (hkDec j < hkDec M ∨ (hkDec j = hkDec M ∧ n5Dec j < n5Dec M)) ∨ j = M) :
    HasDom M (P5 k) := by
  refine ⟨mem_support_P5.mpr hd.1, fun j hj => ?_⟩
  obtain ⟨hjr, hjb⟩ := mem_support_P5.mp hj
  unfold domLe domLt
  rw [hk_dec j, hk_dec M, n5_dec j, n5_dec M]
  exact hd.2 j hjr hjb

lemma HBound_P5_dec {k : ℕ} {b : ℤ}
    (hd : ∀ u ∈ Finset.range (k + 1), p5Coeff k u = true → (hkDec u : ℤ) ≤ b) :
    HBound b (P5 k) := by
  intro j hj
  obtain ⟨hjr, hjb⟩ := mem_support_P5.mp hj
  rw [hk_dec j]
  exact hd j hjr hjb

def P52Prop (m : ℕ) : Prop :=
  (m % 2 = 1 → 1 ≤ n5 m → HasDom (kOfCode 1 (n3 m) (n5 m - 1)) (P5 m)) ∧
  (m % 2 = 1 → n5 m = 0 → HBound ((hk m : ℤ) - 3) (P5 m)) ∧
  (m % 2 = 0 → HBound ((hk m : ℤ) - 2) (P5 m))

lemma P52_ih_iv {k : ℕ} (ih : ∀ m < k, P52Prop m) :
    ∀ u < k, HBound ((hk u : ℤ) - 1) (P5 u) := by
  intro u hu
  obtain ⟨h1, h2, h3⟩ := ih u hu
  rcases Nat.mod_two_eq_zero_or_one u with hue | huo
  · exact HBound_mono (h3 hue) (by omega)
  · by_cases hu5 : 1 ≤ n5 u
    · have hd := HBound_of_HasDom (h1 huo hu5)
      obtain ⟨_, _, _, hh⟩ := kOfCode_spec 1 (n3 u) (n5 u - 1)
      have hku := hk_eq_n3_add_n5 u
      exact HBound_mono hd (by omega)
    · exact HBound_mono (h2 huo (by omega)) (by omega)

set_option maxHeartbeats 800000 in
lemma propP52_lt16 {k : ℕ} (hk16 : k < 16) : P52Prop k := by
  unfold P52Prop
  interval_cases k
  all_goals
    refine ⟨fun hpar h5 => ?_, fun hpar h50 => ?_, fun hpar => ?_⟩
  all_goals try omega
  all_goals try (rw [n5_dec] at h5; exact absurd h5 (by decide))
  all_goals try (rw [n5_dec] at h50; exact absurd h50 (by decide))
  all_goals try (rw [hk_dec]; apply HBound_P5_dec; decide)
  all_goals (
    rw [kOfCode_eq]
    simp only [n3_dec, n5_dec, mInv_dec]
    apply HasDom_P5_dec
    decide)

set_option maxHeartbeats 800000 in
lemma propP52_1a_U {k n r M : ℕ} (ih : ∀ m < k, P52Prop m)
    (hn2 : 2 ≤ n) (hk_eq : k = 4 ^ n + r) (hr_lt : r < 4 ^ n)
    (hr_odd : r % 2 = 1) (hr5_pos : 1 ≤ n5 r)
    (hM_odd : M % 2 = 1)
    (hM_3 : n3 M = n3 r) (hM_5 : n5 M = 2 ^ (n - 1) + (n5 r - 1))
    (hM_h : hk M = 2 ^ (n - 1) + (n3 r + (n5 r - 1))) :
    ∀ j ∈ (U5 n * P5 (r + 4)).support, domLt j M := by
  have hn1 : 1 ≤ n := by omega
  have h4n_ge16 : 16 ≤ 4 ^ n := by
    calc 16 = 4 ^ 2 := by decide
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) hn2
  obtain ⟨heU, _, hdomU, hbU, _⟩ := lemP50 n hn2
  have ha_c := code_aSeq_props n hn1
  have han_p := aSeq_pos hn1
  have hp_pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
  have hcast1 : ((2 ^ (n - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (n - 1) := by push_cast; rfl
  have hr4_odd : (r + 4) % 2 = 1 := by omega
  have hr4_hle := (hk_shifts r).2.2.2.2.2.2
  intro j hjU
  by_cases hr4_5 : n5 (r + 4) = 0
  · have hb_Pr4 := (ih (r + 4) (by omega)).2.1 hr4_odd hr4_5
    have hb_UPr4 := HBound_mul_not_both_odd (Or.inl heU) hbU hb_Pr4
    exact domLt_of_HBound_lt hb_UPr4 (by have := hk_eq_n3_add_n5 r; omega) j hjU
  · have hr4_5pos : 1 ≤ n5 (r + 4) := by omega
    have hdom_Pr4 := (ih (r + 4) (by omega)).1 hr4_odd hr4_5pos
    obtain ⟨hm'_par, hm'_3, hm'_5, hm'_h⟩ := kOfCode_spec 1 (n3 (r + 4)) (n5 (r + 4) - 1)
    set m' := kOfCode 1 (n3 (r + 4)) (n5 (r + 4) - 1)
    have hm'_lt : m' < 4 ^ n := by
      have := (P5_mod8_deg (r + 4) m' hdom_Pr4.1).2; omega
    have ha1_even : (aSeq n - 1) % 2 = 0 := by omega
    have hparU : ∀ u ∈ (U5 n).support, u % 2 = (aSeq n - 1) % 2 := by
      intro u hu; rw [heU u hu, ha1_even]
    have hparPr4 : ∀ u ∈ (P5 (r + 4)).support, u % 2 = m' % 2 := by
      intro u hu; rw [(P5_parity (r + 4)).2 hr4_odd u hu, hm'_par]
    have hPQ_U := (lemPQ_core hdomU hdom_Pr4 hparU hparPr4).2.2
    obtain ⟨hw'_par, hw'_3, hw'_5, hw'_h⟩ := kOfCode_spec ((aSeq n - 1) + m')
      (n3 (aSeq n - 1) + n3 m' + if (aSeq n - 1) % 2 = 1 ∧ m' % 2 = 1 then 1 else 0)
      (n5 (aSeq n - 1) + n5 m')
    set w' := kOfCode ((aSeq n - 1) + m')
      (n3 (aSeq n - 1) + n3 m' + if (aSeq n - 1) % 2 = 1 ∧ m' % 2 = 1 then 1 else 0)
      (n5 (aSeq n - 1) + n5 m')
    have hif0 : (if (aSeq n - 1) % 2 = 1 ∧ m' % 2 = 1 then 1 else 0) = 0 :=
      if_neg (by omega)
    by_cases hcmp_r4 : hk (r + 4) ≤ hk r
    · have hw'_lt : domLt w' M := Or.inl (by
        rw [hw'_h, hif0, add_zero]
        have := hk_eq_n3_add_n5 (r + 4); have := hk_eq_n3_add_n5 r; omega)
      exact domLt_of_domLe_of_domLt (hPQ_U.1 j hjU) hw'_lt
    · have hr4_heq : hk (r + 4) = hk r + 1 := by omega
      by_cases hbit2 : 2 ≤ (r / 2) % 4
      · have hn5_drop := hk_add4_with_bit2 hbit2 hr4_heq
        have hw'_lt : domLt w' M := Or.inr ⟨by
          rw [hw'_h, hif0, add_zero]
          have := hk_eq_n3_add_n5 (r + 4); have := hk_eq_n3_add_n5 r; omega, by omega⟩
        exact domLt_of_domLe_of_domLt (hPQ_U.1 j hjU) hw'_lt
      · obtain ⟨hr4_3, hr4_5eq, _⟩ :=
          hk_add4_no_bit2 (k := r) (by clear ih heU hdomU hbU hdom_Pr4 hparU hparPr4 hPQ_U hjU; omega)
        have hw'_eq_M : w' = M := by
          clear ih heU hdomU hbU hdom_Pr4 hparU hparPr4 hPQ_U hjU
          exact code_same_parity_inj (by omega) (by rw [hw'_3, hif0, add_zero]; omega) (by omega)
        have hne_top : (aSeq n - 1) + m' ≠ w' := by
          clear ih heU hdomU hbU hdom_Pr4 hparU hparPr4 hPQ_U hjU
          intro heq_bad
          have hm'_div_lt : m' / 2 < 2 * 4 ^ (n - 1) := by
            obtain ⟨u, hu⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
            have : 4 ^ n = 4 * 4 ^ (n - 1) := by rw [hu]; simp only [Nat.add_sub_cancel]; ring
            omega
          have hm'_b : 1 ≤ codeB (m' / 2) := by change 1 ≤ n5 m'; omega
          have hcoll := ((aSeq_half_add n (m' / 2) hn1 hm'_div_lt).2 hm'_b).1
          have hdiv_sum : ((aSeq n - 1) + m') / 2 = aSeq n / 2 + m' / 2 := by omega
          have hH_sum : codeH (aSeq n / 2 + m' / 2) =
              2 ^ (n - 1) - 1 + codeH (m' / 2) := by
            have hhk : hk ((aSeq n - 1) + m') = 2 ^ (n - 1) - 1 + hk m' := by
              rw [heq_bad, hw'_eq_M, hM_h]
              have := hk_eq_n3_add_n5 r
              omega
            simpa only [hk, hdiv_sum] using hhk
          have hB_lt := hcoll hH_sum
          have hB_eq : n5 ((aSeq n - 1) + m') = 2 ^ (n - 1) + (n5 m' - 1) := by
            rw [heq_bad, hw'_eq_M, hM_5]; omega
          have hB_eq' : codeB (aSeq n / 2 + m' / 2) = 2 ^ (n - 1) + (n5 m' - 1) := by
            simpa only [n5, hdiv_sum] using hB_eq
          change codeB (aSeq n / 2 + m' / 2) < 2 ^ (n - 1) - 1 + n5 m' at hB_lt
          omega
        rw [← hw'_eq_M]
        exact hPQ_U.2.1 hne_top j hjU

set_option maxHeartbeats 800000 in
lemma propP52_1a {k n r : ℕ} (ih : ∀ m < k, P52Prop m)
    (hn2 : 2 ≤ n) (hk_eq : k = 4 ^ n + r) (hr_lt : r < 4 ^ n)
    (hk_odd : k % 2 = 1) (hr5_pos : 1 ≤ n5 r) :
    HasDom (kOfCode 1 (n3 k) (n5 k - 1)) (P5 k) := by
  have hn1 : 1 ≤ n := by omega
  have h4n_ge16 : 16 ≤ 4 ^ n := by
    calc 16 = 4 ^ 2 := by decide
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) hn2
  have h4n_even : 4 ^ n % 2 = 0 := by
    obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
    have : 4 ^ (u + 1) = 4 * 4 ^ u := by ring
    omega
  obtain ⟨_, _, _, _, _, _, _, _, _, hbV, _, heW, hdomW, _⟩ := lemP50 n hn2
  have hc4 := code_pow4_add (n := n) (m := 0) hn1 (by positivity)
  have h0_3 : n3 0 = 0 := by rw [n3_dec]; decide
  have h0_5 : n5 0 = 0 := by rw [n5_dec]; decide
  simp only [add_zero, h0_3, h0_5] at hc4
  have hp_pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
  have hcast1 : ((2 ^ (n - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (n - 1) := by push_cast; rfl
  obtain ⟨hkr_3, hkr_5, hkr_h⟩ := code_pow4_add hn1 hr_lt
  rw [← hk_eq] at hkr_3 hkr_5 hkr_h
  have hr_odd : r % 2 = 1 := by omega
  have hr1_even : (r + 1) % 2 = 0 := by omega
  have hb_Pr1 : HBound ((hk (r + 1) : ℤ) - 2) (P5 (r + 1)) :=
    (ih (r + 1) (by omega)).2.2 hr1_even
  have hr1_hle := (hk_shifts r).2.1 hr_odd
  have hb_VPr1 : HBound ((hk k : ℤ) - 2) (V5 n * P5 (r + 1)) :=
    HBound_mono
      (HBound_mul_not_both_odd (Or.inr ((P5_parity (r + 1)).1 hr1_even)) hbV hb_Pr1)
      (by omega)
  have hdom_Pr := (ih r (by omega)).1 hr_odd hr5_pos
  obtain ⟨hm_par, hm_3, hm_5, hm_h⟩ := kOfCode_spec 1 (n3 r) (n5 r - 1)
  set m := kOfCode 1 (n3 r) (n5 r - 1)
  have hm_lt : m < 4 ^ n := by
    have := (P5_mod8_deg r m hdom_Pr.1).2; omega
  obtain ⟨hM_3, hM_5, hM_h⟩ := code_pow4_add hn1 hm_lt
  set M := 4 ^ n + m
  have hM_eq : M = kOfCode 1 (n3 k) (n5 k - 1) := by
    obtain ⟨hp_t, h3_t, h5_t, _⟩ := kOfCode_spec 1 (n3 k) (n5 k - 1)
    exact code_same_parity_inj (by omega) (by omega) (by omega)
  rw [← hM_eq, hk_eq, (lemP51 n r).1, add_assoc]
  have hparW : ∀ j ∈ (W5 n).support, j % 2 = 4 ^ n % 2 := by
    intro j hj; rw [heW j hj, h4n_even]
  have hparPr : ∀ j ∈ (P5 r).support, j % 2 = m % 2 := by
    intro j hj; rw [(P5_parity r).2 hr_odd j hj, hm_par]
  have hPQ_eq := (lemPQ_core hdomW hdom_Pr hparW hparPr).2.2.2.2
  have hw'_WPr : kOfCode (4 ^ n + m)
      (n3 (4 ^ n) + n3 m + if 4 ^ n % 2 = 1 ∧ m % 2 = 1 then 1 else 0)
      (n5 (4 ^ n) + n5 m) = M := by
    have hif0 : (if 4 ^ n % 2 = 1 ∧ m % 2 = 1 then 1 else 0) = 0 := if_neg (by omega)
    rw [hif0, add_zero]
    obtain ⟨hp_w, h3_w, h5_w, _⟩ :=
      kOfCode_spec (4 ^ n + m) (n3 (4 ^ n) + n3 m) (n5 (4 ^ n) + n5 m)
    exact code_same_parity_inj hp_w (by omega) (by omega)
  apply HasDom_add_left (hPQ_eq hw'_WPr.symm)
  intro j hj
  change domLt j M
  rcases Finset.mem_union.mp (Polynomial.support_add hj) with hjV | hjU
  · refine domLt_of_HBound_lt hb_VPr1 ?_ j hjV
    clear ih hbV heW hdomW hb_Pr1 hb_VPr1 hdom_Pr hparW hparPr hPQ_eq hj hjV
    have := hk_eq_n3_add_n5 r
    omega
  · exact propP52_1a_U ih hn2 hk_eq hr_lt hr_odd hr5_pos
      (by clear ih hbV heW hdomW hb_Pr1 hb_VPr1 hdom_Pr hparW hparPr hPQ_eq hj hjU; omega)
      (by rw [hM_3, hm_3]) (by rw [hM_5, hm_5]) (by rw [hM_h, hm_h]) j hjU

set_option maxHeartbeats 800000 in
lemma propP52_1b {k n r : ℕ} (ih : ∀ m < k, P52Prop m)
    (hn2 : 2 ≤ n) (hk_eq : k = 4 ^ n + r) (hr_lt : r < 4 ^ n)
    (hk_odd : k % 2 = 1) (hr5_0 : n5 r = 0) :
    HasDom (kOfCode 1 (n3 k) (n5 k - 1)) (P5 k) := by
  have hn1 : 1 ≤ n := by omega
  have h4n_ge16 : 16 ≤ 4 ^ n := by
    calc 16 = 4 ^ 2 := by decide
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) hn2
  have h4n_even : 4 ^ n % 2 = 0 := by
    obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
    have : 4 ^ (u + 1) = 4 * 4 ^ u := by ring
    omega
  obtain ⟨heU, _, hdomU, _, _, _, _, _, _, hbV, _, heW, _, hbW, _⟩ := lemP50 n hn2
  have ha_c := code_aSeq_props n hn1
  have han_p := aSeq_pos hn1
  have hp_pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
  have hcast1 : ((2 ^ (n - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (n - 1) := by push_cast; rfl
  obtain ⟨hkr_3, hkr_5, hkr_h⟩ := code_pow4_add hn1 hr_lt
  rw [← hk_eq] at hkr_3 hkr_5 hkr_h
  have hr_odd : r % 2 = 1 := by omega
  have hr1_even : (r + 1) % 2 = 0 := by omega
  have hb_Pr1 : HBound ((hk (r + 1) : ℤ) - 2) (P5 (r + 1)) :=
    (ih (r + 1) (by omega)).2.2 hr1_even
  have hr1_hle := (hk_shifts r).2.1 hr_odd
  have hb_VPr1 : HBound ((hk k : ℤ) - 2) (V5 n * P5 (r + 1)) :=
    HBound_mono
      (HBound_mul_not_both_odd (Or.inr ((P5_parity (r + 1)).1 hr1_even)) hbV hb_Pr1)
      (by omega)
  have hr_nobit2 : (r / 2) % 4 < 2 := by
    unfold n5 at hr5_0; rw [codeB_eq (r / 2)] at hr5_0; omega
  obtain ⟨hr4_3, hr4_5, _⟩ := hk_add4_no_bit2 hr_nobit2
  have hr4_odd : (r + 4) % 2 = 1 := by omega
  have hdom_Pr4 := (ih (r + 4) (by omega)).1 hr4_odd (by omega)
  obtain ⟨hm'_par, hm'_3, hm'_5, hm'_h⟩ := kOfCode_spec 1 (n3 (r + 4)) (n5 (r + 4) - 1)
  set m' := kOfCode 1 (n3 (r + 4)) (n5 (r + 4) - 1)
  have hm'_lt : m' < 4 ^ n := by
    have := (P5_mod8_deg (r + 4) m' hdom_Pr4.1).2; omega
  have ha1_even : (aSeq n - 1) % 2 = 0 := by omega
  have hparU : ∀ u ∈ (U5 n).support, u % 2 = (aSeq n - 1) % 2 := by
    intro u hu; rw [heU u hu, ha1_even]
  have hparPr4 : ∀ u ∈ (P5 (r + 4)).support, u % 2 = m' % 2 := by
    intro u hu; rw [(P5_parity (r + 4)).2 hr4_odd u hu, hm'_par]
  have hPQ_eq := (lemPQ_core hdomU hdom_Pr4 hparU hparPr4).2.2.2.2
  obtain ⟨hw'_par, hw'_3, hw'_5, hw'_h⟩ := kOfCode_spec ((aSeq n - 1) + m')
    (n3 (aSeq n - 1) + n3 m' + if (aSeq n - 1) % 2 = 1 ∧ m' % 2 = 1 then 1 else 0)
    (n5 (aSeq n - 1) + n5 m')
  set w' := kOfCode ((aSeq n - 1) + m')
    (n3 (aSeq n - 1) + n3 m' + if (aSeq n - 1) % 2 = 1 ∧ m' % 2 = 1 then 1 else 0)
    (n5 (aSeq n - 1) + n5 m')
  have hif0 : (if (aSeq n - 1) % 2 = 1 ∧ m' % 2 = 1 then 1 else 0) = 0 :=
    if_neg (by omega)
  have hm'_div_lt : m' / 2 < 2 * 4 ^ (n - 1) := by
    obtain ⟨u, hu⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
    have : 4 ^ n = 4 * 4 ^ (n - 1) := by rw [hu]; simp only [Nat.add_sub_cancel]; ring
    omega
  have hm'_b0 : codeB (m' / 2) = 0 := by change n5 m' = 0; omega
  obtain ⟨hsumA, hsumB, _⟩ := (aSeq_half_add n (m' / 2) hn1 hm'_div_lt).1 hm'_b0
  have hdiv_sum : ((aSeq n - 1) + m') / 2 = aSeq n / 2 + m' / 2 := by omega
  have htop_eq_w' : (aSeq n - 1) + m' = w' := by
    apply code_same_parity_inj hw'_par.symm
    · rw [hw'_3, hif0, add_zero, ha_c.2.2.2.1, zero_add]
      change codeA (((aSeq n - 1) + m') / 2) = codeA (m' / 2)
      rw [hdiv_sum, hsumA]
    · rw [hw'_5, hm'_5, hr4_5, hr5_0, Nat.add_sub_cancel, add_zero, ha_c.2.2.2.2.1]
      change codeB (((aSeq n - 1) + m') / 2) = 2 ^ (n - 1) - 1
      rw [hdiv_sum, hsumB]
  have hw'_eq_target : w' = kOfCode 1 (n3 k) (n5 k - 1) := by
    obtain ⟨hp_t, h3_t, h5_t, _⟩ := kOfCode_spec 1 (n3 k) (n5 k - 1)
    exact code_same_parity_inj (by omega) (by rw [hw'_3, hif0, add_zero]; omega) (by omega)
  rw [← hw'_eq_target, ← htop_eq_w', hk_eq, (lemP51 n r).1]
  apply HasDom_add_right _ (hPQ_eq htop_eq_w')
  have hb_Pr := (ih r (by omega)).2.1 hr_odd hr5_0
  have hb_WPr : HBound ((hk k : ℤ) - 3) (W5 n * P5 r) :=
    HBound_mono (HBound_mul_not_both_odd (Or.inl heW) hbW hb_Pr) (by omega)
  have hb_sum : HBound ((hk k : ℤ) - 2) (W5 n * P5 r + V5 n * P5 (r + 1)) :=
    HBound_add (HBound_mono hb_WPr (by omega)) hb_VPr1
  apply domLt_of_HBound_lt hb_sum
  rw [htop_eq_w', hw'_h, hif0, add_zero]
  have := hk_eq_n3_add_n5 r
  omega

set_option maxHeartbeats 800000 in
lemma propP52_1even {k n r : ℕ} (ih : ∀ m < k, P52Prop m)
    (hn2 : 2 ≤ n) (hk_eq : k = 4 ^ n + r) (hr_lt : r < 4 ^ n)
    (hk_even : k % 2 = 0) :
    HBound ((hk k : ℤ) - 2) (P5 k) := by
  have hn1 : 1 ≤ n := by omega
  have h4n_ge16 : 16 ≤ 4 ^ n := by
    calc 16 = 4 ^ 2 := by decide
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) hn2
  have h4n_even : 4 ^ n % 2 = 0 := by
    obtain ⟨u, rfl⟩ : ∃ u, n = u + 1 := ⟨n - 1, by omega⟩
    have : 4 ^ (u + 1) = 4 * 4 ^ u := by ring
    omega
  obtain ⟨heU, _, _, hbU, _, _, _, hoV, _, hbV, _, heW, _, hbW, _⟩ := lemP50 n hn2
  have hp_pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
  have hcast1 : ((2 ^ (n - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (n - 1) := by push_cast; rfl
  have ih_iv := P52_ih_iv ih
  obtain ⟨_, _, hkr_h⟩ := code_pow4_add hn1 hr_lt
  rw [← hk_eq] at hkr_h
  have hr_even : r % 2 = 0 := by omega
  have hr1_odd : (r + 1) % 2 = 1 := by omega
  have hr4_even : (r + 4) % 2 = 0 := by omega
  have hr1_eq := ((hk_shifts r).1 hr_even).2.2
  have hr4_hle := (hk_shifts r).2.2.2.2.2.2
  have hb1 : HBound ((hk k : ℤ) - 2) (W5 n * P5 r) :=
    HBound_mono (HBound_mul_not_both_odd (Or.inl heW) hbW ((ih r (by omega)).2.2 hr_even))
      (by omega)
  have hb2 : HBound ((hk k : ℤ) - 1) (V5 n * P5 (r + 1)) :=
    HBound_mono
      (HBound_mul_both_odd hoV ((P5_parity (r + 1)).2 hr1_odd) hbV (ih_iv (r + 1) (by omega)))
      (by omega)
  have hb3 : HBound ((hk k : ℤ) - 2) (U5 n * P5 (r + 4)) :=
    HBound_mono (HBound_mul_not_both_odd (Or.inl heU) hbU ((ih (r + 4) (by omega)).2.2 hr4_even))
      (by omega)
  have hb_all : HBound ((hk k : ℤ) - 1) (P5 k) := by
    have hp_eq : P5 k = W5 n * P5 r + V5 n * P5 (r + 1) + U5 n * P5 (r + 4) := by
      rw [hk_eq, (lemP51 n r).1]
    rw [hp_eq]
    exact HBound_add (HBound_add (HBound_mono hb1 (by omega)) hb2) (HBound_mono hb3 (by omega))
  intro j hj
  have hle := hb_all j hj
  have hmod := P5_hk_mod2 hj
  omega

set_option maxHeartbeats 800000 in
lemma propP52_2i {k n s : ℕ} (ih : ∀ m < k, P52Prop m)
    (hn2 : 2 ≤ n) (hk_eq : k = 2 * 4 ^ n + s) (hs_lt : s < 2 * 4 ^ n)
    (hk_odd : k % 2 = 1) (hn5_ge1 : 1 ≤ n5 k) :
    HasDom (kOfCode 1 (n3 k) (n5 k - 1)) (P5 k) := by
  have hn1 : 1 ≤ n := by omega
  have h4n_ge16 : 16 ≤ 4 ^ n := by
    calc 16 = 4 ^ 2 := by decide
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) hn2
  obtain ⟨_, _, _, _, _, hbXU2, hbX3U2, _, heV2, _, hbV2, _, _, _, heY, hdomY, _⟩ := lemP50 n hn2
  have hc24 := code_two_pow4_add (n := n) (m := 0) hn1 (by positivity)
  have h0_3 : n3 0 = 0 := by rw [n3_dec]; decide
  have h0_5 : n5 0 = 0 := by rw [n5_dec]; decide
  simp only [add_zero, h0_3, h0_5] at hc24
  have hp2_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hcast2 : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
  have ih_iv := P52_ih_iv ih
  obtain ⟨hks_3, hks_5, hks_h⟩ := code_two_pow4_add hn1 hs_lt
  rw [← hk_eq] at hks_3 hks_5 hks_h
  have h24n_even : (2 * 4 ^ n) % 2 = 0 := by omega
  have hs_odd : s % 2 = 1 := by omega
  have hs_n5 : 1 ≤ n5 s := by omega
  have hdom_Ps := (ih s (by omega)).1 hs_odd hs_n5
  obtain ⟨hm_par, hm_3, hm_5, hm_h⟩ := kOfCode_spec 1 (n3 s) (n5 s - 1)
  set m := kOfCode 1 (n3 s) (n5 s - 1)
  have hm_lt : m < 2 * 4 ^ n := by
    have := (P5_mod8_deg s m hdom_Ps.1).2; omega
  obtain ⟨hM_3, hM_5, hM_h⟩ := code_two_pow4_add hn1 hm_lt
  set M := 2 * 4 ^ n + m
  have hM_eq : M = kOfCode 1 (n3 k) (n5 k - 1) := by
    obtain ⟨hp_t, h3_t, h5_t, _⟩ := kOfCode_spec 1 (n3 k) (n5 k - 1)
    exact code_same_parity_inj (by omega) (by omega) (by omega)
  rw [← hM_eq, hk_eq, (lemP51 n s).2, add_assoc, add_assoc]
  have hparY : ∀ j ∈ (Y5 n).support, j % 2 = (2 * 4 ^ n) % 2 := by
    intro j hj; rw [heY j hj, h24n_even]
  have hparPs : ∀ j ∈ (P5 s).support, j % 2 = m % 2 := by
    intro j hj; rw [(P5_parity s).2 hs_odd j hj, hm_par]
  have hPQ_eq := (lemPQ_core hdomY hdom_Ps hparY hparPs).2.2.2.2
  have hw'_YPs : kOfCode (2 * 4 ^ n + m)
      (n3 (2 * 4 ^ n) + n3 m + if (2 * 4 ^ n) % 2 = 1 ∧ m % 2 = 1 then 1 else 0)
      (n5 (2 * 4 ^ n) + n5 m) = M := by
    have hif0 : (if (2 * 4 ^ n) % 2 = 1 ∧ m % 2 = 1 then 1 else 0) = 0 := if_neg (by omega)
    rw [hif0, add_zero]
    obtain ⟨hp_w, h3_w, h5_w, _⟩ :=
      kOfCode_spec (2 * 4 ^ n + m) (n3 (2 * 4 ^ n) + n3 m) (n5 (2 * 4 ^ n) + n5 m)
    exact code_same_parity_inj hp_w (by omega) (by omega)
  apply HasDom_add_left (hPQ_eq hw'_YPs.symm)
  have hs1_hle := (hk_shifts s).2.1 hs_odd
  have hs2_hle : hk (s + 2) ≤ hk s + 1 := by
    by_cases hm4 : s % 4 < 2
    · have := ((hk_shifts s).2.2.2.1 hm4).2.2; omega
    · have := (hk_shifts s).2.2.2.2.1 (by omega); omega
  have hs3_hle := (hk_shifts s).2.2.2.2.2.1
  have hb_t1 : HBound ((hk k : ℤ) - 2) (X ^ 3 * (U5 n) ^ 2 * P5 (s + 1)) :=
    HBound_mono
      (HBound_mul_not_both_odd (Or.inr ((P5_parity (s + 1)).1 (by omega)))
        hbX3U2 ((ih (s + 1) (by omega)).2.2 (by omega)))
      (by omega)
  have hb_t2 : HBound ((hk k : ℤ) - 2) ((V5 n) ^ 2 * P5 (s + 2)) :=
    HBound_mono (HBound_mul_not_both_odd (Or.inl heV2) hbV2 (ih_iv (s + 2) (by omega))) (by omega)
  have hb_t3 : HBound ((hk k : ℤ) - 3) (X * (U5 n) ^ 2 * P5 (s + 3)) :=
    HBound_mono
      (HBound_mul_not_both_odd (Or.inr ((P5_parity (s + 3)).1 (by omega)))
        hbXU2 ((ih (s + 3) (by omega)).2.2 (by omega)))
      (by omega)
  have hb_rest := HBound_add hb_t1 (HBound_add hb_t2 (HBound_mono hb_t3 (by
    clear ih hbXU2 hbX3U2 heV2 hbV2 heY hdomY ih_iv hdom_Ps hparY hparPs hPQ_eq hb_t1 hb_t2 hb_t3
    omega)))
  intro j hj
  change domLt j M
  refine domLt_of_HBound_lt hb_rest ?_ j hj
  clear ih hbXU2 hbX3U2 heV2 hbV2 heY hdomY ih_iv hdom_Ps hparY hparPs hPQ_eq hb_t1 hb_t2 hb_t3 hb_rest hj
  have := hk_eq_n3_add_n5 s
  omega

set_option maxHeartbeats 800000 in
lemma propP52_2ii {k n s : ℕ} (ih : ∀ m < k, P52Prop m)
    (hn2 : 2 ≤ n) (hk_eq : k = 2 * 4 ^ n + s) (hs_lt : s < 2 * 4 ^ n)
    (hk_odd : k % 2 = 1) (hn5_0 : n5 k = 0) :
    HBound ((hk k : ℤ) - 3) (P5 k) := by
  have hn1 : 1 ≤ n := by omega
  have h4n_ge16 : 16 ≤ 4 ^ n := by
    calc 16 = 4 ^ 2 := by decide
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) hn2
  obtain ⟨_, _, _, _, _, hbXU2, hbX3U2, _, heV2, _, hbV2, _, _, _, heY, _, hbY⟩ := lemP50 n hn2
  have hp2_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hcast2 : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
  have ih_iv := P52_ih_iv ih
  obtain ⟨_, hks_5, hks_h⟩ := code_two_pow4_add hn1 hs_lt
  rw [← hk_eq] at hks_5 hks_h
  have hs_odd : s % 2 = 1 := by omega
  have hs_n5 : n5 s = 0 := by omega
  have hs1_hle := (hk_shifts s).2.1 hs_odd
  have hs2_hle : hk (s + 2) ≤ hk s + 1 := by
    by_cases hm4 : s % 4 < 2
    · have := ((hk_shifts s).2.2.2.1 hm4).2.2; omega
    · have := (hk_shifts s).2.2.2.2.1 (by omega); omega
  have hs3_hle := (hk_shifts s).2.2.2.2.2.1
  have hb_t0 : HBound ((hk k : ℤ) - 3) (Y5 n * P5 s) :=
    HBound_mono (HBound_mul_not_both_odd (Or.inl heY) hbY ((ih s (by omega)).2.1 hs_odd hs_n5))
      (by omega)
  have hb_t1 : HBound ((hk k : ℤ) - 2) (X ^ 3 * (U5 n) ^ 2 * P5 (s + 1)) :=
    HBound_mono
      (HBound_mul_not_both_odd (Or.inr ((P5_parity (s + 1)).1 (by omega)))
        hbX3U2 ((ih (s + 1) (by omega)).2.2 (by omega)))
      (by omega)
  have hb_t2 : HBound ((hk k : ℤ) - 2) ((V5 n) ^ 2 * P5 (s + 2)) :=
    HBound_mono (HBound_mul_not_both_odd (Or.inl heV2) hbV2 (ih_iv (s + 2) (by omega))) (by omega)
  have hb_t3 : HBound ((hk k : ℤ) - 3) (X * (U5 n) ^ 2 * P5 (s + 3)) :=
    HBound_mono
      (HBound_mul_not_both_odd (Or.inr ((P5_parity (s + 3)).1 (by omega)))
        hbXU2 ((ih (s + 3) (by omega)).2.2 (by omega)))
      (by omega)
  have hb_all : HBound ((hk k : ℤ) - 2) (P5 k) := by
    have hp_eq : P5 k = Y5 n * P5 s + X ^ 3 * (U5 n) ^ 2 * P5 (s + 1) +
        (V5 n) ^ 2 * P5 (s + 2) + X * (U5 n) ^ 2 * P5 (s + 3) := by
      rw [hk_eq, (lemP51 n s).2]
    rw [hp_eq]
    exact HBound_add (HBound_add (HBound_add (HBound_mono hb_t0 (by omega)) hb_t1) hb_t2)
      (HBound_mono hb_t3 (by omega))
  intro j hj
  have hle := hb_all j hj
  have hmod := P5_hk_mod2 hj
  omega

set_option maxHeartbeats 800000 in
lemma propP52_2iii {k n s : ℕ} (ih : ∀ m < k, P52Prop m)
    (hn2 : 2 ≤ n) (hk_eq : k = 2 * 4 ^ n + s) (hs_lt : s < 2 * 4 ^ n)
    (hk_even : k % 2 = 0) :
    HBound ((hk k : ℤ) - 2) (P5 k) := by
  have hn1 : 1 ≤ n := by omega
  have h4n_ge16 : 16 ≤ 4 ^ n := by
    calc 16 = 4 ^ 2 := by decide
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by decide) hn2
  obtain ⟨_, heU2, _, _, _, hbXU2, hbX3U2, _, heV2, _, hbV2, _, _, _, heY, _, hbY⟩ := lemP50 n hn2
  have hp2_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hcast2 : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
  have ih_iv := P52_ih_iv ih
  obtain ⟨_, _, hks_h⟩ := code_two_pow4_add hn1 hs_lt
  rw [← hk_eq] at hks_h
  have hs_even : s % 2 = 0 := by omega
  have hs1_odd : (s + 1) % 2 = 1 := by omega
  have hs2_even : (s + 2) % 2 = 0 := by omega
  have hs3_odd : (s + 3) % 2 = 1 := by omega
  have hs1_eq := ((hk_shifts s).1 hs_even).2.2
  have hs2_hle : hk (s + 2) ≤ hk s + 1 := by
    by_cases hm4 : s % 4 < 2
    · have := ((hk_shifts s).2.2.2.1 hm4).2.2; omega
    · have := (hk_shifts s).2.2.2.2.1 (by omega); omega
  have hs3_hle := (hk_shifts s).2.2.2.2.2.1
  have ho_X3U2 : IsOddPoly (X ^ 3 * (U5 n) ^ 2) := by
    intro j hj
    rw [Polynomial.mem_support_iff, coeff_X_pow_mul_shift] at hj
    split_ifs at hj with hle
    · have := heU2 (j - 3) (Polynomial.mem_support_iff.mpr hj); omega
    · exact absurd rfl hj
  have ho_XU2 : IsOddPoly (X * (U5 n) ^ 2) := by
    intro j hj
    rw [show X * (U5 n) ^ 2 = X ^ 1 * (U5 n) ^ 2 by rw [pow_one],
      Polynomial.mem_support_iff, coeff_X_pow_mul_shift] at hj
    split_ifs at hj with hle
    · have := heU2 (j - 1) (Polynomial.mem_support_iff.mpr hj); omega
    · exact absurd rfl hj
  have hb_t0 : HBound ((hk k : ℤ) - 2) (Y5 n * P5 s) :=
    HBound_mono (HBound_mul_not_both_odd (Or.inl heY) hbY ((ih s (by omega)).2.2 hs_even))
      (by omega)
  have hb_t1 : HBound ((hk k : ℤ) - 1) (X ^ 3 * (U5 n) ^ 2 * P5 (s + 1)) :=
    HBound_mono
      (HBound_mul_both_odd ho_X3U2 ((P5_parity (s + 1)).2 hs1_odd) hbX3U2
        (ih_iv (s + 1) (by omega)))
      (by omega)
  have hb_t2 : HBound ((hk k : ℤ) - 3) ((V5 n) ^ 2 * P5 (s + 2)) :=
    HBound_mono
      (HBound_mul_not_both_odd (Or.inl heV2) hbV2 ((ih (s + 2) (by omega)).2.2 hs2_even))
      (by omega)
  have hb_t3 : HBound ((hk k : ℤ) - 1) (X * (U5 n) ^ 2 * P5 (s + 3)) :=
    HBound_mono
      (HBound_mul_both_odd ho_XU2 ((P5_parity (s + 3)).2 hs3_odd) hbXU2
        (ih_iv (s + 3) (by omega)))
      (by omega)
  have hb_all : HBound ((hk k : ℤ) - 1) (P5 k) := by
    have hp_eq : P5 k = Y5 n * P5 s + X ^ 3 * (U5 n) ^ 2 * P5 (s + 1) +
        (V5 n) ^ 2 * P5 (s + 2) + X * (U5 n) ^ 2 * P5 (s + 3) := by
      rw [hk_eq, (lemP51 n s).2]
    rw [hp_eq]
    exact HBound_add (HBound_add (HBound_add (HBound_mono hb_t0 (by omega)) hb_t1)
      (HBound_mono hb_t2 (by omega))) hb_t3
  intro j hj
  have hle := hb_all j hj
  have hmod := P5_hk_mod2 hj
  omega

lemma propP52 : ∀ k : ℕ,
    (k % 2 = 1 → 1 ≤ n5 k → HasDom (kOfCode 1 (n3 k) (n5 k - 1)) (P5 k)) ∧
    (k % 2 = 1 → n5 k = 0 → HBound ((hk k : ℤ) - 3) (P5 k)) ∧
    (k % 2 = 0 → HBound ((hk k : ℤ) - 2) (P5 k)) := by
  change ∀ k : ℕ, P52Prop k
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_or_ge k 16 with hk16 | hk16
    · exact propP52_lt16 hk16
    · obtain ⟨n, hn1, hlo, hhi⟩ := exists_four_pow_interval k (by omega)
      have hn2 : 2 ≤ n := by
        by_contra hlt2
        have hn_eq1 : n = 1 := by omega
        subst hn_eq1; omega
      by_cases hmid : k < 2 * 4 ^ n
      · have hp_pos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
        have hr_lt : k - 4 ^ n < 4 ^ n := by omega
        have hkr_5 : n5 k = 2 ^ (n - 1) + n5 (k - 4 ^ n) := by
          have hk_eq : k = 4 ^ n + (k - 4 ^ n) := by omega
          have hc := (code_pow4_add hn1 hr_lt).2.1
          rwa [← hk_eq] at hc
        refine ⟨fun hk_odd _ => ?_, fun _ hn5_0 => by omega,
          fun hk_even => propP52_1even ih hn2 (by omega) hr_lt hk_even⟩
        by_cases hr5 : 1 ≤ n5 (k - 4 ^ n)
        · exact propP52_1a ih hn2 (by omega) hr_lt hk_odd hr5
        · exact propP52_1b ih hn2 (by omega) hr_lt hk_odd (by omega)
      · have hs_lt : k - 2 * 4 ^ n < 2 * 4 ^ n := by
          have : 4 ^ (n + 1) = 4 * 4 ^ n := by ring
          omega
        exact ⟨fun hk_odd hn5_ge1 => propP52_2i ih hn2 (by omega) hs_lt hk_odd hn5_ge1,
          fun hk_odd hn5_0 => propP52_2ii ih hn2 (by omega) hs_lt hk_odd hn5_0,
          fun hk_even => propP52_2iii ih hn2 (by omega) hs_lt hk_even⟩

lemma propP52_iv (k : ℕ) : HBound ((hk k : ℤ) - 1) (P5 k) := by
  obtain ⟨h1, h2, h3⟩ := propP52 k
  rcases Nat.mod_two_eq_zero_or_one k with he | ho
  · exact HBound_mono (h3 he) (by omega)
  · by_cases hk5 : 1 ≤ n5 k
    · have hd := HBound_of_HasDom (h1 ho hk5)
      obtain ⟨_, _, _, hh⟩ := kOfCode_spec 1 (n3 k) (n5 k - 1)
      have := hk_eq_n3_add_n5 k
      exact HBound_mono hd (by omega)
    · exact HBound_mono (h2 ho (by omega)) (by omega)

end NicolasSerreNilpotence

namespace NicolasSerreNilpotence

/-! ### Section D: Abstract nilpotence order on `Polynomial (ZMod 2)` -/

lemma poly2_eq_sum_support (P : Polynomial (ZMod 2)) :
    P = ∑ j ∈ P.support, X ^ j := by
  ext d
  rw [Polynomial.finsetSum_coeff]
  by_cases hd : d ∈ P.support
  · rw [Finset.sum_eq_single d]
    · rw [coeff_X_pow_self]
      exact zmod2_eq_one_of_ne_zero (Polynomial.mem_support_iff.mp hd)
    · intro j _ hne
      rw [coeff_X_pow, if_neg (Ne.symm hne)]
    · intro hnot; exact absurd hd hnot
  · rw [Polynomial.notMem_support_iff.mp hd]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne : d ≠ j := fun h => hd (h ▸ hj)
    rw [coeff_X_pow, if_neg hne]

lemma linear_apply_eq_sum_support (L : Polynomial (ZMod 2) →ₗ[ZMod 2] Polynomial (ZMod 2))
    (P : Polynomial (ZMod 2)) :
    L P = ∑ j ∈ P.support, L (X ^ j) := by
  conv_lhs => rw [poly2_eq_sum_support P]
  rw [map_sum]

def DegBound (d : ℕ) (P : Polynomial (ZMod 2)) : Prop :=
  ∀ j ∈ P.support, j ≤ d

lemma DegBound_add {d : ℕ} {P Q : Polynomial (ZMod 2)} (hP : DegBound d P) (hQ : DegBound d Q) :
    DegBound d (P + Q) := by
  intro j hj
  rcases Finset.mem_union.mp (Polynomial.support_add hj) with h1 | h2
  · exact hP j h1
  · exact hQ j h2

lemma DegBound_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (ZMod 2)) (d : ℕ)
    (hf : ∀ i ∈ s, DegBound d (f i)) : DegBound d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j hj; simp at hj
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact DegBound_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma HBound_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (ZMod 2)) (b : ℤ)
    (hf : ∀ i ∈ s, HBound b (f i)) : HBound b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact HBound_zero b
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact HBound_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma IsOddPoly_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (ZMod 2))
    (hf : ∀ i ∈ s, IsOddPoly (f i)) : IsOddPoly (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j hj; simp at hj
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    intro j hj
    rcases Finset.mem_union.mp (Polynomial.support_add hj) with h1 | h2
    · exact hf a (Finset.mem_insert_self a s) j h1
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) j h2

lemma domLt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (ZMod 2)) (M : ℕ)
    (hf : ∀ i ∈ s, ∀ j ∈ (f i).support, domLt j M) :
    ∀ j ∈ (∑ i ∈ s, f i).support, domLt j M := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j hj; simp at hj
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    intro j hj
    rcases Finset.mem_union.mp (Polynomial.support_add hj) with h1 | h2
    · exact hf a (Finset.mem_insert_self a s) j h1
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) j h2

lemma eq_zero_of_HBound_neg {P : Polynomial (ZMod 2)} (h : HBound (-1) P) : P = 0 := by
  by_contra hne
  obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr hne
  have := h j hj
  omega

lemma eq_X_of_IsOddPoly_HasDom_one {P : Polynomial (ZMod 2)}
    (_ho : IsOddPoly P) (hdom : HasDom 1 P) : P = X := by
  have h1_5 : n5 1 = 0 := by rw [n5_dec]; decide
  have h1_3 : n3 1 = 0 := by rw [n3_dec]; decide
  have h1_h : hk 1 = 0 := by rw [hk_dec]; decide
  have hsup : P.support = {1} := by
    ext j
    rw [Finset.mem_singleton]
    refine ⟨fun hj => ?_, fun h => h ▸ hdom.1⟩
    rcases hdom.2 j hj with (hlt | ⟨heq, h5lt⟩) | rfl
    · omega
    · omega
    · rfl
  rw [poly2_eq_sum_support P, hsup, Finset.sum_singleton, pow_one]

section FixedT3T5

variable (T3_op T5_op : Polynomial (ZMod 2) →ₗ[ZMod 2] Polynomial (ZMod 2))

lemma T3_op_HBound {b : ℤ} {P : Polynomial (ZMod 2)}
    (h3 : ∀ k, T3_op (X ^ k) = P3 k) (hb : HBound b P) :
    HBound (b - 1) (T3_op P) := by
  rw [linear_apply_eq_sum_support T3_op P]
  refine HBound_finset_sum P.support _ (b - 1) fun k hk_mem => ?_
  rw [h3 k]
  exact HBound_mono (propP32 k) (by have := hb k hk_mem; omega)

lemma T5_op_HBound {b : ℤ} {P : Polynomial (ZMod 2)}
    (h5 : ∀ k, T5_op (X ^ k) = P5 k) (hb : HBound b P) :
    HBound (b - 1) (T5_op P) := by
  rw [linear_apply_eq_sum_support T5_op P]
  refine HBound_finset_sum P.support _ (b - 1) fun k hk_mem => ?_
  rw [h5 k]
  exact HBound_mono (propP52_iv k) (by have := hb k hk_mem; omega)

lemma T3_op_DegBound {d : ℕ} {P : Polynomial (ZMod 2)}
    (h3 : ∀ k, T3_op (X ^ k) = P3 k) (hd : DegBound d P) :
    DegBound (d - 2) (T3_op P) := by
  rw [linear_apply_eq_sum_support T3_op P]
  refine DegBound_finset_sum P.support _ (d - 2) fun k hk_mem i hi => ?_
  rw [h3 k] at hi
  have hi_le := (P3_mod8_deg k i hi).2
  have hk_le := hd k hk_mem
  omega

lemma T5_op_DegBound {d : ℕ} {P : Polynomial (ZMod 2)}
    (h5 : ∀ k, T5_op (X ^ k) = P5 k) (hd : DegBound d P) :
    DegBound (d - 2) (T5_op P) := by
  rw [linear_apply_eq_sum_support T5_op P]
  refine DegBound_finset_sum P.support _ (d - 2) fun k hk_mem i hi => ?_
  rw [h5 k] at hi
  have hi_le := (P5_mod8_deg k i hi).2
  have hk_le := hd k hk_mem
  omega

lemma T3_op_HasDom {m1 : ℕ} {P : Polynomial (ZMod 2)}
    (h3 : ∀ k, T3_op (X ^ k) = P3 k)
    (ho : IsOddPoly P) (hdom : HasDom m1 P) (hn3 : 1 ≤ n3 m1) :
    HasDom (kOfCode 1 (n3 m1 - 1) (n5 m1)) (T3_op P) := by
  obtain ⟨_, hM'_3, hM'_5, hM'_h⟩ := kOfCode_spec 1 (n3 m1 - 1) (n5 m1)
  set M' := kOfCode 1 (n3 m1 - 1) (n5 m1)
  have hm1_odd : m1 % 2 = 1 := ho m1 hdom.1
  have hsplit : P.support = insert m1 (P.support.erase m1) :=
    (Finset.insert_erase hdom.1).symm
  rw [linear_apply_eq_sum_support T3_op P, hsplit,
    Finset.sum_insert (Finset.notMem_erase m1 P.support), h3 m1]
  apply HasDom_add_left ((propP32ii m1).1 hm1_odd hn3)
  refine domLt_finset_sum (P.support.erase m1) _ M' fun j hj i hi => ?_
  rw [h3 j] at hi
  obtain ⟨hj_ne, hj_mem⟩ := Finset.mem_erase.mp hj
  have hj_odd : j % 2 = 1 := ho j hj_mem
  have hj_lt : domLt j m1 := by
    rcases hdom.2 j hj_mem with hlt | heq
    · exact hlt
    · exact absurd heq hj_ne
  rcases hj_lt with hlt_h | ⟨heq_h, h5_lt⟩
  · have hi_le := propP32 j i hi
    have hm1_eq := hk_eq_n3_add_n5 m1
    exact Or.inl (by omega)
  · have hj_n3 : 1 ≤ n3 j := by
      have := hk_eq_n3_add_n5 j
      have := hk_eq_n3_add_n5 m1
      omega
    have hdom_Pj := (propP32ii j).1 hj_odd hj_n3
    obtain ⟨_, hJ'_3, hJ'_5, hJ'_h⟩ := kOfCode_spec 1 (n3 j - 1) (n5 j)
    set J' := kOfCode 1 (n3 j - 1) (n5 j)
    have hJ'_lt : domLt J' M' := Or.inr ⟨by
      have := hk_eq_n3_add_n5 j
      have := hk_eq_n3_add_n5 m1
      omega, by omega⟩
    exact domLt_of_domLe_of_domLt (hdom_Pj.2 i hi) hJ'_lt

lemma T5_op_HasDom {m1 : ℕ} {P : Polynomial (ZMod 2)}
    (h5 : ∀ k, T5_op (X ^ k) = P5 k)
    (ho : IsOddPoly P) (hdom : HasDom m1 P) (hn5 : 1 ≤ n5 m1) :
    HasDom (kOfCode 1 (n3 m1) (n5 m1 - 1)) (T5_op P) := by
  obtain ⟨_, hM'_3, hM'_5, hM'_h⟩ := kOfCode_spec 1 (n3 m1) (n5 m1 - 1)
  set M' := kOfCode 1 (n3 m1) (n5 m1 - 1)
  have hm1_odd : m1 % 2 = 1 := ho m1 hdom.1
  have hsplit : P.support = insert m1 (P.support.erase m1) :=
    (Finset.insert_erase hdom.1).symm
  rw [linear_apply_eq_sum_support T5_op P, hsplit,
    Finset.sum_insert (Finset.notMem_erase m1 P.support), h5 m1]
  apply HasDom_add_left ((propP52 m1).1 hm1_odd hn5)
  refine domLt_finset_sum (P.support.erase m1) _ M' fun j hj i hi => ?_
  rw [h5 j] at hi
  obtain ⟨hj_ne, hj_mem⟩ := Finset.mem_erase.mp hj
  have hj_odd : j % 2 = 1 := ho j hj_mem
  have hj_lt : domLt j m1 := by
    rcases hdom.2 j hj_mem with hlt | heq
    · exact hlt
    · exact absurd heq hj_ne
  rcases hj_lt with hlt_h | ⟨heq_h, h5_lt⟩
  · have hi_le := propP52_iv j i hi
    have hm1_eq := hk_eq_n3_add_n5 m1
    exact Or.inl (by omega)
  · by_cases hj5_0 : n5 j = 0
    · have hi_le := (propP52 j).2.1 hj_odd hj5_0 i hi
      have hm1_eq := hk_eq_n3_add_n5 m1
      exact Or.inl (by omega)
    · have hj5_pos : 1 ≤ n5 j := by omega
      have hdom_Pj := (propP52 j).1 hj_odd hj5_pos
      obtain ⟨_, _, hJ'_5, hJ'_h⟩ := kOfCode_spec 1 (n3 j) (n5 j - 1)
      set J' := kOfCode 1 (n3 j) (n5 j - 1)
      have hJ'_lt : domLt J' M' := Or.inr ⟨by
        have := hk_eq_n3_add_n5 j
        have := hk_eq_n3_add_n5 m1
        omega, by omega⟩
      exact domLt_of_domLe_of_domLt (hdom_Pj.2 i hi) hJ'_lt

lemma ker_T3_T5_odd
    (h3 : ∀ k, T3_op (X ^ k) = P3 k) (h5 : ∀ k, T5_op (X ^ k) = P5 k)
    {P : Polynomial (ZMod 2)} (ho : IsOddPoly P)
    (hker3 : T3_op P = 0) (hker5 : T5_op P = 0) :
    P = 0 ∨ P = X := by
  by_cases hP0 : P = 0
  · exact Or.inl hP0
  · obtain ⟨m1, hdom⟩ := exists_HasDom_of_ne_zero hP0 (fun i hi j hj => by rw [ho i hi, ho j hj])
    by_cases hn3 : 1 ≤ n3 m1
    · have hd3 := T3_op_HasDom T3_op h3 ho hdom hn3
      rw [hker3] at hd3
      simp [HasDom] at hd3
    · by_cases hn5 : 1 ≤ n5 m1
      · have hd5 := T5_op_HasDom T5_op h5 ho hdom hn5
        rw [hker5] at hd5
        simp [HasDom] at hd5
      · have hm1_1 : m1 = 1 := by
          have hm1_odd : m1 % 2 = 1 := ho m1 hdom.1
          have h1_3 : n3 1 = 0 := by rw [n3_dec]; decide
          have h1_5 : n5 1 = 0 := by rw [n5_dec]; decide
          exact code_same_parity_inj (by omega) (by omega) (by omega)
        subst hm1_1
        exact Or.inr (eq_X_of_IsOddPoly_HasDom_one ho hdom)

set_option maxHeartbeats 800000 in
lemma Tp_deg_strict
    (h3 : ∀ k, T3_op (X ^ k) = P3 k) (h5 : ∀ k, T5_op (X ^ k) = P5 k)
    (ho3 : ∀ P, IsOddPoly P → IsOddPoly (T3_op P))
    (ho5 : ∀ P, IsOddPoly P → IsOddPoly (T5_op P))
    (L : Polynomial (ZMod 2) →ₗ[ZMod 2] Polynomial (ZMod 2))
    (hcomm3 : ∀ P, L (T3_op P) = T3_op (L P))
    (hcomm5 : ∀ P, L (T5_op P) = T5_op (L P))
    (hoddL : ∀ P, IsOddPoly P → IsOddPoly (L P))
    (hdegL : ∀ k, DegBound k (L (X ^ k)))
    (hLX : L X = 0) :
    ∀ m : ℕ, DegBound (2 * m - 1) (L (X ^ (2 * m + 1))) ∧
      (m = 0 → L (X ^ 1) = 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | m'
    · refine ⟨?_, fun _ => by simpa using hLX⟩
      rw [pow_one, hLX]; intro j hj; simp at hj
    · refine ⟨?_, fun h => by omega⟩
      set k0 := 2 * (m' + 1) + 1
      have hk0_ge3 : 3 ≤ k0 := by omega
      -- Step 1: on odd polynomials of DegBound (2 * r + 1) with r ≤ m', L^(r + 1) kills them!
      have hkill : ∀ r ≤ m', ∀ Q : Polynomial (ZMod 2),
          IsOddPoly Q → DegBound (2 * r + 1) Q → (L^[r + 1]) Q = 0 := by
        intro r
        induction r with
        | zero =>
          intro _ Q hoQ hdQ
          change L Q = 0
          rw [linear_apply_eq_sum_support L Q]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj_odd := hoQ j hj
          have hj_le := hdQ j hj
          have hj1 : j = 1 := by omega
          rw [hj1, pow_one, hLX]
        | succ r ihr =>
          intro hr_le Q hoQ hdQ
          rw [Function.iterate_succ_apply]
          apply ihr (by omega) (L Q) (hoddL Q hoQ)
          rw [linear_apply_eq_sum_support L Q]
          refine DegBound_finset_sum Q.support _ (2 * r + 1) fun j hj i hi => ?_
          have hj_odd := hoQ j hj
          have hj_le := hdQ j hj
          obtain ⟨u, rfl⟩ : ∃ u, j = 2 * u + 1 := ⟨j / 2, by omega⟩
          have hu_le : u ≤ r + 1 := by omega
          rcases eq_or_lt_of_le hu_le with rfl | hu_lt
          · have hi_le := (ih (r + 1) (by omega)).1 i hi
            omega
          · by_cases hu0 : u = 0
            · subst hu0
              rw [show 2 * 0 + 1 = 1 by rfl, pow_one, hLX] at hi
              simp at hi
            · have hi_le := (ih u (by omega)).1 i hi
              omega
      -- Step 2: Suppose for contradiction k0 ∈ (L (X ^ k0)).support
      intro j hj
      have hj_le := hdegL k0 j hj
      have hj_odd : j % 2 = 1 := by
        apply hoddL (X ^ k0) _ j hj
        intro u hu
        rw [Polynomial.mem_support_iff, coeff_X_pow] at hu
        split_ifs at hu with heq
        · subst heq; omega
        · exact absurd rfl hu
      rcases lt_or_eq_of_le hj_le with hlt | rfl
      · omega
      · exfalso
        -- Write L (X ^ k0) = X ^ k0 + G with DegBound (2 * m' + 1) G
        set G := L (X ^ k0) + X ^ k0
        have hLX_split : L (X ^ k0) = X ^ k0 + G := by
          dsimp [G]
          rw [add_comm (L (X ^ k0)) (X ^ k0), ← add_assoc, poly2_add_self, zero_add]
        have ho_Xk0 : IsOddPoly (X ^ k0) := by
          intro u hu
          rw [Polynomial.mem_support_iff, coeff_X_pow] at hu
          split_ifs at hu with heq
          · subst heq; omega
          · exact absurd rfl hu
        have hoG : IsOddPoly G := by
          intro u hu
          rcases Finset.mem_union.mp (Polynomial.support_add hu) with h1 | h2
          · exact hoddL _ ho_Xk0 u h1
          · exact ho_Xk0 u h2
        have hdG : DegBound (2 * m' + 1) G := by
          intro u hu
          have hu_odd := hoG u hu
          have hu_le : u ≤ k0 := by
            rcases Finset.mem_union.mp (Polynomial.support_add hu) with h1 | h2
            · exact hdegL k0 u h1
            · rw [Polynomial.mem_support_iff, coeff_X_pow] at h2
              split_ifs at h2 with heq
              · subst heq; exact le_refl _
              · exact absurd rfl h2
          have hu_ne : u ≠ k0 := by
            intro heq
            subst heq
            have hc1 : (L (X ^ k0)).coeff k0 = 1 :=
              zmod2_eq_one_of_ne_zero (Polynomial.mem_support_iff.mp hj)
            have hcG : G.coeff k0 = 0 := by
              dsimp [G]
              rw [coeff_add, hc1, coeff_X_pow_self, zmod2_add_self]
            exact Polynomial.mem_support_iff.mp hu hcG
          omega
        -- Iterate t := m' + 1 times: φ := (L^[m' + 1]) (X ^ k0)
        have hiter_form : ∀ t : ℕ, ∃ R : Polynomial (ZMod 2),
            IsOddPoly R ∧ DegBound (2 * m' + 1) R ∧ (L^[t]) (X ^ k0) = X ^ k0 + R := by
          intro t
          induction t with
          | zero =>
            exact ⟨0, fun u hu => by simp at hu, fun u hu => by simp at hu, by simp⟩
          | succ t iht =>
            obtain ⟨R, hoR, hdR, hRt⟩ := iht
            rw [Function.iterate_succ_apply', hRt, map_add, hLX_split, add_assoc]
            refine ⟨G + L R, ?_, ?_, rfl⟩
            · intro u hu
              rcases Finset.mem_union.mp (Polynomial.support_add hu) with h1 | h2
              · exact hoG u h1
              · exact hoddL R hoR u h2
            · refine DegBound_add hdG (fun u hu => ?_)
              rw [linear_apply_eq_sum_support L R] at hu
              refine DegBound_finset_sum R.support _ (2 * m' + 1) (fun v hv w hw => ?_) u hu
              have hv_odd := hoR v hv
              have hv_le := hdR v hv
              have hw_le := hdegL v w hw
              omega
        set r := m' + 1
        obtain ⟨R, hoR, hdR, hphi_eq⟩ := hiter_form r
        set phi := (L^[r]) (X ^ k0)
        have hL_phi : L phi = phi := by
          dsimp [phi]
          rw [← Function.iterate_succ_apply' L r, Function.iterate_succ_apply L r, hLX_split]
          have hLG : (L^[r]) G = 0 := hkill m' (le_refl m') G hoG hdG
          have hiter_add : ∀ t (A B : Polynomial (ZMod 2)),
              (L^[t]) (A + B) = (L^[t]) A + (L^[t]) B := by
            intro t
            induction t with
            | zero => simp
            | succ t iht =>
              intro A B
              rw [Function.iterate_succ_apply', iht, map_add,
                ← Function.iterate_succ_apply' L t A,
                ← Function.iterate_succ_apply' L t B]
          rw [hiter_add r (X ^ k0) G, hLG, add_zero]
        have hLr_phi : (L^[r]) phi = phi := by
          have hstep : ∀ t, (L^[t]) phi = phi := by
            intro t
            induction t with
            | zero => rfl
            | succ t iht => rw [Function.iterate_succ_apply', iht, hL_phi]
          exact hstep r
        have ho_phi : IsOddPoly phi := by
          rw [hphi_eq]
          intro u hu
          rcases Finset.mem_union.mp (Polynomial.support_add hu) with h1 | h2
          · exact ho_Xk0 u h1
          · exact hoR u h2
        have hd_phi : DegBound k0 phi := by
          rw [hphi_eq]
          refine DegBound_add (fun u hu => ?_) (fun u hu => le_trans (hdR u hu) (by omega))
          rw [Polynomial.mem_support_iff, coeff_X_pow] at hu
          split_ifs at hu with heq
          · subst heq; exact le_refl _
          · exact absurd rfl hu
        have hk0_mem_phi : k0 ∈ phi.support := by
          rw [hphi_eq, Polynomial.mem_support_iff, coeff_add, coeff_X_pow_self]
          have hR0 : R.coeff k0 = 0 := by
            rw [← Polynomial.notMem_support_iff]
            intro hbad; have := hdR k0 hbad; omega
          rw [hR0, add_zero]; decide
        have hphi_ne0 : phi ≠ 0 := fun h0 => by simp [h0] at hk0_mem_phi
        have hphi_neX : phi ≠ X := by
          intro hX
          rw [hX, Polynomial.mem_support_iff, coeff_X] at hk0_mem_phi
          split_ifs at hk0_mem_phi with h1k
          · dsimp [k0] at h1k; omega
          · exact hk0_mem_phi rfl
        have hnot_both_ker : T3_op phi ≠ 0 ∨ T5_op phi ≠ 0 := by
          by_contra hboth
          push Not at hboth
          rcases ker_T3_T5_odd T3_op T5_op h3 h5 ho_phi hboth.1 hboth.2 with h0 | hX
          · exact hphi_ne0 h0
          · exact hphi_neX hX
        have hcomm_iter : ∀ (T : Polynomial (ZMod 2) →ₗ[ZMod 2] Polynomial (ZMod 2)),
            (∀ P, L (T P) = T (L P)) → ∀ t P, (L^[t]) (T P) = T ((L^[t]) P) := by
          intro T hc t
          induction t with
          | zero => simp
          | succ t iht =>
            intro P
            rw [Function.iterate_succ_apply', iht, hc, Function.iterate_succ_apply']
        rcases hnot_both_ker with hne3 | hne5
        · have hd_T3 : DegBound (2 * m' + 1) (T3_op phi) := by
            have := T3_op_DegBound T3_op h3 hd_phi
            simpa [show k0 - 2 = 2 * m' + 1 by omega] using this
          have hzero := hkill m' (le_refl m') (T3_op phi) (ho3 phi ho_phi) hd_T3
          rw [hcomm_iter T3_op hcomm3 r phi, hLr_phi] at hzero
          exact hne3 hzero
        · have hd_T5 : DegBound (2 * m' + 1) (T5_op phi) := by
            have := T5_op_DegBound T5_op h5 hd_phi
            simpa [show k0 - 2 = 2 * m' + 1 by omega] using this
          have hzero := hkill m' (le_refl m') (T5_op phi) (ho5 phi ho_phi) hd_T5
          rw [hcomm_iter T5_op hcomm5 r phi, hLr_phi] at hzero
          exact hne5 hzero

end FixedT3T5

set_option maxHeartbeats 800000 in
theorem abstract_nilpotence
    (Tp : (p : ℕ) → p.Prime → p ≠ 2 → Polynomial (ZMod 2) →ₗ[ZMod 2] Polynomial (ZMod 2))
    (hcomm : ∀ p hp hp2 q hq hq2 P,
      Tp p hp hp2 (Tp q hq hq2 P) = Tp q hq hq2 (Tp p hp hp2 P))
    (hodd : ∀ p hp hp2 P, IsOddPoly P → IsOddPoly (Tp p hp hp2 P))
    (hdeg : ∀ p hp hp2 k, DegBound k (Tp p hp hp2 (X ^ k)))
    (hX : ∀ p hp hp2, Tp p hp hp2 X = 0)
    (h3 : ∀ hp3 hp3_2 k, Tp 3 hp3 hp3_2 (X ^ k) = P3 k)
    (h5 : ∀ hp5 hp5_2 k, Tp 5 hp5 hp5_2 (X ^ k) = P5 k) :
    ∀ (t : ℕ), 2 ≤ t →
      ∀ (l : List ℕ) (hl : ∀ p ∈ l, p.Prime ∧ p ≠ 2),
        l.length = 2 ^ (t - 1) →
        (l.attach.foldr
          (fun ⟨p, hp_mem⟩ P => Tp p (hl p hp_mem).1 (hl p hp_mem).2 P)
          (X ^ ((4 ^ t - 1) / 3))) = 0 := by
  have hp3 : Nat.Prime 3 := by decide
  have hp3_2 : (3 : ℕ) ≠ 2 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp5_2 : (5 : ℕ) ≠ 2 := by decide
  set T3_op := Tp 3 hp3 hp3_2
  set T5_op := Tp 5 hp5 hp5_2
  have hL_deg_drop : ∀ (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) {d : ℕ} {P : Polynomial (ZMod 2)},
      IsOddPoly P → DegBound d P → DegBound (d - 2) (Tp p hp hp2 P) := by
    intro p hp hp2 d P hoP hdP
    have hstrict := Tp_deg_strict T3_op T5_op (h3 hp3 hp3_2) (h5 hp5 hp5_2)
      (hodd 3 hp3 hp3_2) (hodd 5 hp5 hp5_2) (Tp p hp hp2)
      (hcomm p hp hp2 3 hp3 hp3_2) (hcomm p hp hp2 5 hp5 hp5_2)
      (hodd p hp hp2) (hdeg p hp hp2) (hX p hp hp2)
    rw [linear_apply_eq_sum_support (Tp p hp hp2) P]
    refine DegBound_finset_sum P.support _ (d - 2) fun j hj i hi => ?_
    have hj_odd := hoP j hj
    have hj_le := hdP j hj
    obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
    rcases m with _ | m'
    · rw [show 2 * 0 + 1 = 1 by rfl, pow_one, hX p hp hp2] at hi
      simp at hi
    · have hi_le := (hstrict (m' + 1)).1 i hi
      omega
  -- Main induction on degree bound d: every odd prime drops HBound by 1!
  have hH_step : ∀ (d : ℕ) (P : Polynomial (ZMod 2)),
      IsOddPoly P → DegBound d P →
      ∀ (s : ℕ), HBound (s : ℤ) P →
      ∀ (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2),
        HBound ((s : ℤ) - 1) (Tp p hp hp2 P) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro P hoP hdP s hsP p hp hp2
      set G := Tp p hp hp2 P
      have hoG : IsOddPoly G := hodd p hp hp2 P hoP
      by_cases hG0 : G = 0
      · rw [hG0]; exact HBound_zero _
      · have hd_ge3 : 3 ≤ d := by
          by_contra hlt3
          have hdeg0 := hL_deg_drop p hp hp2 hoP hdP
          rw [show d - 2 = 0 by omega] at hdeg0
          obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr hG0
          have hj_odd := hoG j hj
          have hj_le := hdeg0 j hj
          omega
        rcases s with _ | s'
        · -- s = 0: P has HBound 0 and IsOddPoly, so P = 0 or P = X, forcing G = 0!
          exfalso; apply hG0
          dsimp [G]
          rw [linear_apply_eq_sum_support (Tp p hp hp2) P]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj_odd := hoP j hj
          have hj_hb := hsP j hj
          have hj_3 : n3 j = 0 ∧ n5 j = 0 := by
            have := hk_eq_n3_add_n5 j; omega
          have h1_3 : n3 1 = 0 := by rw [n3_dec]; decide
          have h1_5 : n5 1 = 0 := by rw [n5_dec]; decide
          have hj1 : j = 1 := code_same_parity_inj (by omega) (by omega) (by omega)
          rw [hj1, pow_one, hX p hp hp2]
        · obtain ⟨M, hdomG⟩ :=
            exists_HasDom_of_ne_zero hG0 (fun i hi j hj => by rw [hoG i hi, hoG j hj])
          suffices hM_le : (hk M : ℤ) ≤ ((s' + 1 : ℕ) : ℤ) - 1 by
            exact HBound_mono (HBound_of_HasDom hdomG) hM_le
          by_contra hgt
          have hM_ge : s' + 1 ≤ hk M := by omega
          have hd_T3P : DegBound (d - 2) (T3_op P) :=
            T3_op_DegBound T3_op (h3 hp3 hp3_2) hdP
          have hd_T5P : DegBound (d - 2) (T5_op P) :=
            T5_op_DegBound T5_op (h5 hp5 hp5_2) hdP
          have hb_T3P : HBound (s' : ℤ) (T3_op P) := by
            simpa using T3_op_HBound T3_op (h3 hp3 hp3_2) hsP
          have hb_T5P : HBound (s' : ℤ) (T5_op P) := by
            simpa using T5_op_HBound T5_op (h5 hp5 hp5_2) hsP
          have hb_T3G : HBound ((s' : ℤ) - 1) (T3_op G) := by
            dsimp [G]
            rw [← hcomm p hp hp2 3 hp3 hp3_2 P]
            exact ih (d - 2) (by omega) (T3_op P) (hodd 3 hp3 hp3_2 P hoP)
              hd_T3P s' hb_T3P p hp hp2
          have hb_T5G : HBound ((s' : ℤ) - 1) (T5_op G) := by
            dsimp [G]
            rw [← hcomm p hp hp2 5 hp5 hp5_2 P]
            exact ih (d - 2) (by omega) (T5_op P) (hodd 5 hp5 hp5_2 P hoP)
              hd_T5P s' hb_T5P p hp hp2
          rcases s' with _ | s''
          · -- s' = 0 (s = 1): T3_op G = 0 and T5_op G = 0, so G = X -> M = 1 -> hk M = 0 < 1!
            have h3G0 : T3_op G = 0 := eq_zero_of_HBound_neg (by simpa using hb_T3G)
            have h5G0 : T5_op G = 0 := eq_zero_of_HBound_neg (by simpa using hb_T5G)
            rcases ker_T3_T5_odd T3_op T5_op (h3 hp3 hp3_2) (h5 hp5 hp5_2) hoG h3G0 h5G0
              with h0 | hGX
            · exact hG0 h0
            · rw [hGX] at hdomG hoG
              have hM1 : M = 1 :=
                HasDom_unique hdomG (by simpa using HasDom_monomial 1) (hoG M hdomG.1)
              subst hM1
              rw [hk_dec] at hM_ge
              exact absurd hM_ge (by decide)
          · -- s = s'' + 2 ≥ 2: either n3 M ≥ 1 or n5 M ≥ 1
            have hM_sum := hk_eq_n3_add_n5 M
            by_cases hn3M : 1 ≤ n3 M
            · have hdom3 := T3_op_HasDom T3_op (h3 hp3 hp3_2) hoG hdomG hn3M
              obtain ⟨_, _, _, hh3⟩ := kOfCode_spec 1 (n3 M - 1) (n5 M)
              have hle3 := hb_T3G _ hdom3.1
              omega
            · have hn5M : 1 ≤ n5 M := by omega
              have hdom5 := T5_op_HasDom T5_op (h5 hp5 hp5_2) hoG hdomG hn5M
              obtain ⟨_, _, _, hh5⟩ := kOfCode_spec 1 (n3 M) (n5 M - 1)
              have hle5 := hb_T5G _ hdom5.1
              omega
  -- Fold along any attached list of odd primes!
  have hfold_odd : ∀ (LA : List {p : ℕ // p.Prime ∧ p ≠ 2}) (P : Polynomial (ZMod 2)),
      IsOddPoly P → IsOddPoly (LA.foldr (fun q Q => Tp q.1 q.2.1 q.2.2 Q) P) := by
    intro LA P hoP
    induction LA with
    | nil => exact hoP
    | cons q qs ih_l => exact hodd q.1 q.2.1 q.2.2 _ ih_l
  have hfold_hb : ∀ (LA : List {p : ℕ // p.Prime ∧ p ≠ 2}) (P : Polynomial (ZMod 2)),
      IsOddPoly P → ∀ (s : ℕ), HBound ((LA.length : ℤ) + (s : ℤ) - 1) P →
      HBound ((s : ℤ) - 1) (LA.foldr (fun q Q => Tp q.1 q.2.1 q.2.2 Q) P) := by
    intro LA P hoP
    induction LA with
    | nil =>
      intro s hbP
      simpa using hbP
    | cons q qs ih_l =>
      intro s hbP
      simp only [List.foldr_cons, List.length_cons] at hbP ⊢
      set Q := qs.foldr (fun q' Q' => Tp q'.1 q'.2.1 q'.2.2 Q') P
      have hoQ : IsOddPoly Q := hfold_odd qs P hoP
      have hbP' : HBound ((qs.length : ℤ) + ((s + 1 : ℕ) : ℤ) - 1) P :=
        HBound_mono hbP (by omega)
      have hbQ : HBound (s : ℤ) Q := by
        simpa using ih_l (s + 1) hbP'
      have hdQ : DegBound Q.natDegree Q := fun j hj => Polynomial.le_natDegree_of_mem_supp j hj
      exact hH_step Q.natDegree Q hoQ hdQ s hbQ q.1 q.2.1 q.2.2
  intro t ht2 l hl hlen
  rw [← aSeq_eq_div t]
  have hat_pos := aSeq_pos (n := t) (by omega)
  have ho_init : IsOddPoly (X ^ aSeq t) := by
    intro j hj
    rw [Polynomial.mem_support_iff, coeff_X_pow] at hj
    split_ifs at hj with heq
    · subst heq; omega
    · exact absurd rfl hj
  have ha_c := code_aSeq_props t (by omega)
  have hp_pos : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow (t - 1) 2 (by decide)
  let LA : List {p : ℕ // p.Prime ∧ p ≠ 2} :=
    l.attach.map fun x => ⟨x.1, hl x.1 x.2⟩
  have hLA_len : LA.length = 2 ^ (t - 1) := by
    simp [LA, hlen]
  have hb_init : HBound ((LA.length : ℤ) + (0 : ℕ) - 1) (X ^ aSeq t) := by
    have hb0 := HBound_X_pow (aSeq t)
    rw [ha_c.2.2.1] at hb0
    exact HBound_mono hb0 (by rw [hLA_len]; omega)
  have hzero : LA.foldr (fun q Q => Tp q.1 q.2.1 q.2.2 Q) (X ^ aSeq t) = 0 :=
    eq_zero_of_HBound_neg (by simpa using hfold_hb LA (X ^ aSeq t) ho_init 0 hb_init)
  simpa [LA, List.foldr_map] using hzero

end NicolasSerreNilpotence

  EisensteinSeries Finset Polynomial
open scoped ModularForm Real MatrixGroups Topology Manifold

namespace NicolasSerreModEq

/-! ### Section E1: Degree-bounded Miller basis mod 2 and injectivity of `aeval J` -/

lemma integral_miller_mod2_deg :
    ∀ (r : ℕ) (f : ModularForm 𝒮ℒ (12 * (r : ℤ))) (Fℤ : PowerSeries ℤ),
      Fℤ.map (Int.castRingHom ℂ) = qExpansion 1 f →
        ∃ Q : Polynomial (ZMod 2),
          NicolasSerreNilpotence.DegBound r Q ∧
            Fℤ.map (Int.castRingHom (ZMod 2)) = Polynomial.aeval J Q := by
  intro r
  induction r with
  | zero =>
    intro f Fℤ hF
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const f
    have hfeq : (f : ℍ → ℂ) = c • (1 : ModularForm 𝒮ℒ 0) := by
      ext z; simp [hc]
    have hqf : qExpansion 1 f = c • 1 := by
      rw [hfeq, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c
        (1 : ModularForm 𝒮ℒ 0), ModularForm.qExpansion_one]
    have hc_int : c = (Fℤ.coeff 0 : ℂ) := by
      have h0 := congrArg (PowerSeries.coeff 0) (hF.trans hqf)
      simpa using h0.symm
    have hFℤ_eq : Fℤ = PowerSeries.C (Fℤ.coeff 0) := by
      ext m
      apply Int.cast_injective (α := ℂ)
      have hm := congrArg (PowerSeries.coeff m) (hF.trans hqf)
      rw [PowerSeries.coeff_map, PowerSeries.coeff_smul, smul_eq_mul, hc_int,
        PowerSeries.coeff_one] at hm
      simp only [eq_intCast] at hm
      rw [hm, PowerSeries.coeff_C]
      split_ifs <;> simp
    refine ⟨Polynomial.C (Fℤ.coeff 0 : ZMod 2), ?_, ?_⟩
    · intro j hj
      rw [Polynomial.mem_support_iff, Polynomial.coeff_C] at hj
      split_ifs at hj with hj0
      · subst hj0; exact le_refl 0
      · exact absurd rfl hj
    · conv_lhs => rw [hFℤ_eq]
      rw [PowerSeries.map_C, Polynomial.aeval_C, PowerSeries.C_eq_algebraMap]
      simp only [eq_intCast]
  | succ r ih =>
    intro f Fℤ hF
    let z0 : ℤ := Fℤ.coeff 0
    let ePow : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ)) :=
      ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * (r + 1)))
    let g : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ)) := f - (z0 : ℂ) • ePow
    let Gℤ : PowerSeries ℤ := Fℤ - PowerSeries.C z0 * E₄ℤ ^ (3 * (r + 1))
    have hG_map : Gℤ.map (Int.castRingHom ℂ) = qExpansion 1 g := by
      dsimp [Gℤ, g, ePow]
      rw [map_sub, map_mul, PowerSeries.map_C, map_pow, hF, E₄ℤ_map_complex,
        FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        ModularForm.qExpansion_mcast,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
      simp [Algebra.smul_def]
    have hG0 : (qExpansion 1 g).coeff 0 = 0 := by
      rw [← hG_map, PowerSeries.coeff_map]
      simp only [eq_intCast]
      dsimp [Gℤ, z0]
      have hE0 : (E₄ℤ ^ (3 * (r + 1))).coeff 0 = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
        have hc0 : PowerSeries.constantCoeff E₄ℤ = 1 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff]
          simp [E₄ℤ, Aℤ]
        rw [hc0, one_pow]
      rw [map_sub, PowerSeries.coeff_C_mul, hE0, mul_one, sub_self, Int.cast_zero]
    let h' : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ) - 12) :=
      CuspForm.discriminantEquiv (toCuspForm g hG0)
    let h : ModularForm 𝒮ℒ (12 * (r : ℤ)) := ModularForm.mcast (by push_cast; ring) h'
    have hq_fac : qExpansion 1 g = qExpansion 1 discriminant * qExpansion 1 h := by
      rw [show qExpansion 1 h = qExpansion 1 h' from rfl]
      exact qExpansion_eq_qExpansion_discriminant_mul g hG0
    obtain ⟨Hℤ, hH_map⟩ := div_Δ_integral (hG_map.trans hq_fac)
    obtain ⟨Q', hQ'_deg, hQ'⟩ := ih h Hℤ hH_map
    have hGℤ_eq : Gℤ = Δℤ * Hℤ := by
      ext m
      apply Int.cast_injective (α := ℂ)
      have hm := congrArg (PowerSeries.coeff m) (hG_map.trans hq_fac)
      rw [← Δℤ_map_complex, ← hH_map, ← map_mul, PowerSeries.coeff_map, PowerSeries.coeff_map] at hm
      simpa only [eq_intCast] using hm
    have hFℤ_eq : Fℤ = PowerSeries.C z0 * E₄ℤ ^ (3 * (r + 1)) + Δℤ * Hℤ := by
      rw [← hGℤ_eq]
      dsimp [Gℤ]
      ring
    refine ⟨Polynomial.C (z0 : ZMod 2) + Polynomial.X * Q', ?_, ?_⟩
    · apply NicolasSerreNilpotence.DegBound_add
      · intro j hj
        rw [Polynomial.mem_support_iff, Polynomial.coeff_C] at hj
        split_ifs at hj with hj0
        · subst hj0; omega
        · exact absurd rfl hj
      · intro j hj
        rw [Polynomial.mem_support_iff,
          show Polynomial.X * Q' = Polynomial.X ^ 1 * Q' by rw [pow_one],
          NicolasSerreNilpotence.coeff_X_pow_mul_shift] at hj
        split_ifs at hj with hj1
        · have := hQ'_deg (j - 1) (Polynomial.mem_support_iff.mpr hj); omega
        · exact absurd rfl hj
    · rw [hFℤ_eq, map_add, map_mul, map_mul, PowerSeries.map_C, map_pow,
        E₄ℤ_map_mod2, one_pow, mul_one, Δℤ_map_mod2, hQ', map_add, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, PowerSeries.C_eq_algebraMap]
      simp only [eq_intCast]

lemma powerSeries_coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → PowerSeries R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, map_add, ih, Finset.sum_insert ha]

lemma J_coeff (n : ℕ) :
    J.coeff n = if n % 2 = 1 ∧ n.sqrt * n.sqrt = n then 1 else 0 := by
  rw [J, PowerSeries.coeff_mk]
  have hodd : Odd n ↔ n % 2 = 1 := Nat.odd_iff
  have hsq : IsSquare n ↔ n.sqrt * n.sqrt = n := by
    constructor
    · rintro ⟨m, rfl⟩; rw [Nat.sqrt_eq m]
    · intro h; exact ⟨n.sqrt, h.symm⟩
  simp only [hodd, hsq]

lemma J_coeff_zero : J.coeff 0 = 0 := by
  rw [J_coeff]; decide

lemma J_coeff_one : J.coeff 1 = 1 := by
  rw [J_coeff]; decide

lemma J_pow_coeff_eq_zero_of_lt : ∀ (m k : ℕ), k < m → (J ^ m).coeff k = 0 := by
  intro m
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero ?_
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    dsimp only at hab ⊢
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [J_coeff_zero, mul_zero]
    · rw [ih a (by omega), zero_mul]

lemma J_pow_coeff_self : ∀ m : ℕ, (J ^ m).coeff m = 1 := by
  intro m
  induction m with
  | zero => rw [pow_zero, PowerSeries.coeff_one, if_pos rfl]
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (m, 1)]
    · dsimp only
      rw [ih, J_coeff_one, mul_one]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      dsimp only at hab ⊢
      rcases eq_or_ne b 0 with rfl | hb0
      · rw [J_coeff_zero, mul_zero]
      · rcases eq_or_ne b 1 with rfl | hb1
        · have ha : a = m := by omega
          subst ha
          exact absurd rfl hne
        · rw [J_pow_coeff_eq_zero_of_lt m a (by omega), zero_mul]
    · intro hnot
      have hself : (m, 1) ∈ Finset.antidiagonal (m + 1) := Finset.mem_antidiagonal.mpr rfl
      exact absurd hself hnot

lemma aeval_J_coeff (P : Polynomial (ZMod 2)) (n : ℕ) :
    (Polynomial.aeval J P).coeff n = ∑ j ∈ P.support, (J ^ j).coeff n := by
  conv_lhs => rw [NicolasSerreNilpotence.poly2_eq_sum_support P]
  rw [map_sum, powerSeries_coeff_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_pow, Polynomial.aeval_X]

lemma eq_zero_of_aeval_J_zero_le {k : ℕ} {P : Polynomial (ZMod 2)}
    (hdeg : NicolasSerreNilpotence.DegBound k P)
    (h0 : ∀ r ≤ k, (Polynomial.aeval J P).coeff r = 0) : P = 0 := by
  by_contra hne
  have hsup : P.support.Nonempty := Polynomial.support_nonempty.mpr hne
  let m := P.support.min' hsup
  have hm_mem : m ∈ P.support := Finset.min'_mem P.support hsup
  have hm_le : m ≤ k := hdeg m hm_mem
  have hcm := h0 m hm_le
  rw [aeval_J_coeff P m, Finset.sum_eq_single m] at hcm
  · rw [J_pow_coeff_self m] at hcm
    exact one_ne_zero hcm
  · intro j hj hjm
    have hlt : m < j := lt_of_le_of_ne (Finset.min'_le P.support j hj) (Ne.symm hjm)
    exact J_pow_coeff_eq_zero_of_lt j m hlt
  · intro hnot; exact absurd hm_mem hnot

lemma aeval_J_injective :
    Function.Injective (Polynomial.aeval J : Polynomial (ZMod 2) →ₐ[ZMod 2] PowerSeries (ZMod 2)) := by
  intro P Q hPQ
  have hsum0 : Polynomial.aeval J (P + Q) = 0 := by
    rw [map_add, hPQ]
    ext n
    rw [map_add, map_zero, NicolasSerreNilpotence.zmod2_add_self]
  have hd : NicolasSerreNilpotence.DegBound (P + Q).natDegree (P + Q) :=
    fun j hj => Polynomial.le_natDegree_of_mem_supp j hj
  have hPQ0 : P + Q = 0 := eq_zero_of_aeval_J_zero_le hd fun r _ => by
    rw [hsum0, map_zero]
  calc P = P + (Q + Q) := by rw [NicolasSerreNilpotence.poly2_add_self, add_zero]
    _ = (P + Q) + Q := by ring
    _ = Q := by rw [hPQ0, zero_add]

/-! ### Section E2: Mod-2 Hecke operators `T_mod2` on `PowerSeries (ZMod 2)` and parity -/

noncomputable def T_mod2 (p : ℕ) (F : PowerSeries (ZMod 2)) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun r => F.coeff (r * p) + if p ∣ r then F.coeff (r / p) else 0

lemma T_mod2_coeff (p : ℕ) (F : PowerSeries (ZMod 2)) (r : ℕ) :
    (T_mod2 p F).coeff r = F.coeff (r * p) + if p ∣ r then F.coeff (r / p) else 0 := by
  rw [T_mod2, PowerSeries.coeff_mk]

lemma T_mod2_add (p : ℕ) (F G : PowerSeries (ZMod 2)) :
    T_mod2 p (F + G) = T_mod2 p F + T_mod2 p G := by
  ext r
  simp only [T_mod2_coeff, map_add]
  split_ifs <;> ring

lemma T_mod2_zero (p : ℕ) : T_mod2 p 0 = 0 := by
  ext r
  simp [T_mod2_coeff]

lemma T_mod2_finset_sum {ι : Type*} (p : ℕ) (s : Finset ι) (f : ι → PowerSeries (ZMod 2)) :
    T_mod2 p (∑ i ∈ s, f i) = ∑ i ∈ s, T_mod2 p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [T_mod2_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, T_mod2_add, ih, Finset.sum_insert ha]

lemma T_mod2_J_coeff_one (p : ℕ) (hp : p.Prime) : (T_mod2 p J).coeff 1 = 0 := by
  rw [T_mod2_coeff, one_mul, if_neg hp.not_dvd_one, add_zero, J_coeff]
  have hnsq : p.sqrt * p.sqrt ≠ p := by
    intro hsq
    rcases hp.eq_one_or_self_of_dvd p.sqrt ⟨p.sqrt, hsq.symm⟩ with h1 | hp_eq
    · rw [h1] at hsq; have := hp.two_le; omega
    · rw [hp_eq] at hsq; nlinarith [hp.two_le]
  rw [if_neg (fun h => hnsq h.2)]

lemma T_mod2_comm (p : ℕ) (hp : p.Prime) (q : ℕ) (hq : q.Prime) (F : PowerSeries (ZMod 2)) :
    T_mod2 p (T_mod2 q F) = T_mod2 q (T_mod2 p F) := by
  rcases eq_or_ne p q with rfl | hpq
  · rfl
  · have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    ext r
    simp only [T_mod2_coeff]
    have hqrp : q ∣ r * p ↔ q ∣ r :=
      ⟨fun h => hcop.symm.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h p⟩
    have hprq : p ∣ r * q ↔ p ∣ r :=
      ⟨fun h => hcop.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h q⟩
    have hmul_comm : r * p * q = r * q * p := by ring
    by_cases hpr : p ∣ r <;> by_cases hqr : q ∣ r
    · have hpqr : p * q ∣ r := hcop.mul_dvd_of_dvd_of_dvd hpr hqr
      obtain ⟨c, rfl⟩ := hpqr
      have hq_rp : q ∣ p * q * c * p := hqrp.mpr hqr
      have hp_rq : p ∣ p * q * c * q := hprq.mpr hpr
      have hd1 : p * q * c / p = q * c := by
        rw [show p * q * c = p * (q * c) by ring]
        exact Nat.mul_div_cancel_left (q * c) hp.pos
      have hd2 : p * q * c / q = p * c := by
        rw [show p * q * c = q * (p * c) by ring]
        exact Nat.mul_div_cancel_left (p * c) hq.pos
      have hd_rp_q : p * q * c * p / q = p * c * p := by
        rw [show p * q * c * p = q * (p * c * p) by ring]
        exact Nat.mul_div_cancel_left (p * c * p) hq.pos
      have hd_rq_p : p * q * c * q / p = q * c * q := by
        rw [show p * q * c * q = p * (q * c * q) by ring]
        exact Nat.mul_div_cancel_left (q * c * q) hp.pos
      have hq_d1 : q ∣ q * c := ⟨c, rfl⟩
      have hp_d2 : p ∣ p * c := ⟨c, rfl⟩
      have hd12 : q * c / q = c := Nat.mul_div_cancel_left c hq.pos
      have hd21 : p * c / p = c := Nat.mul_div_cancel_left c hp.pos
      rw [if_pos hpr, if_pos hqr, if_pos hq_rp, if_pos hp_rq, hmul_comm,
        hd1, hd2, hd_rp_q, hd_rq_p, if_pos hq_d1, if_pos hp_d2, hd12, hd21]
      ring
    · have hnq_rp : ¬(q ∣ r * p) := mt hqrp.mp hqr
      rcases hpr with ⟨a, rfl⟩
      have hp_pa : p ∣ p * a := ⟨a, rfl⟩
      have hp_rq : p ∣ p * a * q := ⟨a * q, by ring⟩
      have hd1 : p * a / p = a := Nat.mul_div_cancel_left a hp.pos
      have hd_rq_p : p * a * q / p = a * q := by
        rw [show p * a * q = p * (a * q) by ring]
        exact Nat.mul_div_cancel_left (a * q) hp.pos
      have hnq_a : ¬(q ∣ a) := fun hqa => hqr (dvd_mul_of_dvd_right hqa p)
      rw [if_pos hp_pa, if_neg hqr, if_neg hnq_rp, if_pos hp_rq, hmul_comm,
        hd1, if_neg hnq_a, hd_rq_p]
      ring
    · have hnp_rq : ¬(p ∣ r * q) := mt hprq.mp hpr
      rcases hqr with ⟨b, rfl⟩
      have hq_qb : q ∣ q * b := ⟨b, rfl⟩
      have hq_rp : q ∣ q * b * p := ⟨b * p, by ring⟩
      have hd2 : q * b / q = b := Nat.mul_div_cancel_left b hq.pos
      have hd_rp_q : q * b * p / q = b * p := by
        rw [show q * b * p = q * (b * p) by ring]
        exact Nat.mul_div_cancel_left (b * p) hq.pos
      have hnp_b : ¬(p ∣ b) := fun hpb => hpr (dvd_mul_of_dvd_right hpb q)
      rw [if_neg hpr, if_pos hq_qb, if_pos hq_rp, if_neg hnp_rq, hmul_comm,
        hd2, if_neg hnp_b, hd_rp_q]
      ring
    · have hnq_rp : ¬(q ∣ r * p) := mt hqrp.mp hqr
      have hnp_rq : ¬(p ∣ r * q) := mt hprq.mp hpr
      rw [if_neg hpr, if_neg hqr, if_neg hnq_rp, if_neg hnp_rq, hmul_comm]

def OddSeries (F : PowerSeries (ZMod 2)) : Prop :=
  ∀ n : ℕ, n % 2 = 0 → F.coeff n = 0

def EvenSeries (F : PowerSeries (ZMod 2)) : Prop :=
  ∀ n : ℕ, n % 2 = 1 → F.coeff n = 0

lemma J_pow_series_parity :
    ∀ k : ℕ, (k % 2 = 0 → EvenSeries (J ^ k)) ∧ (k % 2 = 1 → OddSeries (J ^ k)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ n hn => ?_, fun h => by omega⟩
    rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega)]
  | succ k ih =>
    have hJ_odd : OddSeries J := by
      intro n hn
      rw [J_coeff, if_neg (by omega)]
    refine ⟨fun he n hn => ?_, fun ho n hn => ?_⟩
    · have hk1 : k % 2 = 1 := by omega
      have hJk := ih.2 hk1
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero ?_
      rintro ⟨a, b⟩ hab
      rw [Finset.mem_antidiagonal] at hab
      dsimp only at hab ⊢
      rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
      · rw [hJk a ha0, zero_mul]
      · rw [hJ_odd b (by omega), mul_zero]
    · have hk0 : k % 2 = 0 := by omega
      have hJk := ih.1 hk0
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero ?_
      rintro ⟨a, b⟩ hab
      rw [Finset.mem_antidiagonal] at hab
      dsimp only at hab ⊢
      rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
      · rw [hJ_odd b (by omega), mul_zero]
      · rw [hJk a ha1, zero_mul]

lemma OddSeries_of_IsOddPoly {P : Polynomial (ZMod 2)}
    (hP : NicolasSerreNilpotence.IsOddPoly P) : OddSeries (Polynomial.aeval J P) := by
  intro n hn
  rw [aeval_J_coeff]
  exact Finset.sum_eq_zero fun j hj => (J_pow_series_parity j).2 (hP j hj) n hn

lemma IsOddPoly_of_OddSeries {P : Polynomial (ZMod 2)}
    (hF : OddSeries (Polynomial.aeval J P)) : NicolasSerreNilpotence.IsOddPoly P := by
  classical
  let P_odd : Polynomial (ZMod 2) := ∑ j ∈ P.support.filter (fun j => j % 2 = 1), X ^ j
  let P_even : Polynomial (ZMod 2) := ∑ j ∈ P.support.filter (fun j => j % 2 = 0), X ^ j
  have hdecomp : P = P_odd + P_even := by
    conv_lhs => rw [NicolasSerreNilpotence.poly2_eq_sum_support P]
    dsimp [P_odd, P_even]
    rw [← Finset.sum_union]
    · congr 1
      ext j
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj
        rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
        · exact Or.inr ⟨hj, h0⟩
        · exact Or.inl ⟨hj, h1⟩
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    · rw [Finset.disjoint_filter]
      intro j _ h1 h0; omega
  have hodd_part : OddSeries (Polynomial.aeval J P_odd) := by
    intro n hn
    dsimp [P_odd]
    rw [map_sum, powerSeries_coeff_finset_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [map_pow, Polynomial.aeval_X]
    exact (J_pow_series_parity j).2 (Finset.mem_filter.mp hj).2 n hn
  have heven_part : EvenSeries (Polynomial.aeval J P_even) := by
    intro n hn
    dsimp [P_even]
    rw [map_sum, powerSeries_coeff_finset_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [map_pow, Polynomial.aeval_X]
    exact (J_pow_series_parity j).1 (Finset.mem_filter.mp hj).2 n hn
  have heven_zero : Polynomial.aeval J P_even = 0 := by
    ext n
    rw [map_zero]
    rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
    · have hc := congrArg (PowerSeries.coeff n) (congrArg (Polynomial.aeval J) hdecomp)
      rw [map_add, map_add, hF n hn0, hodd_part n hn0, zero_add] at hc
      exact hc.symm
    · exact heven_part n hn1
  have hPe0 : P_even = 0 := aeval_J_injective (by rw [heven_zero, map_zero])
  rw [hdecomp, hPe0, add_zero]
  intro j hj
  dsimp [P_odd] at hj
  rw [Polynomial.mem_support_iff, Polynomial.finsetSum_coeff] at hj
  obtain ⟨u, hu_mem, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  rw [Polynomial.coeff_X_pow] at hu_ne
  split_ifs at hu_ne with hju
  · subst hju; exact (Finset.mem_filter.mp hu_mem).2
  · exact absurd rfl hu_ne

lemma T_mod2_odd_series (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) {F : PowerSeries (ZMod 2)}
    (hF : OddSeries F) : OddSeries (T_mod2 p F) := by
  have hp1 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  intro r hr
  have hrp : (r * p) % 2 = 0 := by rw [Nat.mul_mod, hr, zero_mul, Nat.zero_mod]
  rw [T_mod2_coeff, hF (r * p) hrp, zero_add]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have hq_even : q % 2 = 0 := by
      rw [Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at hr
      exact hr
    rw [Nat.mul_div_cancel_left q hp.pos]
    exact hF q hq_even
  · rfl

/-! ### Section E3: Power sums `P_sum` as level-1 modular forms and operators `Tp` -/

noncomputable def psumFun (p : ℕ) (hp : p.Prime) [Fact p.Prime] (k : ℕ) : ℍ → ℂ :=
  ∑ i ∈ (Finset.univ : Finset (Option (ZMod p))), ∏ _j ∈ Finset.range k, f_p p hp i

lemma psumFun_slash_of_perm (p : ℕ) (hp : p.Prime) [Fact p.Prime] (k : ℕ)
    (γ : SL(2, ℤ)) (perm : Equiv.Perm (Option (ZMod p)))
    (hperm : ∀ i, f_p p hp i ∣[(12 : ℤ)] γ = f_p p hp (perm i)) :
    psumFun p hp k ∣[(12 * (k : ℤ))] γ = psumFun p hp k := by
  unfold psumFun
  rw [SlashAction.sum_slash]
  have hterm :
      ∀ i ∈ (Finset.univ : Finset (Option (ZMod p))),
        (∏ _j ∈ Finset.range k, f_p p hp i) ∣[(12 * (k : ℤ))] γ =
          ∏ _j ∈ Finset.range k, f_p p hp (perm i) := by
    intro i _
    rw [show (12 * (k : ℤ)) = (12 : ℤ) * ((Finset.range k).card : ℤ) by simp,
      ModularForm.SL_slash, ModularForm.prod_slash]
    have hdet1 : |((γ : GL (Fin 2) ℝ).det.val)| = 1 := by
      have hmem : ((γ : GL (Fin 2) ℝ)) ∈ 𝒮ℒ := ⟨γ, rfl⟩
      rw [congrArg Units.val (Subgroup.HasDetOne.det_eq hmem)]
      norm_num
    rw [hdet1, one_zpow, one_smul]
    exact Finset.prod_congr rfl fun _ _ => hperm i
  rw [Finset.sum_congr rfl hterm]
  exact Equiv.sum_comp perm (fun x => ∏ _j ∈ Finset.range k, f_p p hp x)

noncomputable def P_sum (p : ℕ) (hp : p.Prime) [Fact p.Prime] (k : ℕ) :
    ModularForm 𝒮ℒ (12 * (k : ℤ)) where
  toFun := psumFun p hp k
  slash_action_eq' := by
    intro g hg
    obtain ⟨γ, rfl⟩ := hg
    exact slash_action_generators_SL2Z
      (psumFun_slash_of_perm p hp k ModularGroup.S (permS p) (f_p_slash_S p hp))
      (psumFun_slash_of_perm p hp k ModularGroup.T (permT p) (f_p_slash_T p hp)) γ
  holo' := .sum fun i _ => .prod fun _ _ => f_p_holo p hp i
  bdd_at_cusps' := by
    have hγ := slash_action_generators_SL2Z
      (psumFun_slash_of_perm p hp k ModularGroup.S (permS p) (f_p_slash_S p hp))
      (psumFun_slash_of_perm p hp k ModularGroup.T (permT p) (f_p_slash_T p hp))
    intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [hγ γ]
    exact isBoundedAtImInfty_finset_sum _ _ fun i _ =>
      isBoundedAtImInfty_finset_prod (Finset.range k) _ fun _ _ => f_p_bddAtImInfty p hp i

noncomputable def psumAlg (p : ℕ) (hp : p.Prime) [Fact p.Prime] (k : ℕ) : PowerSeries (Ap p) :=
  ∑ i ∈ (Finset.univ : Finset (Option (ZMod p))), (F_alg p hp i) ^ k

lemma addMonoidAlgebra_single_finset_sum {p : ℕ} {ι : Type*} (s : Finset ι)
    (g : ZMod p) (f : ι → ℤ) :
    AddMonoidAlgebra.single g (∑ x ∈ s, f x) =
      ∑ x ∈ s, (AddMonoidAlgebra.single g (f x) : Ap p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, AddMonoidAlgebra.single_add, ih, Finset.sum_insert ha]

lemma addMonoidAlgebra_nsmul_single_zero {p : ℕ} (n : ℕ) (z : ℤ) :
    n • (AddMonoidAlgebra.single (0 : ZMod p) z : Ap p) =
      AddMonoidAlgebra.single 0 ((n : ℤ) * z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ih, ← AddMonoidAlgebra.single_add]
    congr 1
    push_cast
    ring

lemma addMonoidAlgebra_single_zero_pow {p : ℕ} (z : ℤ) (k : ℕ) :
    (AddMonoidAlgebra.single (0 : ZMod p) z : Ap p) ^ k =
      AddMonoidAlgebra.single 0 (z ^ k) := by
  induction k with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, add_zero, ← pow_succ]

lemma F_alg_some_pow_coeff (p : ℕ) (hp : p.Prime) (b : ZMod p) :
    ∀ (k N : ℕ),
      ((F_alg p hp (some b)) ^ k).coeff N =
        AddMonoidAlgebra.single (b * (N : ZMod p)) ((Δℤ ^ k).coeff N) := by
  intro k
  induction k with
  | zero =>
    intro N
    rw [pow_zero, pow_zero, PowerSeries.coeff_one, PowerSeries.coeff_one]
    split_ifs with hN
    · subst hN; simp [AddMonoidAlgebra.one_def]
    · simp
  | succ k ih =>
    intro N
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      addMonoidAlgebra_single_finset_sum]
    refine Finset.sum_congr rfl ?_
    rintro ⟨u, v⟩ huv
    rw [Finset.mem_antidiagonal] at huv
    dsimp only at huv ⊢
    rw [ih u, F_alg, PowerSeries.coeff_mk, τℤ_eq, AddMonoidAlgebra.single_mul_single]
    congr 1
    rw [← mul_add, ← Nat.cast_add, huv]

lemma F_alg_none_pow_coeff_mul (p : ℕ) (hp : p.Prime) (k m : ℕ) :
    ((F_alg p hp none) ^ k).coeff (p * m) =
      AddMonoidAlgebra.single 0
        (if p ∣ m then (p : ℤ) ^ (12 * k) * (Δℤ ^ k).coeff (m / p) else 0) := by
  have hmk : PowerSeries.mk τℤ = Δℤ := by
    ext n; rw [PowerSeries.coeff_mk, τℤ_eq]
  have hpow : (F_alg p hp none) ^ k =
      PowerSeries.C (AddMonoidAlgebra.single 0 ((p : ℤ) ^ (12 * k))) *
        (((Δℤ ^ k).map AddMonoidAlgebra.singleZeroRingHom).expand (p ^ 2)
          (pow_ne_zero 2 hp.ne_zero)) := by
    rw [F_alg, hmk, mul_pow, ← map_pow, addMonoidAlgebra_single_zero_pow, ← pow_mul,
      ← map_pow, ← map_pow]
  rw [hpow, PowerSeries.coeff_C_mul, PowerSeries.coeff_expand]
  by_cases hpm : p ∣ m
  · rcases hpm with ⟨q, rfl⟩
    have hp_pq : p ∣ p * q := ⟨q, rfl⟩
    have hdvd2 : p ^ 2 ∣ p * (p * q) := ⟨q, by ring⟩
    have hdiv1 : p * q / p = q := Nat.mul_div_cancel_left q hp.pos
    have hdiv2 : p * (p * q) / p ^ 2 = q := by
      rw [show p * (p * q) = p ^ 2 * q by ring]
      exact Nat.mul_div_cancel_left q (pow_pos hp.pos 2)
    rw [if_pos hp_pq, if_pos hdvd2, hdiv1, hdiv2, PowerSeries.coeff_map]
    have hs0 : AddMonoidAlgebra.singleZeroRingHom ((Δℤ ^ k).coeff q) =
        (AddMonoidAlgebra.single (0 : ZMod p) ((Δℤ ^ k).coeff q) : Ap p) := rfl
    rw [hs0, AddMonoidAlgebra.single_mul_single, add_zero]
  · have hndvd2 : ¬(p ^ 2 ∣ p * m) := by
      rintro ⟨q, hq⟩
      apply hpm
      refine ⟨q, mul_left_cancel₀ hp.ne_zero ?_⟩
      nlinarith
    rw [if_neg hpm, if_neg hndvd2, mul_zero, AddMonoidAlgebra.single_zero]

noncomputable def Pℤ (p k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m =>
    (p : ℤ) * (Δℤ ^ k).coeff (m * p) +
      if p ∣ m then (p : ℤ) ^ (12 * k) * (Δℤ ^ k).coeff (m / p) else 0

lemma psumAlg_map_evalζ (p : ℕ) (hp : p.Prime) [Fact p.Prime] (k : ℕ) :
    (psumAlg p hp k).map (evalζ p hp) = qExpansion (p : ℝ) (P_sum p hp k) := by
  symm
  change qExpansion (p : ℝ) (psumFun p hp k) = _
  unfold psumFun psumAlg
  rw [(qExpansion_finset_sum (p : ℝ) Finset.univ
    (fun i => ∏ _j ∈ Finset.range k, f_p p hp i)
    (fun i _ => (qExpansion_finset_prod (p : ℝ) (Finset.range k) (fun _ => f_p p hp i)
      (fun _ _ => f_p_analyticAt_cusp p hp i)).1)).2, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(qExpansion_finset_prod (p : ℝ) (Finset.range k) (fun _ => f_p p hp i)
    (fun _ _ => f_p_analyticAt_cusp p hp i)).2, Finset.prod_const, Finset.card_range,
    map_pow, F_alg_map_evalζ]

lemma Pℤ_map_complex (p : ℕ) (hp : p.Prime) [Fact p.Prime] (k : ℕ) :
    (Pℤ p k).map (Int.castRingHom ℂ) = qExpansion 1 (P_sum p hp k) := by
  ext m
  have hexp := congrArg (PowerSeries.coeff (p * m)) (qExpansion_p_levelOne p hp (P_sum p hp k))
  rw [PowerSeries.coeff_expand_mul, ← psumAlg_map_evalζ p hp k, PowerSeries.coeff_map] at hexp
  rw [← hexp, PowerSeries.coeff_map, Pℤ, PowerSeries.coeff_mk]
  simp only [eq_intCast]
  have hcoeff_alg : (psumAlg p hp k).coeff (p * m) =
      AddMonoidAlgebra.single 0
        ((p : ℤ) * (Δℤ ^ k).coeff (m * p) +
          if p ∣ m then (p : ℤ) ^ (12 * k) * (Δℤ ^ k).coeff (m / p) else 0) := by
    unfold psumAlg
    rw [powerSeries_coeff_finset_sum,
      Fintype.sum_option (fun i : Option (ZMod p) => ((F_alg p hp i) ^ k).coeff (p * m)),
      F_alg_none_pow_coeff_mul]
    have hsome : ∀ b : ZMod p,
        ((F_alg p hp (some b)) ^ k).coeff (p * m) =
          AddMonoidAlgebra.single 0 ((Δℤ ^ k).coeff (m * p)) := by
      intro b
      rw [F_alg_some_pow_coeff, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero,
        mul_comm p m]
    simp_rw [hsome]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, addMonoidAlgebra_nsmul_single_zero,
      ← AddMonoidAlgebra.single_add, add_comm]
  rw [hcoeff_alg, evalζ_single, ZMod.val_zero, pow_zero, mul_one]

lemma Pℤ_map_mod2 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    (Pℤ p k).map (Int.castRingHom (ZMod 2)) = T_mod2 p (J ^ k) := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp_mod2 : ((p : ℤ) : ZMod 2) = 1 := by
    obtain ⟨u, rfl⟩ := hp_odd
    have h20 : (2 : ZMod 2) = 0 := by decide
    push_cast; rw [h20, zero_mul, zero_add]
  have hΔpow : (Δℤ ^ k).map (Int.castRingHom (ZMod 2)) = J ^ k := by
    rw [map_pow, Δℤ_map_mod2]
  ext m
  rw [PowerSeries.coeff_map, Pℤ, PowerSeries.coeff_mk, T_mod2_coeff]
  simp only [eq_intCast, Int.cast_add, Int.cast_mul, hp_mod2, one_mul]
  congr 1
  · rw [← hΔpow, PowerSeries.coeff_map]; rfl
  · split_ifs with hpm
    · rw [Int.cast_mul, Int.cast_pow, hp_mod2, one_pow, one_mul, ← hΔpow, PowerSeries.coeff_map]
      rfl
    · simp

lemma exists_tpBasis (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    ∃ Q : Polynomial (ZMod 2),
      NicolasSerreNilpotence.DegBound k Q ∧
        Polynomial.aeval J Q = T_mod2 p (J ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q, hdeg, hQ⟩ := integral_miller_mod2_deg k (P_sum p hp k) (Pℤ p k) (Pℤ_map_complex p hp k)
  exact ⟨Q, hdeg, hQ.symm.trans (Pℤ_map_mod2 p hp hp2 k)⟩

noncomputable def tpBasis (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) : Polynomial (ZMod 2) :=
  Classical.choose (exists_tpBasis p hp hp2 k)

lemma tpBasis_spec (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    NicolasSerreNilpotence.DegBound k (tpBasis p hp hp2 k) ∧
      Polynomial.aeval J (tpBasis p hp hp2 k) = T_mod2 p (J ^ k) :=
  Classical.choose_spec (exists_tpBasis p hp hp2 k)

noncomputable def Tp (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    Polynomial (ZMod 2) →ₗ[ZMod 2] Polynomial (ZMod 2) where
  toFun P := P.sum fun k c => c • tpBasis p hp hp2 k
  map_add' P Q := Polynomial.sum_add_index P Q _
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  map_smul' c P := by
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl
    · simp
    · simp

lemma Tp_X_pow (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    Tp p hp hp2 (X ^ k) = tpBasis p hp hp2 k := by
  have hmon : (X ^ k : Polynomial (ZMod 2)) = Polynomial.monomial k 1 := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
  change (X ^ k : Polynomial (ZMod 2)).sum (fun m c => c • tpBasis p hp hp2 m) = _
  rw [hmon, Polynomial.sum_monomial_index, one_smul]
  exact zero_smul _ _

lemma aeval_Tp (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (P : Polynomial (ZMod 2)) :
    Polynomial.aeval J (Tp p hp hp2 P) = T_mod2 p (Polynomial.aeval J P) := by
  conv_lhs => rw [NicolasSerreNilpotence.linear_apply_eq_sum_support (Tp p hp hp2) P]
  conv_rhs => rw [NicolasSerreNilpotence.poly2_eq_sum_support P]
  rw [map_sum, map_sum, T_mod2_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Tp_X_pow, (tpBasis_spec p hp hp2 j).2, map_pow, Polynomial.aeval_X]

lemma Tp_comm (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (P : Polynomial (ZMod 2)) :
    Tp p hp hp2 (Tp q hq hq2 P) = Tp q hq hq2 (Tp p hp hp2 P) := by
  apply aeval_J_injective
  rw [aeval_Tp, aeval_Tp, aeval_Tp, aeval_Tp, T_mod2_comm p hp q hq]

lemma Tp_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (P : Polynomial (ZMod 2))
    (hP : NicolasSerreNilpotence.IsOddPoly P) :
    NicolasSerreNilpotence.IsOddPoly (Tp p hp hp2 P) := by
  apply IsOddPoly_of_OddSeries
  rw [aeval_Tp]
  exact T_mod2_odd_series p hp hp2 (OddSeries_of_IsOddPoly hP)

lemma Tp_deg (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    NicolasSerreNilpotence.DegBound k (Tp p hp hp2 (X ^ k)) := by
  rw [Tp_X_pow]
  exact (tpBasis_spec p hp hp2 k).1

lemma Tp_X (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : Tp p hp hp2 X = 0 := by
  have hd : NicolasSerreNilpotence.DegBound 1 (Tp p hp hp2 X) := by
    simpa using Tp_deg p hp hp2 1
  have ho : NicolasSerreNilpotence.IsOddPoly (Tp p hp hp2 X) := by
    apply Tp_odd p hp hp2 X
    intro j hj
    rw [Polynomial.mem_support_iff, Polynomial.coeff_X] at hj
    split_ifs at hj with hj1
    · subst hj1; decide
    · exact absurd rfl hj
  apply eq_zero_of_aeval_J_zero_le hd
  intro r hr
  interval_cases r
  · exact OddSeries_of_IsOddPoly ho 0 rfl
  · rw [aeval_Tp, Polynomial.aeval_X]
    exact T_mod2_J_coeff_one p hp

/-! ### Section E4: Newton recurrence and explicit determination for `p = 3` and `p = 5` -/

lemma newton_power_sum_identity {R ι : Type*} [CommRing R] [DecidableEq ι]
    (univI : Finset ι) (f : ι → R) (k : ℕ) :
    (∑ i ∈ univI, f i ^ (univI.card + k)) +
      ∑ r ∈ Finset.Icc 1 univI.card,
        (-1 : R) ^ r * (∑ s ∈ univI.powersetCard r, ∏ j ∈ s, f j) *
          (∑ i ∈ univI, f i ^ (univI.card - r + k)) = 0 := by
  have hroot : ∀ i ∈ univI,
      f i ^ (univI.card + k) +
        ∑ r ∈ Finset.Icc 1 univI.card,
          (-1 : R) ^ r * (∑ s ∈ univI.powersetCard r, ∏ j ∈ s, f j) *
            f i ^ (univI.card - r + k) = 0 := by
    intro i hi
    have hprod0 : ∏ j ∈ univI, (f i - f j) = 0 :=
      Finset.prod_eq_zero hi (sub_self _)
    rw [prod_sub_eq_sum_powersetCard univI f (f i)] at hprod0
    have hsplit : Finset.range (univI.card + 1) = insert 0 (Finset.Icc 1 univI.card) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0_notin : (0 : ℕ) ∉ Finset.Icc 1 univI.card := by simp
    rw [hsplit, Finset.sum_insert h0_notin] at hprod0
    simp only [pow_zero, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty,
      one_mul, Nat.sub_zero] at hprod0
    have hmul := congrArg (fun S => S * f i ^ k) hprod0
    rw [zero_mul, add_mul, Finset.sum_mul, ← pow_add] at hmul
    rw [← hmul]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_add, ← mul_assoc]
  have hsum0 : ∑ i ∈ univI,
      (f i ^ (univI.card + k) +
        ∑ r ∈ Finset.Icc 1 univI.card,
          (-1 : R) ^ r * (∑ s ∈ univI.powersetCard r, ∏ j ∈ s, f j) *
            f i ^ (univI.card - r + k)) = 0 :=
    Finset.sum_eq_zero hroot
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum0
  rw [← hsum0]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum]

lemma Tp_newton (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ e : ℕ → Polynomial (ZMod 2),
      ∀ k : ℕ,
        Tp p hp hp2 (X ^ (p + 1 + k)) +
          ∑ r ∈ Finset.Icc 1 (p + 1), e r * Tp p hp hp2 (X ^ (p + 1 - r + k)) = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let univP : Finset (Option (ZMod p)) := Finset.univ
  have hd_card : univP.card = p + 1 := by
    simp [univP, Fintype.card_option, ZMod.card]
  choose Gℤ hGℤ using E_symm_integral p hp
  have hQ_ex : ∀ r : ℕ, ∃ Q : Polynomial (ZMod 2),
      (Gℤ r).map (Int.castRingHom (ZMod 2)) = Polynomial.aeval J Q :=
    fun r => integral_miller_mod2 r (E_symm p hp r) (Gℤ r) (hGℤ r)
  choose e he using hQ_ex
  have hes_qp : ∀ r : ℕ,
      (∑ s ∈ univP.powersetCard r, ∏ j ∈ s, qExpansion (p : ℝ) (f_p p hp j)) =
        ((Gℤ r).map (Int.castRingHom ℂ)).expand p hp.ne_zero := by
    intro r
    rw [hGℤ r, ← qExpansion_p_levelOne p hp (E_symm p hp r)]
    symm
    change qExpansion (p : ℝ) (esymmFun p hp r) = _
    unfold esymmFun
    rw [(qExpansion_finset_sum (p : ℝ) (univP.powersetCard r)
      (fun t => ∏ i ∈ t, f_p p hp i)
      (fun t _ => (qExpansion_finset_prod (p : ℝ) t (f_p p hp)
        (fun i _ => f_p_analyticAt_cusp p hp i)).1)).2]
    exact Finset.sum_congr rfl fun t _ =>
      (qExpansion_finset_prod (p : ℝ) t (f_p p hp)
        (fun i _ => f_p_analyticAt_cusp p hp i)).2
  have hps_qp : ∀ m : ℕ,
      (∑ i ∈ univP, (qExpansion (p : ℝ) (f_p p hp i)) ^ m) =
        ((Pℤ p m).map (Int.castRingHom ℂ)).expand p hp.ne_zero := by
    intro m
    rw [Pℤ_map_complex p hp m, ← qExpansion_p_levelOne p hp (P_sum p hp m),
      ← psumAlg_map_evalζ p hp m]
    unfold psumAlg
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, F_alg_map_evalζ]
  refine ⟨e, fun k => ?_⟩
  have hnewt_p := newton_power_sum_identity univP (fun i => qExpansion (p : ℝ) (f_p p hp i)) k
  rw [hd_card, hps_qp (p + 1 + k)] at hnewt_p
  have hexp_lhs :
      ((Pℤ p (p + 1 + k)).map (Int.castRingHom ℂ) +
        ∑ r ∈ Finset.Icc 1 (p + 1),
          (-1 : PowerSeries ℂ) ^ r * (Gℤ r).map (Int.castRingHom ℂ) *
            (Pℤ p (p + 1 - r + k)).map (Int.castRingHom ℂ)).expand p hp.ne_zero = 0 := by
    rw [map_add, map_sum, ← hnewt_p]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_mul, map_pow, map_neg, map_one, hes_qp r, hps_qp (p + 1 - r + k)]
  have hnewton_ℤ :
      Pℤ p (p + 1 + k) +
        ∑ r ∈ Finset.Icc 1 (p + 1),
          (-1 : PowerSeries ℤ) ^ r * Gℤ r * Pℤ p (p + 1 - r + k) = 0 := by
    ext n
    apply Int.cast_injective (α := ℂ)
    have hc := congrArg (PowerSeries.coeff (p * n)) hexp_lhs
    rw [PowerSeries.coeff_expand_mul, map_zero] at hc
    have hmap_lhs :
        ((Pℤ p (p + 1 + k) +
          ∑ r ∈ Finset.Icc 1 (p + 1),
            (-1 : PowerSeries ℤ) ^ r * Gℤ r * Pℤ p (p + 1 - r + k)).map
          (Int.castRingHom ℂ)) =
          (Pℤ p (p + 1 + k)).map (Int.castRingHom ℂ) +
            ∑ r ∈ Finset.Icc 1 (p + 1),
              (-1 : PowerSeries ℂ) ^ r * (Gℤ r).map (Int.castRingHom ℂ) *
                (Pℤ p (p + 1 - r + k)).map (Int.castRingHom ℂ) := by
      rw [map_add, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, map_mul, map_pow, map_neg, map_one]
    rw [← hmap_lhs, PowerSeries.coeff_map] at hc
    rw [map_zero]
    simpa only [eq_intCast, Int.cast_zero] using hc
  have hmod2 := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) hnewton_ℤ
  rw [map_zero, map_add, map_sum, Pℤ_map_mod2 p hp hp2] at hmod2
  have hm1 : (-1 : PowerSeries (ZMod 2)) = 1 := by
    ext m
    rw [map_neg, PowerSeries.coeff_one]
    split_ifs <;> decide
  apply aeval_J_injective
  rw [map_zero, map_add, map_sum, aeval_Tp, map_pow, Polynomial.aeval_X, ← hmod2]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, aeval_Tp, map_pow, Polynomial.aeval_X, ← he r,
    map_mul, map_mul, map_pow, map_neg, map_one, hm1, one_pow, one_mul,
    Pℤ_map_mod2 p hp hp2]

/-! ### Computable 56-bit mask recurrence for finite mod-2 Hecke checks -/

def stepJMaskAux (m : ℕ) : ℕ :=
  (((m <<< 1) ^^^ (m <<< 9)) ^^^ ((m <<< 25) ^^^ (m <<< 49))) % (2 ^ 56)

def stepJMask : ℕ → ℕ
  | 0 => 0
  | n + 1 => stepJMaskAux (n + 1)

lemma stepJMask_eq (m : ℕ) : stepJMask m = stepJMaskAux m := by
  cases m
  · decide
  · rfl

lemma stepJMask_testBit (m n : ℕ) (hn : n < 56) :
    (stepJMask m).testBit n =
      xor (xor (if 1 ≤ n then m.testBit (n - 1) else false)
               (if 9 ≤ n then m.testBit (n - 9) else false))
          (xor (if 25 ≤ n then m.testBit (n - 25) else false)
               (if 49 ≤ n then m.testBit (n - 49) else false)) := by
  rw [stepJMask_eq, stepJMaskAux, Nat.testBit_mod_two_pow, decide_eq_true hn, Bool.true_and,
    Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor,
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  have hite : ∀ s : ℕ,
      (decide (n ≥ s) && m.testBit (n - s)) = (if s ≤ n then m.testBit (n - s) else false) := by
    intro s
    by_cases hs : s ≤ n <;> simp [hs]
  rw [hite 1, hite 9, hite 25, hite 49]

def jPowMask : ℕ → ℕ
  | 0 => 1
  | k + 1 => stepJMask (jPowMask k)

lemma antidiag_pick_right (F : PowerSeries (ZMod 2)) (n s : ℕ) :
    (∑ ab ∈ Finset.antidiagonal n, F.coeff ab.1 * (if ab.2 = s then (1 : ZMod 2) else 0)) =
      if s ≤ n then F.coeff (n - s) else 0 := by
  by_cases hs : s ≤ n
  · rw [if_pos hs, Finset.sum_eq_single (n - s, s)]
    · simp
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab; dsimp only at hab ⊢
      have hbs : b ≠ s := fun h => hne (Prod.ext (by omega) h)
      rw [if_neg hbs, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
  · rw [if_neg hs]
    refine Finset.sum_eq_zero ?_
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab; dsimp only at hab ⊢
    rw [if_neg (by omega), mul_zero]

lemma odd_sq_lt56_iff {b : ℕ} (hb : b < 56) :
    (b % 2 = 1 ∧ b.sqrt * b.sqrt = b) ↔ (b = 1 ∨ b = 9 ∨ b = 25 ∨ b = 49) := by
  constructor
  · rintro ⟨hodd, hsq⟩
    have hs8 : b.sqrt < 8 := by nlinarith
    interval_cases hs : b.sqrt <;> omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨by omega, congrArg (fun x => x * x) (Nat.sqrt_eq 1)⟩
    · exact ⟨by omega, congrArg (fun x => x * x) (Nat.sqrt_eq 3)⟩
    · exact ⟨by omega, congrArg (fun x => x * x) (Nat.sqrt_eq 5)⟩
    · exact ⟨by omega, congrArg (fun x => x * x) (Nat.sqrt_eq 7)⟩

lemma J_coeff_lt56 {b : ℕ} (hb : b < 56) :
    J.coeff b =
      (if b = 1 then (1 : ZMod 2) else 0) +
        ((if b = 9 then 1 else 0) +
          ((if b = 25 then 1 else 0) + (if b = 49 then 1 else 0))) := by
  rw [J_coeff, if_congr (odd_sq_lt56_iff hb) rfl rfl]
  by_cases h1 : b = 1
  · subst h1; simp
  · by_cases h9 : b = 9
    · subst h9; simp
    · by_cases h25 : b = 25
      · subst h25; simp
      · by_cases h49 : b = 49
        · subst h49; simp
        · simp [h1, h9, h25, h49]

lemma jPowMask_spec :
    ∀ (k n : ℕ), n < 56 →
      (if (jPowMask k).testBit n then (1 : ZMod 2) else 0) = (J ^ k).coeff n := by
  intro k
  induction k with
  | zero =>
    intro n _
    rw [jPowMask, pow_zero, PowerSeries.coeff_one]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have htb : (1 : ℕ).testBit n = false :=
        Bool.eq_false_iff.mpr (mt Nat.testBit_one_eq_true_iff_self_eq_zero.mp hn0)
      rw [htb, if_neg Bool.false_ne_true, if_neg hn0]
  | succ k ih =>
    intro n hn
    rw [jPowMask, stepJMask_testBit _ _ hn, pow_succ, PowerSeries.coeff_mul]
    have hcongr :
        (∑ ab ∈ Finset.antidiagonal n, (J ^ k).coeff ab.1 * J.coeff ab.2) =
          (∑ ab ∈ Finset.antidiagonal n, (J ^ k).coeff ab.1 * (if ab.2 = 1 then 1 else 0)) +
            ((∑ ab ∈ Finset.antidiagonal n, (J ^ k).coeff ab.1 * (if ab.2 = 9 then 1 else 0)) +
              ((∑ ab ∈ Finset.antidiagonal n, (J ^ k).coeff ab.1 * (if ab.2 = 25 then 1 else 0)) +
                (∑ ab ∈ Finset.antidiagonal n, (J ^ k).coeff ab.1 * (if ab.2 = 49 then 1 else 0)))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      rintro ⟨a, b⟩ hab
      rw [Finset.mem_antidiagonal] at hab; dsimp only at hab ⊢
      rw [J_coeff_lt56 (by omega)]
      ring
    rw [hcongr, antidiag_pick_right, antidiag_pick_right, antidiag_pick_right, antidiag_pick_right]
    have hs : ∀ s : ℕ,
        (if s ≤ n then (J ^ k).coeff (n - s) else 0) =
          if (if s ≤ n then (jPowMask k).testBit (n - s) else false) then (1 : ZMod 2) else 0 := by
      intro s
      by_cases hsn : s ≤ n
      · rw [if_pos hsn, if_pos hsn, ← ih (n - s) (by omega)]
      · simp [hsn]
    rw [hs 1, hs 9, hs 25, hs 49, NicolasSerreNilpotence.zmod2_ite_xor4]

def heckeAt56Bool (p k r : ℕ) : Bool :=
  xor ((jPowMask k).testBit (r * p))
    (if r % p == 0 then (jPowMask k).testBit (r / p) else false)

lemma heckeAt56Bool_eq (p k r : ℕ) (hp : p.Prime) (hrp : r * p < 56) :
    (if heckeAt56Bool p k r then (1 : ZMod 2) else 0) = (T_mod2 p (J ^ k)).coeff r := by
  unfold heckeAt56Bool
  rw [← NicolasSerreNilpotence.zmod2_ite_xor, T_mod2_coeff, jPowMask_spec k (r * p) hrp]
  congr 1
  by_cases hpr : p ∣ r
  · have hmod0 : (r % p == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hpr)
    have hdiv_lt : r / p < 56 :=
      lt_of_le_of_lt (Nat.div_le_self r p) (by nlinarith [hp.two_le])
    rw [hmod0, if_pos rfl, if_pos hpr, jPowMask_spec k (r / p) hdiv_lt]
  · have hmod_ne : (r % p == 0) = false :=
      beq_eq_false_iff_ne.mpr (fun h => hpr (Nat.dvd_of_mod_eq_zero h))
    rw [hmod_ne]; simp [hpr]

lemma Tp_X_pow_eq_zero_of_check (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ)
    (hB : k * p < 56)
    (hchk : (List.range (k + 1)).all (fun r => !heckeAt56Bool p k r) = true) :
    Tp p hp hp2 (X ^ k) = 0 := by
  apply eq_zero_of_aeval_J_zero_le (Tp_deg p hp hp2 k)
  intro r hr
  rw [aeval_Tp, map_pow, Polynomial.aeval_X, ← heckeAt56Bool_eq p k r hp (by nlinarith)]
  have hb := List.all_eq_true.mp hchk r (List.mem_range.mpr (by omega))
  cases hh : heckeAt56Bool p k r
  · rfl
  · rw [hh] at hb; simp at hb

lemma Tp_X_pow_eq_monomial_of_check (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k m : ℕ)
    (hmk : m ≤ k) (hB : k * p < 56)
    (hchk : (List.range (k + 1)).all
      (fun r => heckeAt56Bool p k r == (jPowMask m).testBit r) = true) :
    Tp p hp hp2 (X ^ k) = X ^ m := by
  have hd_Xm : NicolasSerreNilpotence.DegBound k (X ^ m : Polynomial (ZMod 2)) := by
    intro j hj
    rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow] at hj
    split_ifs at hj with hjm
    · subst hjm; exact hmk
    · exact absurd rfl hj
  have hd_sum : NicolasSerreNilpotence.DegBound k (Tp p hp hp2 (X ^ k) + X ^ m) :=
    NicolasSerreNilpotence.DegBound_add (Tp_deg p hp hp2 k) hd_Xm
  have hsum0 : Tp p hp hp2 (X ^ k) + X ^ m = 0 := by
    apply eq_zero_of_aeval_J_zero_le hd_sum
    intro r hr
    have hb := beq_iff_eq.mp (List.all_eq_true.mp hchk r (List.mem_range.mpr (by omega)))
    rw [map_add, map_add, aeval_Tp, map_pow, Polynomial.aeval_X,
      map_pow, Polynomial.aeval_X,
      ← heckeAt56Bool_eq p k r hp (by nlinarith), hb,
      jPowMask_spec m r (by nlinarith [hp.two_le]),
      NicolasSerreNilpotence.zmod2_add_self]
  calc Tp p hp hp2 (X ^ k)
      = Tp p hp hp2 (X ^ k) + (X ^ m + X ^ m) := by
          rw [NicolasSerreNilpotence.poly2_add_self, add_zero]
    _ = (Tp p hp hp2 (X ^ k) + X ^ m) + X ^ m := by ring
    _ = X ^ m := by rw [hsum0, zero_add]

lemma poly2_eq_of_add_eq_zero {P Q : Polynomial (ZMod 2)} (h : P + Q = 0) : P = Q := by
  calc P = P + (Q + Q) := by rw [NicolasSerreNilpotence.poly2_add_self, add_zero]
    _ = (P + Q) + Q := by ring
    _ = Q := by rw [h, zero_add]

lemma poly2_mul_X_eq_zero {P : Polynomial (ZMod 2)} (h : P * X = 0) : P = 0 := by
  ext n
  have hc := congrArg (fun Q : Polynomial (ZMod 2) => Q.coeff (n + 1)) h
  simpa [Polynomial.coeff_mul_X] using hc

set_option maxHeartbeats 800000 in
lemma Tp_three_eq_P3 (hp3 : Nat.Prime 3) (hp3_2 : (3 : ℕ) ≠ 2) :
    ∀ k : ℕ, Tp 3 hp3 hp3_2 (X ^ k) = NicolasSerreNilpotence.P3 k := by
  set L := Tp 3 hp3 hp3_2
  have h0 : L (X ^ 0) = 0 := Tp_X_pow_eq_zero_of_check 3 hp3 hp3_2 0 (by decide) (by decide)
  have h1 : L (X ^ 1) = 0 := Tp_X_pow_eq_zero_of_check 3 hp3 hp3_2 1 (by decide) (by decide)
  have h2 : L (X ^ 2) = 0 := Tp_X_pow_eq_zero_of_check 3 hp3 hp3_2 2 (by decide) (by decide)
  have h3 : L (X ^ 3) = X := by
    simpa using Tp_X_pow_eq_monomial_of_check 3 hp3 hp3_2 3 1 (by decide) (by decide) (by decide)
  have h4 : L (X ^ 4) = 0 := Tp_X_pow_eq_zero_of_check 3 hp3 hp3_2 4 (by decide) (by decide)
  have h5 : L (X ^ 5) = 0 := Tp_X_pow_eq_zero_of_check 3 hp3 hp3_2 5 (by decide) (by decide)
  have h6 : L (X ^ 6) = X ^ 2 :=
    Tp_X_pow_eq_monomial_of_check 3 hp3 hp3_2 6 2 (by decide) (by decide) (by decide)
  have h7 : L (X ^ 7) = X ^ 5 :=
    Tp_X_pow_eq_monomial_of_check 3 hp3 hp3_2 7 5 (by decide) (by decide) (by decide)
  obtain ⟨e, hnewt⟩ := Tp_newton 3 hp3 hp3_2
  have hexp_sum : ∀ k : ℕ,
      L (X ^ (k + 4)) + (e 1 * L (X ^ (k + 3)) + e 2 * L (X ^ (k + 2)) +
        e 3 * L (X ^ (k + 1)) + e 4 * L (X ^ k)) = 0 := by
    intro k
    have hk := hnewt k
    have hicc : Finset.Icc 1 (3 + 1) = ({1, 2, 3, 4} : Finset ℕ) := by decide
    rw [hicc] at hk
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_singleton] at hk
    convert hk using 2
    · congr 2; omega
    · have : e 1 * L (X ^ (3 + 1 - 1 + k)) + (e 2 * L (X ^ (3 + 1 - 2 + k)) +
          (e 3 * L (X ^ (3 + 1 - 3 + k)) + e 4 * L (X ^ (3 + 1 - 4 + k)))) =
          e 1 * L (X ^ (k + 3)) + e 2 * L (X ^ (k + 2)) +
            e 3 * L (X ^ (k + 1)) + e 4 * L (X ^ k) := by
        rw [show 3 + 1 - 1 + k = k + 3 by omega,
          show 3 + 1 - 2 + k = k + 2 by omega,
          show 3 + 1 - 3 + k = k + 1 by omega,
          show 3 + 1 - 4 + k = k by omega]
        ring
      exact this.symm
  have he1 : e 1 = 0 := by
    have eq0 := hexp_sum 0
    simp only [zero_add, h4, h3, h2, h1, h0, mul_zero, add_zero] at eq0
    exact poly2_mul_X_eq_zero eq0
  have he2 : e 2 = 0 := by
    have eq1 := hexp_sum 1
    simp only [he1, zero_mul, zero_add] at eq1
    change L (X ^ 5) + (e 2 * L (X ^ 3) + e 3 * L (X ^ 2) + e 4 * L (X ^ 1)) = 0 at eq1
    rw [h5, h3, h2, h1, mul_zero, mul_zero, add_zero, add_zero, zero_add] at eq1
    exact poly2_mul_X_eq_zero eq1
  have he3 : e 3 = X := by
    have eq2 := hexp_sum 2
    simp only [he1, he2, zero_mul, zero_add] at eq2
    change L (X ^ 6) + (e 3 * L (X ^ 3) + e 4 * L (X ^ 2)) = 0 at eq2
    rw [h6, h3, h2, mul_zero, add_zero] at eq2
    have hmul0 : (e 3 + X) * X = 0 := by convert eq2 using 1; ring
    exact poly2_eq_of_add_eq_zero (poly2_mul_X_eq_zero hmul0)
  have he4 : e 4 = X ^ 4 := by
    have eq3 := hexp_sum 3
    simp only [he1, he2, he3, zero_mul, zero_add] at eq3
    change L (X ^ 7) + (X * L (X ^ 4) + e 4 * L (X ^ 3)) = 0 at eq3
    rw [h7, h4, h3, mul_zero, zero_add] at eq3
    have hmul0 : (e 4 + X ^ 4) * X = 0 := by convert eq3 using 1; ring
    exact poly2_eq_of_add_eq_zero (poly2_mul_X_eq_zero hmul0)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | _ | _ | k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · have eqk := hexp_sum k
      rw [he1, he2, he3, he4] at eqk
      simp only [zero_mul, zero_add] at eqk
      have hrec := poly2_eq_of_add_eq_zero eqk
      rw [hrec, ih (k + 1) (by omega), ih k (by omega)]
      rfl

set_option maxHeartbeats 800000 in
lemma Tp_five_eq_P5 (hp5 : Nat.Prime 5) (hp5_2 : (5 : ℕ) ≠ 2) :
    ∀ k : ℕ, Tp 5 hp5 hp5_2 (X ^ k) = NicolasSerreNilpotence.P5 k := by
  set L := Tp 5 hp5 hp5_2
  have h0 : L (X ^ 0) = 0 := Tp_X_pow_eq_zero_of_check 5 hp5 hp5_2 0 (by decide) (by decide)
  have h1 : L (X ^ 1) = 0 := Tp_X_pow_eq_zero_of_check 5 hp5 hp5_2 1 (by decide) (by decide)
  have h2 : L (X ^ 2) = 0 := Tp_X_pow_eq_zero_of_check 5 hp5 hp5_2 2 (by decide) (by decide)
  have h3 : L (X ^ 3) = 0 := Tp_X_pow_eq_zero_of_check 5 hp5 hp5_2 3 (by decide) (by decide)
  have h4 : L (X ^ 4) = 0 := Tp_X_pow_eq_zero_of_check 5 hp5 hp5_2 4 (by decide) (by decide)
  have h5 : L (X ^ 5) = X := by
    simpa using Tp_X_pow_eq_monomial_of_check 5 hp5 hp5_2 5 1 (by decide) (by decide) (by decide)
  have h6 : L (X ^ 6) = 0 := Tp_X_pow_eq_zero_of_check 5 hp5 hp5_2 6 (by decide) (by decide)
  have h7 : L (X ^ 7) = X ^ 3 :=
    Tp_X_pow_eq_monomial_of_check 5 hp5 hp5_2 7 3 (by decide) (by decide) (by decide)
  have h8 : L (X ^ 8) = 0 := Tp_X_pow_eq_zero_of_check 5 hp5 hp5_2 8 (by decide) (by decide)
  have h9 : L (X ^ 9) = 0 := Tp_X_pow_eq_zero_of_check 5 hp5 hp5_2 9 (by decide) (by decide)
  have h10 : L (X ^ 10) = X ^ 2 :=
    Tp_X_pow_eq_monomial_of_check 5 hp5 hp5_2 10 2 (by decide) (by decide) (by decide)
  have h11 : L (X ^ 11) = 0 := Tp_X_pow_eq_zero_of_check 5 hp5 hp5_2 11 (by decide) (by decide)
  obtain ⟨e, hnewt⟩ := Tp_newton 5 hp5 hp5_2
  have hexp_sum : ∀ k : ℕ,
      L (X ^ (k + 6)) + (e 1 * L (X ^ (k + 5)) + e 2 * L (X ^ (k + 4)) +
        e 3 * L (X ^ (k + 3)) + e 4 * L (X ^ (k + 2)) +
        e 5 * L (X ^ (k + 1)) + e 6 * L (X ^ k)) = 0 := by
    intro k
    have hk := hnewt k
    have hicc : Finset.Icc 1 (5 + 1) = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
    rw [hicc] at hk
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5, 6} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5, 6} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6} : Finset ℕ)),
      Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6} : Finset ℕ)),
      Finset.sum_singleton] at hk
    convert hk using 2
    · congr 2; omega
    · have : e 1 * L (X ^ (5 + 1 - 1 + k)) + (e 2 * L (X ^ (5 + 1 - 2 + k)) +
          (e 3 * L (X ^ (5 + 1 - 3 + k)) + (e 4 * L (X ^ (5 + 1 - 4 + k)) +
          (e 5 * L (X ^ (5 + 1 - 5 + k)) + e 6 * L (X ^ (5 + 1 - 6 + k)))))) =
          e 1 * L (X ^ (k + 5)) + e 2 * L (X ^ (k + 4)) +
            e 3 * L (X ^ (k + 3)) + e 4 * L (X ^ (k + 2)) +
            e 5 * L (X ^ (k + 1)) + e 6 * L (X ^ k) := by
        rw [show 5 + 1 - 1 + k = k + 5 by omega,
          show 5 + 1 - 2 + k = k + 4 by omega,
          show 5 + 1 - 3 + k = k + 3 by omega,
          show 5 + 1 - 4 + k = k + 2 by omega,
          show 5 + 1 - 5 + k = k + 1 by omega,
          show 5 + 1 - 6 + k = k by omega]
        ring
      exact this.symm
  have he1 : e 1 = 0 := by
    have eq0 := hexp_sum 0
    simp only [zero_add, h6, h5, h4, h3, h2, h1, h0, mul_zero, add_zero] at eq0
    exact poly2_mul_X_eq_zero eq0
  have he2 : e 2 = X ^ 2 := by
    have eq1 := hexp_sum 1
    rw [he1] at eq1
    change L (X ^ 7) + (0 * L (X ^ 6) + e 2 * L (X ^ 5) + e 3 * L (X ^ 4) +
      e 4 * L (X ^ 3) + e 5 * L (X ^ 2) + e 6 * L (X ^ 1)) = 0 at eq1
    rw [h7, h5, h4, h3, h2, h1] at eq1
    have hmul0 : (e 2 + X ^ 2) * X = 0 := by convert eq1 using 1; ring
    exact poly2_eq_of_add_eq_zero (poly2_mul_X_eq_zero hmul0)
  have he3 : e 3 = 0 := by
    have eq2 := hexp_sum 2
    rw [he1, he2] at eq2
    change L (X ^ 8) + (0 * L (X ^ 7) + X ^ 2 * L (X ^ 6) + e 3 * L (X ^ 5) +
      e 4 * L (X ^ 4) + e 5 * L (X ^ 3) + e 6 * L (X ^ 2)) = 0 at eq2
    rw [h8, h6, h5, h4, h3, h2] at eq2
    have hmul0 : e 3 * X = 0 := by convert eq2 using 1; ring
    exact poly2_mul_X_eq_zero hmul0
  have he4 : e 4 = X ^ 4 := by
    have eq3 := hexp_sum 3
    rw [he1, he2, he3] at eq3
    change L (X ^ 9) + (0 * L (X ^ 8) + X ^ 2 * L (X ^ 7) + 0 * L (X ^ 6) +
      e 4 * L (X ^ 5) + e 5 * L (X ^ 4) + e 6 * L (X ^ 3)) = 0 at eq3
    rw [h9, h7, h5, h4, h3] at eq3
    have hmul0 : (e 4 + X ^ 4) * X = 0 := by convert eq3 using 1; ring
    exact poly2_eq_of_add_eq_zero (poly2_mul_X_eq_zero hmul0)
  have he5 : e 5 = X := by
    have eq4 := hexp_sum 4
    rw [he1, he2, he3, he4] at eq4
    change L (X ^ 10) + (0 * L (X ^ 9) + X ^ 2 * L (X ^ 8) + 0 * L (X ^ 7) +
      X ^ 4 * L (X ^ 6) + e 5 * L (X ^ 5) + e 6 * L (X ^ 4)) = 0 at eq4
    rw [h10, h8, h6, h5, h4] at eq4
    have hmul0 : (e 5 + X) * X = 0 := by convert eq4 using 1; ring
    exact poly2_eq_of_add_eq_zero (poly2_mul_X_eq_zero hmul0)
  have he6 : e 6 = X ^ 6 := by
    have eq5 := hexp_sum 5
    rw [he1, he2, he3, he4, he5] at eq5
    change L (X ^ 11) + (0 * L (X ^ 10) + X ^ 2 * L (X ^ 9) + 0 * L (X ^ 8) +
      X ^ 4 * L (X ^ 7) + X * L (X ^ 6) + e 6 * L (X ^ 5)) = 0 at eq5
    rw [h11, h9, h7, h6, h5] at eq5
    have hmul0 : (e 6 + X ^ 6) * X = 0 := by convert eq5 using 1; ring
    exact poly2_eq_of_add_eq_zero (poly2_mul_X_eq_zero hmul0)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | _ | _ | _ | _ | k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · have eqk := hexp_sum k
      rw [he1, he2, he3, he4, he5, he6] at eqk
      have hsum_clean :
          L (X ^ (k + 6)) +
            (X ^ 2 * L (X ^ (k + 4)) + X ^ 4 * L (X ^ (k + 2)) +
              X * L (X ^ (k + 1)) + X ^ 6 * L (X ^ k)) = 0 := by
        convert eqk using 1; ring
      have hrec := poly2_eq_of_add_eq_zero hsum_clean
      rw [hrec, ih (k + 4) (by omega), ih (k + 2) (by omega),
        ih (k + 1) (by omega), ih k (by omega)]
      rfl

/-! ### Section E5: Proof of `OMA.R_PartitionParity_bellaiche_nicolas_even_R2_H2_R1.H1` -/

theorem bellaiche_nicolas_even_H1 :
    OMA.R_PartitionParity_bellaiche_nicolas_even_R2_H2_R1.H1 := by
  intro t ht2 l hlen hl u
  let delta : PowerSeries (ZMod 2) := PowerSeries.mk fun n =>
    if n % 2 = 1 ∧ n.sqrt ^ 2 = n then 1 else 0
  have hdelta_eq : delta = J := by
    ext n
    rw [PowerSeries.coeff_mk, J_coeff]
    simp only [pow_two]
  have hfold_intertwine :
      ∀ (LA : List {p : ℕ // p.Prime ∧ p ≠ 2}) (P : Polynomial (ZMod 2)),
        (LA.map Subtype.val).foldr
          (fun p (a : ℕ → ZMod 2) r => a (r * p) + if p ∣ r then a (r / p) else 0)
          (fun n => (Polynomial.aeval J P).coeff n) =
        fun n => (Polynomial.aeval J (LA.foldr (fun q Q => Tp q.1 q.2.1 q.2.2 Q) P)).coeff n := by
    intro LA P
    induction LA with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [ih]
      funext r
      rw [aeval_Tp, T_mod2_coeff]
  let LA : List {p : ℕ // p.Prime ∧ p ≠ 2} :=
    l.attach.map fun x => ⟨x.1, hl x.1 x.2⟩
  have hLA_val : LA.map Subtype.val = l := by
    dsimp [LA]
    rw [List.map_map]
    exact List.attach_map_subtype_val l
  change l.foldr (fun p (a : ℕ → ZMod 2) r => a (r * p) + if p ∣ r then a (r / p) else 0)
      (fun n => PowerSeries.coeff n (delta ^ ((4 ^ t - 1) / 3))) u = 0
  rw [hdelta_eq]
  have hinit :
      (fun n => PowerSeries.coeff n (J ^ ((4 ^ t - 1) / 3))) =
        (fun n => (Polynomial.aeval J (X ^ ((4 ^ t - 1) / 3) : Polynomial (ZMod 2))).coeff n) := by
    funext n
    rw [map_pow (Polynomial.aeval J) X ((4 ^ t - 1) / 3), Polynomial.aeval_X]
  rw [hinit, ← hLA_val, hfold_intertwine]
  have hnilp :
      LA.foldr (fun q Q => Tp q.1 q.2.1 q.2.2 Q) (X ^ ((4 ^ t - 1) / 3)) = 0 := by
    have habs := NicolasSerreNilpotence.abstract_nilpotence
      Tp Tp_comm Tp_odd Tp_deg Tp_X Tp_three_eq_P3 Tp_five_eq_P5 t ht2 l hl hlen
    simpa [LA, List.foldr_map] using habs
  rw [hnilp, map_zero]
  dsimp only
  exact map_zero _

end NicolasSerreModEq

theorem OMA.solution :
    OMA.R_PartitionParity_bellaiche_nicolas_even_R2_H2_R1.H1 :=
  NicolasSerreModEq.bellaiche_nicolas_even_H1
