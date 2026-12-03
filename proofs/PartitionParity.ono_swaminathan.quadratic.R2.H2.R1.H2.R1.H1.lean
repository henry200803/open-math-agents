-- Step PartitionParity.ono_swaminathan.quadratic.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction PartitionParity.ono_swaminathan.quadratic.R2.H2.R1.H2.R1
-- Credit: @henry200803
import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.BigOperators.Ring.Finset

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

lemma degree_finset_sum_lt {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).degree < (d : WithBot ℕ)) :
    (∑ i ∈ s, f i).degree < (d : WithBot ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (hf a (Finset.mem_insert_self a t))
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb)))

theorem modular_equation_mod2 :
    OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1.H1 := by
  classical
  change ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 →
    ∃ P : Polynomial (Polynomial (ZMod 2)), P.Monic ∧
      P.eval₂ (Polynomial.aeval J).toRingHom (J.expand p hp.ne_zero) = 0
  intro p hp hp2
  have : Fact p.Prime := ⟨hp⟩
  let univP : Finset (Option (ZMod p)) := Finset.univ
  let d : ℕ := univP.card
  let Yℤ : PowerSeries ℤ := PowerSeries.C ((p : ℤ) ^ 12) * Δℤ.expand p hp.ne_zero
  have hqp_none :
      qExpansion (p : ℝ) (f_p p hp none) =
        (Yℤ.map (Int.castRingHom ℂ)).expand p hp.ne_zero := by
    rw [qExpansion_p_f_p p hp none]
    ext N
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_expand]
    by_cases hpN : p ∣ N
    · rw [if_pos hpN]
      obtain ⟨k, rfl⟩ := hpN
      rw [Nat.mul_div_cancel_left k hp.pos, PowerSeries.coeff_map, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_expand]
      simp only [eq_intCast, coeffFp, τℤ_eq, pow_two]
      by_cases hpk : p ∣ k
      · rw [if_pos hpk]
        obtain ⟨m, rfl⟩ := hpk
        have hdvd2 : p * p ∣ p * (p * m) := ⟨m, by ring⟩
        rw [if_pos hdvd2, Nat.mul_div_cancel_left m hp.pos,
          show p * (p * m) / (p * p) = m by
            rw [← mul_assoc]; exact Nat.mul_div_cancel_left m (mul_pos hp.pos hp.pos)]
        push_cast; rfl
      · have hndvd2 : ¬(p * p ∣ p * k) := by
          rintro ⟨m, hm⟩
          apply hpk
          refine ⟨m, mul_left_cancel₀ hp.ne_zero ?_⟩
          linarith
        rw [if_neg hpk, if_neg hndvd2, mul_zero, Int.cast_zero]
    · have hndvd2 : ¬(p ^ 2 ∣ N) := by
        rintro ⟨m, rfl⟩
        exact hpN ⟨p * m, by ring⟩
      simp [coeffFp, hpN, hndvd2]
  have hvieta_p :
      ∑ r ∈ Finset.range (d + 1),
          (-1 : PowerSeries ℂ) ^ r *
            (∑ t ∈ univP.powersetCard r, ∏ i ∈ t, qExpansion (p : ℝ) (f_p p hp i)) *
            (qExpansion (p : ℝ) (f_p p hp none)) ^ (d - r) = 0 := by
    rw [← prod_sub_eq_sum_powersetCard univP
      (fun i => qExpansion (p : ℝ) (f_p p hp i)) (qExpansion (p : ℝ) (f_p p hp none))]
    exact Finset.prod_eq_zero (Finset.mem_univ none) (sub_self _)
  have hrange_split : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 d := by simp
  rw [hrange_split, Finset.sum_insert h0_not_mem] at hvieta_p
  simp only [pow_zero, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty,
    one_mul, Nat.sub_zero] at hvieta_p
  have hsum_esymm : ∀ r : ℕ,
      (∑ t ∈ univP.powersetCard r, ∏ i ∈ t, qExpansion (p : ℝ) (f_p p hp i)) =
        (qExpansion 1 (E_symm p hp r)).expand p hp.ne_zero := by
    intro r
    rw [← qExpansion_p_levelOne p hp (E_symm p hp r)]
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
  choose Gℤ hGℤ using E_symm_integral p hp
  have hvieta_1_complex :
      (Yℤ.map (Int.castRingHom ℂ)) ^ d +
        ∑ r ∈ Finset.Icc 1 d,
          (-1 : PowerSeries ℂ) ^ r * (Gℤ r).map (Int.castRingHom ℂ) *
            (Yℤ.map (Int.castRingHom ℂ)) ^ (d - r) = 0 := by
    have hexp_lhs :
        ((Yℤ.map (Int.castRingHom ℂ)) ^ d +
          ∑ r ∈ Finset.Icc 1 d,
            (-1 : PowerSeries ℂ) ^ r * (Gℤ r).map (Int.castRingHom ℂ) *
              (Yℤ.map (Int.castRingHom ℂ)) ^ (d - r)).expand p hp.ne_zero =
          qExpansion (p : ℝ) (f_p p hp none) ^ d +
            ∑ r ∈ Finset.Icc 1 d,
              (-1 : PowerSeries ℂ) ^ r *
                (∑ t ∈ univP.powersetCard r, ∏ i ∈ t, qExpansion (p : ℝ) (f_p p hp i)) *
                qExpansion (p : ℝ) (f_p p hp none) ^ (d - r) := by
      rw [map_add, map_pow, map_sum, ← hqp_none]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_one, ← hqp_none, hGℤ r, ← hsum_esymm r]
    have hexp_eq :
        ((Yℤ.map (Int.castRingHom ℂ)) ^ d +
          ∑ r ∈ Finset.Icc 1 d,
            (-1 : PowerSeries ℂ) ^ r * (Gℤ r).map (Int.castRingHom ℂ) *
              (Yℤ.map (Int.castRingHom ℂ)) ^ (d - r)).expand p hp.ne_zero = 0 :=
      hexp_lhs.trans hvieta_p
    ext n
    have hc := congrArg (PowerSeries.coeff (p * n)) hexp_eq
    rwa [PowerSeries.coeff_expand_mul, map_zero] at hc
  have hvieta_ℤ :
      Yℤ ^ d + ∑ r ∈ Finset.Icc 1 d, (-1 : PowerSeries ℤ) ^ r * Gℤ r * Yℤ ^ (d - r) = 0 := by
    ext n
    apply Int.cast_injective (α := ℂ)
    have hc := congrArg (PowerSeries.coeff n) hvieta_1_complex
    have hmap_lhs :
        ((Yℤ ^ d + ∑ r ∈ Finset.Icc 1 d,
            (-1 : PowerSeries ℤ) ^ r * Gℤ r * Yℤ ^ (d - r)).map
          (Int.castRingHom ℂ)) =
          (Yℤ.map (Int.castRingHom ℂ)) ^ d +
            ∑ r ∈ Finset.Icc 1 d,
              (-1 : PowerSeries ℂ) ^ r * (Gℤ r).map (Int.castRingHom ℂ) *
                (Yℤ.map (Int.castRingHom ℂ)) ^ (d - r) := by
      rw [map_add, map_pow, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_one]
    rw [← hmap_lhs, PowerSeries.coeff_map, map_zero] at hc
    rw [map_zero]
    simpa only [eq_intCast, Int.cast_zero] using hc
  have hQ_ex : ∀ r : ℕ, ∃ Q : Polynomial (ZMod 2),
      (Gℤ r).map (Int.castRingHom (ZMod 2)) = Polynomial.aeval J Q :=
    fun r => integral_miller_mod2 r (E_symm p hp r) (Gℤ r) (hGℤ r)
  choose Q hQ using hQ_ex
  have hY_mod2 : Yℤ.map (Int.castRingHom (ZMod 2)) = J.expand p hp.ne_zero := by
    dsimp [Yℤ]
    rw [map_mul, PowerSeries.map_C]
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hp_mod2 : (((p : ℤ) ^ 12 : ℤ) : ZMod 2) = 1 := by
      obtain ⟨k, rfl⟩ := hp_odd
      have h20 : (2 : ZMod 2) = 0 := by decide
      push_cast
      rw [h20, zero_mul, zero_add, one_pow]
    simp only [eq_intCast, hp_mod2, map_one, one_mul]
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
    split_ifs with hpn
    · rw [← Δℤ_map_mod2, PowerSeries.coeff_map]
    · simp
  have hmod2_eq := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) hvieta_ℤ
  rw [map_zero, map_add, map_pow, hY_mod2, map_sum] at hmod2_eq
  let P : Polynomial (Polynomial (ZMod 2)) :=
    Polynomial.X ^ d + ∑ r ∈ Finset.Icc 1 d, Polynomial.C (Q r) * Polynomial.X ^ (d - r)
  have hP_monic : P.Monic := by
    have hd_pos : 0 < d := Finset.card_pos.mpr ⟨none, Finset.mem_univ _⟩
    apply Polynomial.monic_X_pow_add
    refine degree_finset_sum_lt _ _ d fun r hr => ?_
    have hr_ge1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le (d - r) (Q r)) ?_
    exact WithBot.coe_lt_coe.mpr (Nat.sub_lt hd_pos hr_ge1)
  refine ⟨P, hP_monic, ?_⟩
  dsimp [P]
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
  rw [← hmod2_eq]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    AlgHom.coe_toRingHom, ← hQ r, map_mul, map_mul, map_pow, map_pow, map_neg, map_one, hY_mod2]
  have hm1 : (-1 : PowerSeries (ZMod 2)) = 1 := by
    ext m
    rw [map_neg, PowerSeries.coeff_one]
    split_ifs <;> decide
  rw [hm1, one_pow, one_mul]

end NicolasSerreModEq

theorem OMA.solution :
    OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1.H1 :=
  NicolasSerreModEq.modular_equation_mod2

