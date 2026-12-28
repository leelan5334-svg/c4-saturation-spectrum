import C4Spectrum.Run
import Mathlib.NumberTheory.Bertrand

/-! A compact chain below the four-colour threshold and Bertrand above it.
No asymptotic statement on prime gaps enters the finite results. -/
namespace C4Spectrum
namespace Scale
open Finset
variable {p q : ℕ}

theorem high (hq : 64 ≤ q) (hp : p < q) (h : 3*q ≤ 4*p) :
    2*(q:ℤ)^3 ≤ 5*peak p p := by
  have h₁ := Nat.pow_le_pow_left h 3
  have h₂ := Nat.pow_le_pow_left hp.le 2
  have hh := Nat.mul_le_mul_right (q^2) hq
  have hh' := Nat.mul_le_mul_right q hq
  zify at hp hq h₁ h₂ hh hh'
  unfold peak
  linarith

theorem high_half (hq : 64 ≤ q) (hp : p < q) (h : q ≤ 2*p) :
    (q:ℤ)^3 ≤ 10*peak p p := by
  have h₁ := Nat.pow_le_pow_left h 3
  have h₂ := Nat.pow_le_pow_left hp.le 2
  have hh := Nat.mul_le_mul_right (q^2) hq
  have hh' := Nat.mul_le_mul_right q hq
  zify at hp hq h₁ h₂ hh hh'
  unfold peak
  linarith

theorem low (hq : 64 ≤ q) : 5*entry q ≤ 2*(q:ℤ)^3 := by
  have h₁ : 2*(start q:ℤ) ≤ q+18 := by unfold start; omega
  have h₂ : (q:ℤ) ≤ 2*(start q:ℤ)-4 := by unfold start; omega
  have h₃ : (q:ℤ)-2 ≤ 2*(((q-1)/2:ℕ):ℤ) := by omega
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2)
    (show (0:ℤ) ≤ q by omega)
  have ht := mul_le_mul h₂ h₃ (by omega) (by omega)
  have h₄ := mul_nonneg (show (0:ℤ) ≤ (q:ℤ)-64 by omega) (sq_nonneg (q:ℤ))
  have h₅ := mul_nonneg (show (0:ℤ) ≤ (q:ℤ)-64 by omega) (show (0:ℤ) ≤ q by omega)
  have h₆ : (0:ℤ) ≤ ((q:ℤ)+1)*start q := by positivity
  unfold entry foot peak
  simp only [Nat.cast_ofNat]
  linarith

theorem low_quarter (hq : 65537 ≤ q) : 10*narrow q ≤ (q:ℤ)^3 := by
  let s := q/4+12
  have hs : 10*(s:ℤ) ≤ 3*(q:ℤ) := by unfold s; omega
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2)
    (show (0:ℤ) ≤ q by omega)
  have h₁ : (0:ℤ) ≤ (2*(s:ℤ)-8-1)*8*((q/4:ℕ):ℤ) :=
    mul_nonneg (mul_nonneg (by unfold s; omega) (by norm_num)) (by positivity)
  have h₂ : (0:ℤ) ≤ ((q:ℤ)+1)*s := by positivity
  have h₃ : (0:ℤ) ≤ (q:ℤ)^3 := by positivity
  change 10*foot q s 8 (q/4) ≤ _
  unfold foot peak
  simp only [Nat.cast_ofNat]
  linarith

theorem pow64 : IsPrimePow 64 := (isPrimePow_nat_iff 64).mpr
  ⟨2,6,by norm_num,by decide,by decide⟩

theorem step_small (hq : 64 < q) (hu : q < 65537) :
    ∃ p, IsPrimePow p ∧ 64 ≤ p ∧ p < q ∧ 3*q ≤ 4*p := by
  by_cases h0 : q ≤ 83
  · exact ⟨64,pow64,by omega,by omega,by omega⟩
  by_cases h1 : q ≤ 109
  · exact ⟨83,(show Nat.Prime 83 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h2 : q ≤ 139
  · exact ⟨109,(show Nat.Prime 109 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h3 : q ≤ 181
  · exact ⟨139,(show Nat.Prime 139 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h4 : q ≤ 241
  · exact ⟨181,(show Nat.Prime 181 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h5 : q ≤ 317
  · exact ⟨241,(show Nat.Prime 241 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h6 : q ≤ 421
  · exact ⟨317,(show Nat.Prime 317 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h7 : q ≤ 557
  · exact ⟨421,(show Nat.Prime 421 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h8 : q ≤ 739
  · exact ⟨557,(show Nat.Prime 557 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h9 : q ≤ 983
  · exact ⟨739,(show Nat.Prime 739 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h10 : q ≤ 1307
  · exact ⟨983,(show Nat.Prime 983 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h11 : q ≤ 1741
  · exact ⟨1307,(show Nat.Prime 1307 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h12 : q ≤ 2311
  · exact ⟨1741,(show Nat.Prime 1741 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h13 : q ≤ 3079
  · exact ⟨2311,(show Nat.Prime 2311 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h14 : q ≤ 4099
  · exact ⟨3079,(show Nat.Prime 3079 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h15 : q ≤ 5449
  · exact ⟨4099,(show Nat.Prime 4099 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h16 : q ≤ 7253
  · exact ⟨5449,(show Nat.Prime 5449 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h17 : q ≤ 9661
  · exact ⟨7253,(show Nat.Prime 7253 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h18 : q ≤ 12853
  · exact ⟨9661,(show Nat.Prime 9661 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h19 : q ≤ 17137
  · exact ⟨12853,(show Nat.Prime 12853 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h20 : q ≤ 22817
  · exact ⟨17137,(show Nat.Prime 17137 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h21 : q ≤ 30403
  · exact ⟨22817,(show Nat.Prime 22817 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h22 : q ≤ 40531
  · exact ⟨30403,(show Nat.Prime 30403 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  by_cases h23 : q ≤ 54037
  · exact ⟨40531,(show Nat.Prime 40531 by norm_num).isPrimePow,by omega,by omega,by omega⟩
  exact ⟨54037,(show Nat.Prime 54037 by norm_num).isPrimePow,by omega,by omega,by omega⟩

theorem step_large (hq : 65537 ≤ q) :
    ∃ p, IsPrimePow p ∧ 64 ≤ p ∧ p < q ∧ q ≤ 2*p := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (q/2) (by omega)
  refine ⟨p,hp.isPrimePow,by omega,?_,by omega⟩
  have he := hp.eq_two_or_odd.resolve_left (by omega)
  omega

end Scale
end C4Spectrum
