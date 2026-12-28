import C4Spectrum.BaseChain
import C4Spectrum.Scale

/-! The finite initial interval for every order at least 3393. The field
size can be any qualifying prime power, not necessarily a prime. -/
namespace C4Spectrum
open Finset
open scoped Classical
noncomputable section

def floorQ (q : ℕ) := if 65537 ≤ q then narrow q else entry q

variable {q n m s : ℕ}

theorem run_from (hp : IsPrimePow q) (hq : 53 ≤ q) (hs : start q ≤ s) (hs' : s ≤ q)
    (hn : s*(q+1)+1 ≤ n) (lower : Through n (floorQ q))
    (hl : (3*n-5)/2 ≤ m) (hu : Q n m ≤ peak q s)
    (h₁ : n = s*(q+1)+1 → Q n m ≤ peak q s - 2*(s:ℤ) + 1) : Realizes n m := by
  by_cases he : Q n m ≤ floorQ q
  · exact lower m hl he
  have hh := (lt_of_not_ge he).le
  unfold floorQ at hh
  split at hh
  · exact sparse_run hp (by omega) (by unfold start at hs; omega) hs' hn hh hu h₁
  · exact plain_run hp (by omega) hs hs' hn hh hu h₁

theorem prev_field (hq : 64 < q) :
    ∃ p, IsPrimePow p ∧ 64 ≤ p ∧ p < q ∧ floorQ q ≤ peak p p := by
  unfold floorQ
  split
  · rename_i h
    obtain ⟨p,hp,hl,hu,hr⟩ := Scale.step_large h
    have h₁ := Scale.high_half hq.le hu hr
    have h₂ := Scale.low_quarter h
    exact ⟨p,hp,hl,hu,by omega⟩
  · obtain ⟨p,hp,hl,hu,hr⟩ := Scale.step_small hq (by omega)
    have h₁ := Scale.high hq.le hu hr
    have h₂ := Scale.low hq.le
    exact ⟨p,hp,hl,hu,by omega⟩

theorem small_floor (hl : 53 ≤ q) (hu : q ≤ 64) : floorQ q ≤ peak 53 53 := by
  have hs : start q ≤ 41 := by unfold start; omega
  have h := Nat.mul_le_mul hu (Nat.pow_le_pow_left hs 2)
  zify at h
  have he : 0 ≤ (2*(start q:ℤ) - 3 - 1)*3*(((q-1)/2:ℕ):ℤ) :=
    mul_nonneg (mul_nonneg (by unfold start; omega) (by norm_num)) (by positivity)
  rw [floorQ,ite_eq_right (by omega)]
  unfold entry foot peak
  simp only [Nat.cast_ofNat]
  linarith [show (0:ℤ) ≤ ((q:ℤ)+1)*start q by positivity]

theorem earlier (hn : 3393 ≤ n) (hq : 53 ≤ q) (hn' : q^2 ≤ n) :
    Through n (floorQ q) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases h : q ≤ 64
    · exact fun m hl hu => Through.base hn m hl (hu.trans (small_floor hq h))
    obtain ⟨p,hp,h₁,h₂,he⟩ := prev_field (by omega : 64 < q)
    have hp' := Nat.pow_le_pow_left (show p+1 ≤ q by omega) 2
    have hc : p*(p+1)+2 ≤ n := by nlinarith
    have prev := ih p h₂ (by omega) (by nlinarith)
    intro m hl hu
    exact run_from hp (by omega) (by unfold start; omega) le_rfl (by omega)
      prev hl (hu.trans he) (by omega)

/-- A field-specific form, also allowing partial column counts. -/
theorem flexible (hp : IsPrimePow q) (hq : 53 ≤ q) (hn : 3393 ≤ n) (hn' : q^2 ≤ n)
    (hs : start q ≤ s) (hs' : s ≤ q) (hsize : s*(q+1)+1 ≤ n)
    (hl : (3*n-5)/2 ≤ m) (hu : Q n m ≤ peak q s)
    (h₁ : n = s*(q+1)+1 → Q n m ≤ peak q s - 2*(s:ℤ) + 1) : Realizes n m :=
  run_from hp hq hs hs' hsize (earlier hn hq hn') hl hu h₁

theorem square_range (hp : IsPrimePow q) (hq : 53 ≤ q) (hn : 3393 ≤ n) (hn' : q^2 ≤ n)
    (hl : (3*n-5)/2 ≤ m) (hu : Q n m ≤ (q:ℤ)^3-3*(q:ℤ)^2-2*(q:ℤ)+4) :
    Realizes n m := by
  have hq' : ((q-1:ℕ):ℤ) = (q:ℤ)-1 := by omega
  have he : peak q (q-1) = (q:ℤ)^3-3*(q:ℤ)^2+1 := by unfold peak; rw [hq']; ring
  apply flexible hp hq hn hn' (s := q-1) (by unfold start; omega) (by omega)
  · have hs : (q-1)*(q+1)+1 = q^2 := by
      rw [Nat.sub_mul,one_mul]
      have h : q*(q+1) = q^2+q := by ring
      have h₂ : 1 ≤ q^2 := by nlinarith
      omega
    rwa [hs]
  · exact hl
  · rw [he]; omega
  · rw [he]; omega

def power (n : ℕ) := Nat.findGreatest IsPrimePow (Nat.sqrt n)

theorem largest_power (hn : 3393 ≤ n) :
    IsPrimePow (power n) ∧ 53 ≤ power n ∧ (power n)^2 ≤ n ∧
      ∀ q : ℕ, IsPrimePow q → q^2 ≤ n → q ≤ power n := by
  have hp : IsPrimePow 53 := (show Nat.Prime 53 by norm_num).isPrimePow
  have hs := Nat.le_sqrt'.mpr (show 53^2 ≤ n by omega)
  exact ⟨Nat.findGreatest_spec hs hp,Nat.le_findGreatest hs hp,
    Nat.le_sqrt'.mp (Nat.findGreatest_le _),fun _ h h' => Nat.le_findGreatest (Nat.le_sqrt'.mpr h') h⟩

def raised (n : ℕ) := (3*(n-1) + power n ^ 3 + 4 - 3*power n ^ 2 - 2*power n)/2

/-- A gapless initial interval, with a threshold of 3393 and the largest
prime power at most the square root of n. -/
theorem raised_interval (hn : 3393 ≤ n) (hl : (3*n-5)/2 ≤ m) (hu : m ≤ raised n) :
    Realizes n m := by
  obtain ⟨hp,hq,hs,_⟩ := largest_power hn
  apply square_range hp hq hn hs hl
  unfold Q
  unfold raised at hu
  simp only [← Nat.cast_pow]
  omega

end
end C4Spectrum
