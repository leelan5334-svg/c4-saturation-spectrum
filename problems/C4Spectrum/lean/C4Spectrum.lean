import C4Spectrum.Low
import C4Spectrum.Bridge
import C4Spectrum.Upper
import C4Spectrum.Filled
import C4Spectrum.Minimum
import C4Spectrum.Below
import C4Spectrum.Pencil
import C4Spectrum.SharpSplit
import C4Spectrum.SplitSpectrum

/-! The spectrum of C₄-saturated graphs contains a long initial interval.
The strongest forms are raised_interval, projective, below, expanded,
successive, triple_interval, Replace.full_split_spectrum and pencil_interval. The two earlier prime-only theorems are preserved below.
The prime number theorem is only needed to interpret the endpoint asymptotically. -/

namespace C4Spectrum

def P (n : ℕ) : ℕ := Nat.findGreatest Nat.Prime (Nat.sqrt n)

def bottom (n : ℕ) : ℕ := (3*n-5)/2
def top (n : ℕ) : ℕ := (3*(n-1) + P n ^ 3 - 5 * P n ^ 2)/2

theorem largest_prime {n : ℕ} (hn : 65537^2 ≤ n) :
    (P n).Prime ∧ P n ^ 2 ≤ n ∧ (∀ q : ℕ, q.Prime → q^2 ≤ n → q ≤ P n) := by
  have hr := Nat.le_sqrt'.mpr hn
  refine ⟨Nat.findGreatest_spec hr prime_65537,
    Nat.le_sqrt'.mp (Nat.findGreatest_le _),fun q hq hq' => ?_⟩
  exact Nat.le_findGreatest (Nat.le_sqrt'.mpr hq') hq

/-- The earlier prime-only threshold from the four-colour counting argument. -/
theorem initial_interval {n m : ℕ} (hn : 65537^3+84 ≤ 12*n)
    (hl : bottom n ≤ m) (hu : m ≤ top n) : Realizes n m := by
  have h₀ : 65537^2 ≤ n := by norm_num at hn ⊢; omega
  obtain ⟨hp',hs,hm⟩ := largest_prime h₀
  have hp := hm 65537 prime_65537 h₀
  unfold bottom at hl
  unfold top at hu
  by_cases h : m ≤ 2*n-5
  · exact low_range (by omega) hl h
  · exact above_linear hp hp' hs hn (by omega) (by omega)

/-- Original finite theorem, superseded by raised_interval. -/
theorem main {n m : ℕ} (hn : 65537^3 ≤ n)
    (hl : (3*n-5)/2 ≤ m)
    (hu : m ≤ (3*(n-1)+P n ^ 3 - 5*P n ^ 2)/2) : Realizes n m := by
  apply initial_interval _ hl hu
  norm_num at hn ⊢
  omega

end C4Spectrum
