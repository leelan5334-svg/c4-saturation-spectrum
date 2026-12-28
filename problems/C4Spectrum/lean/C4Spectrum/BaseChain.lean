import C4Spectrum.Run
import C4Spectrum.TwentyThree
import C4Spectrum.Low

/-! Start at order 3393. All special transitions involve fields of order
at most 23 and are checked separately in the kernel. -/
namespace C4Spectrum
open Polarity Polarity.Frame

def Through (n : ℕ) (a : ℤ) : Prop :=
  ∀ m : ℕ, (3*n-5)/2 ≤ m → Q n m ≤ a → Realizes n m

namespace Through
variable {n q s b t : ℕ} {a : ℤ}

theorem low (hn : 3393 ≤ n) : Through n 3387 := by
  intro m hl hu
  unfold Q at hu
  exact low_range (by omega) hl (by omega)

theorem block {K : Type} [Field K] [Fintype K] (h : Through n a)
    (ha : Available K s b t) (hc : Fintype.card K = q) (hb : 0 < b*t)
    (hn : s*(q+1)+2 ≤ n) (link : foot q s b t ≤ a+1) : Through n (peak q s) := by
  subst q
  intro m hl hu
  by_cases he : Q n m ≤ a
  · exact h m hl he
  exact available_window ha hb (by omega) (by omega) hu (by omega)

theorem simple (h : Through n a) (hp : IsPrimePow q)
    (hs : s ≤ q) (hl : q+7+2*(b+2) ≤ 2*s) (hb : 1 ≤ b) (ht : 2*t < q) (hp' : 0 < b*t)
    (hn : s*(q+1)+2 ≤ n) (link : foot q s b t ≤ a+1) : Through n (peak q s) := by
  obtain ⟨K,inst,ft,hc⟩ := prime_field hp
  apply h.block (K := K) _ hc hp' hn link
  exact plain (by omega) (by omega) hb (by omega)

theorem run (h : Through n a) (hp : IsPrimePow q) (hq : 17 ≤ q)
    (hn : q*(q+1)+2 ≤ n) (link : entry q ≤ a+1) : Through n (peak q q) := by
  intro m hl hu
  by_cases he : Q n m ≤ a
  · exact h m hl he
  exact plain_run hp hq (by unfold start; omega) le_rfl (by omega) (by omega) hu (by omega)

theorem base (hn : 3393 ≤ n) : Through n (peak 53 53) := by
  have h₁ := (low hn).simple (q := 16) (s := 16) (b := 2) (t := 7)
    ((isPrimePow_nat_iff 16).mpr ⟨2,4,by norm_num,by decide,by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by decide)
  have h₂ := h₁.simple (q := 17) (s := 16) (b := 2) (t := 8)
    (show Nat.Prime 17 by norm_num).isPrimePow
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by decide)
  have h₃ := h₂.run (show Nat.Prime 17 by norm_num).isPrimePow
    (by decide) (by omega) (by decide)
  have h₄ := h₃.simple (q := 19) (s := 17) (b := 2) (t := 9)
    (show Nat.Prime 19 by norm_num).isPrimePow
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by decide)
  have h₅ := h₄.run (show Nat.Prime 19 by norm_num).isPrimePow
    (by decide) (by omega) (by decide)
  let _ : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have h₆ := h₅.block Small.frame23 (ZMod.card 23) (by decide) (by omega) (by decide)
  have h₇ := h₆.block Small.frame23b (ZMod.card 23) (by decide) (by omega) (by decide)
  have h₈ := h₇.run (show Nat.Prime 23 by norm_num).isPrimePow
    (by decide) (by omega) (by decide)
  have h₉ := h₈.run ((isPrimePow_nat_iff 27).mpr ⟨3,3,by norm_num,by decide,by decide⟩)
    (by decide) (by omega) (by decide)
  have h₁₀ := h₉.run (show Nat.Prime 31 by norm_num).isPrimePow
    (by decide) (by omega) (by decide)
  have h₁₁ := h₁₀.run (show Nat.Prime 37 by norm_num).isPrimePow
    (by decide) (by omega) (by decide)
  have h₁₂ := h₁₁.run (show Nat.Prime 47 by norm_num).isPrimePow
    (by decide) (by omega) (by decide)
  exact h₁₂.run (show Nat.Prime 53 by norm_num).isPrimePow
    (by decide) (by omega) (by decide)

end Through
end C4Spectrum
