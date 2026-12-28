import C4Spectrum.SelectFrame

/-! Fourteen consecutive residues already suffice in the one small field
where the generic half-field estimate would leave a gap. -/
namespace C4Spectrum.Small
open Finset Polarity Polarity.Frame

local instance prim : Fact (Nat.Prime 23) := ⟨by norm_num⟩

def E : Finset (ZMod 23) := (Icc (2:ℕ) 15).image (fun i : ℕ => (i:ZMod 23))

theorem count : E.card = 14 := by decide +kernel
theorem clean : ∀ i ∈ E, i ≠ 0 ∧ i ≠ 1 := by decide +kernel

private def Row (a : ZMod 23) := ∀ b h : ZMod 23, h ≠ 0 → ∃ c ∈ E, ∃ d ∈ E,
  c ≠ a ∧ d ≠ b ∧ c ≠ d ∧ (c-b)*(d-a)=h

-- Check one row at a time to keep peak memory bounded.
set_option maxHeartbeats 2000000
private theorem r0 : Row 0 := by unfold Row; decide +kernel
private theorem r1 : Row 1 := by unfold Row; decide +kernel
private theorem r2 : Row 2 := by unfold Row; decide +kernel
private theorem r3 : Row 3 := by unfold Row; decide +kernel
private theorem r4 : Row 4 := by unfold Row; decide +kernel
private theorem r5 : Row 5 := by unfold Row; decide +kernel
private theorem r6 : Row 6 := by unfold Row; decide +kernel
private theorem r7 : Row 7 := by unfold Row; decide +kernel
private theorem r8 : Row 8 := by unfold Row; decide +kernel
private theorem r9 : Row 9 := by unfold Row; decide +kernel
private theorem r10 : Row 10 := by unfold Row; decide +kernel
private theorem r11 : Row 11 := by unfold Row; decide +kernel
private theorem r12 : Row 12 := by unfold Row; decide +kernel
private theorem r13 : Row 13 := by unfold Row; decide +kernel
private theorem r14 : Row 14 := by unfold Row; decide +kernel
private theorem r15 : Row 15 := by unfold Row; decide +kernel
private theorem r16 : Row 16 := by unfold Row; decide +kernel
private theorem r17 : Row 17 := by unfold Row; decide +kernel
private theorem r18 : Row 18 := by unfold Row; decide +kernel
private theorem r19 : Row 19 := by unfold Row; decide +kernel
private theorem r20 : Row 20 := by unfold Row; decide +kernel
private theorem r21 : Row 21 := by unfold Row; decide +kernel
private theorem r22 : Row 22 := by unfold Row; decide +kernel

theorem cover23 : Covers E := by
  intro a
  change Row a
  fin_cases a
  · exact r0
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  · exact r5
  · exact r6
  · exact r7
  · exact r8
  · exact r9
  · exact r10
  · exact r11
  · exact r12
  · exact r13
  · exact r14
  · exact r15
  · exact r16
  · exact r17
  · exact r18
  · exact r19
  · exact r20
  · exact r21
  · exact r22

theorem frame23 : Available (ZMod 23) 18 2 11 := by
  apply from_cover cover23 clean
  · rw [count]
  all_goals norm_num [ZMod.card]

theorem frame23b : Available (ZMod 23) 19 3 11 := by
  apply from_cover cover23 clean
  · rw [count]
  all_goals norm_num [ZMod.card]

end C4Spectrum.Small
