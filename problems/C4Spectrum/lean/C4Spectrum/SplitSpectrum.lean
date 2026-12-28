import C4Spectrum.SplitFringe

/-! Exact saturation spectrum in the class of hub replacements.
Here g counts the excess over q(q+1)²/2, not over the graph minus
the hub. -/
namespace C4Spectrum.Replace
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] {h g : ℕ}

/-- This minimum requires only q ≥ h. -/
theorem split_minimum (hq : 4 ≤ Fintype.card K) (hh : h ≤ Fintype.card K) :
    IsLeast {g | SplitAt K h g} ((3*h+1)/2) := by
  exact ⟨Fringe.interval hq hh (by omega) (by omega),fun _ hg => by
    have := SplitAt.lower hg hh
    omega⟩

/-- The two counting constraints, together with the minimum, give
the whole spectrum of saturated splits once q ≥ (h+1)(h+6)/6 rounded down. -/
theorem split_spectrum (hq : 4 ≤ Fintype.card K)
    (hw : threshold h ≤ Fintype.card K) :
    SplitAt K h g ↔ (3*h+1)/2 ≤ g ∧ g ≤ optimum (Fintype.card K) h := by
  have hh := large_enough hw
  constructor
  · intro hs
    have := hs.lower (by omega)
    exact ⟨by omega,hs.upper⟩
  · rintro ⟨hl,hu⟩
    by_cases hg : g ≤ 2*h
    · exact Fringe.interval hq (by omega) (by omega) hg
    by_cases he : h = 0
    · simp [he,optimum] at hu
      omega
    exact (split_band_iff hq (by omega) hw (by omega)).mpr hu

/-- State the same result directly for total edge counts, allowing
all natural m, including those below the original polarity count. -/
theorem full_split_spectrum {m : ℕ} (hq : 4 ≤ Fintype.card K)
    (hw : threshold h ≤ Fintype.card K) :
    (∃ (I : Type) (_ : Fintype I) (H : SimpleGraph I) (B : I → K → Prop),
      Fintype.card I = h+1 ∧ Free (total H B) ∧ Lift.Full (total H B) ∧
      Nat.card (total H B).edgeSet = m) ↔
      Fintype.card K*(Fintype.card K+1)^2/2 + (3*h+1)/2 ≤ m ∧
      m ≤ Fintype.card K*(Fintype.card K+1)^2/2 + optimum (Fintype.card K) h := by
  let E := Fintype.card K*(Fintype.card K+1)^2/2
  constructor
  · rintro ⟨I,ft,H,B,hc,hf,hm,he⟩
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    have ht := Floor.floor_bound (Minimum.paths hf hm) i (by have := large_enough hw; omega)
    have hl := total_size H B
    have h₁ : E ≤ m := by unfold E; omega
    have hh : SplitAt K h (m-E) := ⟨I,ft,H,B,hc,hf,hm,he.trans (Nat.add_sub_of_le h₁).symm⟩
    have hb := (split_spectrum hq hw).mp hh
    unfold E at *
    omega
  · rintro ⟨hl,hu⟩
    have hb : SplitAt K h (m-E) := (split_spectrum hq hw).mpr (by unfold E; omega)
    obtain ⟨I,ft,H,B,hc,hf,hm,he⟩ := hb
    exact ⟨I,ft,H,B,hc,hf,hm,he.trans (Nat.add_sub_of_le (by omega))⟩

theorem split_4177 (hk : Fintype.card K = 64) :
    SplitAt K 16 g ↔ 24 ≤ g ∧ g ≤ 108 := by
  rw [split_spectrum (by omega) (by rw [hk]; decide),hk]
  rfl

end
end C4Spectrum.Replace
