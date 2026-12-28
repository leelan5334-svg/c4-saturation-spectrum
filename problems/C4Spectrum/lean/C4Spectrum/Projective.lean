import C4Spectrum.Staircase
import C4Spectrum.EndCap

/-! Consequences at and above projective orders. -/
namespace C4Spectrum
open Finset SimpleGraph Polarity Polarity.Frame
open scoped Classical
noncomputable section
variable {q n m h r : ℕ}

theorem normalized_projective (q : ℕ) :
    Q (q^2+q+1) (q*(q+1)^2/2) ≤ peak q q := by
  have ht : 2*(q*(q+1)^2/2) ≤ q*(q+1)^2 := by omega
  zify at ht
  unfold Q peak
  push_cast
  linarith

/-- At the projective order itself all but at most q−3 integers between
the minimum and the polarity size are achieved. -/
theorem projective (hp : IsPrimePow q) (hq : 59 ≤ q)
    (hl : (3*(q^2+q+1)-5)/2 ≤ m)
    (hu : m ≤ q*(q+1)^2/2-q+2 ∨ m = q*(q+1)^2/2) :
    Realizes (q^2+q+1) m := by
  rcases hu with hu|rfl
  · by_cases hc : m+q ≤ q*(q+1)^2/2
    · have hs : Q (q^2+q+1) m ≤ peak q q - 2*(q:ℤ) := by
        have he := normalized_projective q
        unfold Q at *
        omega
      apply flexible hp (by omega) (by nlinarith) (by omega) (s := q)
        (by unfold start; omega) le_rfl (by nlinarith) hl (by omega)
      omega
    · have hq' : q ≤ q*(q+1)^2/2 := by
        have := Nat.mul_le_mul_left q (show 2 ≤ (q+1)^2 by nlinarith)
        omega
      obtain ⟨K,inst,ft,rfl⟩ := prime_field hp
      exact last_pair (by omega : 4 ≤ Fintype.card K) (by omega) (by omega)
  · obtain ⟨K,inst,ft,rfl⟩ := prime_field hp
    simpa using baseline (K := K) (h := 0) (by omega) (by omega)

/-- A single free graph on h vertices certifies the entire interval,
starting at the sharp minimum. -/
theorem expanded {V : Type} [Fintype V] {G : SimpleGraph V}
    (hp : IsPrimePow q) (hq : 64 ≤ q) (hh : 1 ≤ h) (hh' : h ≤ q)
    (hv : Fintype.card V = h) (hf : Free G)
    (hl : (3*(q^2+q+1+h)-5)/2 ≤ m)
    (hu : m ≤ q*(q+1)^2/2 + 2*h + Nat.card G.edgeSet) :
    Realizes (q^2+q+1+h) m := by
  by_cases he : q*(q+1)^2/2 + 2*h - q ≤ m
  · exact two_sided hp hq hh hh' hv hf he hu
  · have hs : Q (q^2+q+1+h) m ≤ peak q q := by
      have ht := normalized_projective q
      unfold Q at *
      omega
    apply flexible hp (by omega) (by nlinarith) (by omega) (s := q)
      (by unfold start; omega) le_rfl (by nlinarith) hl hs
    intro e
    exfalso
    nlinarith

theorem expanded_spectrum (hp : IsPrimePow q) (hq : 64 ≤ q) (hh : 1 ≤ h) (hh' : h ≤ q)
    (hr : Realizes h r) (hl : (3*(q^2+q+1+h)-5)/2 ≤ m)
    (hu : m ≤ q*(q+1)^2/2 + 2*h + r) : Realizes (q^2+q+1+h) m := by
  obtain ⟨V,inst,G,hv,rfl,hf,_⟩ := hr
  exact expanded hp hq hh hh' hv hf hl hu

theorem seed_polarity (hp : IsPrimePow q) (hq : 3 ≤ q) :
    Realizes (q^2+q+1) (q*(q+1)^2/2) := by
  obtain ⟨K,inst,ft,rfl⟩ := prime_field hp
  simpa using baseline (K := K) (h := 0) hq (by omega)

theorem explicit_4161 (hl : 6239 ≤ m) (hu : m ≤ 135138 ∨ m = 135200) :
    Realizes 4161 m :=
  projective (q := 64) ((isPrimePow_nat_iff 64).mpr ⟨2,6,by norm_num,by decide,by decide⟩)
    (by decide) hl hu

theorem explicit_4218 (hl : 6324 ≤ m) (hu : m ≤ 135538) : Realizes 4218 m := by
  have ht : Realizes 57 224 :=
    seed_polarity (q := 7) (show Nat.Prime 7 by norm_num).isPrimePow (by decide)
  exact expanded_spectrum (q := 64) ((isPrimePow_nat_iff 64).mpr
    ⟨2,6,by norm_num,by decide,by decide⟩) (by decide) (by decide) (by decide) ht hl hu

end
end C4Spectrum
