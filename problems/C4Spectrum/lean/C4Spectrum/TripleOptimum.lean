import C4Spectrum.TriangleBand

/-! The first two bounds of the incidence count are attained throughout
the range q ≥ floor((h+1)(h+6)/6). Every lower target down to 2h is
attained as well, with the old graph off the hub held fixed. -/
namespace C4Spectrum
open SimpleGraph Replace
open scoped Classical
noncomputable section

namespace Replace

def optimum (q h : ℕ) := min ((h+1)^2/2) (((h+1)^2+(h+1)+2*q)/4)
def threshold (h : ℕ) := ((h+1)^2+5*(h+1))/6

variable {K : Type} [Field K] [Fintype K] {h g : ℕ}

theorem SplitAt.upper (hs : SplitAt K h g) : g ≤ optimum (Fintype.card K) h := by
  obtain ⟨I,inst,H,B,hc,hf,_,he⟩ := hs
  have h₁ := split_bound hf
  have h₂ := second_bound hf
  rw [hc,he] at h₁ h₂
  unfold optimum
  omega

theorem large_enough {q : ℕ} (hw : threshold h ≤ q) : h+1 ≤ q := by
  unfold threshold at hw
  have he : (h+1)^2 = h^2+2*h+1 := by ring
  omega

theorem above_base {q : ℕ} (hq : 4 ≤ q) (h : ℕ) : 2*h ≤ optimum q h := by
  have h₁ : 4*h ≤ (h+1)^2 := by nlinarith [Triple.twice h]
  have h₂ : 8*h ≤ (h+1)^2+(h+1)+2*q := by
    zify at hq ⊢
    nlinarith [sq_nonneg ((h:ℤ)-3)]
  unfold optimum
  omega

theorem split_band_iff (hq : 4 ≤ Fintype.card K) (hh : 1 ≤ h)
    (hw : threshold h ≤ Fintype.card K) (hl : 2*h ≤ g) :
    SplitAt K h g ↔ g ≤ optimum (Fintype.card K) h := by
  refine ⟨SplitAt.upper,fun hu => ?_⟩
  unfold optimum at hu
  exact Triple.band hq hh hw hl (by omega) (by omega)

theorem split_maximum (hq : 4 ≤ Fintype.card K) (hh : 1 ≤ h)
    (hw : threshold h ≤ Fintype.card K) :
    IsGreatest {g | SplitAt K h g} (optimum (Fintype.card K) h) := by
  exact ⟨(split_band_iff hq hh hw (above_base hq h)).mpr le_rfl,
    fun _ hg => SplitAt.upper hg⟩

end Replace

variable {q h m : ℕ}

theorem triple_interval (hp : IsPrimePow q) (hq : 59 ≤ q)
    (hh : 1 ≤ h) (hw : threshold h ≤ q) (hl : (3*(q^2+q+1+h)-5)/2 ≤ m)
    (hu : m ≤ q*(q+1)^2/2 + optimum q h) : Realizes (q^2+q+1+h) m := by
  by_cases he : q*(q+1)^2/2+2*h ≤ m
  · obtain ⟨K,inst,ft,rfl⟩ := prime_field hp
    have hr := ((split_band_iff (K := K) (g := m-Fintype.card K*(Fintype.card K+1)^2/2)
      (by omega) hh hw (by omega)).mpr (by omega)).realizes
    rwa [Nat.add_sub_of_le (by omega : Fintype.card K*(Fintype.card K+1)^2/2 ≤ m)] at hr
  have hk := large_enough hw
  have ht : 2*h ≤ (h+1)^2/2 := by
    have : 4*h ≤ (h+1)^2 := by nlinarith [Triple.twice h]
    omega
  by_cases hb : q*(q+1)^2/2+2*h-q ≤ m
  · exact lower_band hp (by omega) hh (by omega) hb (by omega)
  exact sharp_interval hp hq hh (by omega) hl (by omega) (by omega)

theorem explicit_4177 (hl : 6263 ≤ m) (hu : m ≤ 135308) : Realizes 4177 m :=
  triple_interval (q := 64) (h := 16)
    ((isPrimePow_nat_iff _).mpr ⟨2,6,by norm_num,by decide,by decide⟩)
    (by decide) (by decide) (by decide) hl hu

end
end C4Spectrum
