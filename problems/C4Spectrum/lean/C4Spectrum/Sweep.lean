import C4Spectrum.FrameRoot

/-! Each successive hole shifts the normalized upper endpoint by at most
2q. As all admissible targets have the same parity, the windows join. -/
namespace C4Spectrum
open Finset SimpleGraph
open scoped Classical
noncomputable section

def peak (q s : ℕ) : ℤ := (q:ℤ)*s^2 - ((q:ℤ)+1)*s - q
def foot (q s b t : ℕ) : ℤ :=
  peak q s - q + 2 - (2*(s:ℤ) - b - 1)*b*t

namespace Polarity.Frame
variable {K : Type} [Field K] [Fintype K] {f : Frame K} {R : Finset (K × K)}
variable {n m : ℕ}

theorem level_eq (n : ℕ) (h : R ⊆ f.holes) :
    f.level n R = peak (Fintype.card K) f.C.card + (Fintype.card K:ℤ) - loopsIn f.C + 1
      + ((f.spare n R % 2 : ℕ) : ℤ) - (2*(f.C.card:ℤ)-1)*R.card + edges R R := by
  have hr := reduced h
  have hc := complete_weight f.C
  zify at hr hc
  unfold level peak body
  push_cast
  linear_combination hr + hc

theorem level_step (n : ℕ) {x : K × K} (hx : x ∉ R) (h : insert x R ⊆ f.holes) :
    f.level n R ≤ f.level n (insert x R) + 2*(Fintype.card K:ℤ) := by
  have hs := (insert_subset_iff.mp h).2
  rw [level_eq n hs,level_eq n h,card_insert_of_notMem hx,induced_step hx]
  have hc := card_le_univ f.C
  zify at hc
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  have hp : ((f.spare n R % 2 : ℕ) : ℤ) ≤ 1 := by omega
  have hh : (0:ℤ) ≤ ((∑ y ∈ R, bit (Link x y) : ℕ) : ℤ) := by positivity
  linarith [show (0:ℤ) ≤ ((f.spare n (insert x R) % 2 : ℕ) : ℤ) by positivity]

theorem last (f : Frame K) (n : ℕ) :
    f.level n f.holes - 2*(Fintype.card K:ℤ) ≤
      foot (Fintype.card K) f.C.card f.B.card f.T.card := by
  rw [level_eq n (subset_refl _)]
  have hh := induced_le (f := f) (R := f.holes) (subset_refl _)
  have hs : f.holes.card = f.B.card*f.T.card := card_product _ _
  rw [hs] at hh ⊢
  zify at hh
  unfold foot
  simp only [Nat.cast_mul]
  have hp : ((f.spare n f.holes % 2 : ℕ) : ℤ) ≤ 1 := by omega
  linarith [show (0:ℤ) ≤ loopsIn f.C by positivity]

theorem sweep {A : Finset (K × K)} (ha : A ⊆ f.holes)
    (hn : f.body+2 ≤ n+A.card)
    (hl : foot (Fintype.card K) f.C.card f.B.card f.T.card ≤ Q n m)
    (hu : Q n m < f.level n A) : Realizes n m := by
  let S := f.holes.powerset.filter fun R => A ⊆ R ∧ f.level n R - 2*(Fintype.card K:ℤ) ≤ Q n m
  have hex : S.Nonempty := ⟨f.holes,mem_filter.mpr
    ⟨mem_powerset.mpr (subset_refl _),ha,(f.last n).trans hl⟩⟩
  obtain ⟨R,hR,hmin⟩ := exists_min_image S Finset.card hex
  obtain ⟨hs,hA,h₁⟩ := mem_filter.mp hR
  have hr := mem_powerset.mp hs
  have hc := card_le_card hA
  apply window hr (by omega) h₁
  by_cases he : R = A
  · rwa [he]
  obtain ⟨x,hx,hx'⟩ := not_subset.mp (show ¬R ⊆ A from fun h => he (Subset.antisymm h hA))
  have hl' : Q n m < f.level n (R.erase x) - 2*(Fintype.card K:ℤ) := by
    apply lt_of_not_ge
    intro h
    have hm : R.erase x ∈ S := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hr),subset_erase.mpr ⟨hA,hx'⟩,h⟩
    exact (card_erase_lt_of_mem hx).not_ge (hmin _ hm)
  have ht := level_step (f := f) n (notMem_erase x R) (by rwa [insert_erase hx])
  rw [insert_erase hx] at ht
  omega

theorem column_window (f : Frame K) (hn : f.body+2 ≤ n)
    (hl : foot (Fintype.card K) f.C.card f.B.card f.T.card ≤ Q n m)
    (hu : Q n m ≤ peak (Fintype.card K) f.C.card) : Realizes n m := by
  apply sweep (empty_subset f.holes) (by simpa using hn) hl
  rw [level_eq n (empty_subset f.holes),card_empty]
  simp only [Nat.cast_zero,mul_zero]
  have := loops_le f.C
  omega

theorem first_deletion (f : Frame K) (hex : 0 < f.B.card*f.T.card)
    (hn : f.body+1 ≤ n)
    (hl : foot (Fintype.card K) f.C.card f.B.card f.T.card ≤ Q n m)
    (hu : Q n m ≤ peak (Fintype.card K) f.C.card - 2*(f.C.card:ℤ) + 1) :
    Realizes n m := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < f.holes.card by rwa [holes,card_product])
  have hs := singleton_subset_iff.mpr hx
  apply sweep hs (by rw [card_singleton]; omega) hl
  rw [level_eq n hs,card_singleton]
  simp only [Nat.cast_one,mul_one]
  have := loops_le f.C
  omega

end Polarity.Frame
end
end C4Spectrum
