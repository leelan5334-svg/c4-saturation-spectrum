import C4Spectrum.TriangleJoin

/-! With P allowable pairs there are T edge-disjoint triangles such
that 6(P - 2T + k) ≤ n² + 5n. Here k is the size of the hole. -/
namespace C4Spectrum.Replace.Triple
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {U A : Finset I}

def Enough (n k t : ℕ) := 2*n^2 + 9*k ≤ 3*k^2 + 8*n + 12*t

theorem Enough.bound {n k t : ℕ} (h : Enough n k t) :
    6*n.choose 2 + 6*k ≤ 6*k.choose 2 + n^2 + 5*n + 12*t := by
  unfold Enough at h
  have := twice n
  have := twice k
  omega

theorem start (k : ℕ) : Enough k k 0 := by
  unfold Enough
  nlinarith [twice k]

theorem step {n k b l d t : ℕ}
    (hb : b = max k (n/2)) (hn : l+b = n) (hu : Enough b k t)
    (ha : l ≤ b → d = l.choose 2) (hd : 2*l.choose 2 ≤ 2*d+l) :
    Enough n k (d+t) := by
  have hl := twice l
  unfold Enough at *
  by_cases hk : l ≤ k
  · have hbk : b = k := by omega
    have hg := ha (by omega)
    have hz : (k:ℤ) - 2*l ≤ 0 ∨ 1 ≤ (k:ℤ) - 2*l := by omega
    have hw : 4*k*l+k ≤ k^2+4*l^2+2*l := by
      zify
      rcases hz with hz|hz
      · nlinarith [sq_nonneg ((k:ℤ)-2*l)]
      · nlinarith [mul_nonneg (show 0 ≤ (k:ℤ)-2*l by omega) (show 0 ≤ (k:ℤ)-2*l-1 by omega)]
    rw [← hn,hbk]
    nlinarith
  · rcases show l = b ∨ l = b+1 by omega with he|he
    · have hh := ha he.le
      rw [← hn]
      subst l
      nlinarith
    · rw [← hn]
      subst l
      nlinarith

theorem packing {U : Finset I} (ha : A ⊆ U) (hk : A.Nonempty) :
    ∃ T, Pack U A T ∧ Enough U.card A.card T.card := by
  by_cases hu : U.card ≤ A.card
  · have he := eq_of_subset_of_card_le ha hu
    exact ⟨∅,empty U A,by rw [card_empty,he]; exact start _⟩
  let b := max A.card (U.card/2)
  have hb : b < U.card := by unfold b; omega
  obtain ⟨Y,hY,hy,hc⟩ := exists_subsuperset_card_eq ha
    (show A.card ≤ b from le_max_left _ _) hb.le
  let X := U \ Y
  have hxy : X.card + Y.card = U.card := card_sdiff_add_card_eq_card hy
  have hd : Disjoint X Y := sdiff_disjoint
  have he : X ∪ Y = U := sdiff_union_of_subset hy
  obtain ⟨D,f,hf⟩ := paint (X := X) (card_pos.mp (by omega)) (hk.mono hY)
    (by unfold b at *; omega)
  obtain ⟨T,hT,hb'⟩ := packing (U := Y) hY hk
  have hg := hf.group hd
  rw [he] at hg
  obtain ⟨ho,hw⟩ := merge hg hT hy hY
  refine ⟨_,ho,?_⟩
  rw [hw,hf.num hd]
  exact step (l := X.card) (b := Y.card) (d := D.card) (t := T.card) hc hxy hb' hf.all hf.many
termination_by U.card
decreasing_by omega

end
end C4Spectrum.Replace.Triple
