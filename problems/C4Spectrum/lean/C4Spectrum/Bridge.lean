import C4Spectrum.Dense
import C4Spectrum.Sparse
import Mathlib.NumberTheory.Bertrand

/-! Join all prime windows with Bertrand's postulate. In particular this
is a statement for all sufficiently large orders, not a subsequence. -/

namespace C4Spectrum
open Finset Blocks
open scoped Classical
noncomputable section
variable {p s n m : ℕ}

private theorem quarter_columns [Fact p.Prime] (hp : 65537 ≤ p)
    (hs : p/4+17 ≤ s) (hs' : s ≤ p) :
    ∃ S F : Finset (ZMod p), S.card = s ∧ columns p ⊆ S ∧ 0 ∈ F ∧
      Covers F ∧ F ⊆ S ∧ Disjoint F (columns p) := by
  let T := (univ : Finset (ZMod p)) \ columns p
  have ha : (columns p).card ≤ 16 := card_image_le.trans_eq active_card
  have ht : Fintype.card (ZMod p) ≤ T.card+16 := by
    have := card_sdiff_add_card_eq_card (subset_univ (columns p))
    rw [card_univ] at this
    unfold T
    omega
  obtain ⟨E,hE,hEc,hcov⟩ := Sparse.small_cover T (by rw [ZMod.card]; exact hp) ht
  rw [ZMod.card] at hEc
  let F := insert 0 E
  have he : E ⊆ F := subset_insert _ _
  have hc : F.card ≤ E.card+1 := card_insert_le _ _
  have hsmall : (F ∪ columns p).card ≤ s := by
    have := card_union_le F (columns p)
    omega
  obtain ⟨S,hS,_,hcard⟩ := exists_subsuperset_card_eq (subset_univ _) hsmall
    (by rw [card_univ,ZMod.card]; exact hs')
  refine ⟨S,F,hcard,(union_subset_iff.mp hS).2,mem_insert_self _ _,?_,
    (union_subset_iff.mp hS).1,?_⟩
  · intro a b h hn
    obtain ⟨c,hc',d,hd,hpath⟩ := hcov a b h hn
    exact ⟨c,he hc',d,he hd,hpath⟩
  · rw [disjoint_left]
    intro x hx hxa
    rcases mem_insert.mp hx with rfl|h
    · exact zero_off hp hxa
    · exact (mem_sdiff.mp (hE h)).2 hxa

/-- A wider interval using a small set of complete columns. -/
theorem wider_window (hp : 65537 ≤ p) (hp' : p.Prime) (hn : p^2 ≤ n)
    (low : (p:ℤ)^3 ≤ 12*Q n m) (high : Q n m ≤ (p:ℤ)^3-5*(p:ℤ)^2) :
    Realizes n m := by
  let _ : Fact p.Prime := ⟨hp'⟩
  obtain ⟨_,_,_,_,hs,hs',hk,hk',he,hsize,hedge⟩ := sparse_parameters hp hp' hn low high
  obtain ⟨S,F,hS,hA,h₀,hF,hFS,hFA⟩ := quarter_columns hp hs hs'
  exact realize_cover hp hS hA h₀ hF hFS hFA hk hk' he hsize hedge

theorem prime_65537 : Nat.Prime 65537 := by norm_num

private theorem previous (hp : 65537 < p) (hp' : p.Prime) :
    ∃ r : ℕ, 65537 ≤ r ∧ r.Prime ∧ r < p ∧ p ≤ 2*r := by
  have := hp'.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨r,hr,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (p/2) (by omega)
  by_cases h : 65537 ≤ r
  · exact ⟨r,h,hr,by omega,by omega⟩
  · exact ⟨65537,le_rfl,prime_65537,hp,by omega⟩

/-- Contiguous coverage from the bottom of the first prime window up to
the top of any available prime window. -/
theorem joined_windows (hp : 65537 ≤ p) (hp' : p.Prime) (hn : p^2 ≤ n)
    (low : (65537:ℤ)^3 ≤ 12*Q n m) (high : Q n m ≤ (p:ℤ)^3-5*(p:ℤ)^2) :
    Realizes n m := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases h : (p:ℤ)^3 ≤ 12*Q n m
    · exact wider_window hp hp' hn h high
    have hlt : 65537 < p := by
      refine lt_of_le_of_ne hp ?_
      rintro rfl
      exact h low
    obtain ⟨r,hr,hr',hrp,hpr⟩ := previous hlt hp'
    apply ih r hrp hr hr' ((Nat.pow_le_pow_left hrp.le 2).trans hn)
    have hr₁ : (p:ℤ)^3 ≤ 8*(r:ℤ)^3 := by
      have hpow := Nat.pow_le_pow_left hpr 3
      zify at hpow
      linarith
    have hr₂ : 15*(r:ℤ)^2 ≤ (r:ℤ)^3 := by
      have hw := mul_le_mul_of_nonneg_right (show (15:ℤ) ≤ r by omega)
        (sq_nonneg (r:ℤ))
      linarith
    omega

theorem above_linear (hp : 65537 ≤ p) (hp' : p.Prime) (hn : p^2 ≤ n)
    (hlarge : 65537^3+84 ≤ 12*n) (hlo : 2*n-5 ≤ m)
    (hhi : 2*m+5*p^2 ≤ 3*(n-1)+p^3) : Realizes n m := by
  apply joined_windows hp hp' hn
  · unfold Q
    norm_num at hlarge ⊢
    omega
  · unfold Q
    simp only [← Nat.cast_pow]
    omega

end
end C4Spectrum
