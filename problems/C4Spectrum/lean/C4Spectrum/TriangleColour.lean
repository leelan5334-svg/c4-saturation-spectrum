import C4Spectrum.SharpSplit
import Mathlib.Data.ZMod.Basic

/-! A one-factorization is more than we need. Colour pairs on X
by the sum of their labels modulo |X|. When the other side has only
|X|-1 places we omit one colour, which is a matching. -/
namespace C4Spectrum.Replace.Triple
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {X Y : Finset I}

theorem twice (n : ℕ) : 2*n.choose 2+n = n^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith

theorem pair_rep {E : Finset I} {x : I} (he : E.card = 2) (hx : x ∈ E) :
    ∃ y, x ≠ y ∧ E = {x,y} := by
  obtain ⟨a,b,hn,rfl⟩ := card_eq_two.mp he
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b,hn,rfl⟩
  · exact ⟨a,hn.symm,pair_comm _ _⟩

theorem colour (hx : X.Nonempty) :
    ∃ f : Finset I → ZMod X.card, ∀ S ∈ X.powersetCard 2, ∀ T ∈ X.powersetCard 2,
      ∀ i ∈ S, i ∈ T → f S = f T → S = T := by
  let _ : NeZero X.card := ⟨hx.card_pos.ne'⟩
  let l : X ≃ ZMod X.card := Fintype.equivOfCardEq (by rw [Fintype.card_coe,ZMod.card])
  let g (i : I) := if h : i ∈ X then l ⟨i,h⟩ else 0
  refine ⟨fun s => ∑ i ∈ s, g i,?_⟩
  intro S hs T ht i hi hj h
  obtain ⟨a,ha,rfl⟩ := pair_rep (mem_powersetCard.mp hs).2 hi
  obtain ⟨b,hb,rfl⟩ := pair_rep (mem_powersetCard.mp ht).2 hj
  have h₁ : a ∈ X := (mem_powersetCard.mp hs).1 (by simp)
  have h₂ : b ∈ X := (mem_powersetCard.mp ht).1 (by simp)
  dsimp only at h
  rw [sum_pair ha,sum_pair hb] at h
  have he := add_left_cancel h
  simp only [g,dite_eq_left h₁,dite_eq_left h₂] at he
  have : a = b := congrArg Subtype.val (l.injective he)
  rw [this]

theorem matching {D : Finset (Finset I)} (hs : D ⊆ X.powersetCard 2)
    (hu : ∀ S ∈ D, ∀ T ∈ D, ∀ i ∈ S, i ∈ T → S = T) :
    2*D.card ≤ X.card := by
  have hd : (↑D : Set (Finset I)).PairwiseDisjoint id := by
    intro S hS T hT hne
    exact disjoint_left.mpr fun i hi hj => hne (hu S hS T hT i hi hj)
  have he : D.biUnion id ⊆ X := by
    intro i hi
    obtain ⟨s,hs',h⟩ := mem_biUnion.mp hi
    exact (mem_powersetCard.mp (hs hs')).1 h
  have hc := card_le_card he
  rw [card_biUnion hd] at hc
  simp only [id_eq] at hc
  rw [sum_congr rfl (fun s h => (mem_powersetCard.mp (hs h)).2),
    sum_const,smul_eq_mul,mul_comm] at hc
  exact hc

structure Paint (X Y : Finset I) (D : Finset (Finset I)) (f : Finset I → I) : Prop where
  pairs : D ⊆ X.powersetCard 2
  to_right : ∀ S ∈ D, f S ∈ Y
  cancel : ∀ S ∈ D, ∀ T ∈ D, ∀ i ∈ S, i ∈ T → f S = f T → S = T
  all : X.card ≤ Y.card → D.card = X.card.choose 2
  many : 2*X.card.choose 2 ≤ 2*D.card + X.card

theorem paint (hx : X.Nonempty) (hy : Y.Nonempty) (hc : X.card ≤ Y.card+1) :
    ∃ D f, Paint X Y D f := by
  let _ : NeZero X.card := ⟨hx.card_pos.ne'⟩
  obtain ⟨g,hg⟩ := colour hx
  let C : Finset (ZMod X.card) := if X.card ≤ Y.card then univ else univ.erase 0
  have hc' : C.card ≤ Y.card := by
    by_cases he : X.card ≤ Y.card
    · simp [C,he,ZMod.card]
    · have ht := card_erase_add_one (mem_univ (0 : ZMod X.card))
      rw [card_univ,ZMod.card] at ht
      rw [show C = univ.erase 0 by simp [C,he]]
      omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := C) (β := Y)
    (by simpa using hc')
  obtain ⟨y,_⟩ := hy
  let D := (X.powersetCard 2).filter (fun s => g s ∈ C)
  let f (s : Finset I) := if h : g s ∈ C then (e ⟨g s,h⟩).val else y
  refine ⟨D,f,filter_subset _ _,?_,?_,?_,?_⟩
  · intro s hs
    have hh := (mem_filter.mp hs).2
    rw [show f s = (e ⟨g s,hh⟩).val by simp [f,hh]]
    exact Subtype.property _
  · intro s hs t ht i hi hj he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hs
    obtain ⟨h₃,h₄⟩ := mem_filter.mp ht
    simp only [f,dite_eq_left h₂,dite_eq_left h₄] at he
    exact hg s h₁ t h₃ i hi hj (congrArg Subtype.val (e.injective (Subtype.ext he)))
  · intro h
    simp [D,C,h]
  · let B := (X.powersetCard 2).filter (fun s => g s ∉ C)
    have miss (s) (hs : s ∈ B) : g s = 0 := by
      have h := (mem_filter.mp hs).2
      by_cases hm : X.card ≤ Y.card
      · simp [C,hm] at h
      · simpa [C,hm] using h
    have h₀ := matching (X := X) (D := B) (filter_subset _ _) (by
      intro s hs t ht i hi hj
      exact hg s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 i hi hj
        ((miss s hs).trans (miss t ht).symm))
    have h' : D.card+B.card = X.card.choose 2 := by
      unfold D B
      rw [card_filter_add_card_filter_not,card_powersetCard]
    omega

end
end C4Spectrum.Replace.Triple
