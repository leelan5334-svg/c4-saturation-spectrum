import C4Spectrum.TrianglePack

/-! Replace the three pairs of each selected triangle by one block.
Every eligible pair occurs exactly once. -/
namespace C4Spectrum.Replace.Triple
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {A : Finset I} {T : Finset (Finset I)}

def eligible (A : Finset I) := (univ : Finset I).powersetCard 2 \ A.powersetCard 2
def used (T : Finset (Finset I)) := T.biUnion (fun s => s.powersetCard 2)
def rest (A : Finset I) (T : Finset (Finset I)) := eligible A \ used T
def blocks (A : Finset I) (T : Finset (Finset I)) := rest A T ∪ T
def Allowed (A : Finset I) (i j : I) := i ≠ j ∧ ¬(i ∈ A ∧ j ∈ A)

theorem card_eligible (A : Finset I) :
    (eligible A).card + A.card.choose 2 = (Fintype.card I).choose 2 := by
  have h : A.powersetCard 2 ⊆ (univ : Finset I).powersetCard 2 := by
    intro s hs
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hs).2⟩
  have e := card_sdiff_add_card_eq_card h
  rw [card_powersetCard,card_powersetCard,card_univ] at e
  exact e

theorem left_size {s : Finset I} (hs : s ∈ rest A T) : s.card = 2 :=
  (mem_powersetCard.mp (mem_sdiff.mp (mem_sdiff.mp hs).1).1).2

omit [Fintype I] in
theorem pair_subset {x y : I} {s : Finset I} (hx : x ∈ s) (hy : y ∈ s) :
    ({x,y} : Finset I) ⊆ s := by
  intro z hz
  rcases mem_insert.mp hz with rfl|h
  · exact hx
  · exact (mem_singleton.mp h).symm ▸ hy

theorem pair_mem {x y : I} (h : Allowed A x y) : ({x,y} : Finset I) ∈ eligible A := by
  refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair h.1⟩,?_⟩
  intro hs
  have hh := (mem_powersetCard.mp hs).1
  exact h.2 ⟨hh (by simp),hh (by simp)⟩

namespace Pack
variable (h : Pack univ A T)
include h

theorem used_sub : used T ⊆ eligible A := by
  intro s hs
  obtain ⟨t,ht,he⟩ := mem_biUnion.mp hs
  obtain ⟨hs',hh⟩ := mem_powersetCard.mp he
  refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hh⟩,?_⟩
  intro ha
  have hc := (mem_powersetCard.mp ha).1
  obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp (by omega : 1 < s.card)
  exact hn (h.hole _ ht _ (hs' hi) _ (hs' hj) (hc hi) (hc hj))

theorem used_count : (used T).card = 3*T.card := by
  have hd : (↑T : Set (Finset I)).PairwiseDisjoint (fun s => s.powersetCard 2) := by
    intro s hs t ht hn
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hv
    have h₃ := (mem_powersetCard.mp hw).1
    obtain ⟨i,hi,j,hj,he⟩ := one_lt_card.mp (by omega : 1 < v.card)
    exact hn (h.unique s hs t ht i (h₁ hi) j (h₁ hj) he (h₃ hi) (h₃ hj))
  rw [used,card_biUnion hd]
  have he (s : Finset I) (hs : s ∈ T) : (s.powersetCard 2).card = 3 := by
    rw [card_powersetCard,h.size _ hs]; decide
  rw [sum_congr rfl he,sum_const,smul_eq_mul,mul_comm]

theorem rest_count : (rest A T).card + 3*T.card = (eligible A).card := by
  rw [← h.used_count]
  exact card_sdiff_add_card_eq_card h.used_sub

theorem separate : Disjoint (rest A T) T := by
  refine disjoint_left.mpr fun s hs ht => ?_
  have := left_size hs
  have := h.size _ ht
  omega

theorem block_count : (blocks A T).card + 2*T.card = (eligible A).card := by
  rw [blocks,card_union_of_disjoint h.separate]
  have := h.rest_count
  omega

theorem block_mass : (∑ s ∈ blocks A T, s.card) =
    (blocks A T).card + ((rest A T).card + 2*T.card) := by
  rw [blocks,sum_union h.separate,card_union_of_disjoint h.separate,
    sum_congr rfl (fun s hs => left_size (A := A) (T := T) (s := s) hs),
    sum_congr rfl h.size,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  omega

theorem block_size {s : Finset I} (hs : s ∈ blocks A T) : s.card = 2 ∨ s.card = 3 :=
  (mem_union.mp hs).imp left_size (h.size s)

theorem valid {s : Finset I} (hs : s ∈ blocks A T)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hn : i ≠ j) : Allowed A i j := by
  refine ⟨hn,?_⟩
  rintro ⟨h₁,h₂⟩
  rcases mem_union.mp hs with hs|hs
  · have e := eq_of_subset_of_card_le (pair_subset hi hj) (by rw [left_size hs,card_pair hn])
    have hp := (mem_sdiff.mp (mem_sdiff.mp hs).1).2
    apply hp
    rw [← e]
    exact mem_powersetCard.mpr ⟨pair_subset h₁ h₂,card_pair hn⟩
  · exact hn (h.hole _ hs _ hi _ hj h₁ h₂)

omit h in
theorem covered {i j : I} (hij : Allowed A i j) :
    ∃ s ∈ blocks A T, i ∈ s ∧ j ∈ s := by
  by_cases he : ({i,j} : Finset I) ∈ used T
  · obtain ⟨t,ht,hp⟩ := mem_biUnion.mp he
    have hh := (mem_powersetCard.mp hp).1
    exact ⟨t,mem_union_right _ ht,hh (by simp),hh (by simp)⟩
  · exact ⟨{i,j},mem_union_left _ (mem_sdiff.mpr ⟨pair_mem hij,he⟩),by simp,by simp⟩

theorem same {s t : Finset I} (hs : s ∈ blocks A T) (ht : t ∈ blocks A T)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hn : i ≠ j) (hi' : i ∈ t) (hj' : j ∈ t) :
    s = t := by
  have solo {v : Finset I} (hv : v ∈ rest A T) (hx : i ∈ v) (hy : j ∈ v) :
      ({i,j} : Finset I) = v :=
    eq_of_subset_of_card_le (pair_subset hx hy) (by rw [left_size hv,card_pair hn])
  have together {v : Finset I} (hv : v ∈ T) (hx : i ∈ v) (hy : j ∈ v) :
      ({i,j} : Finset I) ∈ used T :=
    mem_biUnion.mpr ⟨v,hv,mem_powersetCard.mpr ⟨pair_subset hx hy,card_pair hn⟩⟩
  rcases mem_union.mp hs with a|a <;> rcases mem_union.mp ht with b|b
  · exact (solo a hi hj).symm.trans (solo b hi' hj')
  · exact ((mem_sdiff.mp a).2 (solo a hi hj ▸ together b hi' hj')).elim
  · exact ((mem_sdiff.mp b).2 (solo b hi' hj' ▸ together a hi hj)).elim
  · exact h.unique _ a _ b _ hi _ hj hn hi' hj'

end Pack
end
end C4Spectrum.Replace.Triple
