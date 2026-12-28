import C4Spectrum.TriangleBlocks

/-! Give each block a different pole. Each remaining pole sees
only the centre. Sharing and counting are independent of the fan. -/
namespace C4Spectrum.Replace.Triple
open Finset
open scoped Classical
noncomputable section
variable {I K : Type} [Fintype I] {A : Finset I} {T : Finset (Finset I)}
variable (e : ↥(blocks A T) ↪ K) (c : I)

def board : K → Finset I := Function.extend e Subtype.val (fun _ => {c})
def link (i : I) (a : K) := i ∈ board e c a

theorem at_block (s : ↥(blocks A T)) : board e c (e s) = s.val :=
  e.injective.extend_apply _ _ _

theorem at_spare {a : K} (ha : a ∉ Set.range e) : board e c a = {c} := by
  simp only [board,Function.extend]
  exact dite_eq_right ha

theorem both {i j : I} (hij : Allowed A i j) : Meet (link e c) i j := by
  obtain ⟨s,hs,hi,hj⟩ := Pack.covered (T := T) hij
  exact ⟨e ⟨s,hs⟩,by rw [link,at_block]; exact hi,by rw [link,at_block]; exact hj⟩

theorem source {i j : I} {a : K} (hi : link e c i a) (hj : link e c j a) (hn : i ≠ j) :
    ∃ s : ↥(blocks A T), a = e s ∧ i ∈ s.val ∧ j ∈ s.val := by
  by_cases h : a ∈ Set.range e
  · obtain ⟨s,rfl⟩ := h
    rw [link,at_block] at hi hj
    exact ⟨s,rfl,hi,hj⟩
  · rw [link,at_spare e c h,mem_singleton] at hi hj
    exact (hn (hi.trans hj.symm)).elim

namespace Pack
variable (h : Pack univ A T)
include h

theorem share {i j : I} {a b : K} (hn : i ≠ j)
    (hi : link e c i a) (hj : link e c j a) (hi' : link e c i b) (hj' : link e c j b) :
    a = b := by
  obtain ⟨s,rfl,hs,ht⟩ := source e c hi hj hn
  obtain ⟨t,rfl,hs',ht'⟩ := source e c hi' hj' hn
  exact congrArg e (Subtype.ext (h.same s.property t.property hs ht hn hs' ht'))

theorem ok {i j : I} {a : K} (hi : link e c i a) (hj : link e c j a) (hn : i ≠ j) :
    Allowed A i j := by
  obtain ⟨s,_,hs,ht⟩ := source e c hi hj hn
  exact h.valid s.property hs ht hn

theorem inhabited (a : K) : ∃ i, link e c i a := by
  by_cases ha : a ∈ Set.range e
  · obtain ⟨s,rfl⟩ := ha
    have := h.block_size s.property
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.val.card by omega)
    exact ⟨i,by rw [link,at_block]; exact hi⟩
  · exact ⟨c,by rw [link,at_spare e c ha]; simp⟩

theorem connections [Fintype K] :
    wires (link e c) + T.card = Fintype.card K + (eligible A).card := by
  let D := univ.image e
  have hf (a : K) : ∑ i, bit (link e c i a) = (board e c a).card := by
    rw [bit_sum]
    have he : univ.filter (fun i => link e c i a) = board e c a := by
      ext i
      exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩
    rw [he]
  have h₁ : ∑ a ∈ D, (board e c a).card = ∑ s ∈ blocks A T, s.card := by
    rw [show D = univ.image e from rfl,sum_image e.injective.injOn]
    simp only [at_block]
    exact sum_coe_sort (blocks A T) card
  have h₂ : ∑ a ∈ univ \ D, (board e c a).card = (univ \ D).card := by
    rw [sum_congr rfl (g := fun _ => 1) (by
      intro a ha
      have hn : a ∉ Set.range e := by simpa [D] using (mem_sdiff.mp ha).2
      rw [at_spare e c hn,card_singleton]),sum_const,smul_eq_mul,mul_one]
  have he : (univ \ D).card + (blocks A T).card = Fintype.card K := by
    have ht := card_sdiff_add_card_eq_card (subset_univ D)
    rw [card_univ,show D.card = (blocks A T).card by
      unfold D
      rw [card_image_of_injective _ e.injective,card_univ,Fintype.card_coe]] at ht
    exact ht
  unfold wires
  simp only [hf]
  rw [← sum_sdiff (subset_univ D),h₂,h₁,h.block_mass]
  have := h.rest_count
  omega

end Pack
end
end C4Spectrum.Replace.Triple
