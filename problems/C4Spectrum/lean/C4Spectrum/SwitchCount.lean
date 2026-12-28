import C4Spectrum.Switch

/-! Counting all deleted edges and choosing a switch of prescribed cost. -/
namespace C4Spectrum.Replace.Switch
open SimpleGraph Finset Polarity
open scoped Classical
noncomputable section
variable {K : Type} [Field K] (c : Switch K)

theorem card_cuts : c.cuts.card = c.U.card+c.drop := by
  have hd : Disjoint (c.U.image cross) ((c.U.erase c.p).image spoke) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    obtain ⟨v,_,hv⟩ := mem_image.mp hq
    simp [cross,spoke,A,P] at hv
  have he : Disjoint (c.U.image cross ∪ (c.U.erase c.p).image spoke)
      ((c.U.erase 0).image slope) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    have hn := (mem_erase.mp hu).1
    rcases mem_union.mp hp with h|h <;> obtain ⟨v,_,hv⟩ := mem_image.mp h <;>
      simp [cross,spoke,slope,A,P,hn.symm] at hv
  have hi : Function.Injective (cross (K := K)) := by
    intro u v h
    simpa [cross,A] using (congrArg Prod.fst h)
  have hj : Function.Injective (spoke (K := K)) := by
    intro u v h
    simpa [spoke,A] using (congrArg Prod.fst h)
  have hk : Function.Injective (slope (K := K)) := by
    intro u v h
    simpa [slope,A] using (congrArg Prod.fst h)
  rw [cuts,card_union_of_disjoint he,card_union_of_disjoint hd,card_image_of_injective _ hi,
    card_image_of_injective _ hj,card_image_of_injective _ hk,drop]
  have := card_erase_add_one c.pin
  omega

theorem cut_edge {x y : Base K} (h : (x,y) ∈ c.cuts) :
    (old K).Adj x y ∧ (y,x) ∉ c.cuts := by
  obtain ⟨u,hu,rfl,hh⟩ := c.deleted.mp h
  have hn := c.no_one hu
  rcases hh with rfl|⟨_,rfl⟩|⟨_,rfl⟩ <;>
    simp [old,SimpleGraph.comap,graph,inc,c.deleted,P,A,hn,hn.symm]

variable [Fintype K]

theorem size : Nat.card c.plus.edgeSet + Fintype.card K + c.drop =
    Fintype.card K*(Fintype.card K+1)^2/2+2 := by
  have step (x y) : bit (c.trim.Adj x y) + bit ((x,y) ∈ c.cuts) + bit ((y,x) ∈ c.cuts) =
      bit ((old K).Adj x y) := by
    by_cases h : (x,y) ∈ c.cuts
    · simp [trim,h,(c.cut_edge h).1,(c.cut_edge h).2]
    by_cases h' : (y,x) ∈ c.cuts
    · simp [trim,h,h',(c.cut_edge h').1.symm]
    · simp [trim,h,h']
  have hs : ∑ x, ∑ y, bit ((x,y) ∈ c.cuts) = c.cuts.card := by
    rw [← Fintype.sum_prod_type' (fun x y => bit ((x,y) ∈ c.cuts)),bit_sum]
    congr 1
    ext; simp
  have rev : ∑ x, ∑ y, bit ((y,x) ∈ c.cuts) = c.cuts.card := by rw [sum_comm,hs]
  have eq := sum_congr (s₁ := univ) rfl fun x _ =>
    sum_congr (s₁ := univ) rfl fun y _ => step x y
  simp only [sum_add_distrib,hs,rev] at eq
  change arcs c.trim + _ + _ = arcs (old K) at eq
  rw [arcs_eq (old K)] at eq
  have hn : ∑ x, bit (c.nbr x) = c.U.card+2 := by
    rw [bit_sum]
    have he : univ.filter c.nbr = insert (P 0) (insert (A 0 0) (c.U.image (A 1))) := by
      ext x
      simp [nbr,eq_comm]
    have hi : Function.Injective (A (1:K)) := by intro a b h; simpa [A] using h
    rw [he,card_insert_of_notMem (by simp [A,P]),card_insert_of_notMem (by simp [A]),
      card_image_of_injective _ hi]
  have ht := arcs_node c.trim c.nbr
  rw [arcs_eq,hn] at ht
  have hh := c.card_cuts
  have h := old_size (K := K)
  unfold plus
  omega

def Room := 2*c.U.card+11 ≤ Fintype.card K

theorem choose {d : ℕ} (hd : d+13 ≤ Fintype.card K) :
    ∃ c : Switch K, c.Room ∧ c.drop = d := by
  obtain ⟨V,hs,hv⟩ := exists_subset_card_eq (s := (univ : Finset K) \ {0,1}) (n := (d+1)/2)
    (by rw [card_sdiff_of_subset (subset_univ _),card_pair zero_ne_one,card_univ]; omega)
  have h₀ : 0 ∉ V := fun h => by simpa using hs h
  have h₁ : 1 ∉ V := fun h => by simpa using hs h
  by_cases he : d%2 = 0
  · let c : Switch K := ⟨insert 0 V,0,by simp,by simp [h₁]⟩
    have hc : c.U.card = V.card+1 := card_insert_of_notMem h₀
    have hu : c.p = 0 := rfl
    have ht := card_erase_add_one c.pin
    rw [hu] at ht
    exact ⟨c,by unfold Room; omega,by unfold drop; omega⟩
  · obtain ⟨v,hv'⟩ := card_pos.mp (show 0 < V.card by omega)
    let c : Switch K := ⟨V,v,hv',h₁⟩
    have hc : c.U.card = V.card := rfl
    have ht : c.U.erase 0 = V := erase_eq_of_notMem h₀
    exact ⟨c,by unfold Room; omega,by rw [drop,ht]; omega⟩

end
end C4Spectrum.Replace.Switch
