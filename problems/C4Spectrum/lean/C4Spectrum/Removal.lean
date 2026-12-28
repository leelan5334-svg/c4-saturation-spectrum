import C4Spectrum.Blocks

/-! A deletion set with *both* its cardinality and its induced edge count
prescribed. All deleted points lie in sixteen nonzero columns. -/

namespace C4Spectrum.Blocks
open Finset
open scoped Classical
noncomputable section

variable {p r : ℕ} [Fact p.Prime] {C D J : Finset Point} {x : Point}

theorem coarse_degree (hr : 2048 ≤ r) (hp : 32*r ≤ p)
    (hJ : J ⊆ filler r) (hx : x ∈ coarse r) :
    (∑ y ∈ fixedA r ∪ fixedB r ∪ J, bit (Link (down p x) (up p y))) = 16 := by
  let f := fun b : ℕ => (b,x.2 + x.1*b)
  have hv : Valid r x := negative_valid hr (Subset.refl _) (Subset.refl (fine r))
    (mem_union_left _ hx)
  have hI : Function.Injective f := fun _ _ h => (Prod.mk.inj h).1
  rw [bit_sum]
  suffices he : ((fixedA r ∪ fixedB r ∪ J).filter
      (fun y => Link (down p x) (up p y))) = active.image f by
    rw [he,card_image_of_injective _ hI,active_card]
  ext y
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hy,h⟩
    have hy' := positive_valid hr hJ hy
    exact ⟨y.1,hy'.1,Prod.ext rfl ((cross_link hr hp hv hy').mp h).symm⟩
  · rintro ⟨b,hb,rfl⟩
    have hprod : x.1*b ≤ 1024 := Nat.mul_le_mul (active_range hv.1).2 (active_range hb).2
    have hym : f b ∈ fixedA r ∪ fixedB r ∪ J := by
      apply mem_union_left
      apply mem_union_left
      simp only [coarse,mem_product,mem_Ico] at hx
      simp only [f,fixedA,mem_product,mem_Ico]
      exact ⟨hb,by omega⟩
    exact ⟨hym,(cross_link hr hp hv (positive_valid hr hJ hym)).mpr rfl⟩

theorem fine_degree (hr : 2048 ≤ r) (hp : 32*r ≤ p)
    (hJ : J ⊆ filler r) (hx : x ∈ fine r) :
    (∑ y ∈ fixedA r ∪ fixedB r ∪ J, bit (Link (down p x) (up p y))) = 1 := by
  have hv : Valid r x := negative_valid hr (Subset.refl (coarse r)) (Subset.refl _)
    (mem_union_right _ hx)
  simp only [fine,mem_product,mem_singleton,mem_Ico] at hx
  rw [bit_sum]
  suffices he : ((fixedA r ∪ fixedB r ∪ J).filter
      (fun y => Link (down p x) (up p y))) = {(2,x.2+4)} by
    rw [he,card_singleton]
  ext y
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨hy,h⟩
    have hy' := positive_valid hr hJ hy
    have hxy := (cross_link hr hp hv hy').mp h
    rw [hx.1] at hxy
    have := active_range hy'.1
    rcases mem_union.mp hy with h₁ | h₁
    · rcases mem_union.mp h₁ with h₂ | h₂
      · simp only [fixedA,mem_product,mem_Ico] at h₂
        omega
      · simp only [fixedB,mem_product,mem_singleton,mem_Ico] at h₂
        exact Prod.ext h₂.1 (by dsimp; omega)
    · have he := hJ h₁
      simp only [filler,mem_product,mem_Ico] at he
      omega
  · rintro rfl
    have hy : (2,x.2+4) ∈ fixedA r ∪ fixedB r ∪ J := by
      apply mem_union_left
      apply mem_union_right
      simp only [fixedB,mem_product,mem_singleton,mem_Ico]
      exact ⟨trivial,by omega⟩
    refine ⟨hy,(cross_link hr hp hv (positive_valid hr hJ hy)).mpr ?_⟩
    rw [hx.1]
    rfl

theorem cross_edges (hr : 2048 ≤ r) (hp : 32*r ≤ p)
    (hC : C ⊆ coarse r) (hD : D ⊆ fine r) (hJ : J ⊆ filler r) :
    edges ((C ∪ D).image (down p)) ((fixedA r ∪ fixedB r ∪ J).image (up p)) =
      16*C.card + D.card := by
  have hu := up_inj hr hp (fun _ hx => positive_valid hr hJ hx)
  have hd := down_inj hr hp (fun _ hx => negative_valid hr hC hD hx)
  unfold edges
  rw [sum_image hd,sum_union (disjointCD hr hC hD)]
  simp only [sum_image hu]
  rw [sum_congr (s₂ := C) rfl (fun x hx => coarse_degree hr hp hJ (hC hx)),
    sum_congr (s₂ := D) rfl (fun x hx => fine_degree hr hp hJ (hD hx))]
  simp [mul_comm]

theorem no_internal {U : Finset (ZMod p × ZMod p)}
    (hc : ∀ x ∈ U, ∀ y ∈ U, x.2 + y.2 ≠ x.1 * y.1) : edges U U = 0 := by
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
  simp [Link,hc x hx y hy]

def columns (p : ℕ) := active.image (fun a : ℕ => (a : ZMod p))

theorem combine (hr : 2048 ≤ r) (hp : 32*r ≤ p)
    (hC : C ⊆ coarse r) (hD : D ⊆ fine r) (hJ : J ⊆ filler r) :
    ∃ R : Finset (ZMod p × ZMod p),
      R.card = 16*r+16+J.card+C.card+D.card ∧
      edges R R = 2*(16*C.card+D.card) ∧
      (∀ x ∈ R, ¬diagonal x) ∧ (∀ x ∈ R, x.1 ∈ columns p) := by
  let U := fixedA r ∪ fixedB r ∪ J
  let V := C ∪ D
  let A := U.image (up p)
  let B := V.image (down p)
  have hu : ∀ x ∈ U, Valid r x := fun _ hx => positive_valid hr hJ hx
  have hv : ∀ x ∈ V, Valid r x := fun _ hx => negative_valid hr hC hD hx
  have hab : Disjoint A B := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz',he⟩ := mem_image.mp hy
    exact opposite hr hp (hv z hz') (hu y hy') he
  have ha : ∀ x ∈ A, ∀ y ∈ A, x.2 + y.2 ≠ x.1 * y.1 := by
    intro x hx y hy
    obtain ⟨a,h₁,rfl⟩ := mem_image.mp hx
    obtain ⟨b,h₂,rfl⟩ := mem_image.mp hy
    exact up_clear hr hp (hu a h₁) (hu b h₂)
  have hb : ∀ x ∈ B, ∀ y ∈ B, x.2 + y.2 ≠ x.1 * y.1 := by
    intro x hx y hy
    obtain ⟨a,h₁,rfl⟩ := mem_image.mp hx
    obtain ⟨b,h₂,rfl⟩ := mem_image.mp hy
    exact down_clear hr hp (hv a h₁) (hv b h₂)
  refine ⟨A ∪ B,?_,?_,?_,?_⟩
  · rw [card_union_of_disjoint hab,card_image_of_injOn (up_inj hr hp hu),
      card_image_of_injOn (down_inj hr hp hv)]
    unfold U V
    rw [card_union_of_disjoint (disjointJ hr hJ),card_union_of_disjoint (disjointAB r),
      card_union_of_disjoint (disjointCD hr hC hD)]
    simp only [fixedA,fixedB,card_product,active_card,Nat.card_Ico,card_singleton]
    omega
  · have hba : edges B A = 16*C.card + D.card := cross_edges hr hp hC hD hJ
    rw [edges_union hab,edges_union_right hab,edges_union_right (C := B) hab,
      edges_comm A B,hba,no_internal ha,no_internal hb]
    omega
  · intro x hx
    rcases mem_union.mp hx with h | h
    · exact ha x h x h
    · exact hb x h x h
  · intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (hu y hy).1
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (hv y hy).1

/-- The adjustment works for every admissible pair of integer counts. -/
theorem exists_removal (hp : 65537 ≤ p) {k e : ℕ}
    (hk : p ≤ k) (hk' : k ≤ 2*p+1) (he : e ≤ 2*p) :
    ∃ R : Finset (ZMod p × ZMod p),
      R.card = k ∧ edges R R = 2*e ∧
      (∀ x ∈ R, ¬diagonal x) ∧ (∀ x ∈ R, x.1 ∈ columns p) := by
  let r := p/32
  let u := e/16
  let v := e%16
  let j := k-16*r-16-u-v
  have hr : 2048 ≤ r := by unfold r; omega
  have hu : u ≤ (coarse r).card := by
    simp only [coarse,card_product,active_card,Nat.card_Ico,u,r]
    omega
  have hv : v ≤ (fine r).card := by
    simp only [fine,card_product,card_singleton,Nat.card_Ico,v]
    omega
  have hj : j ≤ (filler r).card := by
    simp only [filler,card_product,active_card,Nat.card_Ico,j,r]
    omega
  obtain ⟨C,hC,hc⟩ := exists_subset_card_eq hu
  obtain ⟨D,hD,hd⟩ := exists_subset_card_eq hv
  obtain ⟨J,hJ,hj'⟩ := exists_subset_card_eq hj
  obtain ⟨R,hs,hm,ho,ha⟩ := combine hr (by unfold r; omega : 32*r ≤ p) hC hD hJ
  rw [hc,hd,hj'] at hs
  rw [hc,hd] at hm
  refine ⟨R,hs.trans ?_,hm.trans ?_,ho,ha⟩
  · unfold j u v r
    omega
  · unfold u v
    omega

end
end C4Spectrum.Blocks
