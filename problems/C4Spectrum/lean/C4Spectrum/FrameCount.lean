import C4Spectrum.Cloth

/-! The counted edge correction for any partial set of columns and holes. -/
namespace C4Spectrum.Polarity
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {K V : Type} [Field K]

theorem mass_node (G : SimpleGraph V) (W : Finset V) (p : V → Prop) :
    mass (addNode G p) (plusOne W) = mass G W + 2*∑ x ∈ W, bit (p x) := by
  simp only [mass,sum_plus,add_oo,add_os,add_so,add_ss,bit_false,sum_add_distrib]
  omega

namespace Slice
variable (c : Slice K)

theorem old_mass {W : Finset (Pt K)} (hc : c.cuts ⊆ W ×ˢ W) :
    mass c.old W + 2*c.cuts.card = mass (graph K) W := by
  have actual (x y) (h : (x,y) ∈ c.cuts) : (graph K).Adj x y ∧ (y,x) ∉ c.cuts := by
    rcases c.deleted.mp h with ⟨u,_,rfl,rfl⟩|⟨u,_,_,rfl,rfl⟩ <;>
      simp [graph,inc,c.deleted,pole,aff]
  have step (x y) : bit (c.old.Adj x y) + bit ((x,y) ∈ c.cuts) + bit ((y,x) ∈ c.cuts) =
      bit ((graph K).Adj x y) := by
    by_cases h : (x,y) ∈ c.cuts
    · simp [old,h,(actual x y h).1,(actual x y h).2]
    by_cases h' : (y,x) ∈ c.cuts
    · simp [old,h,h',(actual y x h').1.symm]
    · simp [old,h,h']
  have hs : ∑ x ∈ W, ∑ y ∈ W, bit ((x,y) ∈ c.cuts) = c.cuts.card := by
    rw [← sum_product' W W (fun x y => bit ((x,y) ∈ c.cuts)),bit_sum]
    congr 1
    ext x
    simp only [mem_filter,Prod.mk.eta]
    exact ⟨And.right,fun e => ⟨hc e,e⟩⟩
  have rev : ∑ x ∈ W, ∑ y ∈ W, bit ((y,x) ∈ c.cuts) = c.cuts.card := by rw [sum_comm,hs]
  have eq := sum_congr (s₁ := W) rfl fun x _ => sum_congr (s₁ := W) rfl fun y _ => step x y
  simp only [sum_add_distrib,hs,rev] at eq
  unfold mass
  omega

theorem new_mass {W : Finset (Pt K)} (h₀ : pole 0 ∈ W) (h₁ : pole 1 ∈ W)
    (hz : ∀ u, aff 0 u ∈ W) (ho : ∀ u, aff 1 u ∈ W) :
    mass c.enlarged (plusOne W) + 2*c.U.card = mass (graph K) W + 4 := by
  have hc : c.cuts ⊆ W ×ˢ W := by
    rintro ⟨x,y⟩ hh
    rcases c.deleted.mp hh with ⟨u,_,rfl,rfl⟩|⟨u,_,_,rfl,rfl⟩
    · exact mem_product.mpr ⟨hz u,ho _⟩
    · exact mem_product.mpr ⟨hz u,h₀⟩
  have hn : ∑ x ∈ W, bit (c.nbr x) = c.U.card+1 := by
    rw [bit_sum]
    have he : W.filter c.nbr = insert (pole 1) (c.U.image (aff 0)) := by
      ext x
      simp only [mem_filter,mem_insert,mem_image,nbr]
      constructor
      · rintro ⟨_,rfl|⟨u,hu,rfl⟩⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨u,hu,rfl⟩
      · rintro (rfl|⟨u,hu,rfl⟩)
        · exact ⟨h₁,Or.inl rfl⟩
        · exact ⟨hz _,Or.inr ⟨u,hu,rfl⟩⟩
    have hi : Function.Injective (aff (0:K)) := by intro a b h; simpa [aff] using h
    rw [he,card_insert_of_notMem (by simp [aff,pole]),card_image_of_injective _ hi]
  rw [enlarged,mass_node,hn]
  have := c.card_cuts
  have := c.old_mass hc
  omega

end Slice

variable [Fintype K]

def loopsIn (C : Finset K) := ∑ x ∈ box C, bit (diagonal x)

theorem complete_weight (C : Finset K) :
    weight C (box C) + loopsIn C =
    Fintype.card K*C.card^2+2*C.card*(Fintype.card K+1) := by
  have hs := sum_congr (s₁ := box C) rfl fun _ h => row_card h
  rw [sum_add_distrib,sum_const,smul_eq_mul,box_card] at hs
  unfold weight edges loopsIn
  rw [box_card]
  linear_combination hs

theorem loops_full : loopsIn (univ : Finset K) = Fintype.card K := by
  have h := loops (K := K)
  simp only [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_prod_type,inc,
    bit_true,bit_false,sum_const_zero,zero_add] at h
  unfold loopsIn box diagonal
  rw [sum_product]
  have hs : 1 + (∑ a : K, ∑ u : K, bit (u+u = a*a)) = Fintype.card K + 1 := by
    simpa [add_comm] using h
  exact Nat.add_left_cancel (hs.trans (Nat.add_comm _ _))

theorem loops_le (C : Finset K) : loopsIn C ≤ Fintype.card K := by
  rw [← loops_full (K := K)]
  apply sum_le_sum_of_subset
  exact product_subset_product (subset_univ _) (subset_refl _)

namespace Frame
variable {f : Frame K} {R : Finset (K × K)} (c : Slice K)

theorem active_arcs (h : R ⊆ f.holes) :
    arcs (restrictTo c.enlarged (f.active R)) + 2*c.U.card = weight f.C (f.paper R) + 4 := by
  rw [mass_arcs,active,area,c.new_mass (cloth_pole.mpr f.home) (cloth_pole.mpr f.one)
    (fun u => cloth_aff.mpr (zero_col h u)) (fun u => cloth_aff.mpr (one_col h u))]
  rw [mass_cloth (fun x hx => column (a := x.1) (u := x.2) hx)]

theorem reduced (h : R ⊆ f.holes) :
    weight f.C (f.paper R) + 2*R.card*(f.C.card+1) = weight f.C (box f.C) + edges R R := by
  have hs := edges_split (contained h)
  rw [off_edges (contained h) (fun x hx => f.off x (h hx))] at hs
  have hh := card_sdiff_add_card_eq_card (contained h)
  unfold weight paper
  linear_combination hs + 2*hh

theorem induced_row (h : R ⊆ f.holes) (x : K × K) :
    (∑ y ∈ R, bit (Link x y)) ≤ f.B.card := by
  rw [bit_sum]
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ hy => (mem_product.mp (h (mem_filter.mp hy).1)).1
  · intro y hy z hz he
    exact Prod.ext he (add_left_cancel (((mem_filter.mp hy).2.2).trans
      ((congrArg (x.1 * ·) he).trans (mem_filter.mp hz).2.2.symm)))

theorem induced_le (h : R ⊆ f.holes) : edges R R ≤ R.card*f.B.card := by
  have hi := sum_le_sum (s := R) fun x _ => induced_row h x
  rwa [sum_const,smul_eq_mul] at hi

omit [Fintype K] in
theorem induced_step {x : K × K} (hx : x ∉ R) :
    edges (insert x R) (insert x R) = edges R R + 2*∑ y ∈ R, bit (Link x y) := by
  have ht : ∑ y ∈ R, bit (Link y x) = ∑ y ∈ R, bit (Link x y) :=
    sum_congr rfl fun _ _ => congrArg bit (propext ⟨Link.symm,Link.symm⟩)
  have hn : ¬Link x x := fun h => h.1 rfl
  unfold edges
  simp_rw [sum_insert hx]
  rw [sum_add_distrib,ht]
  simp only [hn,bit_false]
  omega

end Frame
end
end C4Spectrum.Polarity
