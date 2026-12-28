import C4Spectrum.Field

/-! Directed edge counts. Deleting k off-diagonal points removes sk edges
minus the number induced on the deleted set. A root restores |K| edges. -/

namespace C4Spectrum
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {K : Type} [Field K]

def edges (A B : Finset (K × K)) := ∑ x ∈ A, ∑ y ∈ B, bit (Link x y)

theorem edges_comm (A B : Finset (K × K)) : edges A B = edges B A := by
  unfold edges
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [show Link y x = Link x y from propext ⟨Link.symm,Link.symm⟩]

theorem edges_union [DecidableEq K] {A B C : Finset (K × K)} (hd : Disjoint A B) :
    edges (A ∪ B) C = edges A C + edges B C := by
  unfold edges
  rw [sum_union hd]

theorem edges_union_right [DecidableEq K] {A B C : Finset (K × K)} (hd : Disjoint A B) :
    edges C (A ∪ B) = edges C A + edges C B := by
  rw [edges_comm,edges_union hd,edges_comm A,edges_comm B]

theorem edges_split [DecidableEq K] {T R : Finset (K × K)} (sub : R ⊆ T) :
    edges (T \ R) (T \ R) + 2 * edges R T = edges T T + edges R R := by
  have hd : Disjoint (T \ R) R :=
    disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hx).2 hy)
  have h₁ : edges T T = edges (T \ R) (T \ R) + edges (T \ R) R + edges R T := by
    calc
      _ = edges ((T \ R) ∪ R) T := by rw [sdiff_union_of_subset sub]
      _ = edges (T \ R) T + edges R T := edges_union hd
      _ = _ := by
        have h : edges (T \ R) T = edges (T \ R) (T \ R) + edges (T \ R) R := by
          convert edges_union_right (C := T \ R) hd using 1
          rw [sdiff_union_of_subset sub]
        rw [h]
  have h₂ : edges R T = edges (T \ R) R + edges R R := by
    rw [edges_comm R T]
    convert edges_union (C := R) hd using 1
    rw [sdiff_union_of_subset sub]
  omega

theorem arcs_plane (P : Finset (K × K)) : arcs (plane P) = edges P P := by
  unfold arcs edges
  simp only [plane,univ_eq_attach]
  rw [← sum_attach P (fun x => ∑ y ∈ P, bit (Link x y))]
  exact sum_congr rfl fun x _ => sum_attach P (fun y => bit (Link x.val y))

variable [Fintype K]

def box (S : Finset K) : Finset (K × K) := S ×ˢ univ

omit [Field K] in
theorem box_card (S : Finset K) : (box S).card = S.card * Fintype.card K := by
  simp [box]

private theorem bit_eq_sum {X : Type} [Fintype X] (x : X) :
    ∑ y, bit (y = x) = 1 := by
  rw [bit_sum]
  convert card_singleton x using 2
  ext
  simp

theorem arcs_core {P : Finset (K × K)} (h₀ : ∀ w, ((0:K),w) ∈ P) :
    arcs (core P) = edges P P + 2 * Fintype.card K := by
  rw [core,arcs_node,arcs_plane]
  have hz : (∑ x : ↥P, bit (x.val.1 = 0)) = Fintype.card K := by
    rw [univ_eq_attach,sum_attach P (fun x => bit (x.1 = 0)),bit_sum]
    have he : P.filter (fun x => x.1 = 0) = (univ : Finset K).image (Prod.mk 0) := by
      ext ⟨a,u⟩
      simp only [mem_filter,mem_image,mem_univ,true_and,Prod.mk.injEq]
      constructor
      · rintro ⟨_,rfl⟩; exact ⟨u,rfl,rfl⟩
      · rintro ⟨v,rfl,rfl⟩; exact ⟨h₀ _,rfl⟩
    rw [he,card_image_of_injective _ (by intro a b e; exact (Prod.mk.inj e).2),card_univ]
  rw [hz]

def diagonal (x : K × K) := x.2 + x.2 = x.1 * x.1

theorem row_card {S : Finset K} {x : K × K} (hx : x ∈ box S) :
    (∑ y ∈ box S, bit (Link x y)) + bit (diagonal x) = S.card := by
  have ht : ∑ y ∈ box S, bit (x.2 + y.2 = x.1*y.1) = S.card := by
    unfold box
    rw [sum_product]
    refine (sum_congr rfl (g := fun _ => 1) ?_).trans (by simp)
    intro a _
    simp only [← eq_sub_iff_add_eq',bit_eq_sum]
  have ha : (∑ y ∈ box S, if y = x then bit (diagonal x) else 0) = bit (diagonal x) := by
    rw [sum_ite_eq' (box S) x (fun _ => bit (diagonal x)),ite_eq_left_iff]
    simp [hx]
  rw [← ha,← sum_add_distrib,← ht]
  apply sum_congr rfl
  intro y _
  by_cases hy : x = y
  · subst y
    simp [Link,diagonal]
  · simp [Link,hy,Ne.symm hy]

theorem box_edges (S : Finset K) (h₂ : (2 : K) ≠ 0) :
    edges (box S) (box S) + S.card = Fintype.card K * S.card^2 := by
  have hd : ∑ x ∈ box S, bit (diagonal x) = S.card := by
    unfold box
    rw [sum_product]
    refine (sum_congr rfl (g := fun _ => 1) ?_).trans (by simp)
    intro a _
    have hx (x : K) : diagonal (a,x) ↔ x = a*a/2 := by
      rw [eq_div_iff h₂]
      simp [diagonal,mul_two]
    simp only [hx,bit_eq_sum]
  unfold edges
  rw [← hd,← sum_add_distrib]
  calc
    _ = ∑ _x ∈ box S, S.card := sum_congr rfl fun _ hx => row_card hx
    _ = _ := by rw [sum_const,box_card,smul_eq_mul,hd]; ring

theorem off_edges {S : Finset K} {R : Finset (K × K)}
    (sub : R ⊆ box S) (off : ∀ x ∈ R, ¬diagonal x) :
    edges R (box S) = R.card * S.card := by
  unfold edges
  refine (sum_congr rfl (g := fun _ => S.card) ?_).trans (by simp)
  intro x hx
  simpa [off x hx] using row_card (sub hx)

theorem deletion_formula [DecidableEq K] {S : Finset K} {R : Finset (K × K)}
    (sub : R ⊆ box S) (off : ∀ x ∈ R, ¬diagonal x)
    (h₀ : ∀ w, ((0:K),w) ∈ box S \ R) (h₂ : (2 : K) ≠ 0) :
    arcs (core (box S \ R)) + S.card + 2 * (R.card * S.card) =
      Fintype.card K * S.card^2 + 2*Fintype.card K + edges R R := by
  rw [arcs_core h₀]
  have h := edges_split sub
  rw [off_edges sub off] at h
  have := box_edges S h₂
  omega

end
end C4Spectrum
