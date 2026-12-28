import C4Spectrum.Cluster

/-! Count the three edges of each triangle, with upper and lower bounds
on the contribution from the matching on unused centres. -/
namespace C4Spectrum.Replace.Cluster
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {Y : Type} [Fintype Y] {t : ℕ} {g : Fin t → Y} (M : Matching g)

theorem count : Nat.card (H M).edgeSet = 3*t + Nat.card M.G.edgeSet := by
  have row (x : Leaves t) : ∑ y : Y, bit (g x.1 = y) = 1 := by
    rw [bit_sum,show univ.filter (fun y => g x.1 = y) = ({g x.1} : Finset Y) by
      ext; simp [eq_comm],card_singleton]
  have row' (x : Leaves t) : ∑ y : Leaves t, bit (flip x = y) = 1 := by
    rw [bit_sum,show univ.filter (fun y => flip x = y) = ({flip x} : Finset (Leaves t)) by
      ext; simp [eq_comm],card_singleton]
  have hs : (∑ y : Y, ∑ x : Leaves t, bit (g x.1 = y)) = t*2 := by
    rw [sum_comm]
    simp [row,Leaves]
  have he := arcs_eq (H M)
  have hg := arcs_eq M.G
  unfold arcs at hg
  simp only [arcs,H,Fintype.sum_sum_type,red,sum_add_distrib,row,row',hs,hg,
    sum_const,card_univ,Leaves,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    smul_eq_mul,mul_one] at he
  unfold H
  omega

theorem upper : 2*Nat.card M.G.edgeSet ≤ Fintype.card Y := by
  rw [← arcs_eq,arcs]
  have hs (a : Y) : ∑ b, bit (M.G.Adj a b) ≤ 1 := by
    rw [bit_sum]
    exact card_le_one.mpr fun _ hi _ hj => M.single _ _ _ (mem_filter.mp hi).2 (mem_filter.mp hj).2
  exact (sum_le_sum (s := univ) fun i _ => hs i).trans (by simp)

theorem lower (D : Finset Y) (hd : ∀ i, g i ∈ D) :
    Fintype.card Y ≤ 2*Nat.card M.G.edgeSet + D.card + 1 := by
  let miss := fun a : Y => a ∉ D ∧ ¬∃ b, M.G.Adj a b
  have hu : (∑ a, bit (miss a)) ≤ 1 := by
    rw [bit_sum]
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha',ha''⟩ := (mem_filter.mp ha).2
    obtain ⟨hb',hb''⟩ := (mem_filter.mp hb).2
    by_contra hn
    rcases M.total a b hn (by rintro ⟨i,rfl⟩; exact ha' (hd i))
        (by rintro ⟨i,rfl⟩; exact hb' (hd i)) with ht|ht
    · exact ha'' ht
    · exact hb'' ht
  have hs (a : Y) : 1 ≤ (∑ b, bit (M.G.Adj a b)) + bit (a ∈ D) + bit (miss a) := by
    by_cases ha : a ∈ D
    · simp [ha]; omega
    by_cases he : ∃ b, M.G.Adj a b
    · obtain ⟨b,hb⟩ := he
      have hp : 0 < ∑ b, bit (M.G.Adj a b) := by
        rw [bit_sum]
        exact card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
      omega
    · rw [show bit (miss a) = 1 by simp [show miss a from ⟨ha,he⟩]]
      omega
  have hh := sum_le_sum (s := univ) fun a _ => hs a
  have hx : (∑ a, bit (a ∈ D)) = D.card := by
    rw [bit_sum]
    congr 1
    ext; simp
  rw [sum_const,card_univ,smul_eq_mul,mul_one,sum_add_distrib,sum_add_distrib,hx] at hh
  rw [← arcs_eq,arcs]
  omega

end
end C4Spectrum.Replace.Cluster
