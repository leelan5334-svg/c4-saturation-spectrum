import C4Spectrum.PairFan

/-! Exact counts in the split family. The t unmatched-to-the-centre
vertices have a maximum matching induced by reversing their order. -/
namespace C4Spectrum.Replace.Fan
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k t : ℕ}

theorem mate_row (i : Fin t) :
    (∑ j, bit (mate i j)) + bit (i = i.rev) = 1 := by
  by_cases hi : i = i.rev
  · have hz (j : Fin t) : ¬mate i j := fun e => e.1 (hi.trans e.2)
    simp [hz,show bit (i = i.rev) = 1 by simp [bit,hi.symm]]
  · have he : univ.filter (mate i) = ({i.rev} : Finset (Fin t)) := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun h => h.2.symm,by rintro rfl; exact ⟨hi,rfl⟩⟩
    rw [bit_sum,he,card_singleton]
    simp [hi]

theorem red_count (k t : ℕ) : Nat.card (H k t).edgeSet = k + t/2 := by
  have hw := sum_congr (s₁ := univ) rfl (fun i : Fin t => fun _ => mate_row i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hw
  have hh : (∑ i : Fin t, bit (i = i.rev)) ≤ 1 := by
    rw [bit_sum]
    exact card_le_one.mpr fun _ hi _ hj => fixed (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have ht := arcs_eq (H k t)
  simp only [arcs,H,Fintype.sum_option,Fintype.sum_sum_type,red,bit_true,bit_false,
    sum_const_zero,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,zero_add,add_zero] at ht
  unfold H
  omega

theorem full_row (i : Fin t) : (∑ j, bit (i ≠ j)) + 1 = t := by
  have he : univ.filter (fun j => i ≠ j) = univ.erase i := by ext; simp [ne_comm]
  rw [bit_sum,he,card_erase_add_one (mem_univ _),card_univ,Fintype.card_fin]

variable (u : Cuts k t)

def lost (u : Cuts k t) := u.R.card*u.D.card

theorem rectangles :
    (∑ i, ∑ j, bit (¬(i ∈ u.R ∧ j ∈ u.D))) + lost u = k*t := by
  have step (i : Fin k) (j : Fin t) :
      bit (¬(i ∈ u.R ∧ j ∈ u.D)) + bit (i ∈ u.R ∧ j ∈ u.D) = 1 := by
    by_cases he : i ∈ u.R ∧ j ∈ u.D <;> simp [he]
  have he := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun j _ => step i j
  have hz : (∑ i, ∑ j, bit (i ∈ u.R ∧ j ∈ u.D)) = lost u := by
    rw [← sum_product' _ _ (fun i j => bit (i ∈ u.R ∧ j ∈ u.D)),bit_sum]
    have eq : (univ ×ˢ univ).filter (fun x : Fin k × Fin t => x.1 ∈ u.R ∧ x.2 ∈ u.D) =
        u.R ×ˢ u.D := by ext; simp
    rw [eq,card_product]; rfl
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at he
  rwa [hz] at he

theorem blue_count : 2*Nat.card (J u).edgeSet + 2*lost u =
    2*k+t+2*(k*t)+t^2 := by
  have hc := rectangles u
  have h₁ := sum_congr (s₁ := univ) rfl fun i : Fin t => fun _ => full_row i
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← pow_two] at h₁
  have ht := arcs_eq (J u)
  have hs := sum_comm (s := univ) (t := univ)
    (f := fun i j => bit (¬(i ∈ u.R ∧ j ∈ u.D)))
  simp only [arcs,J,Fintype.sum_option,Fintype.sum_sum_type,blue,bit_true,bit_false,
    sum_const_zero,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,zero_add,
    sum_add_distrib,Fintype.card_sum] at ht
  unfold J
  omega

def layer (k t : ℕ) := 2*k+t+k*t+t^2/2

theorem count : Nat.card (J u).edgeSet + Nat.card (H k t).edgeSet + lost u = layer k t := by
  have he := blue_count u
  rw [red_count]
  unfold layer
  omega

end
end C4Spectrum.Replace.Fan
