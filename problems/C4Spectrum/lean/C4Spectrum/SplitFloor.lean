import C4Spectrum.SplitScarcity

/-! Sharp lower bound for every saturated split with q ≥ h.
No assumption is made on the internal graph or the incidences. -/
namespace C4Spectrum.Replace
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Floor
variable {I K : Type} [Fintype I] [Fintype K]
  {H : SimpleGraph I} {B : I → K → Prop} {c : I} {a : K}

omit [Fintype K] in
theorem unit_sum (x : I) : ∑ i, bit (i=x) = 1 := by
  rw [bit_sum,show univ.filter (fun i => i=x) = {x} by ext; simp,card_singleton]

variable [Field K] (hp : Paths (total H B))
include hp

theorem overall (hc : Alone B a c) :
    3*Fintype.card I ≤ (∑ i, pay H B c i) + 3 := by
  by_cases low : ∃ x, x ≠ c ∧ pay H B c x < 3
  · obtain ⟨x,hx,hl⟩ := low
    obtain ⟨h₁,h₂,v,hv,h₃⟩ := scarcity hp hc hx hl
    have hh (i : I) : 3+bit (i=v) ≤ pay H B c i + 3*bit (i=c) + bit (i=x) := by
      by_cases he : i = v
      · subst i
        simp only [bit]
        split_ifs <;> omega
      rw [show bit (i=v) = 0 by simp [bit,he]]
      by_cases hi : i = c
      · rw [show bit (i=c) = 1 by simp [bit,hi]]
        omega
      by_cases hj : i = x
      · subst i
        rw [show bit (x=x) = 1 by simp [bit]]
        omega
      have ht : 3 ≤ pay H B c i := by
        by_contra! h
        exact hj (lonely_unique hp (scarcity hp hc hi h).2.1 h₂)
      omega
    have hw := sum_le_sum (s := univ) fun i _ => hh i
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,unit_sum,unit_sum,unit_sum,
      sum_const,card_univ,smul_eq_mul] at hw
    omega
  · have hh (i : I) : 3 ≤ pay H B c i + 3*bit (i=c) := by
      by_cases he : i = c
      · rw [show bit (i=c) = 1 by simp [bit,he]]
        omega
      · exact (le_of_not_gt (fun h => low ⟨i,he,h⟩)).trans (Nat.le_add_right _ _)
    have hw := sum_le_sum (s := univ) fun i _ => hh i
    rw [sum_add_distrib,← mul_sum,unit_sum,sum_const,card_univ,smul_eq_mul] at hw
    omega

omit [Fintype K] in
theorem matched : Fintype.card I ≤ 2*Nat.card H.edgeSet+1 := by
  have h₁ (x : I) : 1 ≤ (∑ y, bit (H.Adj x y)) + bit (Lonely H x) := by
    by_cases hx : Lonely H x
    · rw [show bit (Lonely H x) = 1 by simp [bit,hx]]
      omega
    unfold Lonely at hx
    push Not at hx
    obtain ⟨y,hy⟩ := hx
    have ht : bit (H.Adj x y) ≤ ∑ z, bit (H.Adj x z) :=
      single_le_sum (f := fun z => bit (H.Adj x z)) (fun _ _ => Nat.zero_le _) (mem_univ _)
    rw [show bit (H.Adj x y) = 1 by simp [bit,hy]] at ht
    omega
  have h₂ : ∑ x, bit (Lonely H x) ≤ 1 := by
    rw [bit_sum]
    exact card_le_one.mpr fun i hi j hj =>
      lonely_unique hp (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have h₃ := sum_le_sum (s := univ) fun i _ => h₁ i
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at h₃
  change Fintype.card I ≤ arcs H + _ at h₃
  rw [arcs_eq] at h₃
  omega

theorem floor_bound (c₀ : I) (hsize : Fintype.card I ≤ Fintype.card K+1) :
    3*Fintype.card I + 2*Fintype.card K ≤ 2*Nat.card H.edgeSet + 2*wires B + 3 := by
  have hall := covered hp c₀
  by_cases hs : ∃ a c, Alone B a c
  · obtain ⟨a,c,hc⟩ := hs
    have := overall hp hc
    have := budget H c hall
    omega
  have hspan (a : K) : 2 ≤ load B a := by
    obtain ⟨x,hx⟩ := hall a
    by_contra! hl
    apply hs
    refine ⟨a,x,fun y => ⟨fun hy => ?_,by rintro rfl; exact hx⟩⟩
    by_contra hn
    exact hl.not_ge (twice_seen hy hx hn)
  have hw := sum_le_sum (s := univ) fun a _ => hspan a
  rw [sum_const,card_univ,smul_eq_mul] at hw
  change Fintype.card K*2 ≤ wires B at hw
  have := matched hp
  omega

end Floor

theorem SplitAt.lower {K : Type} [Field K] [Fintype K] {h g : ℕ}
    (hs : SplitAt K h g) (hw : h ≤ Fintype.card K) : 3*h ≤ 2*g := by
  obtain ⟨I,ft,H,B,hc,hf,hm,he⟩ := hs
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have ht := Floor.floor_bound (Minimum.paths hf hm) i (by omega)
  have hh := total_size H B
  omega

end
end C4Spectrum.Replace
