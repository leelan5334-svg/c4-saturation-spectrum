import C4Spectrum.Replace

/-! An upper bound for every C₄-free replacement that attaches only
to the neighbours of the deleted point. No saturation hypothesis. -/
namespace C4Spectrum.Replace
open Finset SimpleGraph Lift
open scoped Classical
noncomputable section
variable {V I K : Type} [Fintype V] [Fintype I] [Fintype K]

def hits (G : SimpleGraph V) (f : I → V) (z : V) := ∑ i, bit (G.Adj (f i) z)

theorem hit_bound {G : SimpleGraph V} (h : Free G) (f : I ↪ V) :
    (∑ z, hits G f z ^ 2) + Fintype.card I ≤ Fintype.card I ^ 2 + ∑ z, hits G f z := by
  have step (i j : I) : common G (f i) (f j) + bit (i = j) ≤
      1 + bit (i = j)*deg G (f i) := by
    by_cases he : i = j
    · subst j
      simp [common,deg,Nat.add_comm]
    · simp only [he,bit_false,zero_mul,add_zero,common,bit_sum]
      exact card_le_one.mpr (fun a ha b hb =>
        h (f.injective.ne he) (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2
          (mem_filter.mp hb).2.1 (mem_filter.mp hb).2.2)
  have row (i : I) : (∑ j, common G (f i) (f j)) + 1 ≤ Fintype.card I + deg G (f i) := by
    have hd : ∑ j, bit (i = j) = 1 := by
      rw [bit_sum]
      convert card_singleton i using 2
      ext
      simp [eq_comm]
    have he := sum_le_sum (s := univ) fun j _ => step i j
    rwa [sum_add_distrib,sum_add_distrib,← sum_mul,hd,sum_const,card_univ,smul_eq_mul,
      mul_one,one_mul] at he
  have whole := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,
    sum_const,card_univ,smul_eq_mul,← pow_two] at whole
  have ht : ∑ z, hits G f z = ∑ i, deg G (f i) := sum_comm
  have ht' : ∑ z, hits G f z ^ 2 = ∑ i, ∑ j, common G (f i) (f j) := by
    have he (i j : I) (z : V) : bit (G.Adj (f i) z ∧ G.Adj (f j) z) =
        bit (G.Adj (f i) z)*bit (G.Adj (f j) z) := by
      by_cases hi : G.Adj (f i) z <;> by_cases hj : G.Adj (f j) z <;> simp [hi,hj]
    unfold common hits
    simp_rw [he,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rwa [ht,ht']

def load (B : I → K → Prop) (a : K) := ∑ i, bit (B i a)

variable [Field K] {H : SimpleGraph I} {B : I → K → Prop}

theorem budget (h : Free (total H B)) :
    (∑ a, load B a ^ 2) + (∑ i, deg H i ^ 2) + Fintype.card I ≤
      Fintype.card I ^ 2 + (wires B + arcs H) := by
  have ht := hit_bound h (I := I) ⟨Sum.inr,Sum.inr_injective⟩
  have hd (i : I) : (∑ j, bit (H.Adj j i)) = deg H i := by
    exact sum_congr rfl fun _ _ => congrArg bit (propext (H.adj_comm _ _))
  simp only [hits,Fintype.sum_sum_type,Function.Embedding.coeFn_mk,total,glue,port,
    bit_false,sum_const_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,hd] at ht
  exact ht

/-- With r replacement vertices, the net gain above the polarity count
is at most floor(r²/2) = choose(r,2)+floor(r/2). -/
theorem split_bound (h : Free (total H B)) :
    2*Nat.card (total H B).edgeSet ≤
      2*(Fintype.card K*(Fintype.card K+1)^2/2) + Fintype.card I ^ 2 := by
  have hl (s : ℕ) : 3*s ≤ s^2+2 := by
    by_cases h₀ : s = 0
    · simp [h₀]
    by_cases h₁ : s = 1
    · simp [h₁]
    have hs : 2 ≤ s := by omega
    nlinarith [Nat.mul_le_mul_left s hs]
  have hd (d : ℕ) : 2*d ≤ d^2+1 := by
    by_cases hd : d = 0
    · simp [hd]
    have he : 1 ≤ d := by omega
    nlinarith
  have hw := sum_le_sum (s := univ) fun a _ => hl (load B a)
  have he := sum_le_sum (s := univ) fun i _ => hd (deg H i)
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,smul_eq_mul] at hw he
  change 3*wires B ≤ _ at hw
  change 2*arcs H ≤ _ at he
  have ht := budget h
  have hs := total_size H B
  have ha := arcs_eq H
  omega

end
end C4Spectrum.Replace
