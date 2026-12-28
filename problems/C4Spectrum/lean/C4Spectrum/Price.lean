import C4Spectrum.Split

/-! A family of upper bounds for splitting the hub. The first two
give the exact threshold for attaining the absolute split bound. -/
namespace C4Spectrum.Replace
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [Fintype K] [Fintype I] {H : SimpleGraph I} {B : I → K → Prop}

private theorem slot (k b : ℕ) : (2*k+1)*b ≤ b^2 + k*(k+1) := by
  zify
  have h : (b:ℤ) ≤ k ∨ (k:ℤ)+1 ≤ b := by omega
  rcases h with h|h
  · nlinarith [mul_nonneg (show (0:ℤ) ≤ k-b by omega) (show (0:ℤ) ≤ k+1-b by omega)]
  · nlinarith [mul_nonneg (show (0:ℤ) ≤ b-k by omega) (show (0:ℤ) ≤ b-(k+1) by omega)]

private theorem price (k d : ℕ) : (k+1)*d ≤ d^2 + (k+1)^2/4 := by
  have he : 4*((k+1)*d) ≤ 4*d^2 + (k+1)^2 := by
    zify
    nlinarith [sq_nonneg (2*(d:ℤ)-(k+1))]
  omega

theorem linear_bound (h : Free (total H B)) (k : ℕ) :
    2*k*Nat.card (total H B).edgeSet + Fintype.card I + k*Fintype.card K ≤
    2*k*(Fintype.card K*(Fintype.card K+1)^2/2) + Fintype.card I^2 +
      ((k+1)^2/4)*Fintype.card I + k^2*Fintype.card K := by
  have hw := sum_le_sum (s := univ) fun a _ => slot k (load B a)
  have he := sum_le_sum (s := univ) fun i _ => price k (deg H i)
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,smul_eq_mul] at hw he
  change (2*k+1)*wires B ≤ _ at hw
  change (k+1)*arcs H ≤ _ at he
  have ht := budget h
  have hs := congrArg (fun x => 2*k*x) (total_size H B)
  have ha := congrArg (fun x => k*x) (arcs_eq H)
  nlinarith only [hw,he,ht,hs,ha]

theorem second_bound (h : Free (total H B)) :
    4*Nat.card (total H B).edgeSet ≤ 4*(Fintype.card K*(Fintype.card K+1)^2/2) +
      Fintype.card I^2 + Fintype.card I + 2*Fintype.card K := by
  have hh := linear_bound h 2
  rw [show (2+1:ℕ)^2/4 = 2 by decide,show (2:ℕ)^2 = 4 by decide,show (2:ℕ)*2 = 4 by decide] at hh
  omega

theorem parity (r : ℕ) : r^2%2 = r%2 := by
  rw [pow_two,Nat.mul_mod]
  have : r%2 = 0 ∨ r%2 = 1 := by omega
  rcases this with h|h <;> simp [h]

theorem necessary (h : Free (total H B))
    (hm : Fintype.card K*(Fintype.card K+1)^2/2 + Fintype.card I^2/2 ≤
      Nat.card (total H B).edgeSet) :
    Fintype.card I^2/2 ≤ Fintype.card K + (Fintype.card I+1)/2 := by
  have := second_bound h
  have := parity (Fintype.card I)
  omega

end
end C4Spectrum.Replace
