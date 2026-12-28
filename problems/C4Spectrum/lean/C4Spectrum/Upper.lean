import C4Spectrum.Core
import Mathlib.Algebra.Order.Chebyshev

/-! Count two-step walks, including returns, to bound the extremal endpoint.
Everything is in natural-number arithmetic. -/

namespace C4Spectrum
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V}

def deg (G : SimpleGraph V) (v : V) := ∑ w, bit (G.Adj v w)

def common (G : SimpleGraph V) (v w : V) := ∑ z, bit (G.Adj v z ∧ G.Adj w z)

theorem two_walks (G : SimpleGraph V) :
    (∑ v, deg G v ^ 2) = ∑ v, ∑ w, common G v w := by
  have he (v w z : V) :
      bit (G.Adj v z ∧ G.Adj w z) = bit (G.Adj z v) * bit (G.Adj z w) := by
    rw [G.adj_comm v z,G.adj_comm w z]
    by_cases hv : G.Adj z v <;> by_cases hw : G.Adj z w <;> simp [hv,hw]
  unfold common deg
  simp_rw [he,pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]

theorem common_bound (h : Free G) (v : V) :
    (∑ w, common G v w) + 1 ≤ Fintype.card V + deg G v := by
  have hf : ∀ w, common G v w + bit (v = w) ≤ 1 + bit (v = w)*deg G v := by
    intro w
    by_cases he : v = w
    · subst w
      simp [common,deg,Nat.add_comm]
    · simp only [he,bit_false,zero_mul,add_zero,common,bit_sum]
      exact card_le_one.mpr (fun x hx y hy =>
        h he (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2
          (mem_filter.mp hy).2.1 (mem_filter.mp hy).2.2)
  have he : ∑ w, bit (v = w) = 1 := by
    rw [bit_sum]
    convert card_singleton v using 2
    ext
    simp [eq_comm]
  have hu := sum_le_sum (s := univ) fun w _ => hf w
  rwa [sum_add_distrib,sum_add_distrib,← sum_mul,he,sum_const,card_univ,smul_eq_mul,
    mul_one,one_mul] at hu

theorem square_bound (h : Free G) :
    (∑ v, deg G v ^ 2) + Fintype.card V ≤ Fintype.card V ^ 2 + arcs G := by
  rw [two_walks]
  have hu := sum_le_sum (s := univ) fun v _ => common_bound h v
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,
    sum_const,card_univ,smul_eq_mul,← pow_two] at hu
  exact hu

/-- The classical extremal inequality, written without square roots:
(2m)^2 ≤ n(n-1)n + 2mn. -/
theorem Realizes.extremal {n m : ℕ} (h : Realizes n m) :
    (2*m)^2 + n^2 ≤ n*(n^2+2*m) := by
  obtain ⟨V,inst,G,rfl,rfl,hf,_⟩ := h
  rw [← arcs_eq]
  have hc : arcs G ^ 2 ≤ Fintype.card V * ∑ v, deg G v ^ 2 := by
    simpa only [card_univ,Nat.cast_id,arcs,deg] using
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := deg G))
  calc
    _ ≤ Fintype.card V*(∑ v, deg G v ^ 2) + Fintype.card V^2 :=
      Nat.add_le_add_right hc _
    _ = Fintype.card V*((∑ v, deg G v ^ 2) + Fintype.card V) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (square_bound hf)

end
end C4Spectrum
