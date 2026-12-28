import C4Spectrum.Lift
import C4Spectrum.TwoColumns
import Mathlib.FieldTheory.Finite.GaloisField

/-! A recursive inclusion of saturation spectra on q²+q+1+h vertices.
This applies to every prime power q ≥ 3 and every h ≤ q. -/

namespace C4Spectrum
namespace Polarity
open SimpleGraph
open scoped Classical
noncomputable section
variable {K I : Type} [Field K]

theorem make_ports (e : I ↪ K) (A B : K → Pt K)
    (h₀ : ∀ a, inc (A a) (A a)) (hp : ∀ a, (graph K).Adj (A a) (B a))
    (haa : ∀ a b, inc (A a) (A b) → a = b)
    (hab : ∀ a b, inc (A a) (B b) → a = b)
    (hbb : ∀ a b, inc (B a) (B b) → a = b) :
    Lift.Ports (graph K) (fun i x => x = A (e i) ∨ x = B (e i)) := by
  refine ⟨fun i => ⟨_,_,(hp (e i)).ne,fun _ => Iff.rfl⟩,?_,?_,?_,?_⟩
  · intro i j x hi hj
    apply e.injective
    rcases hi with rfl|rfl <;> rcases hj with h|h
    · exact haa _ _ (by rw [← h]; exact h₀ _)
    · exact hab _ _ (by rw [← h]; exact h₀ _)
    · exact (hab _ _ (by rw [h]; exact h₀ _)).symm
    · exact hab _ _ (by rw [← h]; exact (hp _).2)
  · intro i j x y hx hy h
    apply e.injective
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact haa _ _ h.2
    · exact hab _ _ h.2
    · exact (hab _ _ h.symm.2).symm
    · exact hbb _ _ h.2
  · intro i x y w hx hy hw hw'
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · rfl
    · exact (absolute (h₀ _) (hp _) hw hw').elim
    · exact (absolute (h₀ _) (hp _) hw' hw).elim
    · rfl
  · intro i x hn
    rcases close (A (e i)) x with hx|ha|⟨w,hw,hw'⟩
    · exact (hn (Or.inl hx.symm)).elim
    · exact ⟨B (e i),A (e i),Or.inr rfl,(hp _).symm,ha⟩
    · exact ⟨A (e i),w,Or.inl rfl,hw,hw'⟩

variable [Fintype K]

theorem supply (hq : 3 ≤ Fintype.card K) (e : I ↪ K) :
    ∃ p : I → Pt K → Prop, Lift.Ports (graph K) p := by
  by_cases h : (2:K) = 0
  · obtain ⟨f,hf,hf'⟩ := two_columns h hq
    have dup (a : K) : a+a = 0 := by rw [← two_mul,h,zero_mul]
    have cancel (a b : K) (hs : a+b = 0) : a = b := add_right_cancel (hs.trans (dup b).symm)
    refine ⟨_,make_ports e (fun a => aff 0 a) (fun a => aff (f a) a) ?_ ?_ ?_ ?_ ?_⟩
    · intro a
      change a+a = 0*0
      rw [dup,zero_mul]
    · intro a
      refine ⟨?_,?_⟩
      · simp [aff,Ne.symm (hf _)]
      · change a+a = 0*f a
        rw [dup,zero_mul]
    · intro a b he
      exact cancel a b (he.trans (zero_mul _))
    · intro a b he
      exact cancel a b (he.trans (zero_mul _))
    · intro a b he
      exact (hf' a b he).elim
  · have twice (a : K) : a*a/2+a*a/2 = a*a := by
      rw [← mul_two,div_mul_cancel₀ _ h]
    refine ⟨_,make_ports e (fun a => aff a (a*a/2)) pole ?_ ?_ ?_ ?_ ?_⟩
    · exact twice
    · exact fun a => ⟨by simp [aff,pole],rfl⟩
    · intro a b he
      change a*a/2 + b*b/2 = a*b at he
      have hs : (a-b)^2 = 0 := by
        linear_combination -(twice a) - (twice b) + 2*he
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
    · exact fun _ _ he => he
    · exact fun _ _ he => False.elim he

theorem recursion_field (hq : 3 ≤ Fintype.card K) {h r : ℕ}
    (hh : h ≤ Fintype.card K) (hr : Realizes h r) :
    Realizes (Fintype.card K ^ 2 + Fintype.card K + 1 + h)
      (Fintype.card K * (Fintype.card K + 1)^2 / 2 + 2*h + r) := by
  rw [← order K,← size]
  apply Lift.transfer (rooted hq z) hr
  intro I inst hi
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (hi.le.trans hh)
  exact supply hq e

end
end Polarity

/-- Each attainable size on h vertices lifts by exactly E_q + 2h edges.
No assumption is made about a particular construction of the small graph. -/
theorem recursion {q h r : ℕ} (hp : IsPrimePow q) (hq : 3 ≤ q)
    (hh : h ≤ q) (hr : Realizes h r) :
    Realizes (q^2+q+1+h) (q*(q+1)^2/2+2*h+r) := by
  obtain ⟨p,k,hprime,hk,rfl⟩ := (isPrimePow_nat_iff q).mp hp
  let _ : Fact p.Prime := ⟨hprime⟩
  let K := GaloisField p k
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = p^k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk.ne'
  rw [← hc] at hq hh ⊢
  exact Polarity.recursion_field hq hh hr

end C4Spectrum
