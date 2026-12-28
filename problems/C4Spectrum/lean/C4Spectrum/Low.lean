import C4Spectrum.Skeleton

/-! Low edge counts. One skeleton and up to three new vertices realize
all four residue classes of the excess. A triangle with three pendant
leaves supplies the remaining even-order minimum. -/

namespace C4Spectrum
open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Skeleton
open V

theorem low_family (u j d n m : ℕ) (hj : j ≤ 3)
    (hn : 4*u+5+j+2*d = n) (hm : 8*u+5+2*j+3*d = m) : Realizes n m := by
  have h₀ := mid_root u
  have e₀ := tip_bare u false
  have h₁ := (hub_root u false).cap_neighbor e₀ h₀ (hub_bare u false).1
  have e₁ := (hub_bare u false).lift (o := V.hub false) (a := tip false (exposed u false))
    (by simp)
  have h₂ := h₁.cap e₁
  have e₂ := ((hub_bare u true).lift (o := V.hub false) (a := tip false (exposed u false))
    (by simp)).lift (o := some mid) (a := some (hub false)) (by simp)
  have h₃ := h₂.cap e₂
  interval_cases j
  · apply h₀.realizes (t := d)
    · rw [card]; omega
    · rw [arcs_graph]; omega
  · apply h₁.realizes (t := d)
    · rw [Fintype.card_option,card]; omega
    · rw [arcs_cap e₀,arcs_graph]; omega
  · apply h₂.realizes (t := d)
    · rw [Fintype.card_option,Fintype.card_option,card]; omega
    · rw [arcs_cap e₁,arcs_cap e₀,arcs_graph]; omega
  · apply h₃.realizes (t := d)
    · rw [Fintype.card_option,Fintype.card_option,Fintype.card_option,card]; omega
    · rw [arcs_cap e₂,arcs_cap e₁,arcs_cap e₀,arcs_graph]; omega

end Skeleton

namespace Leaves
abbrev V := Bool × Fin 3

def rel (x y : V) : Prop :=
  (x.1 = false ∧ y.1 = false ∧ x.2 ≠ y.2) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2)

def graph : SimpleGraph V where
  Adj := rel
  symm.symm := by unfold rel; grind
  loopless.irrefl := by intro x; simp [rel]

theorem rooted : Rooted graph (false,0) := by
  constructor
  · rintro ⟨a,i⟩ ⟨b,j⟩ ⟨c,k⟩ ⟨d,l⟩
    simp only [graph,rel,Prod.mk.injEq,ne_eq]
    grind [cases Bool]
  · simp only [graph,Three,rel]
    decide +kernel
  · simp only [graph,rel]
    decide +kernel

theorem count : arcs graph = 12 := by
  unfold arcs
  simp only [graph,rel,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ]
  simp

theorem even_base (d n m : ℕ) (hn : 6+2*d = n) (hm : 6+3*d = m) : Realizes n m := by
  apply rooted.realizes (t := d)
  · simpa [V] using hn
  · rw [count]; omega

end Leaves

/-- A full interval for all orders n ≥ 5, including both parities of n. -/
theorem low_range {n m : ℕ} (hn : 5 ≤ n)
    (hl : (3*n-5)/2 ≤ m) (hu : m ≤ 2*n-5) : Realizes n m := by
  by_cases hs : 3*n ≤ 2*m+5
  · let w := 2*m+5-3*n
    exact Skeleton.low_family (w/4) (w%4) (2*n-5-m) n m (by omega)
      (by unfold w; omega) (by unfold w; omega)
  · exact Leaves.even_base ((n-6)/2) n m (by omega) (by omega)

end
end C4Spectrum
