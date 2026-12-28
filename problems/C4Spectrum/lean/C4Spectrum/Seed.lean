import C4Spectrum.Upper

/-! A vertex-minimal seed misses a desired edge count by at most the
square root of its order. Only an initial free graph, not its extremality,
is needed. -/
namespace C4Spectrum
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem small_degree [Nonempty V] (hf : Free G) :
    ∃ v, deg G v ^ 2 + 1 ≤ Fintype.card V + deg G v := by
  by_contra! h
  have hs := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset V).Nonempty)
    (fun x _ => h x)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul,← pow_two,
    sum_const,card_univ,smul_eq_mul,mul_one] at hs
  exact (square_bound hf).not_gt hs

theorem complete (hf : Free G) :
    ∃ m, Nat.card G.edgeSet ≤ m ∧ Realizes (Fintype.card V) m := by
  let S : Set (SimpleGraph V) := {H | G ≤ H ∧ Free H}
  have hfin : S.Finite := Set.toFinite S
  obtain ⟨H,⟨hle,hfree⟩,hmax⟩ := hfin.exists_maximal ⟨G,le_rfl,hf⟩
  refine ⟨Nat.card H.edgeSet,?_,V,inferInstance,H,rfl,rfl,hfree,?_⟩
  · rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← G.edgeFinset_card,
      ← H.edgeFinset_card]
    exact card_le_card (edgeFinset_mono hle)
  · intro J hj hjf
    exact hj.not_ge (hmax ⟨hle.trans hj.le,hjf⟩ hj.le)

def without (G : SimpleGraph V) (v : V) : SimpleGraph ↥(univ.erase v) :=
  G.comap (fun x => x.val)

theorem without_free (hf : Free G) (v : V) : Free (without G v) := by
  intro x y a b hxy h₁ h₂ h₃ h₄
  exact Subtype.ext (hf (fun h => hxy (Subtype.ext h)) h₁ h₂ h₃ h₄)

theorem without_size (G : SimpleGraph V) (v : V) :
    Nat.card (without G v).edgeSet + deg G v = Nat.card G.edgeSet := by
  let f (x y : V) := bit (G.Adj x y)
  let s := univ.erase v
  have hv : v ∈ (univ : Finset V) := mem_univ _
  have hs : arcs (without G v) = ∑ x ∈ s, ∑ y ∈ s, f x y := by
    simp only [arcs,without,SimpleGraph.comap,univ_eq_attach]
    rw [← sum_attach s (fun x => ∑ y ∈ s, f x y)]
    exact sum_congr rfl fun x _ => sum_attach s (fun y => f x.val y)
  have ht : ∑ x ∈ s, f x v = deg G v := by
    have step := sum_erase_add univ (fun x => f x v) hv
    rw [show f v v = 0 by simp [f],add_zero] at step
    rw [step]
    exact sum_congr rfl fun x _ => congrArg bit (propext (G.adj_comm x v))
  have hm (x : V) : (∑ y ∈ s, f x y) + f x v = ∑ y, f x y :=
    sum_erase_add univ (fun y => f x y) hv
  have he := sum_congr (s₁ := s) rfl fun x _ => hm x
  rw [sum_add_distrib,← hs,ht] at he
  have hh := sum_erase_add univ (fun x => ∑ y, f x y) hv
  change (∑ x ∈ s, ∑ y, f x y) + deg G v = arcs G at hh
  rw [← he,arcs_eq,arcs_eq] at hh
  omega

/-- Whenever a free graph on h vertices has at least r edges, a saturated
graph on some t ≤ h has exactly r+s edges with s² ≤ t. -/
theorem small_seed (hf : Free G) {r : ℕ} (hr : r ≤ Nat.card G.edgeSet) :
    ∃ t s, t ≤ Fintype.card V ∧ s ^ 2 ≤ t ∧ Realizes t (r+s) := by
  let P (t : ℕ) := ∃ m, r ≤ m ∧ Realizes t m
  obtain ⟨m,hm,hg⟩ := complete hf
  have ex : ∃ t, P t := ⟨_,m,hr.trans hm,hg⟩
  have lower := Nat.find_min' ex (m := Fintype.card V) ⟨m,hr.trans hm,hg⟩
  obtain ⟨e,he,hrz⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,e-r,lower,?_,by rwa [Nat.add_sub_of_le he]⟩
  obtain ⟨W,inst,F,hw,hcard,hfree,_⟩ := hrz
  by_cases hem : Nonempty W
  · obtain ⟨v,hv⟩ := small_degree hfree
    obtain ⟨l,hl,hrl⟩ := complete (without_free hfree v)
    have hl' : l < r := by
      by_contra! hr'
      apply Nat.find_min ex (m := Fintype.card ↥((univ : Finset W).erase v)) _ ⟨l,hr',hrl⟩
      rw [Fintype.card_coe,← hw,← card_univ]
      exact card_erase_lt_of_mem (mem_univ v)
    have hdeg := without_size F v
    have hsmall : (e-r)+1 ≤ deg F v := by omega
    rw [← hw]
    nlinarith [Nat.pow_le_pow_left hsmall 2]
  · have hn : IsEmpty W := not_nonempty_iff.mp hem
    have hz : arcs F = 0 := by simp [arcs]
    rw [arcs_eq] at hz
    have : e-r = 0 := by omega
    simp [this]

end
end C4Spectrum
