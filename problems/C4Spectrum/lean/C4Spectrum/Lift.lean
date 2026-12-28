import C4Spectrum.Core

/-! Inserting a smaller saturated graph at an induced matching.
Every new vertex has two private old neighbours. -/

namespace C4Spectrum.Lift
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V I : Type} {G : SimpleGraph V} {F : SimpleGraph I}

structure Ports (G : SimpleGraph V) (p : I → V → Prop) : Prop where
  two : ∀ i, ∃ a b, a ≠ b ∧ ∀ x, p i x ↔ x = a ∨ x = b
  lone : ∀ i j x, p i x → p j x → i = j
  apart : ∀ i j x y, p i x → p j y → G.Adj x y → i = j
  safe : ∀ i x y z, p i x → p i y → G.Adj x z → G.Adj y z → x = y
  cover : ∀ i x, ¬p i x → ∃ y z, p i y ∧ G.Adj y z ∧ G.Adj z x

def glue (G : SimpleGraph V) (F : SimpleGraph I) (p : I → V → Prop) : SimpleGraph (V ⊕ I) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr i => p i x
    | .inr i, .inl x => p i x
    | .inr i, .inr j => F.Adj i j
  symm.symm := by
    rintro (x|i) (y|j) h <;> first | exact h | exact G.symm.symm _ _ h | exact F.symm.symm _ _ h
  loopless.irrefl := by
    rintro (x|i)
    · exact G.irrefl
    · exact F.irrefl

variable {p : I → V → Prop}

theorem free (hg : Free G) (hf : Free F) (hp : Ports G p) : Free (glue G F p) := by
  have hl := hp.lone
  have ha := hp.apart
  have hs := hp.safe
  have hn (i j) : F.Adj i j → i ≠ j := fun h => h.ne
  rintro (x|i) (y|j) (a|k) (b|l) hne h₁ h₂ h₃ h₄ <;>
    simp only [glue, ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at * <;>
    first | exact hg hne h₁ h₂ h₃ h₄ | exact hf hne h₁ h₂ h₃ h₄ |
      grind [SimpleGraph.adj_comm]

theorem maximal (paths : ∀ x y, x ≠ y → ¬G.Adj x y → Three G x y)
    (hf : ∀ H : SimpleGraph I, F < H → ¬Free H) (hp : Ports G p) :
    ∀ H, glue G F p < H → ¬Free H := by
  intro H hH hfree
  have same : H.comap Sum.inr ≤ F := by
    by_contra hn
    have le : F ≤ H.comap Sum.inr := by
      rw [le_iff_adj]
      exact fun x y h => (le_iff_adj.mp hH.le) (.inr x) (.inr y) h
    apply hf _ (lt_of_le_not_ge le hn)
    intro x y u v hxy hxu hyu hxv hyv
    exact Sum.inr.inj (hfree (fun e => hxy (Sum.inr.inj e)) hxu hyu hxv hyv)
  have force {x y} (hxy : H.Adj x y) (hno : ¬(glue G F p).Adj x y)
      (hpath : Three (glue G F p) x y) : False := by
    obtain ⟨a,b,h₁,h₂,h₃⟩ := hpath
    have hxb : x ≠ b := by rintro rfl; exact hno h₃
    have hay : a ≠ y := by rintro rfl; exact hno h₁
    exact hay (hfree hxb (hH.le h₁) (hH.le h₂.symm) hxy (hH.le h₃))
  have cross (i x) (hx : H.Adj (.inr i) (.inl x)) : p i x := by
    by_contra hn
    obtain ⟨a,b,ha,hb,hc⟩ := hp.cover i x hn
    exact force hx hn ⟨.inl a,.inl b,ha,hb,hc⟩
  apply hH.not_ge
  rw [le_iff_adj]
  rintro (x|i) (y|j) hxy
  · by_contra hn
    obtain ⟨a,b,ha,hb,hc⟩ := paths x y (fun e => hxy.ne (congrArg Sum.inl e)) hn
    exact force hxy hn ⟨.inl a,.inl b,ha,hb,hc⟩
  · exact cross j x hxy.symm
  · exact cross i y hxy
  · exact (le_iff_adj.mp same) i j hxy

theorem count [Fintype V] [Fintype I] (hp : Ports G p) (F : SimpleGraph I) :
    Nat.card (glue G F p).edgeSet =
      Nat.card G.edgeSet + 2 * Fintype.card I + Nat.card F.edgeSet := by
  have hrow (i : I) : ∑ x, bit (p i x) = 2 := by
    obtain ⟨a,b,hab,h⟩ := hp.two i
    rw [bit_sum]
    have he : univ.filter (p i) = {a,b} := by ext; simp [h]
    rw [he]
    simp [hab]
  have htotal : ∑ i : I, ∑ x, bit (p i x) = 2 * Fintype.card I := by
    simp [hrow,mul_comm]
  have ht : ∑ x, ∑ i : I, bit (p i x) = 2 * Fintype.card I := by
    rw [sum_comm,htotal]
  have he : arcs (glue G F p) = arcs G + arcs F + 4 * Fintype.card I := by
    simp only [arcs, Fintype.sum_sum_type, glue, sum_add_distrib, htotal, ht]
    omega
  rw [arcs_eq, arcs_eq, arcs_eq] at he
  omega

theorem transfer [Fintype V] {o : V} (base : Rooted G o)
    {n m : ℕ} (small : Realizes n m)
    (supply : ∀ (I : Type) [Fintype I], Fintype.card I = n →
      ∃ p : I → V → Prop, Ports G p) :
    Realizes (Fintype.card V + n) (Nat.card G.edgeSet + 2*n + m) := by
  obtain ⟨I,inst,F,hi,hf,hfree,hmax⟩ := small
  obtain ⟨p,hp⟩ := supply I hi
  refine ⟨V ⊕ I,inferInstance,glue G F p,?_,?_,free base.free hfree hp,
    maximal base.paths hmax hp⟩
  · rw [Fintype.card_sum,hi]
  · rw [count hp,hi,hf]

end
end C4Spectrum.Lift
