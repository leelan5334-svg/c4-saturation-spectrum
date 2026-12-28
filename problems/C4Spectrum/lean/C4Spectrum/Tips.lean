import C4Spectrum.Assembly
import C4Spectrum.Upper

/-! Three-step paths, and the roots supporting a leaf or a pendant triangle.
These roots form a clique. -/
namespace C4Spectrum
open SimpleGraph Finset Lift
open scoped Classical
noncomputable section
variable {V : Type} {G : SimpleGraph V} {x y v w : V}

def Paths (G : SimpleGraph V) : Prop := ∀ x y, x ≠ y → ¬G.Adj x y → Three G x y

namespace Minimum

def plus (G : SimpleGraph V) {x y : V} (h : x ≠ y) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)
  symm.symm := by
    intro a b he
    rcases he with e|e|e
    · exact Or.inl e.symm
    · exact Or.inr (Or.inr e.symm)
    · exact Or.inr (Or.inl e.symm)
  loopless.irrefl := by
    intro a
    simp only [SimpleGraph.irrefl,false_or]
    grind

theorem old_edge (h : x ≠ y) (hn : ¬Three G x y)
    {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : (plus G h).Adj a b) (hbc : (plus G h).Adj b c)
    (hcd : (plus G h).Adj c d) (hda : (plus G h).Adj d a) : G.Adj a b := by
  have hb := hbc.ne
  have hd := hda.ne
  simp only [plus] at hab hbc hcd hda
  rcases hab with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  · exact (hn (Three.symm ⟨c,d,by grind,by grind,by grind⟩)).elim
  · exact (hn ⟨c,d,by grind,by grind,by grind⟩).elim

theorem paths (hf : Free G) (hm : Full G) : Paths G := by
  intro x y hn he
  by_contra h
  have hlt : G < plus G hn := by
    apply lt_of_le_not_ge
    · exact le_iff_adj.mpr fun _ _ e => Or.inl e
    · intro e
      exact he (le_iff_adj.mp e x y (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  apply hm _ hlt
  intro a c b d hac hab hcb had hcd
  by_contra hbd
  exact hbd (hf hac (old_edge hn h hac hbd hab hcb.symm hcd had.symm)
    (old_edge hn h hac.symm hbd hcb hab.symm had hcd.symm)
    (old_edge hn h hac (Ne.symm hbd) had hcd.symm hcb hab.symm)
    (old_edge hn h hac.symm (Ne.symm hbd) hcd had.symm hab hcb.symm))

def Tip (G : SimpleGraph V) (x v : V) : Prop :=
  G.Adj x v ∧ ∀ a, G.Adj x a → a ≠ v →
    G.Adj a v ∧ ∀ b, G.Adj a b → b ≠ x → b = v

def Centre (G : SimpleGraph V) (v : V) : Prop := ∃ x, Tip G x v

theorem roots (hp : Paths G) (hv : Centre G v) (hw : Centre G w) (hne : v ≠ w) :
    G.Adj v w := by
  obtain ⟨x,hx⟩ := hv
  obtain ⟨y,hy⟩ := hw
  by_cases he : x = y
  · subst y
    exact (hy.2 v hx.1 hne).1
  by_cases ha : G.Adj x y
  · by_cases h : y = v
    · rw [← h]; exact hy.1
    have hw' : w = x := by
      by_contra hn
      exact hne ((hx.2 y ha h).2 w hy.1 hn).symm
    rw [hw']
    exact hx.1.symm
  obtain ⟨a,b,h₁,h₂,h₃⟩ := hp x y he ha
  by_cases hv' : a = v
  · subst a
    by_cases hw' : b = w
    · rwa [← hw']
    · exact (hne ((hy.2 b h₃.symm hw').2 v h₂.symm (by rintro rfl; exact ha h₁))).elim
  · have hb := (hx.2 a h₁ hv').2 b h₂ (by rintro rfl; exact ha h₃)
    subst b
    exact (hy.2 v h₃.symm hne).1

theorem clique_three (hf : Free G) (S : Finset V)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) : S.card ≤ 3 := by
  by_contra! he
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hac,had,hbc,hbd,hcd⟩ := three_lt_card.mp he
  exact hcd (hf hab (h a ha c hc hac) (h b hb c hc hbc) (h a ha d hd had) (h b hb d hd hbd))

variable [Fintype V]

theorem centres_le (hf : Free G) (hp : Paths G) :
    (univ.filter (Centre G)).card ≤ 3 :=
  clique_three hf _ (fun _ hx _ hy => roots hp (mem_filter.mp hx).2 (mem_filter.mp hy).2)

theorem one_neighbor (h : deg G x = 1) :
    ∃ v, G.Adj x v ∧ ∀ w, G.Adj x w → w = v := by
  rw [deg,bit_sum] at h
  obtain ⟨v,hv⟩ := card_eq_one.mp h
  refine ⟨v,(mem_filter.mp (hv.symm ▸ (mem_singleton_self v) :
    v ∈ univ.filter (G.Adj x))).2,?_⟩
  intro w hw
  have he : w ∈ univ.filter (G.Adj x) := mem_filter.mpr ⟨mem_univ _,hw⟩
  rwa [hv,mem_singleton] at he

theorem two_neighbors (h : deg G x = 2) :
    ∃ a b, a ≠ b ∧ G.Adj x a ∧ G.Adj x b ∧ ∀ w, G.Adj x w → w = a ∨ w = b := by
  rw [deg,bit_sum] at h
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp h
  have row (w : V) : G.Adj x w ↔ w = a ∨ w = b := by
    have hm := Finset.ext_iff.mp he w
    simpa only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton] using hm
  exact ⟨a,b,hab,(row a).mpr (Or.inl rfl),(row b).mpr (Or.inr rfl),fun w => (row w).mp⟩

theorem other_neighbor (h : 2 ≤ deg G x) (a : V) : ∃ b, G.Adj x b ∧ b ≠ a := by
  rw [deg,bit_sum] at h
  obtain ⟨b,hb,c,hc,hn⟩ := one_lt_card.mp h
  by_cases he : b = a
  · exact ⟨c,(mem_filter.mp hc).2,he ▸ hn.symm⟩
  · exact ⟨b,(mem_filter.mp hb).2,he⟩

theorem leaves_le (hf : Free G) (hp : Paths G) :
    (univ.filter fun x => deg G x = 1).card ≤ 3 := by
  let S := univ.filter fun x => deg G x = 1
  have h (x : ↥S) := one_neighbor (mem_filter.mp x.property).2
  choose f ha he using h
  have hi : Function.Injective f := by
    intro x y hh
    by_contra hn
    have hne : x.val ≠ y.val := fun e => hn (Subtype.ext e)
    have hxy : ¬G.Adj x.val y.val := by
      intro e
      exact (ha y).ne ((he x _ e).trans hh)
    obtain ⟨a,b,h₁,h₂,h₃⟩ := hp x.val y.val hne hxy
    exact h₂.ne ((he x a h₁).trans (hh.trans (he y b h₃.symm).symm))
  have sub : univ.image f ⊆ univ.filter (Centre G) := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_univ _,x.val,ha x,fun a e hn => (hn (he x a e)).elim⟩
  have hs := (card_le_card sub).trans (centres_le hf hp)
  rwa [card_image_of_injective _ hi,card_univ,Fintype.card_coe] at hs

end Minimum
end
end C4Spectrum
