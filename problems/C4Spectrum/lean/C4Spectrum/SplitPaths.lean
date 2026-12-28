import C4Spectrum.TripleOptimum
import C4Spectrum.Tips

/-! Consequences of saturation in an arbitrary split. In particular a
pole with a single new neighbour c forces every other new point to have
a common neighbour with c. We do not assume a sufficient scheme. -/
namespace C4Spectrum.Replace.Floor
open Finset SimpleGraph Lift Polarity
open scoped Classical
noncomputable section
variable {I K : Type} {H : SimpleGraph I} {B : I → K → Prop}
  {x y c : I} {a : K}

def Alone (B : I → K → Prop) (a : K) (x : I) : Prop := ∀ i, B i a ↔ i = x
def Lonely (H : SimpleGraph I) (x : I) := ∀ y, ¬H.Adj x y

variable [Field K] (hp : Paths (total H B))
include hp

theorem across (x : I) (a : K) (hn : ¬B x a) :
    ∃ y, B y a ∧ Near H B x y := by
  obtain ⟨u,v,h₁,h₂,h₃⟩ := hp (.inr x) (.inl (P a)) (by simp) hn
  rcases u with (b|w)|i <;> rcases v with (d|z)|j <;>
    simp [total,glue,port,old,graph,inc,P] at h₁ h₂ h₃
  · exact (hn (by rwa [← h₃, h₂])).elim
  · exact ⟨j,h₃,Or.inl ⟨b,h₁,h₂⟩⟩
  · exact ⟨j,h₃,Or.inr ⟨i,h₁,h₂.symm⟩⟩

theorem covered (x : I) (a : K) : ∃ i, B i a := by
  by_cases h : B x a
  · exact ⟨x,h⟩
  · obtain ⟨i,hi,_⟩ := across hp x a h
    exact ⟨i,hi⟩

theorem centre (hc : Alone B a c) (hn : x ≠ c) : Near H B x c := by
  obtain ⟨i,hi,he⟩ := across hp x a (mt (hc x).mp hn)
  rwa [← (hc i).mp hi]

theorem inside (hn : x ≠ y) (he : ¬H.Adj x y) :
    (∃ i, H.Adj x i ∧ Near H B i y) ∨ (∃ j, H.Adj y j ∧ Near H B j x) := by
  obtain ⟨u,v,h₁,h₂,h₃⟩ := hp (.inr x) (.inr y) (by simpa) he
  rcases u with (b|w)|i <;> rcases v with (d|z)|j <;>
    simp [total,glue,port,old,graph,inc] at h₁ h₂ h₃
  · exact Or.inr ⟨j,h₃.symm,Or.inl ⟨b,h₂,h₁⟩⟩
  · exact Or.inl ⟨i,h₁,Or.inl ⟨d,h₂,h₃⟩⟩
  · exact Or.inl ⟨i,h₁,Or.inr ⟨j,h₂,h₃.symm⟩⟩

theorem lonely_unique (hx : Lonely H x) (hy : Lonely H y) : x = y := by
  by_contra hn
  rcases inside hp hn (hx y) with ⟨z,he,_⟩|⟨z,he,_⟩
  · exact hx z he
  · exact hy z he

theorem needs_pole (hc : Alone B a c) (hn : ¬H.Adj x c) : ∃ b, B x b := by
  by_contra! he
  obtain ⟨u,v,h₁,h₂,h₃⟩ := hp (.inr x) (.inl (A a 0)) (by simp)
    (show ¬port B x (A a 0) by simp [port])
  rcases u with (b|w)|i <;> rcases v with (d|z)|j <;>
    simp [total,glue,port,old,graph,inc,A,he] at h₁ h₂ h₃
  subst d
  exact hn (((hc i).mp h₂) ▸ h₁)

end
end C4Spectrum.Replace.Floor
