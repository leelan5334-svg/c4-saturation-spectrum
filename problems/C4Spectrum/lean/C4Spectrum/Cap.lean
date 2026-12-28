import C4Spectrum.Core

/-! Put a triangle on an existing edge incident with a root. The edge
must not be in any triangle beforehand. -/

namespace C4Spectrum
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type} {G : SimpleGraph V} {o a : V}

def Bare (G : SimpleGraph V) (o a : V) : Prop :=
  G.Adj o a ∧ ∀ z, G.Adj o z → ¬G.Adj a z

def cap (G : SimpleGraph V) (o a : V) : SimpleGraph (Option V) :=
  addNode G fun v => v = o ∨ v = a

theorem arcs_cap [Fintype V] (h : Bare G o a) : arcs (cap G o a) = arcs G+4 := by
  rw [cap,arcs_node,bit_sum]
  have he : univ.filter (fun x => x = o ∨ x = a) = ({o,a} : Finset V) := by
    ext
    simp
  rw [he,card_pair h.1.ne]

theorem Rooted.cap {o : V} (h : Rooted G o) (e : Bare G o a) :
    Rooted (C4Spectrum.cap G o a) (some o) := by
  let T := C4Spectrum.cap G o a
  have hi (x : V) (hx : ¬(x = o ∨ x = a)) : Three T none (some x) := by
    rcases h.close x with rfl|hadj|⟨y,hy,hyx⟩
    · exact (hx (Or.inl rfl)).elim
    · exact ⟨some a,some o,Or.inr rfl,e.1.symm,hadj⟩
    · exact ⟨some o,some y,Or.inl rfl,hy,hyx⟩
  refine ⟨h.free.node _ ?_,?_,?_⟩
  · intro x y z hx hy hxz hyz
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · rfl
    · exact (e.2 _ hxz hyz).elim
    · exact (e.2 _ hyz hxz).elim
    · rfl
  · rintro (_|x) (_|y) hne ha
    · exact (hne rfl).elim
    · exact hi y ha
    · exact (hi x ha).symm
    · obtain ⟨u,v,h₁,h₂,h₃⟩ := h.paths x y (fun u => hne (congrArg some u)) ha
      exact ⟨some u,some v,h₁,h₂,h₃⟩
  · rintro (_|x)
    · exact Or.inr (Or.inl (Or.inl rfl))
    · rcases h.close x with rfl|ha|⟨y,hy,hyx⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr ⟨some y,hy,hyx⟩)

/-- Another old root adjacent to o still has eccentricity at most two. -/
theorem Rooted.cap_neighbor {r : V} (h : Rooted G o) (e : Bare G o a)
    (h' : Rooted G r) (hr : G.Adj r o) : Rooted (C4Spectrum.cap G o a) (some r) := by
  refine ⟨(h.cap e).free,(h.cap e).paths,?_⟩
  rintro (_|x)
  · exact Or.inr (Or.inr ⟨some o,hr,Or.inl rfl⟩)
  · rcases h'.close x with rfl|ha|⟨y,hy,hyx⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr ⟨some y,hy,hyx⟩)

theorem Bare.lift {x y : V} (e : Bare G x y)
    (hne : ¬((x = o ∨ x = a) ∧ (y = o ∨ y = a))) :
    Bare (cap G o a) (some x) (some y) := by
  refine ⟨e.1,?_⟩
  rintro (_|z) hx hy
  · exact hne ⟨hx,hy⟩
  · exact e.2 z hx hy

end
end C4Spectrum
