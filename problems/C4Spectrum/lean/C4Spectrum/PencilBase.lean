import C4Spectrum.SwitchPaths

/-! A sufficient condition on the incidence structure used to replace
the removed point. All pairs of active vertices have a common neighbour.
At most one of them can be isolated within the active graph. -/
namespace C4Spectrum.Replace
open SimpleGraph Finset Lift
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] {H : SimpleGraph I} {B : I → K → Prop}

structure Rich (H : SimpleGraph I) (B : I → K → Prop) : Prop where
  free : Free H
  shared : ∀ i j a b, i ≠ j → B i a → B j a → B i b → B j b → a = b
  fork : ∀ i j k a, H.Adj i k → H.Adj j k → B i a → B j a → i = j
  cover : ∀ a, ∃ i, B i 0 ∧ B i a
  near : ∀ i j, i ≠ j → Near H B i j
  active : ∀ i j, i ≠ j → (∃ k, H.Adj i k) ∨ ∃ k, H.Adj j k
  rich : ∀ i b v, ∃ a, B i a ∧ a ≠ 0 ∧ a ≠ 1 ∧ a ≠ b ∧ a ≠ v
  short : ∀ i, B i 0 ∨ ∃ j, B j 0 ∧ H.Adj j i
  bare : ∃ i, B i 0 ∧ ∀ j, B j 0 → ¬H.Adj i j

theorem Rich.scheme (h : Rich H B) : Scheme H B := by
  refine ⟨h.free,h.shared,h.fork,?_,?_,?_⟩
  · intro i a he
    obtain ⟨j,_,hj⟩ := h.cover a
    exact ⟨j,hj,h.near i j (by rintro rfl; contradiction)⟩
  · intro i j hn he
    rcases h.active i j hn with ⟨k,hk⟩|⟨k,hk⟩
    · exact Or.inl ⟨k,hk,h.near k j (by rintro rfl; contradiction)⟩
    · exact Or.inr ⟨k,hk,h.near k i (by rintro rfl; exact he hk.symm)⟩
  · intro i a
    obtain ⟨b,hb,_,_,hba,_⟩ := h.rich i a a
    exact Or.inl ⟨b,hba,hb⟩

def line (B : I → K → Prop) (i : I) : Option (Base K) → Prop
  | none => False
  | some x => port B i x

def assembly (c : Switch K) (H : SimpleGraph I) (B : I → K → Prop) :=
  glue c.plus H (line B)

variable (c : Switch K)

theorem Rich.fits (h : Rich H B) : Fits c.plus H (line B) := by
  have g := h.scheme.fits
  refine ⟨?_,?_,?_,?_⟩
  · rintro i (_|x) (_|y) z hx hy he hf <;> try exact False.elim hx
    · exact False.elim hy
    cases z with
    | none =>
      rcases x with a|x <;> rcases y with b|y <;>
        simp [line,port,Switch.plus,Switch.nbr,A,P] at *
      exact he.trans hf.symm
    | some z =>
      exact congrArg some (g.safe i x y z hx hy (c.below he) (c.below hf))
  · rintro i j (_|x) (_|y) hn hx hy hx' hy' <;> try exact False.elim hx
    · exact False.elim hx'
    exact congrArg some (g.shared i j x y hn hx hy hx' hy')
  · rintro i j (_|x) (_|y) he hx hy hn <;> try exact False.elim hx
    · exact False.elim hy
    exact g.apart i j x y he hx hy (c.below hn)
  · rintro i j k (_|x) he he' hi hj
    · exact False.elim hi
    exact g.fork i j k x he he' hi hj

theorem Rich.walk {i j : I} (h : Near H B i j) :
    ∃ x, (assembly c H B).Adj (.inr i) x ∧ (assembly c H B).Adj x (.inr j) := by
  rcases h with ⟨a,hi,hj⟩|⟨k,hi,hj⟩
  · exact ⟨.inl (some (P a)),hi,hj⟩
  · exact ⟨.inr k,hi,hj.symm⟩

theorem Rich.cross (h : Rich H B) (i : I) (x : Option (Base K)) (hn : ¬line B i x) :
    Three (assembly c H B) (.inr i) (.inl x) := by
  rcases x with _|a|⟨b,v⟩
  · rcases h.short i with he|⟨j,hj,he⟩
    · exact ⟨.inl (some (P 0)),.inl (some (A 0 0)),he,c.plain zero_ne_one _,c.zero⟩
    · exact ⟨.inr j,.inl (some (P 0)),he.symm,hj,c.hub⟩
  · obtain ⟨j,hj,hd⟩ := h.scheme.across i a hn
    obtain ⟨v,hv,hv'⟩ := Rich.walk c hd
    exact ⟨v,.inr j,hv,hv',hj⟩
  · obtain ⟨a,ha,h₀,h₁,hb,hv⟩ := h.rich i b v
    exact ⟨.inl (some (P a)),.inl (some (A a (a*b-v))),ha,c.plain h₁ _,
      c.safe h₀ h₁ hb (fun _ => hv) (by ring)⟩

theorem Rich.switchPath (h : Rich H B) (x : Base K) (hn : ¬c.nbr x) :
    Three (assembly c H B) (.inl none) (.inl (some x)) := by
  rcases x with a|⟨b,v⟩
  · obtain ⟨i,hi,hi'⟩ := h.cover a
    exact ⟨.inl (some (P 0)),.inr i,c.hub,hi,hi'⟩
  · obtain ⟨u,w,h₁,h₂,h₃⟩ := c.new_aff b v hn
    exact ⟨.inl u,.inl w,h₁,h₂,h₃⟩

variable [Fintype K]

theorem Rich.paths (h : Rich H B) (hq : c.Room) :
    ∀ x y, x ≠ y → ¬(assembly c H B).Adj x y → Three (assembly c H B) x y := by
  have inter (i j k : I) (ha : H.Adj i k) (hb : Near H B k j) :
      Three (assembly c H B) (.inr i) (.inr j) := by
    obtain ⟨v,hv,hv'⟩ := Rich.walk c hb
    exact ⟨.inr k,v,ha,hv,hv'⟩
  rintro (x|i) (y|j) hn he
  · rcases x with _|x <;> rcases y with _|y
    · exact (hn rfl).elim
    · exact h.switchPath c y he
    · exact (h.switchPath c x he).symm
    · obtain ⟨a,b,h₁,h₂,h₃⟩ := c.original hq x y (fun e => hn (by rw [e])) he
      exact ⟨.inl a,.inl b,h₁,h₂,h₃⟩
  · exact (h.cross c j x he).symm
  · exact h.cross c i y he
  · rcases h.scheme.inside i j (fun e => hn (congrArg Sum.inr e)) he with ⟨k,ha,hb⟩|⟨k,ha,hb⟩
    · exact inter i j k ha hb
    · exact (inter j i k ha hb).symm

theorem Rich.rooted (h : Rich H B) (hq : c.Room) :
    Rooted (assembly c H B) (.inl (some (P 0))) := by
  refine ⟨(h.fits c).free c.free h.free,h.paths c hq,?_⟩
  rintro ((_ | a | ⟨b,v⟩) | i)
  · exact Or.inr (Or.inl c.hub)
  · obtain ⟨i,hi,hi'⟩ := h.cover a
    exact Or.inr (Or.inr ⟨.inr i,hi,hi'⟩)
  · rcases c.close_aff b v with e|⟨y,hy,hy'⟩
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨.inl y,hy,hy'⟩)
  · rcases h.short i with e|⟨j,hj,hj'⟩
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨.inr j,hj,hj'⟩)

omit [Fintype K] in
theorem Rich.canCap (h : Rich H B) :
    ∃ i, Bare (assembly c H B) (.inl (some (P 0))) (.inr i) := by
  obtain ⟨i,hi,hs⟩ := h.bare
  refine ⟨i,hi,?_⟩
  rintro ((_ | a | p) | j) he hn
  · exact False.elim hn
  · exact False.elim he.1.2
  · exact False.elim hn
  · exact hs j he hn

end
end C4Spectrum.Replace
