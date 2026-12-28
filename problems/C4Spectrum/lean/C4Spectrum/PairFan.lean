import C4Spectrum.PairSlots

/-! A star on k leaves and a matching on t other vertices. Poles see
all pairs except leaf pairs and selected pairs at a single other vertex. -/
namespace C4Spectrum.Replace.Fan
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k t : ℕ}

abbrev V (k t : ℕ) := Option (Fin k ⊕ Fin t)
abbrev c : V k t := none
abbrev L (i : Fin k) : V k t := some (.inl i)
abbrev O (i : Fin t) : V k t := some (.inr i)

structure Cuts (k t : ℕ) where
  R : Finset (Fin k)
  D : Finset (Fin t)
  one : D.card ≤ 1
  spare : ∃ i, i ∉ R

def mate (i j : Fin t) := i ≠ j ∧ i.rev = j
theorem mate_symm {i j : Fin t} (h : mate i j) : mate j i :=
  ⟨h.1.symm,Fin.rev_eq_iff.mpr h.2.symm⟩

theorem fixed {i j : Fin t} (hi : i = i.rev) (hj : j = j.rev) : i = j := by
  have h₁ := congrArg Fin.val hi
  have h₂ := congrArg Fin.val hj
  rw [Fin.val_rev] at h₁ h₂
  omega

def red : V k t → V k t → Prop
  | none, some (.inl _) | some (.inl _), none => True
  | some (.inr i), some (.inr j) => mate i j
  | _, _ => False

def H (k t : ℕ) : SimpleGraph (V k t) where
  Adj := red
  symm.symm := by rintro (_|x|i) (_|y|j) h <;> first | exact h | exact mate_symm h
  loopless.irrefl := by rintro (_|x|i) <;> simp [red,mate]

variable (u : Cuts k t)

def blue : V k t → V k t → Prop
  | none, none => False
  | none, some _ | some _, none => True
  | some (.inl _), some (.inl _) => False
  | some (.inl x), some (.inr i) | some (.inr i), some (.inl x) => ¬(x ∈ u.R ∧ i ∈ u.D)
  | some (.inr i), some (.inr j) => i ≠ j

def J : SimpleGraph (V k t) where
  Adj := blue u
  symm.symm := by rintro (_|x|i) (_|y|j) h <;> first | exact h | exact Ne.symm h
  loopless.irrefl := by rintro (_|x|i) <;> simp [blue]

theorem single {x y z : V k t} (h : (H k t).Adj x y) (h' : (H k t).Adj x z)
    (hn : y ≠ z) : x = c := by
  rcases x with _|a|i
  · rfl
  · rcases y with _|b|j <;> rcases z with _|d|l <;> simp [H,red] at *
  · rcases y with _|b|j <;> rcases z with _|d|l <;> simp [H,red,mate] at *
    exact (hn (h.2.symm.trans h'.2)).elim

theorem free (k t : ℕ) : Free (H k t) := by
  intro x y a b hne h₁ h₂ h₃ h₄
  by_contra ha
  exact hne ((single h₁ h₃ ha).trans (single h₂ h₄ ha).symm)

theorem fork (i j a : V k t) (hi : (H k t).Adj i a) (hj : (H k t).Adj j a) :
    ¬(J u).Adj i j := by
  intro he
  have hc := single hi.symm hj.symm he.ne
  subst a
  rcases i with _|x|b <;> rcases j with _|y|d <;> simp [H,J,c,red,blue] at *

theorem missing {x y : V k t} (hne : x ≠ y) (h : ¬Via (H k t) (J u) x y) :
    ∃ i j, j ∈ u.D ∧ ((x = L i ∧ y = O j) ∨ (x = O j ∧ y = L i)) := by
  rcases x with _|a|i <;> rcases y with _|b|j
  · exact (hne rfl).elim
  · exact (h (Or.inl trivial)).elim
  · exact (h (Or.inl trivial)).elim
  · exact (h (Or.inl trivial)).elim
  · exact (h (Or.inr ⟨c,trivial,trivial⟩)).elim
  · have hs : a ∈ u.R ∧ j ∈ u.D := not_not.mp fun e => h (Or.inl e)
    exact ⟨a,j,hs.2,Or.inl ⟨rfl,rfl⟩⟩
  · exact (h (Or.inl trivial)).elim
  · have hs : b ∈ u.R ∧ i ∈ u.D := not_not.mp fun e => h (Or.inl e)
    exact ⟨b,i,hs.2,Or.inr ⟨rfl,rfl⟩⟩
  · exact (h (Or.inl (show i ≠ j from fun e => hne (by rw [e])))).elim

theorem across (i x y : V k t) (e : (J u).Adj x y) (hx : i ≠ x) (hy : i ≠ y) :
    Via (H k t) (J u) i x ∨ Via (H k t) (J u) i y := by
  by_contra! h
  obtain ⟨a,j,hj,h₁⟩ := missing u hx h.1
  obtain ⟨b,l,hl,h₂⟩ := missing u hy h.2
  have he := card_le_one.mp u.one j hj l hl
  subst l
  rcases h₁ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h₂ with ⟨_,rfl⟩|⟨_,rfl⟩ <;>
    simp [J,blue,O,L] at *

theorem hub (i : V k t) (hi : i ≠ c) : (J u).Adj i c := by
  rcases i with _|x|a
  · exact (hi rfl).elim
  all_goals trivial

theorem inside (i j : V k t) (hn : i ≠ j) (he : ¬(H k t).Adj i j) :
    (∃ a, (H k t).Adj i a ∧ Via (H k t) (J u) a j) ∨
    (∃ a, (H k t).Adj j a ∧ Via (H k t) (J u) a i) := by
  obtain ⟨x,hx⟩ := u.spare
  have ho (a : Fin t) : (J u).Adj (L x) (O a) := fun h => hx h.1
  rcases i with _|a|b <;> rcases j with _|d|f
  · exact (hn rfl).elim
  · exact (he trivial).elim
  · exact Or.inl ⟨L x,trivial,Or.inl (ho f)⟩
  · exact (he trivial).elim
  · exact Or.inl ⟨c,trivial,Or.inl trivial⟩
  · exact Or.inl ⟨c,trivial,Or.inl trivial⟩
  · exact Or.inr ⟨L x,trivial,Or.inl (ho b)⟩
  · exact Or.inr ⟨c,trivial,Or.inl trivial⟩
  · by_cases hb : b = b.rev
    · have hf : f ≠ f.rev := fun h => hn (by rw [fixed hb h])
      exact Or.inr ⟨O f.rev,⟨hf,rfl⟩,Or.inl
        (show f.rev ≠ b from fun e => he (mate_symm ⟨by rintro rfl; exact hf e.symm,e⟩))⟩
    · exact Or.inl ⟨O b.rev,⟨hb,rfl⟩,Or.inl
        (show b.rev ≠ f from fun e => he ⟨by rintro rfl; exact hb e.symm,e⟩)⟩

theorem system : PairSystem (H k t) (J u) c := by
  refine ⟨free k t,hub u,fork u,across u,inside u,?_⟩
  obtain ⟨x,hx⟩ := u.spare
  rintro (_|a|b)
  · exact Or.inl ⟨L x,trivial,trivial⟩
  · exact Or.inl ⟨c,trivial,trivial⟩
  · exact Or.inr ⟨c,L x,by simp [c,L],trivial,fun h => hx h.1⟩

end
end C4Spectrum.Replace.Fan
