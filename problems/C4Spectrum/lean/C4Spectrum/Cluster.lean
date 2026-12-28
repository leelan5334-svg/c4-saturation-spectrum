import C4Spectrum.Split

/-! A windmill of triangles at each occupied centre and a maximum
matching on the other centres. Each triangle gets its own pair of leaves. -/
namespace C4Spectrum.Replace.Cluster
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {Y : Type} {t : ℕ}

structure Matching (g : Fin t → Y) where
  G : SimpleGraph Y
  single : ∀ a b c, G.Adj a b → G.Adj a c → b = c
  spare : ∀ u a, ¬G.Adj (g u) a
  total : ∀ a b, a ≠ b → a ∉ Set.range g → b ∉ Set.range g →
    (∃ c, G.Adj a c) ∨ ∃ c, G.Adj b c

theorem matching [Fintype Y] (g : Fin t → Y) : Nonempty (Matching g) := by
  let S := {y : Y // y ∉ Set.range g}
  let e := Fintype.equivFin S
  let G : SimpleGraph Y := {
    Adj := fun a b => ∃ (ha : a ∉ Set.range g) (hb : b ∉ Set.range g),
        Fan.mate (e ⟨a,ha⟩) (e ⟨b,hb⟩)
    symm.symm := by
      rintro a b ⟨ha,hb,h⟩
      exact ⟨hb,ha,Fan.mate_symm h⟩
    loopless.irrefl := by
      rintro a ⟨ha,ha',h⟩
      exact h.1 rfl }
  have fixed (a : Y) (ha : a ∉ Set.range g) (hn : ¬∃ b, G.Adj a b) :
      e ⟨a,ha⟩ = (e ⟨a,ha⟩).rev := by
    by_contra he
    let x := e.symm (e ⟨a,ha⟩).rev
    exact hn ⟨x.val,ha,x.property,by
      change Fan.mate (e ⟨a,ha⟩) (e (e.symm _))
      rw [Equiv.apply_symm_apply]
      exact ⟨he,rfl⟩⟩
  refine ⟨G,?_,?_,?_⟩
  · rintro a b c ⟨ha,hb,h⟩ ⟨ha',hc,h'⟩
    exact congrArg Subtype.val (e.injective (h.2.symm.trans h'.2))
  · rintro u a ⟨ha,_⟩
    exact ha ⟨u,rfl⟩
  · intro a b hab ha hb
    by_cases h : ∃ c, G.Adj a c
    · exact Or.inl h
    right
    by_contra h'
    exact hab (congrArg Subtype.val (e.injective (Fan.fixed (fixed a ha h) (fixed b hb h'))))

abbrev Leaves (t : ℕ) := Fin t × Bool
abbrev V (Y : Type) (t : ℕ) := Y ⊕ Leaves t
def flip (x : Leaves t) : Leaves t := (x.1,!x.2)

@[simp] theorem flip_flip (x : Leaves t) : flip (flip x) = x := by simp [flip]
theorem flip_ne (x : Leaves t) : flip x ≠ x := by rcases x with ⟨j,_|_⟩ <;> simp [flip]
theorem flip_inj : Function.Injective (flip (t := t)) :=
  Function.LeftInverse.injective flip_flip

variable {g : Fin t → Y} (M : Matching g)

def red : V Y t → V Y t → Prop
  | .inl a,.inl b => M.G.Adj a b
  | .inl a,.inr x | .inr x,.inl a => g x.1 = a
  | .inr x,.inr y => flip x = y

def H : SimpleGraph (V Y t) where
  Adj := red M
  symm.symm := by
    rintro (a|x) (b|y) h
    · exact (show M.G.Adj a b from h).symm
    · exact h
    · exact h
    · change flip x = y at h
      exact h ▸ flip_flip x
  loopless.irrefl := by
    rintro (a|x)
    · exact M.G.irrefl
    · exact flip_ne x

def group (g : Fin t → Y) : V Y t → Y
  | .inl a => a
  | .inr x => g x.1

theorem leaf_path (x : Leaves t) :
    ∃ z, (H M).Adj (.inl (g x.1)) z ∧ (H M).Adj (.inr x) z :=
  ⟨.inr (flip x),rfl,rfl⟩

theorem linked {i j : V Y t} (hne : i ≠ j) (hg : group g i = group g j) :
    ∃ z, (H M).Adj i z ∧ (H M).Adj j z := by
  rcases i with a|x <;> rcases j with b|y
  · exact (hne (congrArg Sum.inl hg)).elim
  · change a = g y.1 at hg
    subst a
    exact leaf_path M y
  · change g x.1 = b at hg
    subst b
    obtain ⟨z,hz,hz'⟩ := leaf_path M x
    exact ⟨z,hz',hz⟩
  · exact ⟨.inl (g x.1),rfl,hg.symm⟩

theorem fork {i j z : V Y t} (hn : i ≠ j) (hi : (H M).Adj i z) (hj : (H M).Adj j z) :
    group g i = group g j := by
  rcases z with a|x <;> rcases i with b|y <;> rcases j with c|w <;>
    simp only [H,red,group] at *
  · exact (M.single _ _ _ hi.symm hj.symm)
  · exact (M.spare w.1 b (hj.symm ▸ hi.symm)).elim
  · exact (M.spare y.1 c (hi.symm ▸ hj.symm)).elim
  · exact hi.trans hj.symm
  · exact hi.symm.trans hj
  · rw [← hj] at hi
    exact hi.symm
  · rw [← hi] at hj
    exact hj
  · exact (hn (congrArg Sum.inr (flip_inj (hi.trans hj.symm)))).elim

theorem free : Free (H M) := by
  intro i j x y hn hi hj hi' hj'
  by_contra hxy
  have hc : group g x = group g y := fork M hxy hi.symm hi'.symm
  rcases i with a|v <;> rcases j with b|w <;> rcases x with c|p <;> rcases y with d|q <;>
    simp only [H,red,group,ne_eq,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at *
  all_goals first | exact hxy hc | exact hxy (hi.symm.trans hi') | exact hxy (hj.symm.trans hj') |
    exact hn (hi.symm.trans hj) | exact hn (flip_inj (hi.trans hj.symm)) |
    exact hn (hi'.symm.trans hj') | exact hn (flip_inj (hi'.trans hj'.symm)) |
    exact M.spare _ _ (hc.symm ▸ hi.symm) | exact M.spare _ _ (hc ▸ hi'.symm) |
    exact M.spare _ _ (hc.symm ▸ hj.symm) | exact M.spare _ _ (hc ▸ hj'.symm)

theorem active (i j : V Y t) (hn : i ≠ j) :
    (∃ k, (H M).Adj i k) ∨ ∃ k, (H M).Adj j k := by
  rcases i with a|x
  · rcases j with b|y
    · by_cases ha : a ∈ Set.range g
      · obtain ⟨u,rfl⟩ := ha
        exact Or.inl ⟨.inr (u,false),rfl⟩
      by_cases hb : b ∈ Set.range g
      · obtain ⟨u,rfl⟩ := hb
        exact Or.inr ⟨.inr (u,false),rfl⟩
      rcases M.total a b (fun e => hn (congrArg Sum.inl e)) ha hb with ⟨c,hc⟩|⟨c,hc⟩
      · exact Or.inl ⟨.inl c,hc⟩
      · exact Or.inr ⟨.inl c,hc⟩
    · exact Or.inr ⟨.inl (g y.1),rfl⟩
  · exact Or.inl ⟨.inl (g x.1),rfl⟩

end
end C4Spectrum.Replace.Cluster
