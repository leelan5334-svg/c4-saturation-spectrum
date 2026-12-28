import C4Spectrum.Channels
import C4Spectrum.Seed

/-! A common sufficient condition for the two characteristic-specific
constructions. The t active vertices carry F. The other vertices are
then attached at unused edges through o. -/
namespace C4Spectrum.Polarity.Cuts
open SimpleGraph Finset Lift
open scoped Classical
noncomputable section
variable {K D I J : Type} [Field K] {c : Cuts K D} {F : SimpleGraph I}

structure Layout (c : Cuts K D) (F : SimpleGraph I) (p : I → Pt K → Prop)
    (o : Pt K) (a : J ↪ Pt K) : Prop where
  two : ∀ i, ∃ x y, x ≠ y ∧ p i = pair x y
  safe : ∀ i x y w, p i x → p i y → c.old.Adj x w → c.old.Adj y w → x = y
  lone : ∀ i j x, p i x → p j x → i = j
  apart : ∀ i j x y, F.Adj i j → p i x → p j y → c.old.Adj x y → False
  cover : ∀ i, Reaches c.old (p i)
  restore : ∀ d, ∃ i, p i (c.left d) ∧ p i (pole (c.b d))
  centre : ∀ i, ¬p i o
  touch : ∀ i, ∃ x, p i x ∧ c.old.Adj o x
  usable : ∀ j, Bare c.old o (a j)
  nearby : ∀ j, Near c.old o ∨ Near c.old (a j)

variable {p : I → Pt K → Prop} {o : Pt K} {a : J ↪ Pt K}
variable [Fintype K] [Fintype D] [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
theorem Layout.maximal (h : Layout c F p o a) (hq : 2*Fintype.card D+9 ≤ Fintype.card K)
    (hm : Full F) : Full (glue c.old F p) := by
  apply glue_full (Or.inr ?_) (Or.inl hm) h.cover
  have step (d : D) : Three (glue c.old F p) (.inl (c.left d)) (.inl (c.right d)) := by
    obtain ⟨i,h₁,h₂⟩ := h.restore d
    exact ⟨.inr i,.inl (pole (c.b d)),h₁,h₂,c.pa _ _⟩
  intro x y hn he
  by_cases hc : (graph K).Adj x y
  · by_cases hxy : c.cut x y
    · obtain ⟨d,rfl,rfl⟩ := hxy
      exact step d
    · have hyx : c.cut y x := Classical.byContradiction fun h' => he ⟨hc,hxy,h'⟩
      obtain ⟨d,rfl,rfl⟩ := hyx
      exact (step d).symm
  · obtain ⟨u,v,h₁,h₂,h₃⟩ := c.survive hq x y hn hc
    exact ⟨.inl u,.inl v,h₁,h₂,h₃⟩

theorem Layout.realize (h : Layout c F p o a) (hq : 2*Fintype.card D+9 ≤ Fintype.card K)
    (hf : Free F) (hm : Full F) {r : ℕ} (hr : Nat.card F.edgeSet = r + Fintype.card D) :
    Realizes (Fintype.card K^2 + Fintype.card K + 1 + (Fintype.card I + Fintype.card J))
      (Fintype.card K * (Fintype.card K+1)^2/2 + 2*(Fintype.card I + Fintype.card J) + r) := by
  let H := glue c.old F p
  have hfit : Fits c.old F p :=
    ⟨h.safe, fun i j x _ hn hx hy _ _ => (hn (h.lone i j x hx hy)).elim,
     h.apart,fun i j _ x _ _ => h.lone i j x⟩
  have hfree : Free H := hfit.free c.old_free hf
  let w : J ↪ (Pt K ⊕ I) := ⟨fun j => .inl (a j),
    fun _ _ e => a.injective (Sum.inl.inj e)⟩
  have hb (j : J) : Bare H (.inl o) (w j) := by
    refine ⟨(h.usable j).1,?_⟩
    rintro (x|i) hx hy
    · exact (h.usable j).2 x hx hy
    · exact h.centre i hx
  have hc (j : J) : Reaches H (pair (.inl o) (w j)) := by
    rintro (x|i) hx
    · obtain ⟨y,z,hy,hz,hx'⟩ := reach_near (h.usable j).1 (h.nearby j) x
        (fun hh => hx (hh.imp (congrArg Sum.inl) (congrArg Sum.inl)))
      exact ⟨.inl y,.inl z,hy.imp (congrArg Sum.inl) (congrArg Sum.inl),hz,hx'⟩
    · obtain ⟨x,hx',hox⟩ := h.touch i
      exact ⟨.inl o,.inl x,Or.inl rfl,hox,hx'⟩
  have ht := pad hfree (h.maximal hq hm) (.inl o) w hb hc
  unfold H at ht
  rw [Fintype.card_sum,order,count_pairs _ _ h.two,hr] at ht
  have hs := c.old_size
  convert ht using 1 <;> omega

end
end C4Spectrum.Polarity.Cuts
