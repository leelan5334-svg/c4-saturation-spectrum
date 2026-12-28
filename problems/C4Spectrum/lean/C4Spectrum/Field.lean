import C4Spectrum.Core
import Mathlib.FieldTheory.Finite.Basic

/-! An induced subgraph of the affine polarity graph with a new root.
The retained points outside the full columns can be completely arbitrary. -/

namespace C4Spectrum
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {K : Type} [Field K]

def Link (x y : K × K) : Prop := x ≠ y ∧ x.2 + y.2 = x.1 * y.1

theorem Link.symm {x y : K × K} (h : Link x y) : Link y x :=
  ⟨h.1.symm, by rw [add_comm,h.2,mul_comm]⟩

def plane (P : Finset (K × K)) : SimpleGraph ↥P where
  Adj x y := Link x.val y.val
  symm.symm _ _ := Link.symm
  loopless.irrefl _ h := h.1 rfl

def core (P : Finset (K × K)) : SimpleGraph (Option ↥P) :=
  addNode (plane P) fun x => x.val.1 = 0

theorem core_free (P : Finset (K × K)) : Free (core P) := by
  have hp : Free (plane P) := by
    intro x y u v hxy hxu hyu hxv hyv
    have ha : x.val.1 ≠ y.val.1 := by
      intro h
      apply hxy
      exact Subtype.ext (Prod.ext h (add_right_cancel (hxu.2.trans
        ((congrArg (· * u.val.1) h).trans hyu.2.symm))))
    have hc : (x.val.1-y.val.1)*(u.val.1-v.val.1) = 0 := by
      linear_combination -hxu.2 + hyu.2 + hxv.2 - hyv.2
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr ha))
    exact Subtype.ext (Prod.ext he (add_left_cancel (hxu.2.trans
      ((congrArg (x.val.1 * ·) he).trans hxv.2.symm))))
  apply hp.node
  intro x y z hx hy hxz hyz
  exact Subtype.ext (Prod.ext (hx.trans hy.symm) (add_right_cancel
    (hxz.2.trans ((congrArg (· * z.val.1) (hx.trans hy.symm)).trans hyz.2.symm))))

private theorem erase_bound {X : Type} [DecidableEq X] (s : Finset X) (x : X) :
    s.card ≤ (s.erase x).card+1 := by
  by_cases hx : x ∈ s
  · exact (card_erase_add_one hx).symm.le
  · rw [erase_eq_of_notMem hx]; omega

private theorem quad_unique {a b x y : K} (hne : x ≠ y)
    (he : (x-b)*(x-a) = (y-b)*(y-a)) : x+y = a+b := by
  have h : (x-y)*(x+y-(a+b)) = 0 := by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))

variable [Fintype K]

/-- Find two distinct complete columns for the internal vertices of a path.
First erase both endpoint columns. The fractional linear map is injective
on the remaining set and has at most two fixed points. -/
theorem path_columns {F : Finset K} (hF : Fintype.card K + 7 ≤ 2*F.card)
    (a b h : K) (hne : h ≠ 0) :
    ∃ c ∈ F, ∃ d ∈ F, c ≠ a ∧ d ≠ b ∧ c ≠ d ∧ (c-b)*(d-a) = h := by
  let U := (F.erase a).erase b
  let f := fun c : K => a + h/(c-b)
  have mem {c : K} (hc : c ∈ U) : c ≠ a ∧ c ≠ b ∧ c ∈ F := by
    simp only [U,mem_erase] at hc
    exact ⟨hc.2.1,hc.1,hc.2.2⟩
  have prop (c : K) (hc : c ∈ U) : (c-b)*(f c-a) = h := by
    dsimp [f]
    rw [add_sub_cancel_left,mul_div_cancel₀ _ (sub_ne_zero.mpr (mem hc).2.1)]
  have hi : Set.InjOn f ↑U := by
    intro x hx y hy he
    have e : (x-b)*(f y-a) = (y-b)*(f y-a) := by
      rw [← he]
      exact (prop x hx).trans (by rw [he]; exact (prop y hy).symm)
    have h0 : f y-a ≠ 0 := by
      intro hz
      apply hne
      rw [← prop y hy,hz,mul_zero]
    exact sub_left_inj.mp (mul_right_cancel₀ h0 e)
  have many : 2 < (U ∩ U.image f).card := by
    have ht := card_union_add_card_inter U (U.image f)
    rw [card_image_of_injOn hi] at ht
    have hu := card_le_univ (U ∪ U.image f)
    have hv : F.card ≤ U.card+2 := by
      unfold U
      have := erase_bound F a
      have := erase_bound (F.erase a) b
      omega
    omega
  by_contra hall
  have fixed (d : K) (hd : d ∈ U ∩ U.image f) : (d-b)*(d-a) = h := by
    obtain ⟨hd',hdi⟩ := mem_inter.mp hd
    obtain ⟨c,hc,he⟩ := mem_image.mp hdi
    have hp := prop c hc
    rw [he] at hp
    by_cases hcd : c = d
    · rwa [hcd] at hp
    exact (hall ⟨c,(mem hc).2.2,d,(mem hd').2.2,(mem hc).1,(mem hd').2.1,hcd,hp⟩).elim
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp many
  have h₁ := quad_unique hxy ((fixed x hx).trans (fixed y hy).symm)
  have h₂ := quad_unique hxz ((fixed x hx).trans (fixed z hz).symm)
  exact hyz (add_left_cancel (h₁.trans h₂.symm))

/-- The only condition on a fixed set of complete columns needed for
three-edge paths between affine points. -/
def Covers (F : Finset K) : Prop :=
  ∀ a b h : K, h ≠ 0 →
    ∃ c ∈ F, ∃ d ∈ F, c ≠ a ∧ d ≠ b ∧ c ≠ d ∧ (c-b)*(d-a) = h

omit [Fintype K] in
theorem core_via_cover {P : Finset (K × K)} {F : Finset K}
    (cover : Covers F) (h₀ : (0 : K) ∈ F)
    (full : ∀ c ∈ F, ∀ w, (c,w) ∈ P) : Rooted (core P) none := by
  have off (x : ↥P) (hx : x.val.1 ≠ 0) : Three (core P) none (some x) := by
    obtain ⟨c,hc,hc₀,hcx⟩ : ∃ c ∈ F, c ≠ 0 ∧ c ≠ x.val.1 := by
      obtain ⟨a,ha,b,hb,ha₀,hb₀,hab,_⟩ := cover 0 0 1 one_ne_zero
      by_cases h : a = x.val.1
      · exact ⟨b,hb,hb₀,h ▸ hab.symm⟩
      · exact ⟨a,ha,ha₀,h⟩
    let w := c*x.val.1 - x.val.2
    refine ⟨some ⟨(0,-w),full 0 h₀ _⟩,some ⟨(c,w),full c hc _⟩,rfl,?_,?_⟩
    · exact ⟨fun h => hc₀ (congrArg Prod.fst h.symm), by simp⟩
    · exact ⟨fun h => hcx (congrArg Prod.fst h), by dsimp [w]; ring⟩
  refine ⟨core_free _,?_,?_⟩
  · rintro (_|x) (_|y) hxy he
    · exact (hxy rfl).elim
    · exact off y he
    · exact (off x he).symm
    · have hne : x.val.1*y.val.1-x.val.2-y.val.2 ≠ 0 := by
        intro hh
        apply he
        exact ⟨fun h => hxy (congrArg some (Subtype.ext h)), by linear_combination -hh⟩
      obtain ⟨c,hc,d,hd,hcx,hdy,hcd,hp⟩ := cover x.val.1 y.val.1 _ hne
      refine ⟨some ⟨(c,x.val.1*c-x.val.2),full c hc _⟩,
        some ⟨(d,y.val.1*d-y.val.2),full d hd _⟩,?_,?_,?_⟩
      · exact ⟨fun h => hcx (congrArg Prod.fst h.symm),by simp⟩
      · exact ⟨fun h => hcd (congrArg Prod.fst h),by dsimp; linear_combination -hp⟩
      · exact ⟨fun h => hdy (congrArg Prod.fst h),by dsimp; ring⟩
  · rintro (_|x)
    · exact Or.inl rfl
    · by_cases hx : x.val.1 = 0
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr ⟨some ⟨(0,-x.val.2),full 0 h₀ _⟩,rfl,
          fun h => hx (congrArg Prod.fst h.symm),by simp⟩)

theorem core_rooted {P : Finset (K × K)} {F : Finset K}
    (hF : Fintype.card K + 7 ≤ 2*F.card) (h₀ : (0 : K) ∈ F)
    (full : ∀ c ∈ F, ∀ w, (c,w) ∈ P) : Rooted (core P) none :=
  core_via_cover (path_columns hF) h₀ full

end
end C4Spectrum
