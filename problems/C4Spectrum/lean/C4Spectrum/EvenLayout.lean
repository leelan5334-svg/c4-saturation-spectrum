import C4Spectrum.Deployment
import C4Spectrum.TwoColumns

/-! A placement realizing the exact adjustment in characteristic two. -/
namespace C4Spectrum.Polarity
open SimpleGraph Finset Lift
open scoped Classical
noncomputable section

variable {K I J : Type} [Field K]

theorem spare {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (e : A ↪ C) (h : Fintype.card A + Fintype.card B ≤ Fintype.card C) :
    ∃ a : B ↪ C, ∀ i j, e i ≠ a j := by
  let s := univ \ univ.image e
  have hs : Fintype.card B ≤ Fintype.card ↥s := by
    simp only [Fintype.card_coe,s,card_sdiff_of_subset (subset_univ _),card_univ,
      card_image_of_injective _ e.injective]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hs
  refine ⟨⟨fun i => (f i).val,fun _ _ h => f.injective (Subtype.ext h)⟩,?_⟩
  intro i j he
  exact (mem_sdiff.mp (f j).property).2 (mem_image.mpr ⟨i,mem_univ _,he⟩)

theorem ready_nonzero [Fintype K] {D : Type} [Fintype D] (b : K)
    (h : Fintype.card D+3 ≤ Fintype.card K) :
    ∃ a : D ↪ K, ∀ d, a d ≠ 0 ∧ a d ≠ 1 ∧ a d ≠ b := by
  let s : Finset K := {0,1,b}
  have hs : s.card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)
  have hn : Fintype.card D ≤ Fintype.card ↥(univ \ s) := by
    rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hn
  refine ⟨⟨fun i => (f i).val,fun _ _ h => f.injective (Subtype.ext h)⟩,?_⟩
  intro i
  change (f i).val ≠ 0 ∧ (f i).val ≠ 1 ∧ (f i).val ≠ b
  simpa [s,not_or] using (mem_sdiff.mp (f i).property).2

theorem make_even (F : SimpleGraph I) (h₂ : (2:K) = 0)
    (S : Finset I) (e : I ↪ K) (a : J ↪ K) (ha : ∀ i j, e i ≠ a j)
    (f : K → K) (hf : ∀ u, f u ≠ 0) (he : ∀ u v, u+v ≠ f u * f v)
    (b : ↥S ↪ K) (hb : ∀ d, b d ≠ 0) (hb' : ∀ d v, b d ≠ f v) :
    ∃ (c : Cuts K ↥S) (p : I → Pt K → Prop) (o : Pt K) (y : J ↪ Pt K),
      c.Layout F p o y := by
  let c : Cuts K ↥S :=
    ⟨b,⟨fun d => e d.val, fun _ _ h => Subtype.ext (e.injective h)⟩,hb⟩
  let r (i : I) := if h : i ∈ S then pole (b ⟨i,h⟩) else aff (f (e i)) (e i)
  let t (i : I) := aff 0 (e i)
  let p (i : I) := pair (r i) (t i)
  let o := pole (0:K)
  let y : J ↪ Pt K := ⟨fun j => aff 0 (a j),by
    intro i j h
    simp [aff] at h
    exact h⟩
  have dbl (u : K) : u+u = 0 := by rw [← two_mul,h₂,zero_mul]
  have tt (i j : I) (h : inc (t i) (t j)) : i = j := by
    apply e.injective
    exact add_right_cancel ((h.trans (zero_mul _)).trans (dbl (e j)).symm)
  have rt (i j : I) (h : inc (r i) (t j)) : i = j := by
    by_cases hi : i ∈ S
    · rw [show r i = pole (b ⟨i,hi⟩) by simp [r,hi]] at h
      exact (hb ⟨i,hi⟩ h.symm).elim
    · rw [show r i = aff (f (e i)) (e i) by simp [r,hi]] at h
      exact e.injective (add_right_cancel ((h.trans (mul_zero _)).trans (dbl (e j)).symm))
  have rr (i j : I) : ¬inc (r i) (r j) := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp only [r,hi,hj,dite_eq_left,pole,aff,inc]
    · exact not_false
    · exact Ne.symm (hb' _ _)
    · exact Ne.symm (hb' _ _)
    · exact he _ _
  have ri : Function.Injective r := by
    intro i j h
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [r,hi,hj,pole,aff] at h
    · exact h
    · exact h.2
  have ti : Function.Injective t := by
    intro i j h
    simp [t,aff] at h
    exact h
  have diff (i j : I) : r i ≠ t j := by
    by_cases hi : i ∈ S <;> simp [r,t,hi,pole,aff,hf]
  have bare (i : I) (hi : i ∉ S) : Bare c.old (r i) (t i) := by
    have hh : ∀ d, c.b d ≠ f (e i) := fun d => hb' _ _
    have hrt : c.old.Adj (r i) (t i) := by
      rw [show r i = aff (f (e i)) (e i) by simp [r,hi]]
      exact c.keep_diff (hf _) (by rw [dbl,mul_zero]) (fun _ e' => (hf _ e').elim)
        (fun d _ _ => Ne.symm (hh d))
    exact ⟨hrt,fun w hw hw' => absolute (x := t i)
      (show e i+e i = 0*0 by rw [dbl,zero_mul]) hrt.1.symm hw'.1 hw.1⟩
  refine ⟨c,p,o,y,fun i => ⟨_,_,diff i i,rfl⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ S
    · have ep : p i = pair (pole (c.b ⟨i,hi⟩)) (c.left ⟨i,hi⟩) := by
        unfold p r
        rw [dite_eq_left hi]
        rfl
      rw [ep]
      exact pair_safe (c.safe_disturbed _)
    · exact pair_safe (bare i hi).2
  · intro i j x hx hy
    rcases hx with rfl|rfl <;> rcases hy with h|h
    · exact ri h
    · exact (diff _ _ h).elim
    · exact (diff _ _ h.symm).elim
    · exact ti h
  · intro i j x w hij hx hw h
    apply hij.ne
    rcases hx with rfl|rfl <;> rcases hw with rfl|rfl
    · exact (rr _ _ h.1.2).elim
    · exact rt _ _ h.1.2
    · exact (rt _ _ h.1.symm.2).symm
    · exact tt _ _ h.1.2
  · intro i
    by_cases hi : i ∈ S
    · have ep : p i = pair (pole (c.b ⟨i,hi⟩)) (c.left ⟨i,hi⟩) := by
        unfold p r
        rw [dite_eq_left hi]
        rfl
      rw [ep]
      apply c.reach_disturbed
      intro v hv
      rw [dbl] at hv
      exact (mul_ne_zero (c.nz _) (c.nz _) hv.symm).elim
    · apply Cuts.reach_near (bare i hi).1
      right
      apply c.near_zero (dbl _)
      intro d hd
      exact hi (e.injective hd ▸ d.property)
  · rintro ⟨i,hi⟩
    exact ⟨i,Or.inr rfl,Or.inl (by simp [r,hi,c])⟩
  · intro i
    by_cases hi : i ∈ S
    · simp [p,pair,r,t,o,hi,pole,aff,Ne.symm (hb ⟨i,hi⟩)]
    · simp [p,pair,r,t,o,hi,pole,aff]
  · exact fun i => ⟨t i,Or.inr rfl,c.pa _ _⟩
  · intro j
    exact c.bare_regular (by rw [dbl,zero_mul])
  · intro j
    exact Or.inr (c.near_zero (dbl (a j)) (fun i => ha i.val j))

end
end C4Spectrum.Polarity
