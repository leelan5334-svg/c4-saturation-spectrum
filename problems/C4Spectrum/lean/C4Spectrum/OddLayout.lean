import C4Spectrum.OddChoice

/-! A placement realizing the exact adjustment in odd characteristic. -/
namespace C4Spectrum.Polarity
open SimpleGraph Finset Lift
open scoped Classical
noncomputable section
variable {K I J : Type} [Field K]

theorem make_odd (F : SimpleGraph I) (h₂ : (2:K) ≠ 0)
    (S : Finset I) (e : I ↪ K) (a : J ↪ K)
    (nz : ∀ i ∈ S, e i ≠ 0) (far : ∀ i ∈ S, ∀ j, F.Adj i j → e j ≠ 0)
    (u : ↥S ↪ K) (opp : ∀ i j, u i ≠ -u j)
    (pos : ∀ i : ↥S, u i ≠ e i.val*e i.val/2) (neg : ∀ i x, u i ≠ -(x*x/2)) :
    ∃ (c : Cuts K ↥S) (p : I → Pt K → Prop) (o : Pt K) (y : J ↪ Pt K),
      c.Layout F p o y := by
  let c : Cuts K ↥S :=
    ⟨⟨fun d => e d.val,fun _ _ h => Subtype.ext (e.injective h)⟩,u,fun d => nz _ d.property⟩
  let t (i : I) := if h : i ∈ S then aff 0 (u ⟨i,h⟩) else aff (e i) (e i*e i/2)
  let p (i : I) := pair (pole (e i)) (t i)
  let y : J ↪ Pt K := ⟨fun j => pole (a j),by
    intro i j h
    simp [pole] at h
    exact h⟩
  have hnz (i : ↥S) : u i ≠ 0 := by simpa using neg i 0
  have twice (x : K) : x*x/2+x*x/2 = x*x := by rw [← mul_two,div_mul_cancel₀ _ h₂]
  have pt (i j : I) (hij : F.Adj i j) : ¬inc (pole (e i)) (t j) := by
    by_cases hj : j ∈ S
    · simp only [t,dite_eq_left hj,pole,aff,inc]
      exact Ne.symm (far j hj i hij.symm)
    · simp only [t,dite_eq_right hj,pole,aff,inc]
      exact fun h => hij.ne (e.injective h.symm)
  have tt (i j : I) (h : inc (t i) (t j)) : i = j := by
    unfold t at h
    split_ifs at h <;> simp only [inc,zero_mul,mul_zero] at h
    · exact (opp _ _ (eq_neg_iff_add_eq_zero.mpr h)).elim
    · exact (neg _ _ (eq_neg_iff_add_eq_zero.mpr h)).elim
    · exact (neg _ _ (eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans h))).elim
    · have hs : (e i-e j)^2 = 0 := by
        linear_combination -(twice (e i)) - (twice (e j)) + 2*h
      exact e.injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hs))
  have ti : Function.Injective t := by
    intro i j h
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [t,hi,hj,aff] at h
    · exact h
    · exact (hnz ⟨i,hi⟩ (by rw [h.2,← h.1]; simp)).elim
    · exact (hnz ⟨j,hj⟩ (by rw [← h.2,h.1]; simp)).elim
    · exact h.1
  have diff (i j : I) : pole (e i) ≠ t j := by by_cases hj : j ∈ S <;> simp [t,hj,pole,aff]
  have ep (i) (hi : i ∈ S) : p i = pair (pole (c.b ⟨i,hi⟩)) (c.left ⟨i,hi⟩) := by
    unfold p t
    rw [dite_eq_left hi]
    rfl
  have eq (i) (hi : i ∉ S) : p i = pair (pole (e i)) (aff (e i) (e i*e i/2)) := by
    simp [p,t,hi]
  refine ⟨c,p,z,y,fun i => ⟨_,_,diff i i,rfl⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ S
    · rw [ep _ hi]
      exact pair_safe (c.safe_disturbed _)
    · rw [eq _ hi]
      exact pair_safe (c.bare_regular (twice _)).2
  · intro i j x hx hy
    rcases hx with rfl|rfl <;> rcases hy with h|h
    · simpa [pole] using h
    · exact (diff _ _ h).elim
    · exact (diff _ _ h.symm).elim
    · exact ti h
  · intro i j x w hij hx hw h
    rcases hx with rfl|rfl <;> rcases hw with rfl|rfl
    · exact h.1.2
    · exact pt _ _ hij h.1.2
    · exact pt _ _ hij.symm h.1.symm.2
    · exact hij.ne (tt _ _ h.1.2)
  · intro i
    by_cases hi : i ∈ S
    · rw [ep _ hi]
      apply c.reach_disturbed
      intro v hv
      have he : v = e i * e i / 2 := (eq_div_iff h₂).mpr (by rw [mul_two]; exact hv)
      rw [he]
      exact ⟨pos ⟨i,hi⟩,neg ⟨i,hi⟩ _⟩
    · rw [eq _ hi]
      exact c.reach_regular h₂ hnz (fun d h => hi (e.injective h ▸ d.property))
  · rintro ⟨i,hi⟩
    exact ⟨i,Or.inr (by simp [t,hi,c,Cuts.left]),Or.inl rfl⟩
  · intro i
    by_cases hi : i ∈ S <;> simp [p,pair,t,hi,z,pole,aff]
  · exact fun i => ⟨pole (e i),Or.inl rfl,c.zp _⟩
  · intro j
    exact ⟨c.zp _,fun _ h₁ h₂' => absolute (x := z) trivial (c.zp _).1 h₁.1 h₂'.1⟩
  · exact fun _ => Or.inl c.near_z

end
end C4Spectrum.Polarity
