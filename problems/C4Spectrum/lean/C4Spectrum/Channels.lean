import C4Spectrum.Cuts

/-! The old neighbours of both kinds of new vertices. -/
namespace C4Spectrum.Polarity.Cuts
open SimpleGraph Finset Lift
open scoped Classical
noncomputable section
variable {K D : Type} [Field K] (c : Cuts K D)

def To (G : SimpleGraph (Pt K)) (p : Pt K → Prop) (x : Pt K) : Prop :=
  ∃ y w, p y ∧ G.Adj y w ∧ G.Adj w x

theorem reach_pole {a b u : K}
    (diag : ∀ v, v+v = b*b → ¬pair (pole b) (aff a u) (aff b v) →
      To c.old (pair (pole b) (aff a u)) (aff b v))
    (exception : ∀ d v, b ≠ d → ¬pair (pole b) (aff a u) (aff d v) →
      ¬c.old.Adj (aff b (b*d-v)) (aff d v) →
      To c.old (pair (pole b) (aff a u)) (aff d v)) :
    Reaches c.old (pair (pole b) (aff a u)) := by
  rintro (_|d|⟨d,v⟩) h
  · exact ⟨aff a u,pole a,Or.inr rfl,(c.pa _ _).symm,(c.zp _).symm⟩
  · exact ⟨pole b,z,Or.inl rfl,(c.zp _).symm,c.zp _⟩
  · by_cases he : b = d
    · subst d
      by_cases hv : v+v = b*b
      · exact diag v hv h
      · exact ⟨pole b,aff b (b*b-v),Or.inl rfl,c.pa _ _,
          c.inside (fun e => hv (by linear_combination -e)) (by ring)⟩
    · by_cases hk : c.old.Adj (aff b (b*d-v)) (aff d v)
      · exact ⟨pole b,aff b (b*d-v),Or.inl rfl,c.pa _ _,hk⟩
      · exact exception d v he h hk

theorem bare_regular {b v : K} (h : v+v = b*b) :
    Bare c.old (pole b) (aff b v) := by
  refine ⟨c.pa _ _,fun x h₁ h₂ => ?_⟩
  exact absolute (x := aff b v) h (c.below (c.pa _ _).symm) h₂.1 h₁.1

theorem reach_regular (h₂ : (2:K) ≠ 0) (hnz : ∀ i, c.u i ≠ 0)
    {b : K} (hb : ∀ i, c.b i ≠ b) :
    Reaches c.old (pair (pole b) (aff b (b*b/2))) := by
  apply c.reach_pole
  · intro v hv hn
    have he : v = b*b/2 := (eq_div_iff h₂).mpr (by rw [mul_two,hv])
    exact (hn (Or.inr (congrArg (aff b) he))).elim
  · intro d v hbd _ hn
    by_cases hz : b = 0
    · subst b
      have hd : d ≠ 0 := hbd.symm
      have hv : v ≠ 0 := by
        intro e
        apply hn
        exact c.keep_diff hbd (by ring)
          (fun i _ he => (hnz i (by rw [← he,e]; ring)).elim)
          (fun _ eq => (hd eq).elim)
      have hq := div_ne_zero hv hd
      refine ⟨aff 0 0,aff (v/d) 0,Or.inr (by simp),?_,?_⟩
      · exact c.keep_diff (Ne.symm hq) (by ring) (fun i _ e => (hnz i e.symm).elim)
          (fun _ e => (hq e).elim)
      · apply c.keep
        · exact ⟨by simp [aff,Ne.symm hv],show (0:K)+v = v/d*d by rw [zero_add,div_mul_cancel₀ _ hd]⟩
        · exact fun _ e => (hq e).elim
        · exact fun _ e => (hd e).elim
    · exact (hn (c.keep_diff hbd (by ring) (fun _ e => (hz e).elim)
        (fun i _ _ => Ne.symm (hb i)))).elim

theorem safe_disturbed (i : D) (w) (h₁ : c.old.Adj (pole (c.b i)) w)
    (h₂ : c.old.Adj (c.left i) w) : False := by
  have hne : pole (c.b i) ≠ c.left i := by simp [left,pole,aff]
  have he : w = c.right i := (meets hne).unique ⟨h₁.1.2,h₂.1.2⟩
    ⟨(c.pa (c.b i) (-c.u i)).1.2,(c.link i).2⟩
  exact h₂.2.1 ⟨i,rfl,he⟩

theorem reach_disturbed (i : D)
    (hv : ∀ v, v+v = c.b i*c.b i → c.u i ≠ v ∧ c.u i ≠ -v) :
    Reaches c.old (pair (pole (c.b i)) (c.left i)) := by
  apply c.reach_pole
  · intro v he _
    obtain ⟨hu,hu'⟩ := hv v he
    let d := (v-c.u i)/c.b i
    have hd : d*c.b i = v-c.u i := div_mul_cancel₀ _ (c.nz i)
    have hd₀ : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr hu.symm) (c.nz i)
    have hdb : d ≠ c.b i := by
      intro h
      rw [h] at hd
      apply hu'
      linear_combination hd + he
    refine ⟨c.left i,aff d (-c.u i),Or.inr rfl,?_,?_⟩
    · apply c.keep_diff (Ne.symm hd₀) (by ring)
      · intro j _ e
        rw [← c.u.injective e]
        exact hdb
      · intro _ e; exact (hd₀ e).elim
    · exact c.keep_diff hdb (by linear_combination -hd) (fun _ e => (hd₀ e).elim)
        (fun _ e => (c.nz i e).elim)
  · intro d v hbd hn hk
    exfalso
    apply hk
    apply c.keep_diff hbd (by ring) (fun _ e => (c.nz i e).elim)
    intro j hd he hb
    have hj := c.b.injective hb
    subst j
    exact hn (Or.inr (by rw [hd,he]))

def Near (G : SimpleGraph (Pt K)) (a : Pt K) :=
  ∀ w, a = w ∨ G.Adj a w ∨ ∃ x, G.Adj a x ∧ G.Adj x w

theorem near_z : Near c.old z := by
  rintro (_|b|⟨b,v⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (c.zp b))
  · exact Or.inr (Or.inr ⟨pole b,c.zp b,c.pa b v⟩)

theorem near_zero {u : K} (h₂ : u+u = 0) (hu : ∀ i, c.u i ≠ u) : Near c.old (aff 0 u) := by
  have good (w : Pt K) (h : w = aff 0 u ∨ (graph K).Adj (aff 0 u) w) :
      ∀ i, w ≠ c.left i ∧ w ≠ c.right i := by
    intro i
    rcases h with rfl|h
    · simp [left,right,aff,Ne.symm (hu i),Ne.symm (c.nz i)]
    · constructor
      · rintro rfl
        have he : u + c.u i = 0*0 := h.2
        exact hu i (by linear_combination he - h₂)
      · rintro rfl
        have he : u + -c.u i = 0*c.b i := h.2
        exact hu i (by linear_combination -he)
  have step {w x} (h : w = aff 0 u ∨ (graph K).Adj (aff 0 u) w) (he : (graph K).Adj w x) :
      c.old.Adj w x := by
    refine ⟨he,?_,?_⟩
    · rintro ⟨i,e,_⟩; exact (good _ h i).1 e
    · rintro ⟨i,_,e⟩; exact (good _ h i).2 e
  intro w
  rcases close (aff 0 u) w with he|he|⟨x,hx,hw⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl (step (Or.inl rfl) he))
  · exact Or.inr (Or.inr ⟨x,step (Or.inl rfl) hx,step (Or.inr hx) hw⟩)

omit [Field K] in
theorem reach_near {G : SimpleGraph (Pt K)} {x y : Pt K}
    (he : G.Adj x y) (h : Near G x ∨ Near G y) : Reaches G (pair x y) := by
  intro w hn
  rcases h with h|h
  · rcases h w with e|a|⟨z,hz,hw⟩
    · exact (hn (Or.inl e.symm)).elim
    · exact ⟨y,x,Or.inr rfl,he.symm,a⟩
    · exact ⟨x,z,Or.inl rfl,hz,hw⟩
  · rcases h w with e|a|⟨z,hz,hw⟩
    · exact (hn (Or.inr e.symm)).elim
    · exact ⟨x,y,Or.inl rfl,he,a⟩
    · exact ⟨y,z,Or.inr rfl,hz,hw⟩

end
end C4Spectrum.Polarity.Cuts
