import C4Spectrum.SplitFloor

/-! Gains from ceil(3h/2) to 2h. A matched pair of leaves makes a
triangle at the centre. A single leaf receives a private pole. -/
namespace C4Spectrum.Replace.Fringe
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {K : Type} {d t : ℕ}

abbrev V (d t : ℕ) := Option (Fin d ⊕ Fin t × Bool)

def rel : V d t → V d t → Prop
  | none, none => False
  | none, some _ | some _, none => True
  | some (.inr (i,b)), some (.inr (j,c)) => i = j ∧ (!b) = c
  | _, _ => False

def fan (d t : ℕ) : SimpleGraph (V d t) where
  Adj := rel
  symm.symm := by
    rintro (_|i|⟨i,b⟩) (_|j|⟨j,c⟩) <;> simp [rel]
    rintro rfl rfl
    simp
  loopless.irrefl := by rintro (_|i|⟨i,b⟩) <;> simp [rel]

theorem away {x y z : V d t} (hx : x ≠ none) (hy : y ≠ none) (hz : z ≠ none)
    (h₁ : (fan d t).Adj x y) (h₂ : (fan d t).Adj x z) : y = z := by
  rcases x with _|i|⟨i,b⟩ <;> rcases y with _|j|⟨j,c⟩ <;>
    rcases z with _|k|⟨k,e⟩ <;> simp [fan,rel] at *
  exact ⟨h₁.1.symm.trans h₂.1,by simpa using h₁.2.symm.trans h₂.2⟩

theorem free (d t : ℕ) : Free (fan d t) := by
  intro x y u v hn h₁ h₂ h₃ h₄
  by_contra hu
  have h (a b p q : V d t) (hne : a ≠ b) (h₁ : (fan d t).Adj a p)
      (h₂ : (fan d t).Adj b p) (h₃ : (fan d t).Adj a q) (h₄ : (fan d t).Adj b q)
      (hp : p ≠ q) : p = none ∨ q = none := by
    by_contra! hh
    by_cases ha : a = none
    · exact hp (away (by grind) hh.1 hh.2 h₂ h₄)
    · exact hp (away ha hh.1 hh.2 h₁ h₃)
  have hxy := h u v x y hu h₁.symm h₃.symm h₂.symm h₄.symm hn
  have huv := h x y u v hn h₁ h₂ h₃ h₄ hu
  grind

variable (e : Fin d ↪ K)
def touch : V d t → K → Prop
  | none, _ => True
  | some (.inl i), a => e i = a
  | some (.inr _), _ => False

theorem near (x : V d t) (hx : x ≠ none) : Near (fan d t) (touch e) x none := by
  rcases x with _|i|⟨i,b⟩
  · exact (hx rfl).elim
  · exact Or.inl ⟨e i,rfl,trivial⟩
  · exact Or.inr ⟨some (.inr (i,!b)),⟨rfl,rfl⟩,trivial⟩

theorem scheme [Nontrivial K] : Scheme (fan d t) (touch e) := by
  refine ⟨free d t,?_,?_,?_,?_,?_⟩
  · rintro (_|i|p) (_|j|q) a b hn h₁ h₂ h₃ h₄ <;>
      simp [touch] at * <;> grind
  · rintro (_|i|p) (_|j|q) (_|k|r) a h₁ h₂ h₃ h₄ <;>
      simp [touch,fan,rel] at *
    grind
  · intro x a hn
    exact ⟨none,trivial,near e x (by rintro rfl; exact hn trivial)⟩
  · intro x y hn he
    have hx : x ≠ none := by rintro rfl; cases y <;> simp [fan,rel] at *
    have hy : y ≠ none := by rintro rfl; cases x <;> simp [fan,rel] at *
    have ht : (fan d t).Adj x none := by cases x <;> simp [fan,rel] at *
    refine Or.inl ⟨none,ht,?_⟩
    rcases near e y hy with ⟨a,ha,hb⟩|⟨z,ha,hb⟩
    · exact Or.inl ⟨a,hb,ha⟩
    · exact Or.inr ⟨z,hb,ha⟩
  · rintro (_|x) a
    · obtain ⟨b,hb⟩ := exists_ne a
      exact Or.inl ⟨b,hb,trivial⟩
    · exact Or.inr ⟨none,trivial,trivial⟩

theorem red_count (d t : ℕ) : Nat.card (fan d t).edgeSet = d+3*t := by
  have he := arcs_eq (fan d t)
  have hi (i : Fin t) (b : Bool) :
      (∑ j : Fin t × Bool, bit (i = j.1 ∧ (!b) = j.2)) = 1 := by
    rw [bit_sum]
    have hh : univ.filter (fun j : Fin t × Bool => i=j.1 ∧ (!b)=j.2) = {(i,!b)} := by
      ext ⟨j,c⟩
      simp [eq_comm]
    rw [hh,card_singleton]
  simp only [arcs,fan,Fintype.sum_option,Fintype.sum_sum_type,rel,bit_true,bit_false,
    hi,sum_const_zero,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    smul_eq_mul,mul_one,zero_add,add_zero] at he
  unfold fan
  omega

theorem blue_count [Fintype K] :
    wires (touch (t := t) e) = Fintype.card K + d := by
  have hw : (∑ i, ∑ a, bit (touch (t := t) e i a)) = wires (touch (t := t) e) := sum_comm
  have hx (i : Fin d) : (∑ a, bit (e i = a)) = 1 := by
    rw [bit_sum,show univ.filter (fun a => e i = a) = {e i} by ext; simp [eq_comm],
      card_singleton]
  rw [← hw]
  simp only [Fintype.sum_option,Fintype.sum_sum_type,touch,bit_true,bit_false,hx,
    sum_const_zero,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,add_zero]

theorem realize [Field K] [Fintype K] (hq : 4 ≤ Fintype.card K) (hd : d ≤ Fintype.card K)
    (t : ℕ) : SplitAt K (d+2*t) (2*d+3*t) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin d) (β := K)
    (by rwa [Fintype.card_fin])
  have hs := scheme (t := t) f
  refine ⟨V d t,inferInstance,fan d t,touch f,?_,hs.fits.free (old_free K) hs.free,?_,?_⟩
  · rw [Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_fin,Fintype.card_bool]
    omega
  · intro G hG hf
    apply hG.not_ge
    rw [le_iff_adj]
    intro x y hxy
    by_contra hn
    exact Lift.force_path hG.le hf hxy hn (hs.paths hq x y hxy.ne hn)
  · have he := total_size (fan d t) (touch f)
    rw [red_count,blue_count] at he
    omega

theorem interval [Field K] [Fintype K] {h g : ℕ} (hq : 4 ≤ Fintype.card K)
    (hh : h ≤ Fintype.card K) (hl : 3*h ≤ 2*g) (hu : g ≤ 2*h) : SplitAt K h g := by
  have hr := realize (d := 2*g-3*h) hq (by omega) (2*h-g)
  rw [show 2*g-3*h+2*(2*h-g) = h by omega,show 2*(2*g-3*h)+3*(2*h-g) = g by omega] at hr
  exact hr

end
end C4Spectrum.Replace.Fringe
