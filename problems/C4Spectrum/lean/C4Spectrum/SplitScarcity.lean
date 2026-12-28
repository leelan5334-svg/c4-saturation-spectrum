import C4Spectrum.SplitPay

/-! At most one new point other than c can receive fewer than three
units. If it exists, the three-edge path to c forces a fourth unit
somewhere else. -/
namespace C4Spectrum.Replace.Floor
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {I K : Type} [Fintype I] [Fintype K]
  {H : SimpleGraph I} {B : I → K → Prop} {x y c : I} {a : K}

omit [Fintype I] in
theorem outer_positive (hx : x ≠ c) (hn : ¬H.Adj x c) (he : H.Adj x y) :
    1 ≤ fee H c x y := by
  have hh : rank H c y ≤ 2 := by unfold rank; split_ifs <;> decide
  rw [fee,ite_eq_left he,show rank H c x = 2 by simp [rank,hx,hn]]
  split_ifs <;> omega

omit [Fintype K] in
theorem toll_positive (hn : x ≠ c) (hx : B x a) (hy : B y a) (hne : x ≠ y) :
    1 ≤ toll B c x a := by
  by_cases hc : B c a
  · rw [double hc hx hn]; decide
  · simp [toll,hc,twice_seen hx hy hne,hx,bit]

theorem bonus (he : H.Adj x c) (hm : Meet B x c) : 4 ≤ pay H B c x := by
  obtain ⟨b,hx,hc⟩ := hm
  have h₁ := red_one H c x c
  have h₂ := blue_one B c x b
  rw [from_centre he] at h₁
  rw [double hc hx he.ne] at h₂
  unfold pay
  omega

theorem neighbour (he : H.Adj x c) (h : Near H B x c) : 3 ≤ pay H B c x := by
  rcases h with hm|⟨z,hx,hc⟩
  · exact le_trans (by decide : 3 ≤ 4) (bonus he hm)
  · have hs := red_two H c x hc.ne
    rw [from_centre he,side he.ne hc.symm.ne (iff_of_true he hc.symm) hx] at hs
    unfold pay
    omega

theorem outer_two (hx : x ≠ c) (hn : ¬H.Adj x c) (h : Near H B x c) :
    2 ≤ pay H B c x := by
  unfold pay
  rcases h with ⟨b,h₁,h₂⟩|⟨z,h₁,h₂⟩
  · have hh := blue_one B c x b
    rw [double h₂ h₁ hx] at hh
    omega
  · have hh := red_one H c x z
    rw [into_outer hx hn h₁ h₂.symm] at hh
    omega

theorem sole (hx : x ≠ c) (hb : blue B c x = 0) (he : B x a) : Alone B a x := by
  intro i
  refine ⟨fun hi => ?_,by rintro rfl; exact he⟩
  by_contra hn
  have := toll_positive hx he hi (Ne.symm hn)
  have := blue_one B c x a
  omega

variable [Field K] (hp : Paths (total H B)) (hc : Alone B a c)
include hp hc

theorem low_meet (hx : x ≠ c) (hn : ¬H.Adj x c) (hl : pay H B c x < 3) :
    Meet B x c := by
  rcases centre hp hc hx with h|⟨z,h₁,h₂⟩
  · exact h
  have hh := red_one H c x z
  have ht := into_outer hx hn h₁ h₂.symm
  unfold pay at hl
  have hb : blue B c x = 0 := by omega
  obtain ⟨b,hb'⟩ := needs_pole hp hc hn
  rcases centre hp (sole hx hb hb') h₁.symm.ne with ⟨d,h₃,h₄⟩|⟨i,h₃,h₄⟩
  · exact (h₁.symm.ne ((sole hx hb h₄ z).mp h₃)).elim
  · have hd := red_two H c x h₃.ne
    have := outer_positive hx hn h₄
    omega

theorem scarcity (hx : x ≠ c) (hl : pay H B c x < 3) :
    2 ≤ pay H B c x ∧ Lonely H x ∧ ∃ v, v ≠ c ∧ 4 ≤ pay H B c v := by
  have ht := centre hp hc hx
  have hn : ¬H.Adj x c := fun h => hl.not_ge (neighbour h ht)
  refine ⟨outer_two hx hn ht,?_⟩
  obtain ⟨b,h₁,h₂⟩ := low_meet hp hc hx hn hl
  have hblue := blue_one B c x b
  have hdb := double h₂ h₁ hx
  have hem : Lonely H x := by
    intro y hy
    have := outer_positive hx hn hy
    have := red_one H c x y
    unfold pay at hl
    omega
  refine ⟨hem,?_⟩
  rcases inside hp hx hn with ⟨z,hz,_⟩|⟨v,hv,hv'⟩
  · exact (hem z hz).elim
  rcases hv' with ⟨d,hd,he⟩|⟨z,_,hz⟩
  · have hd' : d = b := by
      by_contra hne
      have hvx : x ≠ v := by rintro rfl; exact hn hv.symm
      have hpos := toll_positive hx he hd hvx
      have := blue_two B c x hne
      unfold pay at hl
      omega
    subst d
    exact ⟨v,hv.symm.ne,bonus hv.symm ⟨b,hd,h₂⟩⟩
  · exact (hem z hz).elim

end
end C4Spectrum.Replace.Floor
