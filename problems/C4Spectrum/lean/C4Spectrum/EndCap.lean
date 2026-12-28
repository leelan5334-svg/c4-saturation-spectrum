import C4Spectrum.Band

/-! Delete an affine point and cap an edge at infinity. The deleted
point may be absolute or ordinary, giving consecutive sizes. -/
namespace C4Spectrum.Polarity
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K]

theorem degree_eq (x : Pt K) :
    deg (graph K) x + bit (inc x x) = Fintype.card K + 1 := by
  have he (y : Pt K) : bit ((graph K).Adj x y) +
      (if y = x then bit (inc x x) else 0) = bit (inc x y) := by
    by_cases h : x = y
    · subst y
      simp
    · simp [graph,h,Ne.symm h]
  have hs := sum_congr (s₁ := univ) rfl (fun y _ => he y)
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),line_size] at hs
  exact hs

local instance (priority := high) polDec : DecidableEq (Pt K) :=
  fun a b => Classical.propDecidable (a = b)

/-- At most four of the q+1 choices for the first step need to be avoided. -/
theorem avoid_one (hq : 4 ≤ Fintype.card K) (a : Pt K)
    (x y : ↥(univ.erase a)) (hne : x ≠ y) (hn : ¬(without (graph K) a).Adj x y) :
    Three (without (graph K) a) x y := by
  obtain ⟨u,_,hu⟩ := meets (show x.val ≠ y.val from fun e => hne (Subtype.ext e))
  obtain ⟨v,_,hv⟩ := meets (mem_erase.mp x.property).1
  have hs : ¬univ.filter (inc x.val) ⊆ ({x.val,a,u,v} : Finset _) := by
    intro h
    have hc := card_le_card h
    have ht : ({u,v} : Finset (Pt K)).card ≤ 2 := card_le_two
    have hi := card_insert_le a ({u,v} : Finset (Pt K))
    have hj := card_insert_le x.val ({a,u,v} : Finset (Pt K))
    have hl := line_size x.val
    rw [bit_sum] at hl
    omega
  obtain ⟨w,hw,hnw⟩ := not_subset.mp hs
  simp only [mem_filter,mem_insert,mem_singleton,not_or] at hw hnw
  have hxw : (graph K).Adj x.val w := ⟨Ne.symm hnw.1,hw.2⟩
  rcases close w y.val with e|h|⟨b,ha,hb⟩
  · rw [e] at hxw
    exact (hn hxw).elim
  · exact (hnw.2.2.1 (hu _ ⟨hw.2,h.symm.2⟩)).elim
  · have hba : b ≠ a := by
      rintro rfl
      exact hnw.2.2.2 (hv _ ⟨hw.2,ha.symm.2⟩)
    exact ⟨⟨w,mem_erase.mpr ⟨hnw.2.1,mem_univ _⟩⟩,⟨b,mem_erase.mpr ⟨hba,mem_univ _⟩⟩,hxw,ha,hb⟩

theorem restore (hq : 4 ≤ Fintype.card K) (a u : K) :
    Realizes (Fintype.card K^2+Fintype.card K+1)
      (Fintype.card K*(Fintype.card K+1)^2/2+2-deg (graph K) (aff a u)) := by
  let x := aff a u
  let o : ↥(univ.erase x) := ⟨z,by simp [z,x,aff]⟩
  let p (b : K) : ↥(univ.erase x) := ⟨pole b,by simp [pole,x,aff]⟩
  have he (b : K) : (graph K).Adj z (pole b) := ⟨by simp [z,pole],trivial⟩
  have hr : Rooted (without (graph K) x) o := by
    refine ⟨without_free (free K) x,avoid_one hq x,?_⟩
    rintro ⟨(_|b|⟨b,v⟩),_⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (he b))
    · have ha : (graph K).Adj (pole b) (aff b v) := ⟨by simp [pole,aff],rfl⟩
      exact Or.inr (Or.inr ⟨p b,he b,ha⟩)
  have hb : Bare (without (graph K) x) o (p 0) :=
    ⟨he 0,fun _ h₁ h₂ => absolute (x := z) trivial (he 0) h₁ h₂⟩
  apply (hr.cap hb).realizes (t := 0)
  · rw [Fintype.card_option,Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ,order]
    omega
  · have hs := without_size (graph K) x
    rw [size] at hs
    rw [arcs_cap hb,arcs_eq]
    unfold x at *
    omega

theorem last_pair (hq : 4 ≤ Fintype.card K) {m : ℕ}
    (hl : Fintype.card K*(Fintype.card K+1)^2/2+1 ≤ m+Fintype.card K)
    (hu : m+Fintype.card K ≤ Fintype.card K*(Fintype.card K+1)^2/2+2) :
    Realizes (Fintype.card K^2+Fintype.card K+1) m := by
  have hd := degree_eq (K := K) (aff 0 0)
  have hd' := degree_eq (K := K) (aff 1 0)
  simp [aff,inc] at hd hd'
  by_cases he : m+Fintype.card K = Fintype.card K*(Fintype.card K+1)^2/2+2
  · convert restore hq 0 0 using 1
    simp only [aff]
    omega
  · convert restore hq 1 0 using 1
    simp only [aff]
    omega

end
end C4Spectrum.Polarity
