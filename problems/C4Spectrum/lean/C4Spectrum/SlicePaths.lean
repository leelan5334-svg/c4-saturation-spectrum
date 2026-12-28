import C4Spectrum.Slice
import C4Spectrum.Tips

/-! All three-edge paths needed after transferring the incidences. -/
namespace C4Spectrum.Polarity.Slice
open SimpleGraph Finset Lift
open scoped Classical
noncomputable section
variable {K : Type} [Field K] (c : Slice K)

theorem lift_three {x y : Pt K} (h : Three c.old x y) :
    Three c.enlarged (some x) (some y) := by
  obtain ⟨a,b,h₁,h₂,h₃⟩ := h
  exact ⟨some a,some b,h₁,h₂,h₃⟩

theorem restored {x y : Pt K} (h : (x,y) ∈ c.cuts) :
    Three c.enlarged (some x) (some y) := by
  rcases c.deleted.mp h with ⟨u,hu,rfl,rfl⟩|⟨u,hu,_,rfl,rfl⟩
  · exact ⟨none,some (pole 1),c.left _ hu,c.right,c.nonzero one_ne_zero _⟩
  · exact ⟨none,some (aff 0 0),c.left _ hu,c.start,c.at_zero.symm⟩

theorem poles_zero (a : K) (ha : a ≠ 0) :
    Three c.enlarged (some (pole 0)) (some (pole a)) := by
  by_cases e : a = 1
  · subst a
    exact ⟨some (aff 0 0),none,c.at_zero,c.start,c.right⟩
  · exact c.lift_three ⟨aff 0 0,aff a 0,c.at_zero,
      (c.untouched ha e ha (by ring)).symm,(c.nonzero ha _).symm⟩

theorem poles (a b : K) (hne : a ≠ b) :
    Three c.enlarged (some (pole a)) (some (pole b)) := by
  by_cases ha : a = 0
  · subst a
    exact c.poles_zero _ hne.symm
  by_cases hb : b = 0
  · subst b
    exact (c.poles_zero _ hne).symm
  exact c.lift_three ⟨aff a 0,aff b (a*b),c.nonzero ha _,
    c.keep (by simp [aff,hne]) (by ring) (fun h => (ha h).elim) (fun h => (hb h).elim),
    (c.nonzero hb _).symm⟩

theorem via_new (x : Pt K) (hn : ¬c.nbr x) : Three c.enlarged none (some x) := by
  rcases x with _|b|⟨b,v⟩
  · exact ⟨some (aff 0 0),some (pole 0),c.start,c.at_zero.symm,(c.zp _).symm⟩
  · exact ⟨some (pole 1),some z,c.right,(c.zp _).symm,c.zp _⟩
  by_cases hb : (1:K) = b
  · subst b
    by_cases hv : v+v = 1
    · have h₀ : v ≠ 0 := by rintro rfl; simp at hv
      have h₁ : v ≠ 1 := by
        intro h
        exact h₀ (add_right_cancel (show v+v = 0+v by rw [zero_add,hv,h]))
      exact ⟨some (aff 0 0),some (aff v 0),c.start,
        (c.untouched h₀ h₁ h₀ (by ring)).symm,c.untouched h₀ h₁ h₁ (by ring)⟩
    · have he : 1-v ≠ v := fun e => hv (by linear_combination -e)
      exact ⟨some (pole 1),some (aff 1 (1-v)),c.right,c.nonzero one_ne_zero _,
        c.keep (by simp [aff,he]) (by ring) (fun e => (one_ne_zero e).elim)
          (fun e => (one_ne_zero e).elim)⟩
  · have hu : b = 0 → v ∉ c.U := by rintro rfl he; exact hn (c.left v he)
    exact ⟨some (pole 1),some (aff 1 (b-v)),c.right,c.nonzero one_ne_zero _,c.one_to hb hu⟩

theorem bare (j : K) : Bare c.enlarged (some z) (some (pole j)) := by
  refine ⟨c.zp _,?_⟩
  rintro (_|w) hx hy
  · simp [enlarged,nbr,z,pole,aff] at hx
  · exact absolute (x := z) trivial (c.zp j).1 (c.below hx) (c.below hy)

theorem reach (j : K) (hj : j ≠ 0) :
    Reaches c.enlarged (pair (some z) (some (pole j))) := by
  rintro (_|(_|b|⟨b,v⟩)) hn
  · exact ⟨some z,some (pole 1),Or.inl rfl,c.zp _,c.right⟩
  · exact (hn (Or.inl rfl)).elim
  · exact ⟨some (pole j),some z,Or.inr rfl,(c.zp _).symm,c.zp _⟩
  · by_cases hc : b = 0 ∧ v ∈ c.U
    · obtain ⟨rfl,hu⟩ := hc
      by_cases h : j = 1
      · subst j
        exact ⟨some (pole 1),none,Or.inr rfl,c.right,c.left v hu⟩
      · exact ⟨some (pole j),some (aff j (-v)),Or.inr rfl,c.nonzero hj _,
          c.untouched hj h hj (by ring)⟩
    · exact ⟨some z,some (pole b),Or.inl rfl,c.zp _,c.pa (fun hb hu => (hc ⟨hb,hu⟩).elim)⟩

variable [Fintype K]

def intact (K : Type) [Field K] [Fintype K] : Finset K := univ \ {0,1}

theorem many (hq : 11 ≤ Fintype.card K) :
    Fintype.card K + 7 ≤ 2*(intact K).card := by
  rw [intact,card_sdiff_of_subset (subset_univ _),card_univ,card_pair zero_ne_one]
  omega

theorem spare_column (hq : 11 ≤ Fintype.card K) (a : K) :
    ∃ d : K, d ≠ 0 ∧ d ≠ 1 ∧ d ≠ a := by
  have hm := many hq
  obtain ⟨d,hd,he⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset K).card < (intact K).card by rw [card_singleton]; omega)
  simp [intact,not_or] at hd
  exact ⟨d,hd.1,hd.2,by simpa using he⟩

theorem za (hq : 11 ≤ Fintype.card K) (b v : K) :
    Three c.enlarged (some z) (some (aff b v)) := by
  obtain ⟨d,hd,hd',hdb⟩ := spare_column hq b
  exact c.lift_three ⟨pole d,aff d (d*b-v),c.zp _,c.nonzero hd _,
    c.untouched hd hd' hdb (by ring)⟩

theorem pole_aff (hq : 11 ≤ Fintype.card K) (a b v : K) :
    Three c.enlarged (some (pole a)) (some (aff b v)) := by
  by_cases hc : c.old.Adj (pole b) (aff b v)
  · exact c.lift_three ⟨z,pole b,(c.zp _).symm,c.zp _,hc⟩
  have hb : b = 0 := by by_contra e; exact hc (c.nonzero e v)
  subst b
  have hu : v ∈ c.U := by by_contra e; exact hc (c.pa (fun _ h => (e h).elim))
  by_cases ha : a = 0
  · subst a
    exact ⟨some (aff 0 0),none,c.at_zero,c.start,c.left v hu⟩
  · obtain ⟨d,hd,hd',hda⟩ := spare_column hq a
    exact c.lift_three ⟨aff a (v+a*d),aff d (-v),c.nonzero ha _,
      (c.untouched hd hd' hda (by ring)).symm,c.untouched hd hd' hd (by ring)⟩

theorem affines (hq : 11 ≤ Fintype.card K) (a u b v : K) (hne : aff a u ≠ aff b v)
    (hn : ¬c.old.Adj (aff a u) (aff b v)) :
    Three c.enlarged (some (aff a u)) (some (aff b v)) := by
  by_cases h : (graph K).Adj (aff a u) (aff b v)
  · by_cases h₁ : (aff a u,aff b v) ∈ c.cuts
    · exact c.restored h₁
    · exact (c.restored (Classical.byContradiction fun e => hn ⟨h,h₁,e⟩)).symm
  have hh : a*b-u-v ≠ 0 := fun e => h ⟨hne,show u+v=a*b by linear_combination -e⟩
  obtain ⟨j,hj,k,hk,hja,hkb,hjk,he⟩ := path_columns (many hq) a b _ hh
  simp [intact,not_or] at hj hk
  exact c.lift_three ⟨aff j (a*j-u),aff k (b*k-v),
    (c.untouched hj.1 hj.2 hja (by ring)).symm,
    c.untouched hj.1 hj.2 hjk (by linear_combination -he),
    c.untouched hk.1 hk.2 hkb (by ring)⟩

theorem paths (hq : 11 ≤ Fintype.card K) : Paths c.enlarged := by
  rintro (_|x) (_|y) hne hn
  · exact (hne rfl).elim
  · exact c.via_new y hn
  · exact (c.via_new x (fun e => hn e)).symm
  · have ne : x ≠ y := fun e => hne (congrArg some e)
    rcases x with _|a|⟨a,u⟩ <;> rcases y with _|b|⟨b,v⟩
    · exact (ne rfl).elim
    · exact (hn (c.zp _)).elim
    · exact c.za hq _ _
    · exact (hn (c.zp _).symm).elim
    · exact c.poles _ _ (fun e => ne (congrArg pole e))
    · exact c.pole_aff hq _ _ _
    · exact (c.za hq _ _).symm
    · exact (c.pole_aff hq _ _ _).symm
    · exact c.affines hq a u b v ne hn

theorem full (hq : 11 ≤ Fintype.card K) : Full c.enlarged := by
  intro H hh hf
  apply hh.not_ge
  rw [le_iff_adj]
  intro x y hxy
  by_contra hn
  exact force_path hh.le hf hxy hn (c.paths hq x y hxy.ne hn)

end
end C4Spectrum.Polarity.Slice
