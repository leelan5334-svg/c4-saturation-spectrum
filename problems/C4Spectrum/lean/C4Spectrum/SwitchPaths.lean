import C4Spectrum.SwitchCount

/-! Three-edge paths after a switch. Only the paths from the new vertex
to the other poles require the later attachment of the active groups. -/
namespace C4Spectrum.Replace.Switch
open SimpleGraph Finset Polarity
open scoped Classical
noncomputable section
variable {K : Type} [Field K] (c : Switch K)

theorem lift_three {x y : Base K} (h : Three c.trim x y) : Three c.plus (some x) (some y) := by
  obtain ⟨a,b,h₁,h₂,h₃⟩ := h
  exact ⟨some a,some b,h₁,h₂,h₃⟩

theorem restored {x y : Base K} (h : (x,y) ∈ c.cuts) :
    Three c.plus (some x) (some y) := by
  obtain ⟨u,hu,rfl,hh⟩ := c.deleted.mp h
  rcases hh with rfl|⟨_,rfl⟩|⟨hne,rfl⟩
  · exact ⟨none,some (P 0),c.arm _ hu,c.hub,c.plain zero_ne_one _⟩
  · exact ⟨none,some (A 1 c.p),c.arm _ hu,c.arm _ c.pin,(c.pa (fun _ _ => rfl)).symm⟩
  · exact ⟨none,some (A 0 0),c.arm _ hu,c.zero,by
      simpa [plus] using c.at_zero (v := 0) hne (fun e => (c.no_one hu e).elim)⟩

theorem new_aff (b v : K) (hn : ¬c.nbr (A b v)) :
    Three c.plus none (some (A b v)) := by
  by_cases hb : b = 0
  · subst b
    exact ⟨some (A 0 0),some (P 0),c.zero,(c.plain zero_ne_one _).symm,c.plain zero_ne_one _⟩
  · exact ⟨some (P 0),some (A 0 (-v)),c.hub,c.plain zero_ne_one _,
      c.at_zero hb (by rintro rfl hv; exact hn (c.arm v hv))⟩

theorem close_aff (b v : K) : c.plus.Adj (some (P 0)) (some (A b v)) ∨
    ∃ y, c.plus.Adj (some (P 0)) y ∧ c.plus.Adj y (some (A b v)) := by
  by_cases hb : b = 0
  · subst b
    exact Or.inl (c.plain zero_ne_one v)
  by_cases hv : b = 1 ∧ v ∈ c.U
  · obtain ⟨rfl,h⟩ := hv
    exact Or.inr ⟨none,c.hub,c.arm _ h⟩
  · exact Or.inr ⟨some (A 0 (-v)),c.plain zero_ne_one _,c.at_zero hb (fun e h => hv ⟨e,h⟩)⟩

theorem clear {a b u v : K} (hu : u ∉ c.U) (hv : v ∉ c.U) (hab : a ≠ b)
    (he : u+v = a*b) : c.trim.Adj (A a u) (A b v) := by
  refine ⟨⟨by simp [A,hab],he⟩,?_,?_⟩
  · rw [c.deleted]
    rintro ⟨w,hw,hx,_⟩
    simp [A] at hx
    exact hu (hx.2.symm ▸ hw)
  · rw [c.deleted]
    rintro ⟨w,hw,hx,_⟩
    simp [A] at hx
    exact hv (hx.2.symm ▸ hw)

variable [Fintype K]

def intact : Finset K := univ \ (insert 0 (insert 1 c.U))

theorem many (h : c.Room) : Fintype.card K+7 ≤ 2*c.intact.card := by
  have h₁ := card_insert_le (0:K) (insert 1 c.U)
  have h₂ := card_insert_le (1:K) c.U
  rw [intact,card_sdiff_of_subset (subset_univ _),card_univ]
  unfold Room at h
  omega

theorem good_of_mem {j : K} (hj : j ∈ c.intact) : c.good j := by
  simpa [good,intact,not_or] using hj

theorem poles (h : c.Room) (a b : K) (hne : a ≠ b) :
    Three c.plus (some (P a)) (some (P b)) := by
  let f := fun u => a*b-u
  have hi : (c.U.image f).card ≤ c.U.card := card_image_le
  have hm := c.many h
  unfold Room at h
  obtain ⟨u,hu,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show (c.U.image f).card < c.intact.card by omega)
  have hs := (c.good_of_mem hu).2.2
  have ht : f u ∉ c.U := fun hv => hx (mem_image.mpr ⟨f u,hv,by simp [f]⟩)
  exact c.lift_three ⟨A a u,A b (f u),c.pa (fun _ e => (hs e).elim),
    c.clear hs ht hne (by unfold f; ring),(c.pa (fun _ e => (ht e).elim)).symm⟩

theorem pole_aff (h : c.Room) (a b v : K) (hn : ¬c.trim.Adj (P a) (A b v)) :
    Three c.plus (some (P a)) (some (A b v)) := by
  by_cases he : a = b
  · subst b
    have he' : (A a v,P a) ∈ c.cuts := by
      by_contra he''
      exact hn ⟨⟨by simp [P,A],rfl⟩,by simp [c.deleted,P,A],he''⟩
    exact (c.restored he').symm
  let f := fun u => (u-v)/(a-b)
  let M := insert a (insert b (c.U.image f))
  have hi : M.card ≤ c.U.card + 2 := by
    have h₁ := card_insert_le a (insert b (c.U.image f))
    have h₂ := card_insert_le b (c.U.image f)
    have h₃ : (c.U.image f).card ≤ c.U.card := card_image_le
    unfold M
    omega
  have hm := c.many h
  unfold Room at h
  obtain ⟨j,hj,hx⟩ := exists_mem_notMem_of_card_lt_card (show M.card < c.intact.card by omega)
  simp only [M,mem_insert,not_or] at hx
  have ht : v+(a-b)*j ∉ c.U := by
    intro hu
    exact hx.2.2 (mem_image.mpr ⟨_,hu,by unfold f; field_simp [sub_ne_zero.mpr he]; ring⟩)
  have hg := c.good_of_mem hj
  exact c.lift_three ⟨A a (v+(a-b)*j),A j (b*j-v),c.pa (fun _ e => (ht e).elim),
    (c.clean hg hx.1 (by ring)).symm,c.clean hg hx.2.1 (by ring)⟩

theorem affines (h : c.Room) (a u b v : K) (hne : A a u ≠ A b v)
    (hn : ¬c.trim.Adj (A a u) (A b v)) :
    Three c.plus (some (A a u)) (some (A b v)) := by
  by_cases he : (old K).Adj (A a u) (A b v)
  · by_cases h₁ : (A a u,A b v) ∈ c.cuts
    · exact c.restored h₁
    · exact (c.restored (Classical.byContradiction fun e => hn ⟨he,h₁,e⟩)).symm
  have hh : a*b-u-v ≠ 0 := fun e => he ⟨fun eq => hne (Option.some.inj eq),
    show u+v=a*b by linear_combination -e⟩
  obtain ⟨j,hj,k,hk,hja,hkb,hjk,hat⟩ := path_columns (c.many h) a b _ hh
  exact c.lift_three ⟨A j (a*j-u),A k (b*k-v),
    (c.clean (c.good_of_mem hj) hja (by ring)).symm,
    c.clean (c.good_of_mem hj) hjk (by linear_combination -hat),
    c.clean (c.good_of_mem hk) hkb (by ring)⟩

theorem original (h : c.Room) (x y : Base K) (hne : x ≠ y) (hn : ¬c.trim.Adj x y) :
    Three c.plus (some x) (some y) := by
  rcases x with a|⟨a,u⟩ <;> rcases y with b|⟨b,v⟩
  · exact c.poles h _ _ (fun e => hne (congrArg P e))
  · exact c.pole_aff h _ _ _ hn
  · exact (c.pole_aff h _ _ _ (fun e => hn e.symm)).symm
  · exact c.affines h _ _ _ _ hne hn

end
end C4Spectrum.Replace.Switch
