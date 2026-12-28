import C4Spectrum.Charge
import C4Spectrum.Gaps

/-! The classical minimum for C₄-saturation. We only prove the inequality,
not the classification of the equality cases. -/
namespace C4Spectrum
open Finset SimpleGraph Lift
open scoped Classical
noncomputable section
namespace Minimum
variable {V : Type} [Fintype V] {G : SimpleGraph V} {o x a b : V}

def core (G : SimpleGraph V) (o : V) := univ.filter (Inner G o)

theorem core_size (G : SimpleGraph V) (o : V) : (core G o).card = deg G o+1 := by
  have he : core G o = insert o (univ.filter (G.Adj o)) := by ext; simp [core,Inner]
  rw [he,card_insert_of_notMem (by simp),deg,bit_sum]

theorem core_cost (G : SimpleGraph V) (o : V) :
    2*deg G o ≤ ∑ x ∈ core G o, score G o x := by
  have ho : deg G o ≤ score G o o := by
    apply sum_le_sum
    intro x _
    by_cases he : G.Adj o x
    · rw [inside (Or.inl rfl) (Or.inr he) he]
      simp [bit,he]
    · simp [he]
  have hc (x : V) (hx : x ∈ univ.filter (G.Adj o)) : 1 ≤ score G o x := by
    have ha := (mem_filter.mp hx).2
    rw [← inside (Or.inr ha) (Or.inl rfl) ha.symm]
    exact single_le_sum (f := cost G o x) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hs := sum_le_sum hc
  rw [sum_const,smul_eq_mul,mul_one,← bit_sum] at hs
  have he : core G o = insert o (univ.filter (G.Adj o)) := by ext; simp [core,Inner]
  rw [he,sum_insert (by simp)]
  unfold deg at *
  omega

theorem triangle_cost (ha : G.Adj o a) (hb : G.Adj o b) (he : G.Adj a b) :
    6 ≤ ∑ x ∈ core G o, score G o x := by
  have h (x y z : V) (hx : Inner G o x) (hy : Inner G o y) (hz : Inner G o z)
      (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : 2 ≤ score G o x := by
    have hh := pair_le (G := G) (o := o) (x := x) hyz.ne
    rw [inside hx hy hxy,inside hx hz hxz] at hh
    exact hh
  have h₁ := h o a b (Or.inl rfl) (Or.inr ha) (Or.inr hb) ha hb he
  have h₂ := h a o b (Or.inr ha) (Or.inl rfl) (Or.inr hb) ha.symm he hb
  have h₃ := h b o a (Or.inr hb) (Or.inl rfl) (Or.inr ha) hb.symm he.symm ha
  have hs : ({o,a,b} : Finset V) ⊆ core G o := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases hu with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr ha
    · exact Or.inr hb
  have ht := sum_le_sum_of_subset (f := score G o) hs
  rw [sum_insert (by simp [ha.ne,hb.ne]),sum_pair he.ne] at ht
  omega

theorem balance (G : SimpleGraph V) (o : V) (p : V → Prop) [DecidablePred p]
    (h₁ : ∀ x, ¬Inner G o x → 3 ≤ score G o x + bit (p x))
    (h₂ : 3*(core G o).card + ((core G o)ᶜ.filter p).card ≤
      (∑ x ∈ core G o, score G o x) + 6) :
    3*Fintype.card V ≤ 2*Nat.card G.edgeSet+6 := by
  have hs := sum_le_sum (s := (core G o)ᶜ) fun x hx =>
    h₁ x (fun e => (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,e⟩))
  rw [sum_const,smul_eq_mul,sum_add_distrib,bit_sum,card_compl] at hs
  have ht := sum_add_sum_compl (core G o) (score G o)
  rw [total] at ht
  have hb := card_le_univ (core G o)
  omega

theorem leaf_bound (hf : Free G) (hp : Paths G) (hd : ∀ x, 1 ≤ deg G x) (ho : deg G o = 1) :
    3*Fintype.card V ≤ 2*Nat.card G.edgeSet+6 := by
  obtain ⟨a,_,hu⟩ := one_neighbor ho
  have hplain : Plain G o := by
    intro x y hx hy h
    exact h.ne ((hu x hx).trans (hu y hy).symm)
  apply balance G o (fun x => deg G x = 1)
  · intro x hi
    by_cases hm : Middle G o x
    · exact (plain_three hp hplain hm).trans (Nat.le_add_right _ _)
    have hh := last_score hp hi hm
    have := hd x
    unfold bit
    split <;> omega
  · let L := univ.filter fun x => deg G x = 1
    have hsub : ((core G o)ᶜ.filter fun x => deg G x = 1) ⊆ L.erase o := by
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨fun h => (mem_compl.mp hx)
        (mem_filter.mpr ⟨mem_univ _,Or.inl h⟩),mem_filter.mpr ⟨mem_univ _,he⟩⟩
    have hl : L.card ≤ 3 := leaves_le hf hp
    have hs := card_le_card hsub
    rw [card_erase_of_mem (show o ∈ L from mem_filter.mpr ⟨mem_univ _,ho⟩)] at hs
    have hc := core_cost G o
    rw [core_size]
    omega

theorem plain_bound (hp : Paths G) (hd : ∀ x, 2 ≤ deg G x)
    (ho : deg G o = 2) (h : Plain G o) :
    3*Fintype.card V ≤ 2*Nat.card G.edgeSet+6 := by
  apply balance G o (fun _ => False)
  · intro x hi
    rw [bit_false,add_zero]
    by_cases hm : Middle G o x
    · exact plain_three hp h hm
    · exact (last_score hp hi hm).2 (hd x)
  · have hc := core_cost G o
    simp only [core_size,ho,filter_false,card_empty]
    omega

theorem triangle_bound (hf : Free G) (hp : Paths G) (hd : ∀ x, 2 ≤ deg G x)
    (ht : Triangles G) (ho : deg G o = 2) :
    3*Fintype.card V ≤ 2*Nat.card G.edgeSet+6 := by
  apply balance G o (Centre G)
  · intro x hi
    by_cases h : 3 ≤ score G o x
    · exact h.trans (Nat.le_add_right _ _)
    by_cases hm : Middle G o x
    · have hc := bad_middle hd ht hm (by omega)
      have h₂ := middle_two hm
      simp [bit,hc]
      omega
    · exact (h ((last_score hp hi hm).2 (hd x))).elim
  · have hs := (card_le_card (filter_subset_filter (Centre G) (subset_univ (core G o)ᶜ))).trans
      (centres_le hf hp)
    obtain ⟨a,b,he,ha,hb,_⟩ := two_neighbors ho
    have hc := triangle_cost ha hb (ht o ho a b ha hb he)
    rw [core_size]
    omega

theorem lower (hf : Free G) (hp : Paths G) (hn : 2 ≤ Fintype.card V) :
    3*Fintype.card V ≤ 2*Nat.card G.edgeSet+6 := by
  have hd (x : V) : 1 ≤ deg G x := by
    obtain ⟨y,hy⟩ := Fintype.exists_ne_of_one_lt_card hn x
    rw [deg,bit_sum]
    apply Finset.card_pos.mpr
    by_cases he : G.Adj x y
    · exact ⟨y,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    obtain ⟨a,_,ha,_⟩ := hp x y hy.symm he
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  by_cases h : ∃ o, deg G o = 1
  · obtain ⟨o,ho⟩ := h
    exact leaf_bound hf hp hd ho
  have hd' (x : V) : 2 ≤ deg G x := by
    have hs := hd x
    have hh : deg G x ≠ 1 := fun e => h ⟨x,e⟩
    omega
  by_cases h₂ : ∃ o, deg G o = 2
  · obtain ⟨o,ho⟩ := h₂
    by_cases ht : Triangles G
    · exact triangle_bound hf hp hd' ht ho
    unfold Triangles at ht
    push Not at ht
    obtain ⟨w,hw,a,b,ha,hb,hab,hnab⟩ := ht
    apply plain_bound hp hd' hw
    intro u v hu hv he
    have both := low_neighbours (hd' w) hw.le ha hb hab
    rcases both u hu with rfl|rfl <;> rcases both v hv with rfl|rfl <;>
      first | exact he.ne rfl | exact hnab he | exact hnab he.symm
  · have h₃ (x : V) (_ : x ∈ (univ : Finset V)) : 3 ≤ deg G x := by
      have hl := hd' x
      have hh : deg G x ≠ 2 := fun e => h₂ ⟨x,e⟩
      omega
    have hs := sum_le_sum h₃
    rw [sum_const,card_univ,smul_eq_mul,mul_comm] at hs
    change 3*Fintype.card V ≤ arcs G at hs
    rw [arcs_eq] at hs
    omega

end Minimum

/-- The lower inequality of the Ollmann--Tuza minimum-size theorem. -/
theorem Realizes.minimum {n m : ℕ} (h : Realizes n m) : (3*n-5)/2 ≤ m := by
  obtain ⟨V,inst,G,rfl,rfl,hf,hm⟩ := h
  by_cases hn : 2 ≤ Fintype.card V
  · have hh := Minimum.lower hf (Minimum.paths hf hm) hn
    omega
  · omega

theorem least_size {n : ℕ} (hn : 5 ≤ n) : IsLeast {m | Realizes n m} ((3*n-5)/2) :=
  ⟨low_range hn le_rfl (by omega),fun _ h => Realizes.minimum h⟩

/-- The gap bound uses only membership of the two endpoints and the
absence of intermediate attainable sizes. -/
theorem successive {n a b : ℕ} (hn : 5 ≤ n) (ha : Realizes n a) (hb : Realizes n b)
    (hab : a < b) (gap : ∀ m, a < m → m < b → ¬Realizes n m) :
    (b-a)^2+3 ≤ n := consecutive hn ha.minimum hb hab gap

end
end C4Spectrum
