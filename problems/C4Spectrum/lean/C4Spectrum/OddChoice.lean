import C4Spectrum.EvenLayout

/-! In odd characteristic reserve non-zero columns and choose ordinates
which avoid opposite pairs and the ordinates of absolute points. -/
namespace C4Spectrum.Polarity
open SimpleGraph Finset Lift
open scoped Classical
noncomputable section
variable {K I D : Type} [Field K] [Fintype K] [Fintype I] [Fintype D]

theorem room {s q : ℕ} (hq : 64 ≤ q) (hs : s^2 ≤ q) : 6*s + 2 ≤ q := by
  by_cases h : s ≤ 8
  · omega
  · nlinarith

theorem odd_columns {F : SimpleGraph I} (hf : Free F)
    (h : Fintype.card I ≤ Fintype.card K) (hq : 64 ≤ Fintype.card K)
    {s : ℕ} (hs : s^2 ≤ Fintype.card I) :
    ∃ (e : I ↪ K) (S : Finset I), S.card = s ∧ (∀ i ∈ S, e i ≠ 0) ∧
      (∀ i ∈ S, ∀ j, F.Adj i j → e j ≠ 0) := by
  have ht : s ≤ Fintype.card I := by nlinarith
  by_cases htq : Fintype.card I < Fintype.card K
  · have hc : Fintype.card I ≤ Fintype.card ↥((univ : Finset K).erase 0) := by
      rw [Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ]
      omega
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
    let e : I ↪ K := ⟨fun i => (f i).val,fun _ _ he => f.injective (Subtype.ext he)⟩
    have nz (i : I) : e i ≠ 0 := (mem_erase.mp (f i).property).1
    obtain ⟨S,_,hS⟩ := exists_subset_card_eq (n := s) (s := (univ : Finset I)) (by rwa [card_univ])
    exact ⟨e,S,hS,fun i _ => nz i,fun _ _ j _ => nz j⟩
  · have hn : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v,hv⟩ := small_degree hf
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
    let e := f.trans (Equiv.swap (f v) 0).toEmbedding
    have hz : e v = 0 := Equiv.swap_apply_left _ _
    let B := insert v (univ.filter (F.Adj v))
    have hb : B.card ≤ deg F v + 1 := by
      unfold B deg
      rw [bit_sum]
      exact card_insert_le _ _
    have hs' := room hq (hs.trans h)
    have hd : 2*deg F v + 2 ≤ Fintype.card I := by
      by_cases ha : deg F v ≤ 8
      · omega
      · nlinarith
    obtain ⟨S,hsub,hcard⟩ := exists_subset_card_eq (n := s) (s := univ \ B)
      (by rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega)
    have out (i) (hi : i ∈ S) : i ∉ B := (mem_sdiff.mp (hsub hi)).2
    refine ⟨e,S,hcard,?_,?_⟩
    · intro i hi he
      apply out i hi
      rw [e.injective (he.trans hz.symm)]
      exact mem_insert_self _ _
    · intro i hi j hij he
      have hj := e.injective (he.trans hz.symm)
      subst j
      exact out i hi (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hij.symm⟩))

omit [Fintype K] in
theorem ne_opposite (h₂ : (2:K) ≠ 0) {x : K} (hx : x ≠ 0) : x ≠ -x := by
  intro e
  have h := eq_neg_iff_add_eq_zero.mp e
  rw [← two_mul] at h
  exact mul_ne_zero h₂ hx h

theorem even_image (h₂ : (2:K) ≠ 0) (f : K → K) (he : ∀ x, f (-x) = f x) :
    2*(univ.image f).card ≤ Fintype.card K + 2 := by
  let e := Fintype.equivFin K
  let S := univ.filter fun x => e x < e (-x)
  have hd : Disjoint S (S.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨y,hm,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hm).2.not_ge (le_of_lt (by simpa using (mem_filter.mp hx).2))
  have hb := card_le_univ (S ∪ S.image Neg.neg)
  rw [card_union_of_disjoint hd,card_image_of_injective _ neg_injective] at hb
  have hi : univ.image f ⊆ insert (f 0) (S.image f) := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    by_cases hz : y = 0
    · subst y
      exact mem_insert_self _ _
    apply mem_insert_of_mem
    rcases lt_or_gt_of_ne (e.injective.ne (ne_opposite h₂ hz)) with h|h
    · exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    · exact mem_image.mpr ⟨-y,mem_filter.mpr ⟨mem_univ _,by simpa using h⟩,he y⟩
  have h₁ := card_le_card hi
  have h₂' := card_insert_le (f 0) (S.image f)
  have h₃ : (S.image f).card ≤ S.card := card_image_le
  omega

theorem select_unpaired (h₂ : (2:K) ≠ 0) (B : Finset K) (hB : 0 ∈ B)
    (s : ℕ) (hs : 2*s+B.card ≤ Fintype.card K) :
    ∃ U : Finset K, U.card = s ∧ (∀ x ∈ U, x ∉ B) ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ -y) := by
  induction s with
  | zero => exact ⟨∅,by simp⟩
  | succ s ih =>
    obtain ⟨U,hu,hout,hneg⟩ := ih (by omega)
    let A := B ∪ U ∪ U.image Neg.neg
    have ha : A.card < (univ : Finset K).card := by
      have h₁ := card_union_le B U
      have h₂' := card_union_le (B ∪ U) (U.image Neg.neg)
      rw [card_image_of_injective _ neg_injective] at h₂'
      rw [card_univ]
      unfold A
      omega
    obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card ha
    simp only [A,mem_union,not_or] at hx
    have hx0 : x ≠ 0 := by rintro rfl; exact hx.1.1 hB
    have new (y : K) (hy : y ∈ U) : x ≠ -y := fun e =>
      hx.2 (mem_image.mpr ⟨y,hy,e.symm⟩)
    refine ⟨insert x U,by rw [card_insert_of_notMem hx.1.2,hu],?_,?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|h
      · exact hx.1.1
      · exact hout y h
    · intro y hy z hz
      rcases mem_insert.mp hy with rfl|h <;> rcases mem_insert.mp hz with rfl|k
      · exact ne_opposite h₂ hx0
      · exact new _ k
      · intro e
        exact new _ h (by rw [e,neg_neg])
      · exact hneg _ h _ k

theorem ordinates (h₂ : (2:K) ≠ 0) (b : D ↪ K)
    (h : 6*Fintype.card D+2 ≤ Fintype.card K) :
    ∃ u : D ↪ K, (∀ i j, u i ≠ -u j) ∧
      (∀ i, u i ≠ b i*b i/2) ∧ ∀ i x, u i ≠ -(x*x/2) := by
  let f : K → K := fun x => -(x*x/2)
  let g : D → K := fun i => b i*b i/2
  let B := univ.image f ∪ univ.image g
  have h0 : (0:K) ∈ B := mem_union_left _ (mem_image.mpr ⟨0,mem_univ _,by simp [f]⟩)
  have hc : 2*Fintype.card D+B.card ≤ Fintype.card K := by
    have h₁ := even_image h₂ f (by intro x; simp [f])
    have h₂' := card_union_le (univ.image f) (univ.image g)
    have h₃ : (univ.image g).card ≤ Fintype.card D := card_image_le.trans (card_univ.le)
    unfold B
    omega
  obtain ⟨U,hu,hout,hneg⟩ := select_unpaired h₂ B h0 (Fintype.card D) hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card D ≤ Fintype.card ↥U by rw [Fintype.card_coe,hu])
  let u : D ↪ K := ⟨fun i => (e i).val,fun _ _ he => e.injective (Subtype.ext he)⟩
  have mem (i : D) : u i ∈ U := (e i).property
  refine ⟨u,fun i j => hneg _ (mem i) _ (mem j),?_,?_⟩
  · exact fun i he => hout _ (mem i) (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,he.symm⟩))
  · exact fun i x he => hout _ (mem i) (mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,he.symm⟩))

end
end C4Spectrum.Polarity
