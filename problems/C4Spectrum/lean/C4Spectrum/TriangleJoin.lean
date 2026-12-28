import C4Spectrum.TriangleColour

/-! Packings in a complete graph with a hole. Joining the two sides
uses one point of Y and two points of X for each painted pair. -/
namespace C4Spectrum.Replace.Triple
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {U A X Y : Finset I} {T D : Finset (Finset I)}
  {f : Finset I → I}

structure Pack (U A : Finset I) (T : Finset (Finset I)) : Prop where
  size : ∀ S ∈ T, S.card = 3
  sub : ∀ S ∈ T, S ⊆ U
  hole : ∀ S ∈ T, ∀ i ∈ S, ∀ j ∈ S, i ∈ A → j ∈ A → i = j
  unique : ∀ S ∈ T, ∀ R ∈ T, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i ∈ R → j ∈ R → S = R

theorem Pack.reduce (h : Pack U A T) (hd : D ⊆ T) : Pack U A D :=
  ⟨fun s hs => h.size s (hd hs),fun s hs => h.sub s (hd hs),
   fun s hs => h.hole s (hd hs),fun s hs t ht => h.unique s (hd hs) t (hd ht)⟩

theorem empty (U A : Finset I) : Pack U A ∅ := by
  constructor <;> simp

def expand (f : Finset I → I) (s : Finset I) := insert (f s) s
def fresh (D : Finset (Finset I)) (f : Finset I → I) := D.image (expand f)

namespace Paint
variable (p : Paint X Y D f) (hd : Disjoint X Y)
include p hd

theorem outside {s : Finset I} (hs : s ∈ D) : f s ∉ X :=
  fun h => disjoint_left.mp hd h (p.to_right s hs)

theorem inside {s : Finset I} (hs : s ∈ D) {i : I} (hi : i ∈ s) : i ∉ Y :=
  disjoint_left.mp hd ((mem_powersetCard.mp (p.pairs hs)).1 hi)

theorem trace {s : Finset I} (hs : s ∈ D) : expand f s ∩ X = s := by
  ext i
  simp only [expand,mem_inter,mem_insert]
  exact ⟨fun h => h.1.resolve_left (fun he => p.outside hd hs (he ▸ h.2)),
    fun h => ⟨Or.inr h,(mem_powersetCard.mp (p.pairs hs)).1 h⟩⟩

theorem num : (fresh D f).card = D.card := by
  refine card_image_of_injOn ?_
  intro s hs t ht he
  exact (p.trace hd hs).symm.trans ((congrArg (· ∩ X) he).trans (p.trace hd ht))

theorem cross_unique {s t : Finset I} (hs : s ∈ D) (ht : t ∈ D)
    {i j : I} (hi : i ∈ expand f s) (hj : j ∈ expand f s) (hn : i ≠ j)
    (hi' : i ∈ expand f t) (hj' : j ∈ expand f t) : s = t := by
  have test {x : I} (hx : x ∈ expand f s) (hy : x ∈ expand f t) :
      (x = f s ∧ x = f t) ∨ (x ∈ s ∧ x ∈ t) := by
    rcases mem_insert.mp hx with h|h <;> rcases mem_insert.mp hy with h'|h'
    · exact Or.inl ⟨h,h'⟩
    · exact (p.inside hd ht h' (h.symm ▸ p.to_right _ hs)).elim
    · exact (p.inside hd hs h (h'.symm ▸ p.to_right _ ht)).elim
    · exact Or.inr ⟨h,h'⟩
  rcases test hi hi' with a|a <;> rcases test hj hj' with b|b
  · exact (hn (a.1.trans b.1.symm)).elim
  · exact p.cancel _ hs _ ht j b.1 b.2 (a.1.symm.trans a.2)
  · exact p.cancel _ hs _ ht i a.1 a.2 (b.1.symm.trans b.2)
  · have he : ({i,j} : Finset I).card = 2 := card_pair hn
    exact (eq_of_subset_of_card_le (show ({i,j} : Finset I) ⊆ s by
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact a.1
      · exact (mem_singleton.mp hx).symm ▸ b.1)
      (by rw [he,(mem_powersetCard.mp (p.pairs hs)).2])).symm.trans
      (eq_of_subset_of_card_le (show ({i,j} : Finset I) ⊆ t by
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact a.2
        · exact (mem_singleton.mp hx).symm ▸ b.2)
        (by rw [he,(mem_powersetCard.mp (p.pairs ht)).2]))

theorem group : Pack (X ∪ Y) Y (fresh D f) := by
  constructor
  · intro S hS
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hS
    have hn : f s ∉ s := fun h => p.outside hd hs ((mem_powersetCard.mp (p.pairs hs)).1 h)
    rw [expand,card_insert_of_notMem hn,(mem_powersetCard.mp (p.pairs hs)).2]
  · intro S hS i hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hS
    rcases mem_insert.mp hi with rfl|h
    · exact mem_union_right _ (p.to_right _ hs)
    · exact mem_union_left _ ((mem_powersetCard.mp (p.pairs hs)).1 h)
  · intro S hS i hi j hj ha hb
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hS
    have e := (mem_insert.mp hi).resolve_right fun h => p.inside hd hs h ha
    exact e.trans ((mem_insert.mp hj).resolve_right fun h => p.inside hd hs h hb).symm
  · intro S hS R hR i hi j hj hn h₁ h₂
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hS
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hR
    rw [p.cross_unique hd hs ht hi hj hn h₁ h₂]

end Paint

theorem merge (h : Pack U Y D) (g : Pack Y A T) (hy : Y ⊆ U) (ha : A ⊆ Y) :
    Pack U A (D ∪ T) ∧ (D ∪ T).card = D.card+T.card := by
  have sep {s t : Finset I} (hs : s ∈ D) (ht : t ∈ T)
      {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hi' : i ∈ t) (hj' : j ∈ t) : i = j :=
    h.hole s hs i hi j hj (g.sub _ ht hi') (g.sub _ ht hj')
  refine ⟨⟨?_,?_,?_,?_⟩,card_union_of_disjoint (disjoint_left.mpr ?_)⟩
  · intro s hs
    exact (mem_union.mp hs).elim (h.size s) (g.size s)
  · intro s hs
    exact (mem_union.mp hs).elim (h.sub s) fun ht => (g.sub s ht).trans hy
  · intro s hs i hi j hj h₁ h₂
    rcases mem_union.mp hs with hs|hs
    · exact h.hole _ hs i hi j hj (ha h₁) (ha h₂)
    · exact g.hole _ hs i hi j hj h₁ h₂
  · intro s hs t ht i hi j hj hn h₁ h₂
    rcases mem_union.mp hs with hs|hs <;> rcases mem_union.mp ht with ht|ht
    · exact h.unique _ hs _ ht i hi j hj hn h₁ h₂
    · exact (hn (sep hs ht hi hj h₁ h₂)).elim
    · exact (hn (sep ht hs h₁ h₂ hi hj)).elim
    · exact g.unique _ hs _ ht i hi j hj hn h₁ h₂
  · intro s hs ht
    obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp (show 1 < s.card by rw [h.size s hs]; decide)
    exact hn (sep hs ht hi hj hi hj)

end
end C4Spectrum.Replace.Triple
