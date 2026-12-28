import C4Spectrum.TriangleSlots

/-! Assign the blocks to the poles of the old graph. The common-neighbour
relation of the new vertices is unchanged by grouping the pairs. -/
namespace C4Spectrum.Replace.Triple
open Finset SimpleGraph Fan
open scoped Classical
noncomputable section
variable {k t : ℕ} {K : Type}

def leaves (k t : ℕ) : Finset (V k t) := univ.image L

theorem nleaves (k t : ℕ) : (leaves k t).card = k := by
  rw [leaves,card_image_of_injective _ (by
    intro x y h
    simpa [L] using h),card_univ,Fintype.card_fin]

@[simp] theorem leaf_in (i : Fin k) : (L i : V k t) ∈ leaves k t :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

@[simp] theorem other_out (i : Fin t) : (O i : V k t) ∉ leaves k t := by
  simp [leaves,O,L]

@[simp] theorem hub_out : (c : V k t) ∉ leaves k t := by simp [leaves,c,L]

def plain {k t : ℕ} (hk : 1 ≤ k) : Cuts k t :=
  ⟨∅,∅,by simp,⟨0,hk⟩,by simp⟩

theorem blue_iff (hk : 1 ≤ k) (i j : V k t) :
    (J (plain hk)).Adj i j ↔ Allowed (leaves k t) i j := by
  rcases i with _|x|a <;> rcases j with _|y|b <;>
    simp [J,blue,plain,Allowed,leaves,L]

variable {T : Finset (Finset (V k t))}
variable (p : Pack univ (leaves k t) T) (e : ↥(blocks (leaves k t) T) ↪ K)

theorem near (hk : 1 ≤ k) {x y : V k t} (h : Via (H k t) (J (plain hk)) x y) :
    Near (H k t) (link e c) x y :=
  h.imp_left fun h' => both e c ((blue_iff hk _ _).mp h')

theorem together (hk : 1 ≤ k) {x y : V k t} (hne : x ≠ y) :
    Near (H k t) (link e c) x y := by
  apply near e hk
  by_contra h
  obtain ⟨_,_,hh,_⟩ := missing (plain hk) hne h
  simp [plain] at hh

theorem partner {x : V k t} (a : K)
    (h : ∃ j, (H k t).Adj x j ∧ Allowed (leaves k t) x j) :
    (∃ b, b ≠ a ∧ link e c x b) ∨ (∃ j, (H k t).Adj x j ∧ link e c j a) := by
  obtain ⟨j,hj,hp⟩ := h
  obtain ⟨b,hx,hb⟩ := both e c hp
  by_cases he : b = a
  · exact Or.inr ⟨j,hj,he ▸ hb⟩
  · exact Or.inl ⟨b,he,hx⟩

include p
theorem front (hk : 1 ≤ k) (ht : 2 ≤ k ∨ t%2 = 0) (x : V k t) (a : K) :
    (∃ b, b ≠ a ∧ link e c x b) ∨ (∃ j, (H k t).Adj x j ∧ link e c j a) := by
  rcases x with _|i|i
  · exact partner e a ⟨L ⟨0,hk⟩,trivial,(blue_iff hk _ _).mp trivial⟩
  · exact partner e a ⟨c,trivial,(blue_iff hk _ _).mp trivial⟩
  · rcases ht with h|h
    · let x : Fin k := ⟨0,hk⟩
      let y : Fin k := ⟨1,h⟩
      have hn : (L x : V k t) ≠ L y := by simp [L,x,y,Fin.ext_iff]
      have aux (v : Fin k) : Allowed (leaves k t) (O i) (L v) :=
        ⟨by simp [O,L],fun he => other_out _ he.1⟩
      obtain ⟨b,hb,hi⟩ := both e c (aux x)
      obtain ⟨d,hd,hj⟩ := both e c (aux y)
      left
      by_cases he : b = a
      · refine ⟨d,?_,hd⟩
        intro he'
        have h' := p.ok e c hi (show link e c (L y) b by rwa [he,← he']) hn
        exact h'.2 ⟨leaf_in _,leaf_in _⟩
      · exact ⟨b,he,hb⟩
    · have hn : i ≠ i.rev := by
        intro he
        have ht := congrArg Fin.val he
        rw [Fin.val_rev] at ht
        omega
      exact partner e a ⟨O i.rev,⟨hn,rfl⟩,(blue_iff hk _ _).mp hn⟩

theorem scheme (hk : 1 ≤ k) (ht : 2 ≤ k ∨ t%2 = 0) : Scheme (H k t) (link e c) := by
  refine ⟨Fan.free _ _,fun _ _ _ _ hn => p.share e c hn,?_,?_,?_,front p e hk ht⟩
  · intro i j z a hi hj h₁ h₂
    by_contra hn
    exact (system (plain hk)).fork i j z hi hj ((blue_iff hk _ _).mpr (p.ok e c h₁ h₂ hn))
  · intro i a hi
    obtain ⟨j,hj⟩ := p.inhabited e c a
    exact ⟨j,hj,together e hk (fun he => hi (he.symm ▸ hj))⟩
  · intro i j hn he
    rcases (system (plain hk)).inside i j hn he with ⟨z,ha,hb⟩|⟨z,ha,hb⟩
    · exact Or.inl ⟨z,ha,near e hk hb⟩
    · exact Or.inr ⟨z,ha,near e hk hb⟩

theorem realize [Field K] [Fintype K] (hq : 4 ≤ Fintype.card K)
    (hk : 1 ≤ k) (ht : 2 ≤ k ∨ t%2 = 0)
    (hp : (eligible (leaves k t)).card ≤ Fintype.card K + 2*T.card)
    {g : ℕ} (hg : g + T.card = (eligible (leaves k t)).card + (k+t/2)) :
    SplitAt K (k+t) g := by
  have := p.block_count
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥(blocks (leaves k t) T)) (β := K) (by rw [Fintype.card_coe]; omega)
  have hs := scheme p f hk ht
  refine ⟨V k t,inferInstance,H k t,link f c,?_,hs.fits.free (old_free K) hs.free,?_,?_⟩
  · rw [Fintype.card_option,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  · intro G hG hf
    apply hG.not_ge
    rw [le_iff_adj]
    intro x y hxy
    by_contra hn
    exact Lift.force_path hG.le hf hxy hn (hs.paths hq x y hxy.ne hn)
  · have he := total_size (H k t) (link f c)
    have hw := p.connections f c
    rw [red_count] at he
    omega

end
end C4Spectrum.Replace.Triple
