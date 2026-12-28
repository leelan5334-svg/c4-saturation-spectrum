import C4Spectrum.Cloth

/-! Keep paths inside the chosen columns, despite the deleted rectangle. -/
namespace C4Spectrum.Polarity.Frame
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] {f : Frame K} {R : Finset (K × K)}
variable {a b u v : K}

theorem live_z : some z ∈ f.active R := plus_some.mpr cloth_z
theorem live_p (ha : a ∈ f.C) : some (pole a) ∈ f.active R := plus_some.mpr (cloth_pole.mpr ha)
theorem live_a (hp : (a,u) ∈ f.paper R) : some (aff a u) ∈ f.active R :=
  plus_some.mpr (cloth_aff.mpr hp)
theorem live_new : none ∈ f.active R := plus_none

theorem clean_match (f : Frame K) (w : K) : ∃ u : K, u ∉ f.T ∧ w-u ∉ f.T := by
  have h := f.half
  have hc : (f.T ∪ f.T.image (w-·)).card < (univ : Finset K).card := by
    have hh := card_union_le f.T (f.T.image (w-·))
    have hi : (f.T.image (w-·)).card ≤ f.T.card := card_image_le
    rw [card_univ]
    omega
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨u,fun e => hu (mem_union_left _ e),fun e => hu (mem_union_right _ ?_)⟩
  exact mem_image.mpr ⟨w-u,e,by ring⟩

theorem choose_middle (f : Frame K) (ha : a ≠ 0) (v : K) :
    ∃ d ∈ f.F, d ≠ a ∧ v+a*d ∉ f.T := by
  let g := fun d => v+a*d
  have hi : Function.Injective g :=
    fun _ _ he => mul_left_cancel₀ ha (add_left_cancel he)
  have hh := f.plenty
  have hu : f.F.card ≤ (f.F.erase a).card + 1 := by
    by_cases e : a ∈ f.F
    · exact (card_erase_add_one e).ge
    · rw [erase_eq_of_notMem e]; omega
  obtain ⟨w,hw,hout⟩ := exists_mem_notMem_of_card_lt_card
    (show f.T.card < ((f.F.erase a).image g).card by rw [card_image_of_injective _ hi]; omega)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
  exact ⟨d,(mem_erase.mp hd).2,(mem_erase.mp hd).1,hout⟩

variable (c : Slice K) (h : R ⊆ f.holes)
include h

theorem from_zero (ha : a ∈ f.C) (ha' : a ≠ 0) :
    Within c.enlarged (f.active R) (some (pole 0)) (some (pole a)) := by
  by_cases e : a = 1
  · subst a
    exact ⟨_,live_a (zero_col h 0),_,live_new,c.at_zero,c.start,c.right⟩
  · exact ⟨_,live_a (zero_col h 0),_,live_a (zero_row h ha),c.at_zero,
      (c.untouched ha' e ha' (by ring)).symm,(c.nonzero ha' _).symm⟩

theorem pole_pair (ha : a ∈ f.C) (hb : b ∈ f.C) (hne : a ≠ b) :
    Within c.enlarged (f.active R) (some (pole a)) (some (pole b)) := by
  by_cases ha' : a = 0
  · subst a
    exact from_zero c h hb hne.symm
  by_cases hb' : b = 0
  · subst b
    exact (from_zero c h ha hne).symm
  obtain ⟨u,hu,hv⟩ := f.clean_match (a*b)
  exact ⟨_,live_a (stays h ha (fun _ => hu)),_,live_a (stays h hb (fun _ => hv)),
    c.nonzero ha' _,c.keep (by simp [aff,hne]) (by ring) (fun e => (ha' e).elim)
      (fun e => (hb' e).elim),(c.nonzero hb' _).symm⟩

theorem z_aff (b v : K) :
    Within c.enlarged (f.active R) (some z) (some (aff b v)) := by
  obtain ⟨d,hd,hdb⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b} : Finset K).card < f.F.card by have := f.plenty; rw [card_singleton]; omega)
  obtain ⟨hd₀,hd₁⟩ := f.clean d hd
  exact ⟨_,live_p (f.inside hd),_,live_a (full_col h hd (d*b-v)),c.zp _,c.nonzero hd₀ _,
    c.untouched hd₀ hd₁ (by simpa using hdb) (by ring)⟩

theorem pole_to_aff (ha : a ∈ f.C) (hb : b ∈ f.C) (v : K) :
    Within c.enlarged (f.active R) (some (pole a)) (some (aff b v)) := by
  by_cases hc : c.old.Adj (pole b) (aff b v)
  · exact ⟨_,live_z,_,live_p hb,(c.zp _).symm,c.zp _,hc⟩
  have he : b = 0 := by by_contra e; exact hc (c.nonzero e v)
  subst b
  have hu : v ∈ c.U := by by_contra e; exact hc (c.pa (fun _ e' => (e e').elim))
  by_cases ha' : a = 0
  · subst a
    exact ⟨_,live_a (zero_col h 0),_,live_new,c.at_zero,c.start,c.left v hu⟩
  obtain ⟨d,hd,hda,hv⟩ := f.choose_middle ha' v
  obtain ⟨hd₀,hd₁⟩ := f.clean d hd
  exact ⟨_,live_a (stays h ha (fun _ => hv)),_,live_a (full_col h hd (-v)),c.nonzero ha' _,
    (c.untouched hd₀ hd₁ hda (by ring)).symm,c.untouched hd₀ hd₁ hd₀ (by ring)⟩

theorem restored {x y : Pt K} (hxy : (x,y) ∈ c.cuts) :
    Within c.enlarged (f.active R) (some x) (some y) := by
  rcases c.deleted.mp hxy with ⟨u,hu,rfl,rfl⟩|⟨u,hu,_,rfl,rfl⟩
  · exact ⟨_,live_new,_,live_p f.one,c.left _ hu,c.right,c.nonzero one_ne_zero _⟩
  · exact ⟨_,live_new,_,live_a (zero_col h 0),c.left _ hu,c.start,c.at_zero.symm⟩

theorem affine_pair (hne : aff a u ≠ aff b v) (hn : ¬c.old.Adj (aff a u) (aff b v)) :
    Within c.enlarged (f.active R) (some (aff a u)) (some (aff b v)) := by
  by_cases hadj : (graph K).Adj (aff a u) (aff b v)
  · by_cases h₁ : (aff a u,aff b v) ∈ c.cuts
    · exact restored c h h₁
    · exact (restored c h (Classical.byContradiction fun e => hn ⟨hadj,h₁,e⟩)).symm
  have hh : a*b-u-v ≠ 0 := fun e => hadj ⟨hne,show u+v=a*b by linear_combination -e⟩
  obtain ⟨j,hj,k,hk,hja,hkb,hjk,he⟩ := f.cover a b _ hh
  obtain ⟨hj₀,hj₁⟩ := f.clean _ hj
  obtain ⟨hk₀,hk₁⟩ := f.clean _ hk
  exact ⟨_,live_a (full_col h hj (a*j-u)),_,live_a (full_col h hk (b*k-v)),
    (c.untouched hj₀ hj₁ hja (by ring)).symm,
    c.untouched hj₀ hj₁ hjk (by linear_combination -he),
    c.untouched hk₀ hk₁ hkb (by ring)⟩

theorem new_to_old (x : Pt K) (hn : ¬c.nbr x) :
    Within c.enlarged (f.active R) none (some x) := by
  rcases x with _|b|⟨b,v⟩
  · exact ⟨_,live_a (zero_col h 0),_,live_p f.home,c.start,c.at_zero.symm,(c.zp _).symm⟩
  · exact ⟨_,live_p f.one,_,live_z,c.right,(c.zp _).symm,c.zp _⟩
  by_cases hb : (1:K) = b
  · subst b
    by_cases hv : v+v = 1
    · have h₀ : v ≠ 0 := by rintro rfl; simp at hv
      have h₁ : v ≠ 1 := by
        intro he
        exact h₀ (add_right_cancel (show v+v = 0+v by rw [zero_add,hv,he]))
      have ht : (2:K) ≠ 0 := by intro he; rw [← two_mul,he,zero_mul] at hv; exact zero_ne_one hv
      have hc : v ∈ f.C := by
        rw [show v = 1/2 from (eq_div_iff ht).mpr (by rw [mul_two,hv])]
        exact f.half_mem
      exact ⟨_,live_a (zero_col h 0),_,live_a (zero_row h hc),c.start,
        (c.untouched h₀ h₁ h₀ (by ring)).symm,c.untouched h₀ h₁ h₁ (by ring)⟩
    · have he : 1-v ≠ v := fun e => hv (by linear_combination -e)
      exact ⟨_,live_p f.one,_,live_a (one_col h (1-v)),c.right,c.nonzero one_ne_zero _,
        c.keep (by simp [aff,he]) (by ring) (fun e => (one_ne_zero e).elim)
          (fun e => (one_ne_zero e).elim)⟩
  · have hu : b = 0 → v ∉ c.U := by rintro rfl he; exact hn (c.left v he)
    exact ⟨_,live_p f.one,_,live_a (one_col h (b-v)),c.right,c.nonzero one_ne_zero _,c.one_to hb hu⟩

theorem path {x y : Option (Pt K)} (hx : x ∈ f.active R) (hy : y ∈ f.active R)
    (hne : x ≠ y) (hn : ¬c.enlarged.Adj x y) : Within c.enlarged (f.active R) x y := by
  rcases x with _|x <;> rcases y with _|y
  · exact (hne rfl).elim
  · exact new_to_old c h y hn
  · exact (new_to_old c h x (fun e => hn e)).symm
  · have ne : x ≠ y := fun e => hne (congrArg some e)
    rcases x with _|a|⟨a,u⟩ <;> rcases y with _|b|⟨b,v⟩ <;>
      simp only [active,area,plus_some,cloth_pole,cloth_aff] at hx hy
    · exact (ne rfl).elim
    · exact (hn (c.zp _)).elim
    · exact z_aff c h _ _
    · exact (hn (c.zp _).symm).elim
    · exact pole_pair c h hx hy (fun e => ne (congrArg pole e))
    · exact pole_to_aff c h hx (column hy) _
    · exact (z_aff c h _ _).symm
    · exact (pole_to_aff c h hy (column hx) _).symm
    · exact affine_pair c h ne hn

end
end C4Spectrum.Polarity.Frame
