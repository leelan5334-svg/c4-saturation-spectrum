import C4Spectrum.FrameCount
import C4Spectrum.FramePaths
import C4Spectrum.Parameters

/-! The pole of column one still sees the whole graph within two steps.
One cap corrects parity. All further padding uses triangles. -/
namespace C4Spectrum.Polarity.Frame
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] {f : Frame K} {R : Finset (K × K)}
variable {n m k : ℕ}

def anchor (f : Frame K) (R : Finset (K × K)) : ↥(f.active R) := ⟨_,live_p f.one⟩
def sky (f : Frame K) (R : Finset (K × K)) : ↥(f.active R) := ⟨_,live_z⟩

theorem rooted (c : Slice K) (h : R ⊆ f.holes) :
    Rooted (restrictTo c.enlarged (f.active R)) (f.anchor R) := by
  refine ⟨restricted_free c.enlarged_free _,?_,?_⟩
  · intro x y hn he
    exact Within.three (path c h x.property y.property (fun e => hn (Subtype.ext e)) he)
  · rintro ⟨(_|(_|b|⟨b,v⟩)),_⟩
    · exact Or.inr (Or.inl c.right)
    · exact Or.inr (Or.inl (c.zp _).symm)
    · exact Or.inr (Or.inr ⟨f.sky R,(c.zp _).symm,c.zp b⟩)
    · by_cases hb : (1:K) = b
      · subst b
        exact Or.inr (Or.inl (c.nonzero one_ne_zero _))
      by_cases hc : b = 0 ∧ v ∈ c.U
      · obtain ⟨rfl,hv⟩ := hc
        exact Or.inr (Or.inr ⟨⟨_,live_new⟩,c.right,c.left _ hv⟩)
      · exact Or.inr (Or.inr ⟨⟨_,live_a (one_col h (b-v))⟩,c.nonzero one_ne_zero _,
          c.one_to hb (fun he e => hc ⟨he,e⟩)⟩)

theorem bare (c : Slice K) :
    Bare (restrictTo c.enlarged (f.active R)) (f.anchor R) (f.sky R) :=
  ⟨(c.zp _).symm,fun x ha hb => (c.bare 1).2 x.val hb ha⟩

theorem pick (hk : 1 ≤ k) (hk' : k ≤ Fintype.card K) : ∃ c : Slice K, c.U.card = k := by
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq (s := (univ : Finset K).erase 0) (n := k-1)
    (by rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
  refine ⟨⟨insert 0 U,mem_insert_self _ _⟩,?_⟩
  change (insert 0 U).card = k
  rw [card_insert_of_notMem (fun h => (mem_erase.mp (hU h)).1 rfl)]
  omega

def body (f : Frame K) := f.C.card*(Fintype.card K+1)
def spare (f : Frame K) (n : ℕ) (R : Finset (K × K)) := n+R.card-(f.body+2)
def level (f : Frame K) (n : ℕ) (R : Finset (K × K)) : ℤ :=
  (weight f.C (f.paper R) : ℤ) - 3*(f.body : ℤ) + 1 + 3*(R.card : ℤ) +
    ((f.spare n R % 2 : ℕ) : ℤ)

theorem weight_even (f : Frame K) (R : Finset (K × K)) :
    2 ∣ weight f.C (f.paper R) := by
  rw [← mass_cloth (fun x hx => column (a := x.1) (u := x.2) hx),← mass_arcs,arcs_eq]
  exact dvd_mul_right _ _

theorem realize_level (h : R ⊆ f.holes) (hn : f.body+2 ≤ n+R.card)
    (hk : 1 ≤ k) (hk' : k ≤ Fintype.card K)
    (he : Q n m = f.level n R - 2*(k:ℤ)) : Realizes n m := by
  obtain ⟨c,hc⟩ := pick hk hk'
  have hs := active_card h
  change (f.active R).card + R.card = f.body+2 at hs
  have ha := active_arcs c h
  rw [hc] at ha
  have hh := rooted c h
  unfold Q level spare at he
  by_cases hp : f.spare n R % 2 = 0
  · apply hh.realizes (t := f.spare n R / 2)
    · rw [Fintype.card_coe]
      unfold spare at *
      omega
    · unfold spare at *
      omega
  · apply (hh.cap (bare c)).realizes (t := f.spare n R / 2)
    · rw [Fintype.card_option,Fintype.card_coe]
      unfold spare at *
      omega
    · rw [arcs_cap (bare c)]
      unfold spare at *
      omega

theorem window (h : R ⊆ f.holes) (hn : f.body+2 ≤ n+R.card)
    (hl : f.level n R - 2*(Fintype.card K:ℤ) ≤ Q n m)
    (hu : Q n m < f.level n R) : Realizes n m := by
  have he := f.weight_even R
  have hk : ∃ k : ℕ, 1 ≤ k ∧ k ≤ Fintype.card K ∧ Q n m = f.level n R - 2*(k:ℤ) := by
    refine ⟨(f.level n R - Q n m).toNat / 2,?_⟩
    unfold level spare Q at *
    omega
  obtain ⟨k,hk,hk',heq⟩ := hk
  exact realize_level h hn hk hk' heq

end
end C4Spectrum.Polarity.Frame
