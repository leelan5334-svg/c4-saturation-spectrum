import C4Spectrum.Sweep
import C4Spectrum.Sparse

/-! Choose disjoint intact and modifiable columns. The forbidden rows consist
only of row zero and at most one diagonal row per modifiable column. -/
namespace C4Spectrum.Polarity.Frame
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] {s b t : ℕ}

theorem choose_rows (B : Finset K) (hb : ∀ a ∈ B, a ≠ 0)
    (ht : B.card+t+1 ≤ Fintype.card K) :
    ∃ T : Finset K, T.card = t ∧ 0 ∉ T ∧ ∀ x ∈ B ×ˢ T, ¬diagonal x := by
  let g := fun a : K => a*a/2
  let Z := insert 0 (B.image g)
  have hz : Z.card ≤ B.card+1 := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (s := univ \ Z) (n := t)
    (by rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega)
  have out (u : K) (hu : u ∈ T) : u ∉ Z := (mem_sdiff.mp (hT hu)).2
  refine ⟨T,hc,fun e => out _ e (mem_insert_self _ _),?_⟩
  rintro ⟨a,u⟩ hx he
  obtain ⟨ha,hu⟩ := mem_product.mp hx
  change u+u = a*a at he
  by_cases h₂ : (2:K) = 0
  · rw [← two_mul,h₂,zero_mul] at he
    exact mul_ne_zero (hb a ha) (hb a ha) he.symm
  · exact out u hu (mem_insert_of_mem (mem_image.mpr
      ⟨a,ha,((eq_div_iff h₂).mpr (by rw [mul_two,he] : u*2=a*a)).symm⟩))

def Available (K : Type) [Field K] [Fintype K] (s b t : ℕ) :=
  ∃ f : Frame K, f.C.card = s ∧ f.B.card = b ∧ f.T.card = t

theorem from_cover {E : Finset K} (hc : Covers E) (hout : ∀ i ∈ E, i ≠ 0 ∧ i ≠ 1)
    (hE : E.card+b+2 ≤ s) (hb : 1 ≤ b) (hs : s ≤ Fintype.card K)
    (ht : 2*t < Fintype.card K) (hw : t+b+4 ≤ s) : Available K s b t := by
  let Z := insert 0 (insert 1 E)
  have hz : Z.card ≤ E.card+2 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _)
  obtain ⟨C,hC,_,hcard⟩ := exists_subsuperset_card_eq
    (subset_univ (insert ((1:K)/2) Z)) (n := s)
    (by have := card_insert_le ((1:K)/2) Z; omega) (by rwa [card_univ])
  have hz' : Z ⊆ C := (subset_insert _ _).trans hC
  obtain ⟨B,hB,hb'⟩ := exists_subset_card_eq (s := C \ Z) (n := b)
    (by rw [card_sdiff_of_subset hz']; omega)
  have bh : B ⊆ C := hB.trans sdiff_subset
  have bo (i : K) (hi : i ∈ B) : i ≠ 0 ∧ i ≠ 1 := by
    have h := (mem_sdiff.mp (hB hi)).2
    simp only [Z,mem_insert,not_or] at h
    exact ⟨h.1,h.2.1⟩
  obtain ⟨T,hT,hz₀,hoff⟩ := choose_rows B (fun i hi => (bo i hi).1) (t := t) (by omega)
  let F := C \ insert 0 (insert 1 B)
  have hF (i : K) (hi : i ∈ F) : i ≠ 0 ∧ i ≠ 1 ∧ i ∉ B := by
    simpa only [mem_insert,not_or] using (mem_sdiff.mp hi).2
  have hEF : E ⊆ F := by
    intro i hi
    have hiZ : i ∈ Z := mem_insert_of_mem (mem_insert_of_mem hi)
    refine mem_sdiff.mpr ⟨hz' hiZ,?_⟩
    simp only [mem_insert,not_or]
    exact ⟨(hout i hi).1,(hout i hi).2,fun h => (mem_sdiff.mp (hB h)).2 hiZ⟩
  have hcf : Covers F := by
    intro a d h hh
    obtain ⟨u,hu,v,hv,hp⟩ := hc a d h hh
    exact ⟨u,hEF hu,v,hEF hv,hp⟩
  have hsize : T.card+2 ≤ F.card := by
    have hu : (insert 0 (insert 1 B)).card ≤ B.card+2 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _)
    have hi : insert 0 (insert 1 B) ⊆ C :=
      insert_subset_iff.mpr ⟨hz' (mem_insert_self _ _),insert_subset_iff.mpr
        ⟨hz' (mem_insert_of_mem (mem_insert_self _ _)),bh⟩⟩
    have h' := card_sdiff_add_card_eq_card hi
    unfold F
    omega
  exact ⟨⟨C,F,B,T,hz' (mem_insert_self _ _),hz' (mem_insert_of_mem (mem_insert_self _ _)),
    hC (mem_insert_self _ _),sdiff_subset,fun i hi => ⟨(hF i hi).1,(hF i hi).2.1⟩,bh,bo,
    Finset.disjoint_left.mpr (fun i hi => (hF i hi).2.2),hz₀,by omega,hsize,hoff,hcf⟩,
    hcard,hb',hT⟩

theorem plain (hs : s ≤ Fintype.card K)
    (hl : Fintype.card K + 7 + 2*(b+2) ≤ 2*s) (hb : 1 ≤ b)
    (ht : 2*t < Fintype.card K) : Available K s b t := by
  let A := Slice.intact K
  obtain ⟨E,hE,he⟩ := exists_subset_card_eq (s := A) (n := s-(b+2))
    (by rw [show A.card = Fintype.card K-2 by
          unfold A Slice.intact
          rw [card_sdiff_of_subset (subset_univ _),card_univ,card_pair zero_ne_one]]
        omega)
  apply from_cover (E := E) (path_columns (by omega)) _ (by omega) hb hs ht (by omega)
  intro i hi
  simpa [A,Slice.intact,not_or] using hE hi

theorem sparse (hq : 65537 ≤ Fintype.card K) (hs : s ≤ Fintype.card K)
    (hl : Fintype.card K/4 + 12 ≤ s) :
    Available K s 8 (Fintype.card K/4) := by
  obtain ⟨E,hE,he,hc⟩ := Sparse.small_cover (Slice.intact K) hq
    (by rw [Slice.intact,card_sdiff_of_subset (subset_univ _),card_univ,card_pair zero_ne_one]; omega)
  apply from_cover hc _ (by omega) (by omega) hs (by omega) (by omega)
  intro i hi
  simpa [Slice.intact,not_or] using hE hi

end
end C4Spectrum.Polarity.Frame
