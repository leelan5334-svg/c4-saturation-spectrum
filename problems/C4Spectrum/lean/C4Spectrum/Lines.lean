import C4Spectrum.SmallField

/-! The number of attachments is independent of the selected leaves.
There are a per active vertex in the design and q-a² singleton attachments. -/
namespace C4Spectrum.Replace.Pencil
open Finset
open scoped Classical
noncomputable section
variable {L K I : Type} [Field L] [Fintype L] (e : Label L ↪ K) (f : I → Point L) (o : I)

theorem degree (x : Point L) : ∑ w, bit (lies x w) = Fintype.card L := by
  rw [bit_sum]
  have he : univ.filter (lies x) = univ.image (beam x) := by
    ext w
    simp [incidence]
  rw [he,card_image_of_injective _ (beam_inj x),card_univ]

theorem many [Field K] (h : 5 ≤ Fintype.card L) (i : I) (b v : K) :
    ∃ a, attach e f o i a ∧ a ≠ 0 ∧ a ≠ 1 ∧ a ≠ b ∧ a ≠ v := by
  let g := fun u => e (beam (f i) u)
  have hi : Function.Injective g := e.injective.comp (beam_inj _)
  have hc : ({0,1,b,v} : Finset K).card < (univ.image g).card := by
    rw [card_image_of_injective _ hi,card_univ]
    have h₀ := card_insert_le (0:K) {1,b,v}
    have h₁ := card_insert_le (1:K) {b,v}
    have h₂ : ({b,v} : Finset K).card ≤ 2 := card_le_two
    omega
  obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  simp only [mem_insert,mem_singleton,not_or] at hn
  exact ⟨_,(at_label e f o _ _).mpr ((incidence _ _).mpr ⟨u,rfl⟩),hn⟩

theorem wires_eq [Fintype K] [Fintype I] :
    wires (attach e f o) + Fintype.card L^2 =
      Fintype.card K + Fintype.card I*Fintype.card L := by
  let T := univ.image e
  let F := fun a => ∑ i, bit (attach e f o i a)
  have ht : T.card = Fintype.card L^2 := by
    unfold T
    rw [card_image_of_injective _ e.injective,card_univ,Fintype.card_prod,pow_two]
  have hs : ∑ a ∈ T, F a = Fintype.card I*Fintype.card L := by
    unfold T F
    rw [sum_image e.injective.injOn,sum_comm]
    simp only [at_label,degree,sum_const,card_univ,smul_eq_mul]
  have hrest : ∑ a ∈ Tᶜ, F a = Tᶜ.card := by
    calc
      _ = ∑ _a ∈ Tᶜ, 1 := by
        apply sum_congr rfl
        intro a ha
        have hh : a ∉ Set.range e := by simpa [T] using ha
        dsimp only [F]
        simp only [extra e f o _ hh]
        rw [bit_sum,show univ.filter (fun i => i = o) = ({o} : Finset I) by
          ext; simp,card_singleton]
      _ = _ := by simp
  have he := sum_add_sum_compl T F
  change _ + _ = wires (attach e f o) at he
  have hc := card_add_card_compl T
  omega

variable [Field K] [Fintype K]

theorem labels (hq : Fintype.card L^2 ≤ Fintype.card K) :
    ∃ e : Label L ↪ K, e (0,0) = 0 := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := Label L) (β := K)
    (by rwa [Fintype.card_prod,← pow_two])
  exact ⟨j.trans (Equiv.swap (j (0,0)) 0).toEmbedding,Equiv.swap_apply_left _ _⟩

end
end C4Spectrum.Replace.Pencil
