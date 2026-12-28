import C4Spectrum.Lines
import C4Spectrum.ClusterCount

/-! A placement of leaf pairs in arbitrary groups, including the group
at infinity. Distinct leaves in the same group carry distinct nonzero labels. -/
namespace C4Spectrum.Replace.Pencil
open Finset Cluster
open scoped Classical
noncomputable section
variable {L K : Type} [Field L] {t : ℕ}

structure Plan (L : Type) [Field L] (t : ℕ) where
  g : Fin t → Option L
  tag : Leaves t → L
  nz : ∀ x, tag x ≠ 0
  apart : ∀ x y, g x.1 = g y.1 → tag x = tag y → x = y

namespace Plan
variable (p : Plan L t)

def code (i : V (Option L) t) : Point L :=
  (group p.g i,Sum.elim (fun _ => 0) p.tag i)

theorem injective : Function.Injective p.code := by
  rintro (a|x) (b|y) h <;> simp only [code,group,Prod.mk.injEq,Sum.elim_inl,
    Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at h ⊢
  · exact h.1
  · exact p.nz y h.2.symm
  · exact p.nz x h.2
  · exact p.apart x y h.1 h.2

abbrev anyCentre : V (Option L) t := .inl none

variable (e : Label L ↪ K)

def B := attach e p.code anyCentre

variable [Field K]
theorem anchor (he : e (0,0) = 0) (a : Option L) : p.B e (.inl a) 0 := by
  rw [B,← he,at_label]
  cases a <;> simp [code,group,lies,val]

theorem not_anchor (he : e (0,0) = 0) (x : Leaves t) : ¬p.B e (.inr x) 0 := by
  rw [B,← he,at_label]
  change ¬val (0,0) (p.g x.1) = p.tag x
  cases p.g x.1 <;> simp [val,(p.nz x).symm]

theorem covered (he : e (0,0) = 0) (a : K) : ∃ i, p.B e i 0 ∧ p.B e i a := by
  by_cases ha : a ∈ Set.range e
  · obtain ⟨w,rfl⟩ := ha
    obtain ⟨y,hy⟩ := centre w
    exact ⟨.inl y,p.anchor e he y,(at_label e p.code _ _ w).mpr hy⟩
  · exact ⟨.inl none,p.anchor e he none,(extra e p.code _ _ ha).mpr rfl⟩

variable (M : Matching p.g)
theorem rich [Fintype L] (he : e (0,0) = 0) (ha : 5 ≤ Fintype.card L) (ht : 1 ≤ t) :
    Rich (H M) (p.B e) := by
  refine ⟨Cluster.free M,shared e p.code _ p.injective,?_,p.covered e he,?_,
    Cluster.active M,many e p.code _ ha,?_,?_⟩
  · intro i j k a hi hj hi' hj'
    by_contra hn
    exact (identify e p.code anyCentre p.injective hn hi' hj').1 (Cluster.fork M hn hi hj)
  · intro i j hn
    by_cases hg : group p.g i = group p.g j
    · exact Or.inr (Cluster.linked M hn hg)
    · exact Or.inl (together e p.code _ i j hg)
  · rintro (a|x)
    · exact Or.inl (p.anchor e he a)
    · exact Or.inr ⟨.inl (p.g x.1),p.anchor e he _,rfl⟩
  · let u : Fin t := ⟨0,ht⟩
    refine ⟨.inl (p.g u),p.anchor e he _,?_⟩
    rintro (a|x) hj
    · exact M.spare u a
    · exact (p.not_anchor e he x hj).elim

end Plan

theorem place [Fintype L] {d : ℕ} (hd : d ≤ Fintype.card L+1)
    (ht : t ≤ d*((Fintype.card L-1)/2)) :
    ∃ (p : Plan L t) (D : Finset (Option L)), D.card = d ∧ ∀ i, p.g i ∈ D := by
  let c := (Fintype.card L-1)/2
  obtain ⟨D,_,hc⟩ := exists_subset_card_eq (s := (univ : Finset (Option L))) (n := d)
    (by rwa [card_univ,Fintype.card_option])
  obtain ⟨pos⟩ := Function.Embedding.nonempty_of_card_le (α := Fin t) (β := ↥D × Fin c)
    (by rwa [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,hc])
  let W := (univ : Finset L).erase 0
  obtain ⟨lab⟩ := Function.Embedding.nonempty_of_card_le (α := Fin c × Bool) (β := ↥W)
    (by rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Fintype.card_fin]
        unfold W c
        rw [card_erase_of_mem (mem_univ _),card_univ]
        omega)
  let g := fun i => (pos i).1.val
  let tag := fun x : Leaves t => (lab ((pos x.1).2,x.2)).val
  have nz (x : Leaves t) : tag x ≠ 0 := (mem_erase.mp (lab ((pos x.1).2,x.2)).property).1
  have sep (x y : Leaves t) (hg : g x.1 = g y.1) (he : tag x = tag y) : x = y := by
    have hh : ((pos x.1).2,x.2) = ((pos y.1).2,y.2) := lab.injective (Subtype.ext he)
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh
    exact Prod.ext (pos.injective (Prod.ext (Subtype.ext hg) h₁)) h₂
  exact ⟨⟨g,tag,nz,sep⟩,D,hc,fun i => (pos i).1.property⟩

end
end C4Spectrum.Replace.Pencil
