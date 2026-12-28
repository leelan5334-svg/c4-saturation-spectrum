import C4Spectrum.Seed
import C4Spectrum.Assembly

/-! Turn a non-neighbour u of v into a leaf at v. The loss of edges is
at most the degree of u in the subgraph on the non-neighbours of v. -/
namespace C4Spectrum.Gap
open Finset SimpleGraph Lift
open scoped Classical
noncomputable section
variable {V : Type} {G H : SimpleGraph V} {u v : V}

def leaf (G : SimpleGraph V) {u v : V} (h : u ≠ v) : SimpleGraph V where
  Adj x y := (x ≠ u ∧ y ≠ u ∧ G.Adj x y) ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  symm.symm := by
    intro x y e
    rcases e with ⟨h₁,h₂,h₃⟩|h'|h'
    · exact Or.inl ⟨h₂,h₁,h₃.symm⟩
    · exact Or.inr (Or.inr h'.symm)
    · exact Or.inr (Or.inl h'.symm)
  loopless.irrefl := by
    intro x
    simp only [SimpleGraph.irrefl,and_false,false_or]
    grind

theorem leaf_free (hf : Free G) (h : u ≠ v) : Free (leaf G h) := by
  intro x y a b hn h₁ h₂ h₃ h₄
  have hy {w : V} : (leaf G h).Adj u w → w = v := by simp [leaf,h]
  by_cases hx : x = u
  · subst x
    exact (hy h₁).trans (hy h₃).symm
  by_cases hy' : y = u
  · subst y
    exact (hy h₂).trans (hy h₄).symm
  have ha : a ≠ u := by
    rintro rfl
    exact hn ((hy h₁.symm).trans (hy h₂.symm).symm)
  have hb : b ≠ u := by
    rintro rfl
    exact hn ((hy h₃.symm).trans (hy h₄.symm).symm)
  simp [leaf,hx,hy',ha,hb] at h₁ h₂ h₃ h₄
  exact hf hn h₁ h₂ h₃ h₄

variable [Fintype V]

theorem extend (hf : Free G) :
    ∃ H : SimpleGraph V, G ≤ H ∧ Free H ∧ Full H := by
  let S : Set (SimpleGraph V) := {H | G ≤ H ∧ Free H}
  have hfin : S.Finite := Set.toFinite S
  obtain ⟨H,⟨hle,hfree⟩,hmax⟩ := hfin.exists_maximal ⟨G,le_rfl,hf⟩
  exact ⟨H,hle,hfree,fun J hj hjf => hj.not_ge (hmax ⟨hle.trans hj.le,hjf⟩ hj.le)⟩

theorem size_mono (h : G ≤ H) : Nat.card G.edgeSet ≤ Nat.card H.edgeSet := by
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← G.edgeFinset_card,
      ← H.edgeFinset_card]
  exact card_le_card (edgeFinset_mono h)

theorem leaf_size (G : SimpleGraph V) (h : u ≠ v) :
    Nat.card (leaf G h).edgeSet + deg G u = Nat.card G.edgeSet + 1 := by
  have he : without (leaf G h) u = without G u := by
    apply SimpleGraph.ext
    funext x y
    have hx : x.val ≠ u := (mem_erase.mp x.property).1
    have hy : y.val ≠ u := (mem_erase.mp y.property).1
    simp [without,SimpleGraph.comap,leaf,hx,hy]
  have hd : deg (leaf G h) u = 1 := by
    rw [deg,bit_sum]
    have ha : (univ.filter ((leaf G h).Adj u)) = {v} := by ext; simp [leaf,h]
    rw [ha,card_singleton]
  have hh := without_size (leaf G h) u
  rw [he,hd] at hh
  have ht := without_size G u
  omega

theorem grow (h : u ≠ v) (hn : ¬G.Adj v u) (hle : leaf G h ≤ H) :
    deg G v < deg H v := by
  simp only [deg,bit_sum]
  apply card_lt_card
  have hs : univ.filter (G.Adj v) ⊆ univ.filter (H.Adj v) := by
    intro w hw
    have he := (mem_filter.mp hw).2
    have hd : w ≠ u := by rintro rfl; exact hn he
    exact mem_filter.mpr ⟨mem_univ _,hle (show (leaf G h).Adj v w from Or.inl ⟨h.symm,hd,he⟩)⟩
  apply (ssubset_iff_of_subset hs).mpr
  exact ⟨u,mem_filter.mpr ⟨mem_univ _,hle (show (leaf G h).Adj v u from Or.inr (Or.inr ⟨rfl,rfl⟩))⟩,
    fun e => hn (mem_filter.mp e).2⟩

def outer (G : SimpleGraph V) (v : V) : Finset V :=
  (univ.erase v).filter fun w => ¬G.Adj v w

theorem partition (G : SimpleGraph V) (v : V) :
    (outer G v).card + deg G v + 1 = Fintype.card V := by
  have hp := card_filter_add_card_filter_not (s := univ.erase v) (G.Adj v)
  have hnot : v ∉ univ.filter (G.Adj v) := by simp
  rw [filter_erase,erase_eq_of_notMem hnot,card_erase_of_mem (mem_univ _),card_univ] at hp
  have hpos := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨v⟩)
  rw [deg,bit_sum]
  unfold outer
  omega

theorem outside_degree (hf : Free G) (h : u ≠ v) :
    deg G u ≤ ((outer G v).filter (G.Adj u)).card + 1 + bit (G.Adj u v) := by
  let S := (univ.erase v).filter (G.Adj u)
  have hc : (S.filter (G.Adj v)).card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    exact hf h (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mp hx).2
      (mem_filter.mp (mem_filter.mp hy).1).2 (mem_filter.mp hy).2
  have he : S.filter (fun w => ¬G.Adj v w) = (outer G v).filter (G.Adj u) := by
    ext; simp [S,outer,and_assoc,and_comm,and_left_comm]
  have hp := card_filter_add_card_filter_not (s := S) (G.Adj v)
  rw [he] at hp
  have hm := sum_erase_add univ (fun w => bit (G.Adj u w)) (mem_univ v)
  rw [bit_sum] at hm
  change S.card + bit (G.Adj u v) = deg G u at hm
  omega

theorem fan (hf : Free G) (v : V) (he : outer G v = ∅) :
    Nat.card G.edgeSet ≤ 3*(Fintype.card V-1)/2 := by
  have hd (u : V) (hu : u ∈ univ.erase v) : deg G u ≤ 2 := by
    have h := outside_degree hf (mem_erase.mp hu).1
    simp only [he,filter_empty,card_empty] at h
    unfold bit at h
    split at h <;> omega
  have hs := sum_le_sum hd
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ] at hs
  have hv := partition G v
  rw [he,card_empty] at hv
  have hm := sum_erase_add univ (deg G) (mem_univ v)
  change (∑ u ∈ univ.erase v, deg G u) + deg G v = arcs G at hm
  rw [arcs_eq] at hm
  omega

end
end C4Spectrum.Gap
