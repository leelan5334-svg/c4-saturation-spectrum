import C4Spectrum.SplitBound

/-! Assign one pole to each edge of J. Extra poles get a single
neighbour, the centre. H is the induced graph on the new vertices. -/
namespace C4Spectrum.Replace
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {I K : Type} {c : I} {H J : SimpleGraph I}

def Via (H J : SimpleGraph I) (i j : I) := J.Adj i j ∨ ∃ k, H.Adj i k ∧ H.Adj j k

structure PairSystem (H J : SimpleGraph I) (c : I) : Prop where
  free : Free H
  hub : ∀ i, i ≠ c → J.Adj i c
  fork : ∀ i j k, H.Adj i k → H.Adj j k → ¬J.Adj i j
  across : ∀ i x y, J.Adj x y → i ≠ x → i ≠ y → Via H J i x ∨ Via H J i y
  inside : ∀ i j, i ≠ j → ¬H.Adj i j →
    (∃ k, H.Adj i k ∧ Via H J k j) ∨ (∃ k, H.Adj j k ∧ Via H J k i)
  front : ∀ i, (∃ j, H.Adj i j ∧ J.Adj i j) ∨
    (∃ j k, j ≠ k ∧ J.Adj i j ∧ J.Adj i k)

variable (e : J.edgeSet ↪ K) (c : I)

def slots : K → Finset I :=
  Function.extend e (fun v => v.val.toFinset) (fun _ => {c})

def assign (i : I) (a : K) := i ∈ slots e c a

theorem used (v : J.edgeSet) : slots e c (e v) = v.val.toFinset :=
  e.injective.extend_apply _ _ _

theorem unused {a : K} (ha : a ∉ Set.range e) : slots e c a = {c} := by
  simp only [slots,Function.extend]
  exact dite_eq_right ha

theorem contents (a : K) :
    (∀ i, assign e c i a ↔ i = c) ∨
    ∃ x y, J.Adj x y ∧ ∀ i, assign e c i a ↔ i = x ∨ i = y := by
  by_cases ha : a ∈ Set.range e
  · obtain ⟨⟨v,hv⟩,rfl⟩ := ha
    induction v using Sym2.inductionOn with
    | _ x y =>
      exact Or.inr ⟨x,y,(J.mem_edgeSet).mp hv,by simp [assign,used,Sym2.mem_iff]⟩
  · exact Or.inl (by simp [assign,unused e c ha])

theorem same_slot {i j : I} (h : J.Adj i j) : Meet (assign e c) i j := by
  let v : J.edgeSet := ⟨s(i,j),J.mem_edgeSet.mpr h⟩
  exact ⟨e v,by rw [assign,used,Sym2.mem_toFinset]; exact Sym2.mem_mk_left _ _,
    by rw [assign,used,Sym2.mem_toFinset]; exact Sym2.mem_mk_right _ _⟩

theorem identify {i j : I} {a : K} (hn : i ≠ j)
    (hi : assign e c i a) (hj : assign e c j a) :
    ∃ h : s(i,j) ∈ J.edgeSet, a = e ⟨s(i,j),h⟩ := by
  by_cases ha : a ∈ Set.range e
  · obtain ⟨⟨v,hv⟩,rfl⟩ := ha
    rw [assign,used,Sym2.mem_toFinset] at hi hj
    obtain ⟨t,ht⟩ := Sym2.mem_iff_exists.mp hi
    change v = s(i,t) at ht
    subst v
    rcases Sym2.mem_iff.mp hj with he|he
    · exact (hn he.symm).elim
    · subst t
      exact ⟨hv,rfl⟩
  · simp only [assign,unused e c ha,mem_singleton] at hi hj
    exact (hn (hi.trans hj.symm)).elim

theorem near_of_via {i j : I} (h : Via H J i j) : Near H (assign e c) i j :=
  h.imp_left (same_slot e c)

variable {c}

theorem PairSystem.scheme (h : PairSystem H J c) : Scheme H (assign e c) := by
  refine ⟨h.free,?_,?_,?_,?_,?_⟩
  · intro i j a b hn h₁ h₂ h₃ h₄
    obtain ⟨_,ha⟩ := identify e c hn h₁ h₂
    obtain ⟨_,hb⟩ := identify e c hn h₃ h₄
    exact ha.trans hb.symm
  · intro i j k a hi hj h₁ h₂
    by_contra hn
    obtain ⟨hij,_⟩ := identify e c hn h₁ h₂
    exact h.fork _ _ _ hi hj (J.mem_edgeSet.mp hij)
  · intro i a hi
    rcases contents e c a with hc|⟨x,y,hxy,hs⟩
    · exact ⟨c,(hc _).mpr rfl,Or.inl (same_slot e c (h.hub _ (mt (hc _).mpr hi)))⟩
    · have hn := mt (hs i).mpr hi
      rcases h.across i x y hxy (fun e => hn (Or.inl e)) (fun e => hn (Or.inr e)) with hx|hy
      · exact ⟨x,(hs _).mpr (Or.inl rfl),near_of_via e c hx⟩
      · exact ⟨y,(hs _).mpr (Or.inr rfl),near_of_via e c hy⟩
  · intro i j hn he
    rcases h.inside i j hn he with ⟨k,ha,hb⟩|⟨k,ha,hb⟩
    · exact Or.inl ⟨k,ha,near_of_via e c hb⟩
    · exact Or.inr ⟨k,ha,near_of_via e c hb⟩
  · intro i a
    rcases h.front i with ⟨j,hij,hj⟩|⟨j,k,hne,hj,hk⟩
    · obtain ⟨b,hi,hb⟩ := same_slot e c hj
      by_cases he : b = a
      · exact Or.inr ⟨j,hij,he ▸ hb⟩
      · exact Or.inl ⟨b,he,hi⟩
    · let x := (⟨s(i,j),J.mem_edgeSet.mpr hj⟩ : J.edgeSet)
      let y := (⟨s(i,k),J.mem_edgeSet.mpr hk⟩ : J.edgeSet)
      have hxy : e x ≠ e y := by
        intro hh
        have ht : s(i,j) = s(i,k) := congrArg Subtype.val (e.injective hh)
        rcases Sym2.eq_iff.mp ht with hh|hh
        · exact hne hh.2
        · exact hne (hh.2.trans hh.1)
      left
      by_cases ha : e x = a
      · exact ⟨e y,by grind,by rw [assign,used,Sym2.mem_toFinset]; exact Sym2.mem_mk_left _ _⟩
      · exact ⟨e x,ha,by rw [assign,used,Sym2.mem_toFinset]; exact Sym2.mem_mk_left _ _⟩

variable [Fintype I] [Fintype K]

theorem wire_count (c : I) : wires (assign e c) = Fintype.card K + Nat.card J.edgeSet := by
  let T := univ.image e
  have hc (a : K) : ∑ i, bit (assign e c i a) = 1 + bit (a ∈ T) := by
    rw [bit_sum,show (univ : Finset I).filter (fun i => assign e c i a) = slots e c a by
      apply Finset.ext
      intro j
      exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩]
    by_cases ha : a ∈ T
    · obtain ⟨v,rfl⟩ := (show a ∈ Set.range e by simpa [T] using ha)
      rw [used,Sym2.card_toFinset,ite_eq_right (J.not_isDiag_of_mem_edgeSet v.property)]
      simp [ha]
    · rw [unused e c (show a ∉ Set.range e by simpa [T] using ha)]
      simp [ha]
  unfold wires
  simp only [hc,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,bit_sum]
  have ht : univ.filter (· ∈ T) = T := by ext; simp
  rw [ht,show T.card = Fintype.card J.edgeSet by rw [show T = univ.image e from rfl,
    card_image_of_injective _ e.injective,card_univ],Nat.card_eq_fintype_card]

theorem PairSystem.realizes [Field K] (h : PairSystem H J c)
    (hq : 4 ≤ Fintype.card K) (he : Nat.card J.edgeSet ≤ Fintype.card K) :
    Realizes (Fintype.card K^2+Fintype.card K+Fintype.card I)
      (Fintype.card K*(Fintype.card K+1)^2/2 + Nat.card J.edgeSet + Nat.card H.edgeSet) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := J.edgeSet) (β := K)
    (by rwa [← Nat.card_eq_fintype_card])
  apply (h.scheme f).realizes hq
  rw [wire_count]
  omega

end
end C4Spectrum.Replace
