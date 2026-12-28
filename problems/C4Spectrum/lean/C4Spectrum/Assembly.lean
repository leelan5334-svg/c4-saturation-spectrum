import C4Spectrum.Lift
import C4Spectrum.Cap

/-! Gluing across a prescribed old neighbourhood. The old graph may have
lost edges, provided the new vertices restore their three-edge paths. -/

namespace C4Spectrum.Lift
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V I : Type} {G : SimpleGraph V} {F : SimpleGraph I} {p : I → V → Prop}

def Reaches (G : SimpleGraph V) (s : V → Prop) :=
  ∀ x, ¬s x → ∃ y z, s y ∧ G.Adj y z ∧ G.Adj z x

def Full (G : SimpleGraph V) := ∀ H : SimpleGraph V, G < H → ¬Free H

def pair (x y : V) : V → Prop := fun v => v = x ∨ v = y

structure Fits (G : SimpleGraph V) (F : SimpleGraph I) (p : I → V → Prop) : Prop where
  safe : ∀ i x y z, p i x → p i y → G.Adj x z → G.Adj y z → x = y
  shared : ∀ i j x y, i ≠ j → p i x → p j x → p i y → p j y → x = y
  apart : ∀ i j x y, F.Adj i j → p i x → p j y → G.Adj x y → False
  fork : ∀ i j k x, F.Adj i k → F.Adj j k → p i x → p j x → i = j

theorem Fits.free (hp : Fits G F p) (hg : Free G) (hf : Free F) :
    Free (glue G F p) := by
  have hs := hp.safe
  have hh := hp.shared
  have ha := hp.apart
  have hk := hp.fork
  rintro (x|i) (y|j) (a|k) (b|l) hn h₁ h₂ h₃ h₄ <;>
    simp only [glue, ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at * <;>
    first | exact hg hn h₁ h₂ h₃ h₄ | exact hf hn h₁ h₂ h₃ h₄ |
      grind [SimpleGraph.adj_comm]

theorem force_path {H : SimpleGraph V} (h : G ≤ H) (hf : Free H) {x y}
    (he : H.Adj x y) (hn : ¬G.Adj x y) (hp : Three G x y) : False := by
  obtain ⟨a,b,h₁,h₂,h₃⟩ := hp
  have hxb : x ≠ b := by rintro rfl; exact hn h₃
  have hay : a ≠ y := by rintro rfl; exact hn h₁
  exact hay (hf hxb (h h₁) (h h₂.symm) he (h h₃))

theorem restriction {H : SimpleGraph V} (hf : Free H) (f : I ↪ V)
    (h : F ≤ H.comap f) (hmax : Full F) : H.comap f ≤ F := by
  by_contra hn
  apply hmax _ (lt_of_le_not_ge h hn)
  intro x y u v hxy hxu hyu hxv hyv
  exact f.injective (hf (f.injective.ne hxy) hxu hyu hxv hyv)

theorem glue_full (old : Full G ∨
      ∀ x y, x ≠ y → ¬G.Adj x y → Three (glue G F p) (.inl x) (.inl y))
    (fresh : Full F ∨
      ∀ i j, i ≠ j → ¬F.Adj i j → Three (glue G F p) (.inr i) (.inr j))
    (reach : ∀ i, Reaches G (p i)) : Full (glue G F p) := by
  intro H hH hf
  have cross (i x) (he : H.Adj (.inr i) (.inl x)) : p i x := by
    by_contra hn
    obtain ⟨a,b,ha,hb,hc⟩ := reach i x hn
    exact force_path hH.le hf he hn ⟨.inl a,.inl b,ha,hb,hc⟩
  apply hH.not_ge
  rw [le_iff_adj]
  rintro (x|i) (y|j) he
  · rcases old with ho|ho
    · have hl : G ≤ H.comap Sum.inl := by
        rw [le_iff_adj]
        exact fun x y h => (le_iff_adj.mp hH.le) (.inl x) (.inl y) h
      exact le_iff_adj.mp (restriction hf ⟨_,Sum.inl_injective⟩ hl ho) x y he
    · by_contra hn
      exact force_path hH.le hf he hn (ho _ _ (fun e => he.ne (congrArg _ e)) hn)
  · exact cross j x he.symm
  · exact cross i y he
  · rcases fresh with hi|hi
    · have hl : F ≤ H.comap Sum.inr := by
        rw [le_iff_adj]
        exact fun x y h => (le_iff_adj.mp hH.le) (.inr x) (.inr y) h
      exact le_iff_adj.mp (restriction hf ⟨_,Sum.inr_injective⟩ hl hi) i j he
    · by_contra hn
      exact force_path hH.le hf he hn (hi _ _ (fun e => he.ne (congrArg _ e)) hn)

theorem count_pairs [Fintype V] [Fintype I] (G : SimpleGraph V) (F : SimpleGraph I)
    (two : ∀ i, ∃ a b, a ≠ b ∧ p i = pair a b) :
    Nat.card (glue G F p).edgeSet =
      Nat.card G.edgeSet + 2 * Fintype.card I + Nat.card F.edgeSet := by
  have hrow (i : I) : ∑ x, bit (p i x) = 2 := by
    obtain ⟨a,b,hab,h⟩ := two i
    rw [bit_sum]
    have he : univ.filter (p i) = {a,b} := by ext; simp [h,pair]
    rw [he,card_pair hab]
  have htotal : ∑ i : I, ∑ x, bit (p i x) = 2 * Fintype.card I := by
    simp [hrow,mul_comm]
  have ht : ∑ x, ∑ i : I, bit (p i x) = 2 * Fintype.card I := by rw [sum_comm,htotal]
  have he : arcs (glue G F p) = arcs G + arcs F + 4 * Fintype.card I := by
    simp only [arcs,Fintype.sum_sum_type,glue,sum_add_distrib,htotal,ht]
    omega
  rw [arcs_eq,arcs_eq,arcs_eq] at he
  omega

theorem pair_safe {a b : V} (h : ∀ z, G.Adj a z → ¬G.Adj b z) :
    ∀ x y z, pair a b x → pair a b y → G.Adj x z → G.Adj y z → x = y := by
  rintro _ _ w (rfl|rfl) (rfl|rfl) hx hy
  · rfl
  · exact (h _ hx hy).elim
  · exact (h _ hy hx).elim
  · rfl

/-- The remaining vertices share an old centre, use different untriangulated
edges, and have no edges amongst themselves. -/
theorem pad [Fintype V] [Fintype I] (hg : Free G) (hs : Full G)
    (o : V) (a : I ↪ V) (hb : ∀ i, Bare G o (a i)) (hr : ∀ i, Reaches G (pair o (a i))) :
    Realizes (Fintype.card V + Fintype.card I) (Nat.card G.edgeSet + 2*Fintype.card I) := by
  let p := fun i => pair o (a i)
  let F : SimpleGraph I := ⊥
  have hp : Fits G F p := by
    refine ⟨fun i => pair_safe (hb i).2,?_,?_,?_⟩
    · intro i j x y hij hxi hxj hyi hyj
      have := a.injective.ne hij
      unfold p pair at *
      grind
    · exact fun _ _ _ _ h => False.elim h
    · exact fun _ _ _ _ h => False.elim h
  have hfull : Full (glue G F p) := by
    apply glue_full (Or.inl hs) (Or.inr ?_) hr
    intro i j _ _
    exact ⟨.inl (a i),.inl o,Or.inr rfl,(hb i).1.symm,Or.inl rfl⟩
  refine ⟨V ⊕ I,inferInstance,glue G F p,Fintype.card_sum,?_,
    hp.free hg (fun _ _ _ _ _ h => False.elim h),hfull⟩
  have he : Nat.card F.edgeSet = 0 := by
    have ha : arcs F = 0 := by simp [arcs,F]
    rw [arcs_eq] at ha
    omega
  rw [count_pairs G F (fun i => ⟨_,_,(hb i).1.ne,rfl⟩),he,add_zero]

end
end C4Spectrum.Lift
