import C4Spectrum.Polarity
import C4Spectrum.Assembly

/-! Transfer a nonempty set of incidences from column 0 to one new point.
The loss compared with two ordinary new edges is the size of the set. -/
namespace C4Spectrum.Polarity
open SimpleGraph Finset Lift
open scoped Classical
noncomputable section

structure Slice (K : Type) [Field K] where
  U : Finset K
  root : 0 ∈ U

namespace Slice
variable {K : Type} [Field K] (c : Slice K)

def cross (u : K) : Pt K × Pt K := (aff 0 u,aff 1 (-u))
def spoke (u : K) : Pt K × Pt K := (aff 0 u,pole 0)
def cuts := c.U.image cross ∪ (c.U.erase 0).image spoke

def old : SimpleGraph (Pt K) where
  Adj x y := (graph K).Adj x y ∧ (x,y) ∉ c.cuts ∧ (y,x) ∉ c.cuts
  symm.symm _ _ h := ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless.irrefl _ h := h.1.ne rfl

def nbr (x : Pt K) : Prop := x = pole 1 ∨ ∃ u ∈ c.U, x = aff 0 u
def enlarged := addNode c.old c.nbr

theorem deleted {x y : Pt K} : (x,y) ∈ c.cuts ↔
    (∃ u ∈ c.U, x = aff 0 u ∧ y = aff 1 (-u)) ∨
    (∃ u ∈ c.U, u ≠ 0 ∧ x = aff 0 u ∧ y = pole 0) := by
  simp only [cuts,mem_union,mem_image,mem_erase,cross,spoke,Prod.mk.injEq]
  grind

theorem below : c.old ≤ graph K := le_iff_adj.mpr fun _ _ h => h.1

theorem zp (a : K) : c.old.Adj z (pole a) := by
  simp [old,graph,inc,z,pole,aff,c.deleted]

theorem pa {a u : K} (h : a = 0 → u ∈ c.U → u = 0) :
    c.old.Adj (pole a) (aff a u) := by
  refine ⟨⟨by simp [pole,aff],rfl⟩,?_,?_⟩
  · simp [c.deleted,pole,aff]
  · rw [c.deleted]
    rintro (⟨_,_,_,he⟩|⟨v,hv,hn,he,_⟩)
    · simp [aff,pole] at he
    · simp [aff] at he
      exact hn (he.2.symm.trans (h he.1 (he.2.symm ▸ hv)))

theorem nonzero {a : K} (ha : a ≠ 0) (u : K) : c.old.Adj (pole a) (aff a u) :=
  c.pa (fun he => (ha he).elim)

theorem at_zero : c.old.Adj (pole 0) (aff 0 0) := c.pa (fun _ _ => rfl)

theorem keep {a b u v : K} (hne : aff a u ≠ aff b v) (he : u+v = a*b)
    (h₁ : a = 0 → b = 1 → u ∉ c.U) (h₂ : b = 0 → a = 1 → v ∉ c.U) :
    c.old.Adj (aff a u) (aff b v) := by
  refine ⟨⟨hne,he⟩,?_,?_⟩
  · rw [c.deleted]
    rintro (⟨w,hw,hx,hy⟩|⟨_,_,_,_,hh⟩)
    · simp [aff] at hx hy
      exact h₁ hx.1 hy.1 (hx.2.symm ▸ hw)
    · simp [pole,aff] at hh
  · rw [c.deleted]
    rintro (⟨w,hw,hx,hy⟩|⟨_,_,_,_,hh⟩)
    · simp [aff] at hx hy
      exact h₂ hx.1 hy.1 (hx.2.symm ▸ hw)
    · simp [pole,aff] at hh

theorem untouched {a b u v : K} (ha : a ≠ 0) (ha' : a ≠ 1) (hab : a ≠ b)
    (he : u+v = a*b) : c.old.Adj (aff a u) (aff b v) :=
  c.keep (by simp [aff,hab]) he (fun h => (ha h).elim) (fun _ h => (ha' h).elim)

theorem one_to {b v : K} (hb : (1:K) ≠ b) (h : b = 0 → v ∉ c.U) :
    c.old.Adj (aff 1 (b-v)) (aff b v) :=
  c.keep (by simp [aff,hb]) (by ring) (fun e => (one_ne_zero e).elim) (fun e _ => h e)

theorem left (u : K) (hu : u ∈ c.U) : c.nbr (aff 0 u) := Or.inr ⟨u,hu,rfl⟩
theorem start : c.nbr (aff 0 0) := c.left 0 c.root
theorem right : c.nbr (pole 1) := Or.inl rfl

theorem apart (u : K) (hu : u ∈ c.U) (w : Pt K) (h : c.old.Adj (pole 1) w)
    (h' : c.old.Adj (aff 0 u) w) : False := by
  have he : w = aff 1 (-u) := (meets (show pole (1:K) ≠ aff 0 u by simp [pole,aff])).unique
    ⟨h.1.2,h'.1.2⟩ ⟨rfl,show u + -u = 0*1 by ring⟩
  exact h'.2.1 (c.deleted.mpr (Or.inl ⟨u,hu,rfl,he⟩))

theorem enlarged_free : Free c.enlarged := by
  have hf : Free c.old := fun _ _ _ _ h h₁ h₂ h₃ h₄ => free K h h₁.1 h₂.1 h₃.1 h₄.1
  apply hf.node
  intro x y w hx hy h₁ h₂
  rcases hx with rfl|⟨u,hu,rfl⟩ <;> rcases hy with rfl|⟨v,hv,rfl⟩
  · rfl
  · exact (c.apart v hv _ h₁ h₂).elim
  · exact (c.apart u hu _ h₂ h₁).elim
  · by_contra hn
    have he : w = pole 0 := (meets hn).unique ⟨h₁.1.2,h₂.1.2⟩ ⟨rfl,rfl⟩
    have h₃ : u = 0 := by
      by_contra e
      exact h₁.2.1 (c.deleted.mpr (Or.inr ⟨u,hu,e,rfl,he⟩))
    have h₄ : v = 0 := by
      by_contra e
      exact h₂.2.1 (c.deleted.mpr (Or.inr ⟨v,hv,e,rfl,he⟩))
    exact hn (congrArg (aff 0) (h₃.trans h₄.symm))

theorem card_cuts : c.cuts.card + 1 = 2*c.U.card := by
  have hd : Disjoint (c.U.image cross) ((c.U.erase 0).image spoke) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    obtain ⟨v,_,hv⟩ := mem_image.mp hq
    simp [cross,spoke,aff,pole] at hv
  have hi : Function.Injective (cross (K := K)) := by
    intro u v h
    simpa [cross,aff] using (congrArg Prod.fst h)
  have hj : Function.Injective (spoke (K := K)) := by
    intro u v h
    simpa [spoke,aff] using (congrArg Prod.fst h)
  rw [cuts,card_union_of_disjoint hd,card_image_of_injective _ hi,card_image_of_injective _ hj]
  have := card_erase_add_one c.root
  omega

variable [Fintype K]

theorem enlarged_size : Nat.card c.enlarged.edgeSet + c.U.card =
    Fintype.card K * (Fintype.card K+1)^2/2 + 2 := by
  have hc (x y) (h : (x,y) ∈ c.cuts) : (graph K).Adj x y ∧ (y,x) ∉ c.cuts := by
    rcases c.deleted.mp h with ⟨u,_,rfl,rfl⟩|⟨u,_,_,rfl,rfl⟩ <;>
      simp [graph,inc,c.deleted,pole,aff]
  have step (x y) : bit (c.old.Adj x y) + bit ((x,y) ∈ c.cuts) + bit ((y,x) ∈ c.cuts) =
      bit ((graph K).Adj x y) := by
    by_cases h : (x,y) ∈ c.cuts
    · simp [old,h,(hc x y h).1,(hc x y h).2]
    by_cases h' : (y,x) ∈ c.cuts
    · simp [old,h,h',(hc y x h').1.symm]
    · simp [old,h,h']
  have hs : ∑ x, ∑ y, bit ((x,y) ∈ c.cuts) = c.cuts.card := by
    rw [← Fintype.sum_prod_type' (fun x y => bit ((x,y) ∈ c.cuts)),bit_sum]
    congr 1
    ext; simp
  have rev : ∑ x, ∑ y, bit ((y,x) ∈ c.cuts) = c.cuts.card := by rw [sum_comm,hs]
  have eq := sum_congr (s₁ := univ) rfl fun x _ =>
    sum_congr (s₁ := univ) rfl fun y _ => step x y
  simp only [sum_add_distrib,hs,rev] at eq
  change arcs c.old + _ + _ = arcs (graph K) at eq
  rw [arcs_eq (graph K),size] at eq
  have hn : ∑ x, bit (c.nbr x) = c.U.card+1 := by
    rw [bit_sum]
    have he : univ.filter c.nbr = insert (pole 1) (c.U.image (aff 0)) := by
      ext x
      simp [nbr,eq_comm]
    have hi : Function.Injective (aff (0:K)) := by intro a b h; simpa [aff] using h
    rw [he,card_insert_of_notMem (by simp [aff,pole]),card_image_of_injective _ hi]
  have ht := arcs_node c.old c.nbr
  rw [arcs_eq,hn] at ht
  have hh := c.card_cuts
  unfold enlarged
  omega

end Slice
end
end C4Spectrum.Polarity
