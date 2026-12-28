import C4Spectrum.Replace

/-! A one-vertex modification of the plane with its hub removed.
The new point has two fixed neighbours, and a variable number of neighbours
in one column. The edge count changes by exactly 2 minus the chosen discount. -/
namespace C4Spectrum.Replace
open SimpleGraph Finset Polarity
open scoped Classical
noncomputable section

structure Switch (K : Type) [Field K] where
  U : Finset K
  p : K
  pin : p ∈ U
  out : 1 ∉ U

namespace Switch
variable {K : Type} [Field K] (c : Switch K)

def drop := c.U.card+(c.U.erase 0).card-1
def cross (u : K) : Base K × Base K := (A 1 u,A 0 (-u))
def spoke (u : K) : Base K × Base K := (A 1 u,P 1)
def slope (u : K) : Base K × Base K := (A 1 u,A u 0)
def cuts := (c.U.image cross ∪ (c.U.erase c.p).image spoke) ∪ (c.U.erase 0).image slope

def trim : SimpleGraph (Base K) where
  Adj x y := (old K).Adj x y ∧ (x,y) ∉ c.cuts ∧ (y,x) ∉ c.cuts
  symm.symm _ _ h := ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless.irrefl _ h := h.1.ne rfl

def nbr (x : Base K) := x = P 0 ∨ x = A 0 0 ∨ ∃ u ∈ c.U, x = A 1 u
def plus := addNode c.trim c.nbr

theorem deleted {x y : Base K} : (x,y) ∈ c.cuts ↔
    ∃ u ∈ c.U, x = A 1 u ∧
      (y = A 0 (-u) ∨ (u ≠ c.p ∧ y = P 1) ∨ (u ≠ 0 ∧ y = A u 0)) := by
  simp only [cuts,mem_union,mem_image,mem_erase,cross,spoke,slope,Prod.mk.injEq]
  grind

theorem no_one {u : K} (h : u ∈ c.U) : u ≠ 1 := by rintro rfl; exact c.out h

theorem below : c.trim ≤ old K := le_iff_adj.mpr fun _ _ h => h.1

theorem pa {a u : K} (h : a = 1 → u ∈ c.U → u = c.p) :
    c.trim.Adj (P a) (A a u) := by
  refine ⟨⟨by simp [P,A],rfl⟩,?_,?_⟩
  · simp [c.deleted,P,A]
  · rw [c.deleted]
    rintro ⟨v,hv,he,hh⟩
    simp [P,A] at he hh
    obtain ⟨rfl,rfl⟩ := he
    exact hh.1 (h rfl hv)

theorem plain {a : K} (ha : a ≠ 1) (u : K) : c.trim.Adj (P a) (A a u) :=
  c.pa fun h => (ha h).elim

def good (a : K) : Prop := a ≠ 0 ∧ a ≠ 1 ∧ a ∉ c.U

theorem clean {a b u v : K} (ha : c.good a) (hab : a ≠ b)
    (he : u+v = a*b) : c.trim.Adj (A a u) (A b v) := by
  refine ⟨⟨by simp [A,hab],he⟩,?_,?_⟩
  · simp [c.deleted,A,ha.2.1]
  · rw [c.deleted]
    rintro ⟨w,hw,_,hh⟩
    simp [A,P,ha.1] at hh
    exact ha.2.2 (hh.2.1.symm ▸ hw)

theorem safe {a b u v : K} (ha : a ≠ 0) (ha' : a ≠ 1) (hab : a ≠ b)
    (hav : b = 1 → a ≠ v) (he : u+v = a*b) : c.trim.Adj (A a u) (A b v) := by
  refine ⟨⟨by simp [A,hab],he⟩,?_,?_⟩
  · simp [c.deleted,A,ha']
  · rw [c.deleted]
    rintro ⟨w,hw,hx,hh⟩
    simp [A,P,ha] at hh hx
    exact hav hx.1 (hh.2.1.trans hx.2.symm)

theorem at_zero {b v : K} (hb : b ≠ 0) (h : b = 1 → v ∉ c.U) :
    c.trim.Adj (A 0 (-v)) (A b v) := by
  refine ⟨⟨by simp [A,hb.symm],show -v+v=0*b by ring⟩,?_,?_⟩
  · simp [c.deleted,A]
  · rw [c.deleted]
    rintro ⟨w,hw,hx,_⟩
    simp [A] at hx
    exact h hx.1 (hx.2.symm ▸ hw)

theorem arm (u : K) (hu : u ∈ c.U) : c.nbr (A 1 u) := Or.inr (Or.inr ⟨u,hu,rfl⟩)
theorem hub : c.nbr (P 0) := Or.inl rfl
theorem zero : c.nbr (A 0 0) := Or.inr (Or.inl rfl)

theorem apart (u : K) (hu : u ∈ c.U) (w : Base K) (h : c.trim.Adj (P 0) w)
    (h' : c.trim.Adj (A 1 u) w) : False := by
  have he : some w = aff 0 (-u) := (meets (show pole 0 ≠ aff 1 u by simp [pole,aff])).unique
    ⟨h.1.2,h'.1.2⟩ ⟨rfl,show u + -u = 1*0 by ring⟩
  exact h'.2.1 (c.deleted.mpr ⟨u,hu,rfl,Or.inl (Option.some.inj he)⟩)

theorem apart' (u : K) (hu : u ∈ c.U) (w : Base K) (h : c.trim.Adj (A 0 0) w)
    (h' : c.trim.Adj (A 1 u) w) : False := by
  have he : some w = aff u 0 := (meets (show aff 0 0 ≠ aff 1 u by simp [aff])).unique
    ⟨h.1.2,h'.1.2⟩ ⟨show (0:K)+0=0*u by ring,show u+0=1*u by ring⟩
  have hp : u ≠ 0 := by rintro rfl; exact h.1.1 he.symm
  exact h'.2.1 (c.deleted.mpr ⟨u,hu,rfl,Or.inr (Or.inr ⟨hp,Option.some.inj he⟩)⟩)

theorem apart_zero (w : Base K) (h : c.trim.Adj (P 0) w)
    (h' : c.trim.Adj (A 0 0) w) : False := by
  have he : some w = aff 0 0 := (meets (show pole (0:K) ≠ aff 0 0 by simp [pole,aff])).unique
    ⟨h.1.2,h'.1.2⟩ ⟨rfl,show (0:K)+0=0*0 by ring⟩
  exact h'.1.1 he.symm

theorem free : Free c.plus := by
  have hf : Free c.trim := fun _ _ _ _ h h₁ h₂ h₃ h₄ => old_free K h h₁.1 h₂.1 h₃.1 h₄.1
  apply hf.node
  intro x y w hx hy h₁ h₂
  rcases hx with rfl|rfl|⟨u,hu,rfl⟩ <;> rcases hy with rfl|rfl|⟨v,hv,rfl⟩
  · rfl
  · exact (c.apart_zero _ h₁ h₂).elim
  · exact (c.apart v hv _ h₁ h₂).elim
  · exact (c.apart_zero _ h₂ h₁).elim
  · rfl
  · exact (c.apart' v hv _ h₁ h₂).elim
  · exact (c.apart u hu _ h₂ h₁).elim
  · exact (c.apart' u hu _ h₂ h₁).elim
  · by_contra hn
    have he : some w = pole 1 := (meets (show aff 1 u ≠ aff 1 v from
      fun e => hn (Option.some.inj e))).unique ⟨h₁.1.2,h₂.1.2⟩ ⟨rfl,rfl⟩
    have h₃ : u = c.p := by
      by_contra e
      exact h₁.2.1 (c.deleted.mpr ⟨u,hu,rfl,Or.inr (Or.inl ⟨e,Option.some.inj he⟩)⟩)
    have h₄ : v = c.p := by
      by_contra e
      exact h₂.2.1 (c.deleted.mpr ⟨v,hv,rfl,Or.inr (Or.inl ⟨e,Option.some.inj he⟩)⟩)
    exact hn (congrArg (A 1) (h₃.trans h₄.symm))

end Switch
end
end C4Spectrum.Replace
