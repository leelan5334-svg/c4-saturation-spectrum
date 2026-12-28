import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! Maximal C₄-free simple graphs, counted by their actual Mathlib edge sets.
A three-step walk joining nonadjacent, distinct endpoints is automatically simple. -/

namespace C4Spectrum
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type} {G : SimpleGraph V}

/-- Distinct vertices have at most one common neighbour. -/
def Free (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y u v : V⦄, x ≠ y → G.Adj x u → G.Adj y u → G.Adj x v → G.Adj y v → u = v

def Three (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ a b, G.Adj x a ∧ G.Adj a b ∧ G.Adj b y

theorem Three.symm {x y : V} (h : Three G x y) : Three G y x := by
  obtain ⟨a,b,h₁,h₂,h₃⟩ := h
  exact ⟨b,a,h₃.symm,h₂.symm,h₁.symm⟩

structure Rooted (G : SimpleGraph V) (o : V) : Prop where
  free : Free G
  paths : ∀ x y, x ≠ y → ¬G.Adj x y → Three G x y
  close : ∀ x, x = o ∨ G.Adj o x ∨ ∃ y, G.Adj o y ∧ G.Adj y x

def Realizes (n m : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    Fintype.card V = n ∧ Nat.card G.edgeSet = m ∧
    Free G ∧ ∀ H : SimpleGraph V, G < H → ¬ Free H

theorem Rooted.maximal {o : V} (h : Rooted G o) : ∀ H : SimpleGraph V, G < H → ¬ Free H := by
  intro H hH hf
  apply hH.not_ge
  rw [le_iff_adj]
  intro x y hxy
  by_contra hn
  obtain ⟨a,b,h₁,h₂,h₃⟩ := h.paths x y hxy.ne hn
  have hxb : x ≠ b := by rintro rfl; exact hn h₃
  have hay : a ≠ y := by rintro rfl; exact hn h₁
  exact hay (hf hxb (hH.le h₁) (hH.le h₂.symm) hxy (hH.le h₃))

def bit (P : Prop) : ℕ := if P then 1 else 0

@[simp] theorem bit_true : bit True = 1 := by simp [bit]
@[simp] theorem bit_false : bit False = 0 := by simp [bit]

theorem bit_sum {X : Type} (s : Finset X) (p : X → Prop) [DecidablePred p] :
    ∑ x ∈ s, bit (p x) = (s.filter p).card := by
  simp only [bit]
  convert sum_boole (R := ℕ) p s using 1
  · apply sum_congr rfl
    intro x _
    split_ifs <;> rfl

def arcs [Fintype V] (G : SimpleGraph V) : ℕ := ∑ x, ∑ y, bit (G.Adj x y)

theorem arcs_eq [Fintype V] (G : SimpleGraph V) : arcs G = 2 * Nat.card G.edgeSet := by
  have hc (v : V) : ∑ y, bit (G.Adj v y) = G.degree v := by
    rw [bit_sum,← G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]
  simp only [arcs,hc,G.sum_degrees_eq_twice_card_edges,Nat.card_eq_fintype_card]
  rw [G.edgeFinset_card]

/-- Adjoin one vertex with a prescribed old neighbourhood. -/
def addNode (G : SimpleGraph V) (p : V → Prop) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some y => p y
    | some x, none => p x
    | some x, some y => G.Adj x y
  symm.symm := by
    rintro (_|x) (_|y) h <;> first | exact h | exact G.symm.symm _ _ h
  loopless.irrefl := by
    rintro (_|x)
    · exact id
    · exact G.irrefl

@[simp] theorem add_oo (G : SimpleGraph V) (p : V → Prop) :
    (addNode G p).Adj none none ↔ False := Iff.rfl
@[simp] theorem add_os (G : SimpleGraph V) (p : V → Prop) (x : V) :
    (addNode G p).Adj none (some x) ↔ p x := Iff.rfl
@[simp] theorem add_so (G : SimpleGraph V) (p : V → Prop) (x : V) :
    (addNode G p).Adj (some x) none ↔ p x := Iff.rfl
@[simp] theorem add_ss (G : SimpleGraph V) (p : V → Prop) (x y : V) :
    (addNode G p).Adj (some x) (some y) ↔ G.Adj x y := Iff.rfl

theorem arcs_node [Fintype V] (G : SimpleGraph V) (p : V → Prop) :
    arcs (addNode G p) = arcs G + 2 * ∑ v, bit (p v) := by
  simp only [arcs,Fintype.sum_option,add_oo,add_os,add_so,add_ss,bit_false,
    Finset.sum_add_distrib]
  omega

theorem Free.node (h : Free G) (p : V → Prop)
    (hp : ∀ x y z, p x → p y → G.Adj x z → G.Adj y z → x = y) : Free (addNode G p) := by
  rintro (_|x) (_|y) (_|u) (_|v) <;>
    simp only [add_oo,add_os,add_so,add_ss,ne_eq,Option.some.injEq,not_true_eq_false,
      false_implies,not_false_eq_true,true_implies,imp_false,reduceCtorEq] <;>
    intro h₁ <;> intros <;> first | apply h <;> assumption | grind [SimpleGraph.adj_comm]

def triangle (G : SimpleGraph V) (o : V) : SimpleGraph (Option (Option V)) :=
  addNode (addNode G (· = o)) (fun v => v = none ∨ v = some o)

theorem triangle_free {o : V} (h : Free G) : Free (triangle G o) := by
  apply (h.node (· = o) (by intros; grind)).node
  rintro x y (_|z) hx hy hxz hyz <;>
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    simp_all only [add_os,add_so,add_ss,SimpleGraph.irrefl]

theorem arcs_triangle [Fintype V] (G : SimpleGraph V) (o : V) :
    arcs (triangle G o) = arcs G + 6 := by
  rw [triangle,arcs_node,arcs_node,Fintype.sum_option]
  have he : (∑ x : V, bit (x = o)) = 1 := by
    rw [bit_sum]
    convert card_singleton o using 2
    ext
    simp
  simp only [Option.some.injEq,reduceCtorEq,false_or,true_or,bit_true,he]
  omega

theorem Rooted.triangle {o : V} (h : Rooted G o) :
    Rooted (C4Spectrum.triangle G o) (some (some o)) := by
  let T := C4Spectrum.triangle G o
  let l := fun x : V => some (some x)
  have left (x : V) (hx : x ≠ o) : Three T none (l x) := by
    rcases h.close x with he|ha|⟨y,hy,hyx⟩
    · exact (hx he).elim
    · exact ⟨some none,l o,Or.inl rfl,rfl,ha⟩
    · exact ⟨l o,l y,Or.inr rfl,hy,hyx⟩
  have right (x : V) (hx : x ≠ o) : Three T (some none) (l x) := by
    rcases h.close x with he|ha|⟨y,hy,hyx⟩
    · exact (hx he).elim
    · exact ⟨none,l o,Or.inl rfl,Or.inr rfl,ha⟩
    · exact ⟨l o,l y,rfl,hy,hyx⟩
  refine ⟨triangle_free h.free,?_,?_⟩
  · rintro (_|(_|x)) (_|(_|y)) hn ha
    · exact (hn rfl).elim
    · exact (ha (Or.inl rfl)).elim
    · exact left y (by rintro rfl; exact ha (Or.inr rfl))
    · exact (ha (Or.inl rfl)).elim
    · exact (hn rfl).elim
    · exact right y ha
    · exact (left x (by rintro rfl; exact ha (Or.inr rfl))).symm
    · exact (right x ha).symm
    · obtain ⟨a,b,h₁,h₂,h₃⟩ := h.paths x y (by rintro rfl; exact hn rfl) ha
      exact ⟨l a,l b,h₁,h₂,h₃⟩
  · rintro (_|(_|x))
    · exact Or.inr (Or.inl (Or.inr rfl))
    · exact Or.inr (Or.inl rfl)
    · rcases h.close x with he|ha|⟨y,hy,hyx⟩
      · subst x; exact Or.inl rfl
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr ⟨l y,hy,hyx⟩)

theorem Rooted.pad [Fintype V] {o : V} (h : Rooted G o) (t : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (r : W),
      Rooted H r ∧ Fintype.card W = Fintype.card V + 2*t ∧ arcs H = arcs G + 6*t := by
  induction t with
  | zero => exact ⟨V,‹Fintype V›,G,o,h,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨W,inst,H,r,hr,hW,hH⟩ := ih
    refine ⟨Option (Option W),inferInstance,_,_,hr.triangle,?_,?_⟩
    · rw [Fintype.card_option,Fintype.card_option,hW]
      omega
    · rw [arcs_triangle,hH]
      omega

theorem Rooted.realizes [Fintype V] {o : V} (h : Rooted G o) {t n m : ℕ}
    (hn : Fintype.card V + 2*t = n) (hm : arcs G + 6*t = 2*m) : Realizes n m := by
  obtain ⟨W,inst,H,r,hr,hW,hH⟩ := h.pad t
  refine ⟨W,inst,H,hW.trans hn,?_,hr.free,hr.maximal⟩
  rw [arcs_eq H] at hH
  omega

end
end C4Spectrum
