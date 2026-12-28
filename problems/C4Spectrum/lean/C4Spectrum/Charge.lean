import C4Spectrum.Tips

/-! Give both units of an edge across the first cut to the outer endpoint.
A second transfer only goes to vertices of degree at most two at distance
three. An edge not used for a transfer gives one unit to each endpoint. -/
namespace C4Spectrum.Minimum
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {o x y s : V}

def Inner (G : SimpleGraph V) (o x : V) := x = o ∨ G.Adj o x
def Middle (G : SimpleGraph V) (o x : V) :=
  ¬Inner G o x ∧ ∃ s, Inner G o s ∧ G.Adj x s
def Low (G : SimpleGraph V) (o x : V) :=
  ¬Inner G o x ∧ ¬Middle G o x ∧ deg G x ≤ 2
def Takes (G : SimpleGraph V) (o x y : V) :=
  (¬Inner G o x ∧ Inner G o y) ∨ (Low G o x ∧ Middle G o y)

def cost (G : SimpleGraph V) (o x y : V) : ℕ :=
  if G.Adj x y then if Takes G o x y then 2 else if Takes G o y x then 0 else 1 else 0

def score (G : SimpleGraph V) (o x : V) := ∑ y, cost G o x y

theorem opposite (G : SimpleGraph V) (o x y : V) :
    cost G o x y + cost G o y x = bit (G.Adj x y) + bit (G.Adj y x) := by
  have hd : Takes G o x y → ¬Takes G o y x := by
    rintro (⟨hx,hy⟩|⟨hx,hy⟩) (⟨hy',hx'⟩|⟨hy',hx'⟩)
    · exact hx hx'
    · exact hy'.1 hy
    · exact hx.1 hx'
    · exact hx.2.1 hx'
  simp only [cost,bit,G.adj_comm y x]
  split_ifs <;> first | rfl | tauto

theorem total (G : SimpleGraph V) (o : V) : ∑ x, score G o x = 2*Nat.card G.edgeSet := by
  have hs := sum_congr (s₁ := univ) rfl fun x _ =>
    sum_congr (s₁ := univ) rfl fun y _ => opposite G o x y
  simp only [sum_add_distrib] at hs
  have swap (f : V → V → ℕ) : (∑ x, ∑ y, f y x) = ∑ x, ∑ y, f x y := sum_comm
  rw [swap (cost G o),swap (fun x y => bit (G.Adj x y))] at hs
  unfold score
  rw [← arcs_eq]
  unfold arcs
  omega

theorem inside (hx : Inner G o x) (hy : Inner G o y) (h : G.Adj x y) :
    cost G o x y = 1 := by simp [cost,h,Takes,Low,hx,hy]

theorem pair_le {a b : V} (h : a ≠ b) :
    cost G o x a + cost G o x b ≤ score G o x := by
  rw [← sum_pair h]
  exact sum_le_sum_of_subset (subset_univ _)

theorem first (hx : ¬Inner G o x) (hs : Inner G o s) (h : G.Adj x s) : cost G o x s = 2 := by
  simp [cost,h,Takes,hx,hs]

theorem middle_two (hx : Middle G o x) : 2 ≤ score G o x := by
  obtain ⟨hn,s,hs,he⟩ := hx
  rw [← first hn hs he]
  exact single_le_sum (f := cost G o x) (fun _ _ => Nat.zero_le _) (mem_univ _)

theorem must_pay (hx : Middle G o x) (hs : Inner G o s) (he : G.Adj x s)
    (h : score G o x < 3) (hy : G.Adj x y) (hne : y ≠ s) : Low G o y := by
  by_contra hn
  have hi : ¬Takes G o y x := by simp [Takes,hx.1,hn]
  have h₁ := pair_le (G := G) (o := o) (x := x) hne
  rw [first hx.1 hs he] at h₁
  have h₂ : 1 ≤ cost G o x y := by simp [cost,hy,hi]; split <;> decide
  omega

omit [Fintype V] in
theorem last_step (hp : Paths G) (hi : ¬Inner G o x) (hm : ¬Middle G o x) :
    ∃ w, G.Adj x w ∧ Middle G o w := by
  obtain ⟨p,w,hop,hpw,hwx⟩ := hp o x (fun e => hi (Or.inl e.symm)) (fun h => hi (Or.inr h))
  exact ⟨w,hwx.symm,fun h => hm ⟨hi,w,h,hwx.symm⟩,p,Or.inr hop,hpw.symm⟩

theorem last_score (hp : Paths G) (hi : ¬Inner G o x) (hm : ¬Middle G o x) :
    2 ≤ score G o x ∧ (2 ≤ deg G x → 3 ≤ score G o x) := by
  have hn (y) : ¬Takes G o y x := by simp [Takes,hi,hm]
  have hcost (y) : bit (G.Adj x y) ≤ cost G o x y := by
    simp only [cost,bit]
    split_ifs <;> first | decide | exact (hn _ ‹_›).elim
  have hd : deg G x ≤ score G o x := sum_le_sum (fun y _ => hcost y)
  by_cases h : deg G x ≤ 2
  · obtain ⟨w,hw,hw'⟩ := last_step hp hi hm
    have hc : cost G o x w = 2 := by
      have ht : Takes G o x w := Or.inr ⟨⟨hi,hm,h⟩,hw'⟩
      simp [cost,hw,ht]
    have hs := sum_le_sum (s := univ.erase w) fun y _ => hcost y
    have h₁ := sum_erase_add univ (cost G o x) (mem_univ w)
    have h₂ := sum_erase_add univ (fun y => bit (G.Adj x y)) (mem_univ w)
    rw [hc] at h₁
    rw [show bit (G.Adj x w) = 1 by simp [bit,hw]] at h₂
    unfold score deg
    omega
  · omega

def Plain (G : SimpleGraph V) (o : V) := ∀ a b, G.Adj o a → G.Adj o b → ¬G.Adj a b

theorem plain_three (hp : Paths G) (h : Plain G o) (hx : Middle G o x) :
    3 ≤ score G o x := by
  by_contra! hn
  obtain ⟨s,hs,he⟩ := hx.2
  obtain ⟨a,b,h₁,h₂,h₃⟩ := hp o x (fun e => hx.1 (Or.inl e.symm)) (fun e => hx.1 (Or.inr e))
  have hb : ¬Inner G o b := by
    rintro (rfl|h')
    · exact hx.1 (Or.inr h₃)
    · exact h a b h₁ h' h₂
  have hl := must_pay hx hs he hn h₃.symm (by rintro rfl; exact hb hs)
  exact hl.2.1 ⟨hb,a,Or.inr h₁,h₂.symm⟩

def Triangles (G : SimpleGraph V) := ∀ z, deg G z = 2 →
  ∀ a b, G.Adj z a → G.Adj z b → a ≠ b → G.Adj a b

theorem low_neighbours (h : 2 ≤ deg G x) (hl : deg G x ≤ 2)
    {a b : V} (ha : G.Adj x a) (hb : G.Adj x b) (hne : a ≠ b) :
    ∀ y, G.Adj x y → y = a ∨ y = b := by
  obtain ⟨u,v,_,_,_,hu⟩ := two_neighbors (le_antisymm hl h)
  intro y hy
  have := hu a ha
  have := hu b hb
  have := hu y hy
  grind

theorem bad_middle (hd : ∀ w, 2 ≤ deg G w) (ht : Triangles G)
    (hx : Middle G o x) (h : score G o x < 3) : Centre G x := by
  obtain ⟨s,hs,he⟩ := hx.2
  obtain ⟨w,hw,hw'⟩ := other_neighbor (hd x) s
  have hl := must_pay hx hs he h hw hw'
  refine ⟨w,hw.symm,?_⟩
  intro a ha hn
  have hax := ht w (le_antisymm hl.2.2 (hd w)) a x ha hw.symm hn
  have has : a ≠ s := by rintro rfl; exact hl.2.1 ⟨hl.1,a,hs,ha⟩
  have hla := must_pay hx hs he h hax.symm has
  refine ⟨hax,fun b hb hn' => ?_⟩
  exact (low_neighbours (hd a) hla.2.2 ha.symm hax hw.symm.ne b hb).resolve_left hn'

end
end C4Spectrum.Minimum
