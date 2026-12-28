import C4Spectrum.Count

/-! Deletion blocks in natural coordinates. The actual graph lives over
ZMod p. The inequalities here certify that no modular wraparound occurs. -/

namespace C4Spectrum.Blocks
open Finset
open scoped Classical
noncomputable section

abbrev Point := ℕ × ℕ

def active : Finset ℕ := (Icc 1 16).image (fun a => 2*a)
theorem active_card : active.card = 16 := by decide
theorem two_active : 2 ∈ active := by decide
theorem active_range {a : ℕ} (ha : a ∈ active) : 2 ≤ a ∧ a ≤ 32 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  rw [mem_Icc] at hi
  omega

def fixedA (r : ℕ) : Finset Point := active ×ˢ Ico (2*r) (3*r)
def fixedB (r : ℕ) : Finset Point := ({2} : Finset ℕ) ×ˢ Ico (5*r) (5*r+16)
def filler (r : ℕ) : Finset Point := active ×ˢ Ico (7*r) (12*r)
def coarse (r : ℕ) : Finset Point := active ×ˢ Ico (2*r) (3*r-1024)
def fine (r : ℕ) : Finset Point := ({2} : Finset ℕ) ×ˢ Ico (5*r-4) (5*r+12)

def Valid (r : ℕ) (x : Point) : Prop := x.1 ∈ active ∧ 2*r ≤ x.2 ∧ x.2 < 12*r

variable {p r : ℕ} {x y : Point}

theorem positive_valid (hr : 2048 ≤ r) {J : Finset Point} (hJ : J ⊆ filler r)
    (hx : x ∈ fixedA r ∪ fixedB r ∪ J) : Valid r x := by
  rcases mem_union.mp hx with h | h
  · rcases mem_union.mp h with h | h
    · simp only [fixedA,mem_product,mem_Ico] at h
      exact ⟨h.1,by omega⟩
    · simp only [fixedB,mem_product,mem_singleton,mem_Ico] at h
      exact ⟨h.1.symm ▸ two_active,by omega⟩
  · have h' := hJ h
    simp only [filler,mem_product,mem_Ico] at h'
    exact ⟨h'.1,by omega⟩

theorem negative_valid (hr : 2048 ≤ r) {C D : Finset Point} (hC : C ⊆ coarse r)
    (hD : D ⊆ fine r) (hx : x ∈ C ∪ D) : Valid r x := by
  rcases mem_union.mp hx with h | h
  · have h' := hC h
    simp only [coarse,mem_product,mem_Ico] at h'
    exact ⟨h'.1,by omega⟩
  · have h' := hD h
    simp only [fine,mem_product,mem_singleton,mem_Ico] at h'
    exact ⟨h'.1.symm ▸ two_active,by omega⟩

theorem disjointAB (r : ℕ) : Disjoint (fixedA r) (fixedB r) := by
  rw [disjoint_left]
  intro x hx hy
  simp only [fixedA,fixedB,mem_product,mem_Ico] at *
  omega

theorem disjointJ (hr : 2048 ≤ r) {J : Finset Point} (hJ : J ⊆ filler r) :
    Disjoint (fixedA r ∪ fixedB r) J := by
  rw [disjoint_left]
  intro x hx hy
  have := hJ hy
  simp only [fixedA,fixedB,filler,mem_product,mem_union,mem_Ico] at *
  omega

theorem disjointCD (hr : 2048 ≤ r) {C D : Finset Point} (hC : C ⊆ coarse r)
    (hD : D ⊆ fine r) : Disjoint C D := by
  rw [disjoint_left]
  intro x hx hy
  have := hC hx
  have := hD hy
  simp only [coarse,fine,mem_product,mem_Ico] at *
  omega

/-- The images of positive and negative vertical coordinates. -/
def up (p : ℕ) (x : Point) : ZMod p × ZMod p := (x.1,x.2)
def down (p : ℕ) (x : Point) : ZMod p × ZMod p := (x.1,-(x.2 : ZMod p))

theorem lift_eq {a b : ℕ} (ha : a < p) (hb : b < p) :
    ((a : ZMod p) = b) ↔ a = b := by
  refine ⟨fun e => ?_,fun e => congrArg _ e⟩
  have h := congrArg ZMod.val e
  rwa [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] at h

theorem small_product (hx : x.1 ∈ active) (hy : y.1 ∈ active) :
    x.1*y.1 ≤ 1024 :=
  Nat.mul_le_mul (active_range hx).2 (active_range hy).2

theorem up_inj (hr : 2048 ≤ r) (hp : 32*r ≤ p) {U : Finset Point}
    (hu : ∀ x ∈ U, Valid r x) : Set.InjOn (up p) ↑U := by
  intro x hx y hy he
  obtain ⟨xa,_,xt⟩ := hu x hx
  obtain ⟨ya,_,yt⟩ := hu y hy
  have := active_range xa
  have := active_range ya
  exact Prod.ext ((lift_eq (by omega : x.1 < p) (by omega : y.1 < p)).mp
    (congrArg Prod.fst he)) ((lift_eq (by omega : x.2 < p) (by omega : y.2 < p)).mp
    (congrArg Prod.snd he))

theorem down_inj (hr : 2048 ≤ r) (hp : 32*r ≤ p) {U : Finset Point}
    (hu : ∀ x ∈ U, Valid r x) : Set.InjOn (down p) ↑U := by
  intro x hx y hy he
  apply up_inj hr hp hu hx hy
  have h₁ := congrArg Prod.fst he
  have h₂ : -(x.2 : ZMod p) = -(y.2 : ZMod p) := congrArg Prod.snd he
  exact Prod.ext h₁ (neg_injective h₂)

theorem opposite (_hr : 2048 ≤ r) (hp : 32*r ≤ p) (hx : Valid r x) (hy : Valid r y) :
    down p x ≠ up p y := by
  intro he
  have hh : -(x.2 : ZMod p) = y.2 := congrArg Prod.snd he
  have hc : ((x.2+y.2 : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
    rw [Nat.cast_add,← hh,add_neg_cancel,Nat.cast_zero]
  unfold Valid at *
  have := (lift_eq (by omega) (by omega)).mp hc
  omega

variable [Fact p.Prime]

theorem up_clear (hr : 2048 ≤ r) (hp : 32*r ≤ p) (hx : Valid r x) (hy : Valid r y) :
    (up p x).2 + (up p y).2 ≠ (up p x).1 * (up p y).1 := by
  have hm := small_product hx.1 hy.1
  unfold Valid at *
  simp only [up,← Nat.cast_add,← Nat.cast_mul]
  rw [Ne, lift_eq (by omega) (by omega)]
  omega

theorem down_clear (hr : 2048 ≤ r) (hp : 32*r ≤ p) (hx : Valid r x) (hy : Valid r y) :
    (down p x).2 + (down p y).2 ≠ (down p x).1 * (down p y).1 := by
  have hm := small_product hx.1 hy.1
  intro h
  have hc : ((x.2+y.2+x.1*y.1 : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
    push_cast
    dsimp [down] at h
    rw [← h]
    ring
  unfold Valid at *
  have := (lift_eq (by omega) (by omega)).mp hc
  omega

theorem cross_link (hr : 2048 ≤ r) (hp : 32*r ≤ p) (hx : Valid r x) (hy : Valid r y) :
    Link (down p x) (up p y) ↔ y.2 = x.2 + x.1*y.1 := by
  have hm := small_product hx.1 hy.1
  rw [Link,and_iff_right (opposite hr hp hx hy)]
  have he : -(x.2 : ZMod p) + y.2 = (x.1 : ZMod p) * y.1 ↔
      (y.2 : ZMod p) = ((x.2 + x.1*y.1 : ℕ) : ZMod p) := by
    push_cast
    exact neg_add_eq_iff_eq_add
  unfold Valid at *
  exact he.trans (lift_eq (by omega) (by omega))

end
end C4Spectrum.Blocks
