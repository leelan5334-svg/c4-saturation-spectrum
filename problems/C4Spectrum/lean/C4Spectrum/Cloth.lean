import C4Spectrum.Band

/-! Retain selected columns, with arbitrary holes in a reserved rectangle.
The two columns carrying the new point and the path columns stay intact. -/
namespace C4Spectrum.Polarity
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {K V : Type} [Field K]

def restrictTo (G : SimpleGraph V) (W : Finset V) : SimpleGraph ↥W :=
  G.comap (fun x => x.val)

theorem restricted_free {G : SimpleGraph V} (hf : Free G) (W : Finset V) :
    Free (restrictTo G W) := fun _ _ _ _ h h₁ h₂ h₃ h₄ =>
  Subtype.ext (hf (fun e => h (Subtype.ext e)) h₁ h₂ h₃ h₄)

def Within (G : SimpleGraph V) (W : Finset V) (x y : V) :=
  ∃ a ∈ W, ∃ b ∈ W, G.Adj x a ∧ G.Adj a b ∧ G.Adj b y

theorem Within.symm {G : SimpleGraph V} {W : Finset V} {x y : V} (h : Within G W x y) :
    Within G W y x := by
  obtain ⟨a,ha,b,hb,h₁,h₂,h₃⟩ := h
  exact ⟨b,hb,a,ha,h₃.symm,h₂.symm,h₁.symm⟩

theorem Within.three {G : SimpleGraph V} {W : Finset V} {x y : ↥W}
    (h : Within G W x.val y.val) : Three (restrictTo G W) x y := by
  obtain ⟨a,ha,b,hb,h₁,h₂,h₃⟩ := h
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,h₁,h₂,h₃⟩

def mass (G : SimpleGraph V) (W : Finset V) := ∑ x ∈ W, ∑ y ∈ W, bit (G.Adj x y)

theorem mass_arcs (G : SimpleGraph V) (W : Finset V) :
    arcs (restrictTo G W) = mass G W := by
  simp only [arcs,restrictTo,SimpleGraph.comap,univ_eq_attach,mass]
  rw [← sum_attach W (fun x => ∑ y ∈ W, bit (G.Adj x y))]
  exact sum_congr rfl fun x _ => sum_attach W (fun y => bit (G.Adj x.val y))

def point (x : K × K) : Pt K := aff x.1 x.2

def cloth (C : Finset K) (P : Finset (K × K)) : Finset (Pt K) :=
  insert z (C.image pole ∪ P.image point)

def plusOne (W : Finset V) := insert none (W.image some)

variable {C : Finset K} {P : Finset (K × K)}

omit [Field K] in
@[simp] theorem cloth_z : (z : Pt K) ∈ cloth C P := mem_insert_self _ _
@[simp] theorem cloth_pole {a : K} : pole a ∈ cloth C P ↔ a ∈ C := by
  simp [cloth,z,pole,point,aff]
@[simp] theorem cloth_aff {a u : K} : aff a u ∈ cloth C P ↔ (a,u) ∈ P := by
  simp [cloth,z,pole,point,aff]
@[simp] theorem plus_none {W : Finset V} : none ∈ plusOne W := mem_insert_self _ _
@[simp] theorem plus_some {W : Finset V} {x : V} : some x ∈ plusOne W ↔ x ∈ W := by
  simp [plusOne]

theorem sum_cloth (f : Pt K → ℕ) :
    ∑ x ∈ cloth C P, f x = f z + ((∑ a ∈ C, f (pole a)) + ∑ p ∈ P, f (point p)) := by
  have hp : Function.Injective (pole (K := K)) := by intro _ _ h; simpa [pole] using h
  have ha : Function.Injective (point (K := K)) := by intro _ _ h; simpa [point,aff] using h
  have hd : Disjoint (C.image pole) (P.image point) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    simp [point,pole,aff] at hy
  rw [cloth,sum_insert (by simp [z,pole,point,aff]),sum_union hd,sum_image hp.injOn,
    sum_image ha.injOn]

theorem sum_plus (W : Finset V) (f : Option V → ℕ) :
    ∑ x ∈ plusOne W, f x = f none + ∑ x ∈ W, f (some x) := by
  rw [plusOne,sum_insert (by simp),sum_image (Option.some_injective V).injOn]

theorem cloth_card (C : Finset K) (P : Finset (K × K)) :
    (cloth C P).card = 1 + (C.card + P.card) := by
  simpa using sum_cloth (C := C) (P := P) (fun _ => 1)

theorem plus_card (W : Finset V) : (plusOne W).card = W.card + 1 := by
  rw [plusOne,card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective V)]

def weight (C : Finset K) (P : Finset (K × K)) :=
  edges P P + 2*P.card + 2*C.card

theorem mass_cloth (h : ∀ x ∈ P, x.1 ∈ C) :
    mass (graph K) (cloth C P) = weight C P := by
  let f := fun x y : Pt K => bit ((graph K).Adj x y)
  have hz : ∑ x ∈ cloth C P, f z x = C.card := by
    rw [sum_cloth]
    simp [f,graph,inc,point,aff,pole,z]
  have hpa (a : K) (x : K × K) : f (pole a) (point x) = bit (x.1 = a) := by
    simp [f,graph,inc,pole,point,aff]
  have hap (a : K) (x : K × K) : f (point x) (pole a) = bit (x.1 = a) := by
    simp [f,graph,inc,pole,point,aff]
  have sum_ap : ∑ x ∈ P, ∑ a ∈ C, bit (x.1 = a) = P.card := by
    refine (sum_congr rfl (g := fun _ => 1) ?_).trans (by simp)
    intro x hx
    rw [bit_sum]
    have he : C.filter (fun a => x.1 = a) = {x.1} := by
      ext a
      simp only [mem_filter,mem_singleton]
      exact ⟨fun e => e.2.symm,by rintro rfl; exact ⟨h x hx,rfl⟩⟩
    rw [he,card_singleton]
  have sum_pa : ∑ a ∈ C, ∑ x ∈ P, bit (x.1 = a) = P.card := by rw [sum_comm,sum_ap]
  have hp (a : K) : ∑ x ∈ cloth C P, f (pole a) x = 1 + ∑ x ∈ P, bit (x.1 = a) := by
    rw [sum_cloth]
    simp_rw [hpa]
    simp [f,graph,inc,pole,z]
  have ha (x : K × K) : ∑ y ∈ cloth C P, f (point x) y =
      (∑ a ∈ C, bit (x.1 = a)) + ∑ y ∈ P, bit (Link x y) := by
    rw [sum_cloth]
    simp_rw [hap]
    have he (y) : f (point x) (point y) = bit (Link x y) := by
      simp [f,graph,point,inc,aff,Link,Prod.ext_iff]
    simp_rw [he]
    simp [f,point,graph,aff,inc,z]
  change (∑ x ∈ cloth C P, ∑ y ∈ cloth C P, f x y) = _
  rw [sum_cloth,hz]
  simp_rw [hp,ha]
  rw [sum_add_distrib,sum_add_distrib,sum_ap,sum_pa,sum_const,smul_eq_mul,mul_one]
  unfold weight edges
  omega

structure Frame (K : Type) [Field K] [Fintype K] where
  C : Finset K
  F : Finset K
  B : Finset K
  T : Finset K
  home : 0 ∈ C
  one : 1 ∈ C
  half_mem : (1:K)/2 ∈ C
  inside : F ⊆ C
  clean : ∀ j ∈ F, j ≠ 0 ∧ j ≠ 1
  reserve : B ⊆ C
  other : ∀ j ∈ B, j ≠ 0 ∧ j ≠ 1
  separate : Disjoint F B
  nz : 0 ∉ T
  half : 2*T.card < Fintype.card K
  plenty : T.card + 2 ≤ F.card
  off : ∀ x ∈ B ×ˢ T, ¬diagonal x
  cover : Covers F

namespace Frame
variable [Fintype K] (f : Frame K)

def holes := f.B ×ˢ f.T
def paper (R : Finset (K × K)) := box f.C \ R
def area (R : Finset (K × K)) := cloth f.C (f.paper R)
def active (R : Finset (K × K)) := plusOne (f.area R)

variable {f} {R : Finset (K × K)} {a u : K}
theorem contained (h : R ⊆ f.holes) : R ⊆ box f.C :=
  fun _ hx => mem_product.mpr ⟨f.reserve (mem_product.mp (h hx)).1,mem_univ _⟩

theorem column (h : (a,u) ∈ f.paper R) : a ∈ f.C :=
  (mem_product.mp (mem_sdiff.mp h).1).1

theorem stays (h : R ⊆ f.holes) (ha : a ∈ f.C) (hu : a ∈ f.B → u ∉ f.T) :
    (a,u) ∈ f.paper R := by
  refine mem_sdiff.mpr ⟨mem_product.mpr ⟨ha,mem_univ _⟩,?_⟩
  intro e
  exact hu (mem_product.mp (h e)).1 (mem_product.mp (h e)).2

theorem zero_col (h : R ⊆ f.holes) (v : K) : (0,v) ∈ f.paper R :=
  stays h f.home (fun he => ((f.other _ he).1 rfl).elim)
theorem one_col (h : R ⊆ f.holes) (v : K) : (1,v) ∈ f.paper R :=
  stays h f.one (fun he => ((f.other _ he).2 rfl).elim)
theorem full_col (h : R ⊆ f.holes) (ha : a ∈ f.F) (v : K) : (a,v) ∈ f.paper R :=
  stays h (f.inside ha) (fun e => (Finset.disjoint_left.mp f.separate ha e).elim)
theorem zero_row (h : R ⊆ f.holes) (ha : a ∈ f.C) : (a,0) ∈ f.paper R :=
  stays h ha (fun _ => f.nz)

theorem active_card (h : R ⊆ f.holes) :
    (f.active R).card + R.card = f.C.card*(Fintype.card K+1)+2 := by
  rw [active,plus_card,area,cloth_card,paper]
  have he := card_sdiff_add_card_eq_card (contained h)
  rw [box_card] at he
  rw [mul_add,mul_one]
  omega

end Frame
end
end C4Spectrum.Polarity
