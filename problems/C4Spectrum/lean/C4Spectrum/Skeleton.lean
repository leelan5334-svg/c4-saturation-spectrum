import C4Spectrum.Cap

/-! Only odd numbers of parallel three-edge paths are needed. Two matchings
have one exposed vertex each. The centre and both hubs can serve as roots. -/

namespace C4Spectrum.Skeleton
open Finset SimpleGraph
open scoped Classical
noncomputable section

abbrev I (u : ℕ) := Fin (2*u+1)

inductive V (u : ℕ)
  | mid
  | hub (b : Bool)
  | tip (b : Bool) (i : I u)
  deriving DecidableEq

open V
variable {u : ℕ}

def equivV (u : ℕ) : Option (Bool × Option (I u)) ≃ V u where
  toFun
    | none => mid
    | some (b,none) => hub b
    | some (b,some i) => tip b i
  invFun
    | mid => none
    | hub b => some (b,none)
    | tip b i => some (b,some i)
  left_inv := by rintro (_|⟨b,(_|i)⟩) <;> rfl
  right_inv := by intro v; cases v <;> rfl

instance : Fintype (V u) := Fintype.ofEquiv _ (equivV u)

theorem card (u : ℕ) : Fintype.card (V u) = 4*u+5 := by
  rw [← Fintype.card_congr (equivV u)]
  simp [I]
  omega

theorem sumV (f : V u → ℕ) :
    ∑ x, f x = f mid + ∑ b, (f (hub b) + ∑ i, f (tip b i)) := by
  rw [← Equiv.sum_comp (equivV u) f,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Fintype.sum_option]
  rfl

def paired (b : Bool) (i j : I u) := i ≠ j ∧ i.val+j.val = 2*u+b.toNat

def exposed (u : ℕ) (b : Bool) : I u := ⟨if b then 0 else u,by split <;> omega⟩

theorem paired_flip {b : Bool} {i j : I u} (h : paired b i j) : paired b j i :=
  ⟨h.1.symm,by rw [Nat.add_comm,h.2]⟩

theorem mate_unique {b : Bool} {i j k : I u} (h : paired b i j) (h' : paired b i k) :
    j = k := Fin.ext (Nat.add_left_cancel (h.2.trans h'.2.symm))

theorem side_unique {a b : Bool} {i j : I u} (h : paired a i j) (h' : paired b i j) :
    a = b := by
  have := Nat.add_left_cancel (h.2.symm.trans h'.2)
  cases a <;> cases b <;> simp_all

theorem exposed_free (b : Bool) (j : I u) : ¬paired b (exposed u b) j := by
  rintro ⟨hne,he⟩
  apply hne
  apply Fin.ext
  cases b <;> simp [exposed] at he ⊢ <;> omega

theorem has_mate {b : Bool} {i : I u} (h : i ≠ exposed u b) : ∃ j, paired b i j := by
  cases b
  · have hi : i.val ≠ u := fun hi => h (Fin.ext hi)
    exact ⟨⟨2*u-i.val,by omega⟩,fun he => hi (by have := congrArg Fin.val he; dsimp at this; omega),
      by simp only [Bool.toNat_false]; omega⟩
  · have hi : i.val ≠ 0 := fun hi => h (Fin.ext hi)
    exact ⟨⟨2*u+1-i.val,by omega⟩,fun he => by have := congrArg Fin.val he; dsimp at this; omega,
      by simp only [Bool.toNat_true]; omega⟩

def relation : V u → V u → Prop
  | mid, hub _ => True
  | hub _, mid => True
  | hub b, tip c _ => b = c
  | tip c _, hub b => b = c
  | tip b i, tip c j => (b = c ∧ paired b i j) ∨ (b ≠ c ∧ i = j)
  | _, _ => False

def graph (u : ℕ) : SimpleGraph (V u) where
  Adj := relation
  symm.symm := by
    intro x y
    cases x <;> cases y <;> simp only [relation] <;> try exact id
    rintro (⟨rfl,h⟩|⟨h,rfl⟩)
    · exact Or.inl ⟨rfl,paired_flip h⟩
    · exact Or.inr ⟨h.symm,rfl⟩
  loopless.irrefl := by
    intro x
    cases x <;> simp [relation,paired]

theorem free (u : ℕ) : Free (graph u) := by
  have hm {b : Bool} {i j k : I u} (h : paired b i k) (h' : paired b j k) : i = j :=
    mate_unique (paired_flip h) (paired_flip h')
  have hs {a b : Bool} {i j : I u} (h : paired a i j) (h' : paired b j i) : a = b :=
    side_unique h (paired_flip h')
  intro x y a b
  cases x <;> cases y <;> cases a <;> cases b <;>
    simp only [graph,relation,ne_eq,hub.injEq,tip.injEq,reduceCtorEq,
      not_false_eq_true,not_true_eq_false,false_implies,true_implies] <;>
    grind [mate_unique,cases Bool]

theorem paths (u : ℕ) (x y : V u) (hne : x ≠ y) (ha : ¬(graph u).Adj x y) :
    Three (graph u) x y := by
  have from_mid (b : Bool) (i : I u) : Three (graph u) mid (tip b i) :=
    ⟨hub (!b),tip (!b) i,trivial,rfl,Or.inr ⟨by cases b <;> decide,rfl⟩⟩
  have from_hub (b c : Bool) (i : I u) : Three (graph u) (hub b) (tip c i) :=
    ⟨mid,hub c,trivial,trivial,rfl⟩
  have matched (b : Bool) (i j : I u) (hi : i ≠ exposed u b) :
      Three (graph u) (tip b i) (tip b j) := by
    obtain ⟨k,hk⟩ := has_mate hi
    exact ⟨tip b k,hub b,Or.inl ⟨rfl,hk⟩,rfl,rfl⟩
  cases x with
  | mid =>
    cases y with
    | mid => exact (hne rfl).elim
    | hub _ => exact (ha trivial).elim
    | tip b i => exact from_mid b i
  | hub b =>
    cases y with
    | mid => exact (ha trivial).elim
    | hub c =>
      have h : b ≠ c := fun e => hne (e ▸ rfl)
      exact ⟨tip b (exposed u b),tip c (exposed u b),rfl,Or.inr ⟨h,rfl⟩,rfl⟩
    | tip c j => exact from_hub b c j
  | tip b i =>
    cases y with
    | mid => exact (from_mid b i).symm
    | hub c => exact (from_hub c b i).symm
    | tip c j =>
      by_cases he : b = c
      · subst c
        by_cases hi : i = exposed u b
        · exact (matched b j i (fun hj => hne (by rw [hi,hj]))).symm
        · exact matched b i j hi
      · exact ⟨tip c i,hub c,Or.inr ⟨he,rfl⟩,rfl,rfl⟩

theorem mid_root (u : ℕ) : Rooted (graph u) mid := by
  refine ⟨free u,paths u,?_⟩
  rintro (_|b|⟨b,i⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl trivial)
  · exact Or.inr (Or.inr ⟨hub b,trivial,rfl⟩)

theorem hub_root (u : ℕ) (b : Bool) : Rooted (graph u) (hub b) := by
  refine ⟨free u,paths u,?_⟩
  intro x
  cases x with
  | mid => exact Or.inr (Or.inl trivial)
  | hub _ => exact Or.inr (Or.inr ⟨mid,trivial,trivial⟩)
  | tip c i =>
    by_cases h : b = c
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨tip b i,rfl,Or.inr ⟨h,rfl⟩⟩)

theorem hub_bare (u : ℕ) (b : Bool) : Bare (graph u) mid (hub b) := by
  refine ⟨trivial,?_⟩
  intro x
  cases x <;> simp [graph,relation]

theorem tip_bare (u : ℕ) (b : Bool) :
    Bare (graph u) (hub b) (tip b (exposed u b)) := by
  refine ⟨rfl,?_⟩
  intro x
  cases x <;> simp [graph,relation,exposed_free]
  grind

private theorem match_count (b : Bool) (i : I u) :
    (∑ j, bit (paired b i j)) + bit (i = exposed u b) = 1 := by
  by_cases hi : i = exposed u b
  · simp [hi,exposed_free]
  obtain ⟨j,hj⟩ := has_mate hi
  have he : univ.filter (paired b i) = ({j} : Finset (I u)) := by
    ext k
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun hk => mate_unique hk hj,fun h => h ▸ hj⟩
  rw [bit_sum,he,card_singleton]
  simp [hi]

private theorem count_one (i : I u) : ∑ j, bit (i = j) = 1 := by
  rw [bit_sum]
  convert card_singleton i using 2
  ext
  simp [eq_comm]

def degreeAt (v : V u) := ∑ w, bit ((graph u).Adj v w)

theorem degrees (u : ℕ) (b : Bool) :
    degreeAt (hub b : V u) + (∑ i, degreeAt (tip b i : V u)) = 8*u+4 := by
  have hh : degreeAt (hub b : V u) = 2*u+2 := by
    unfold degreeAt
    rw [sumV,Fintype.sum_bool]
    cases b <;> simp [graph,relation,I] <;> omega
  have ht (i : I u) : degreeAt (tip b i) + bit (i = exposed u b) = 3 := by
    have hm := match_count b i
    unfold degreeAt
    rw [sumV,Fintype.sum_bool]
    cases b <;> simp [graph,relation,count_one] <;> omega
  have he : ∑ i, bit (i = exposed u b) = 1 := by
    simp_rw [eq_comm (b := exposed u b)]
    exact count_one _
  have hsum := sum_congr (s₁ := univ) rfl (fun i _ => ht i)
  rw [sum_add_distrib,he,sum_const,card_univ,smul_eq_mul] at hsum
  simp only [I,Fintype.card_fin] at hsum
  unfold I at *
  omega

theorem arcs_graph (u : ℕ) : arcs (graph u) = 16*u+10 := by
  change ∑ v : V u, degreeAt v = _
  have h : degreeAt (mid : V u) = 2 := by
    unfold degreeAt
    rw [sumV,Fintype.sum_bool]
    simp [graph,relation]
  rw [sumV,h,Fintype.sum_bool,degrees,degrees]
  omega

end
end C4Spectrum.Skeleton
