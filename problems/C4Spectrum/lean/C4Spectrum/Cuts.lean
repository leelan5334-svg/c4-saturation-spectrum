import C4Spectrum.Polarity
import C4Spectrum.Assembly

/-! Delete a matching from column zero to distinct other columns.
All pre-existing nonedges retain their three-edge paths. -/

namespace C4Spectrum.Polarity
open SimpleGraph Finset Lift
open scoped Classical
noncomputable section
variable {K D : Type} [Field K]

structure Cuts (K D : Type) [Field K] where
  b : D ↪ K
  u : D ↪ K
  nz : ∀ i, b i ≠ 0

namespace Cuts

variable (c : Cuts K D)
abbrev left (i : D) : Pt K := aff 0 (c.u i)
abbrev right (i : D) : Pt K := aff (c.b i) (-c.u i)
def cut (x y : Pt K) := ∃ i, x = c.left i ∧ y = c.right i
def old : SimpleGraph (Pt K) where
  Adj x y := (graph K).Adj x y ∧ ¬c.cut x y ∧ ¬c.cut y x
  symm.symm _ _ h := ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless.irrefl _ h := h.1.ne rfl

theorem below : c.old ≤ graph K := by
  rw [le_iff_adj]
  exact fun _ _ h => h.1

theorem old_free : Free c.old := by
  intro x y a b hxy h₁ h₂ h₃ h₄
  exact free K hxy h₁.1 h₂.1 h₃.1 h₄.1

theorem link (i : D) : (graph K).Adj (c.left i) (c.right i) := by
  refine ⟨by simp [left,right,aff,Ne.symm (c.nz i)],?_⟩
  change c.u i + -c.u i = 0*c.b i
  ring

theorem zp (b : K) : c.old.Adj z (pole b) := by
  simp [old,graph,inc,z,pole,cut,left,right,aff]

theorem pa (b v : K) : c.old.Adj (pole b) (aff b v) := by
  simp [old,graph,inc,pole,cut,left,right,aff]

theorem keep {a u b v : K} (h : (graph K).Adj (aff a u) (aff b v))
    (h₁ : ∀ i, a = 0 → u = c.u i → b ≠ c.b i)
    (h₂ : ∀ i, b = 0 → v = c.u i → a ≠ c.b i) :
    c.old.Adj (aff a u) (aff b v) := by
  refine ⟨h,?_,?_⟩
  · rintro ⟨i,he,hf⟩
    simp only [left,right,aff,Option.some.injEq,Sum.inr.injEq,Prod.mk.injEq] at he hf
    exact h₁ i he.1 he.2 hf.1
  · rintro ⟨i,he,hf⟩
    simp only [left,right,aff,Option.some.injEq,Sum.inr.injEq,Prod.mk.injEq] at he hf
    exact h₂ i he.1 he.2 hf.1

theorem keep_diff {a b u v : K} (hab : a ≠ b) (he : u+v = a*b)
    (h₁ : ∀ i, a = 0 → u = c.u i → b ≠ c.b i)
    (h₂ : ∀ i, b = 0 → v = c.u i → a ≠ c.b i) :
    c.old.Adj (aff a u) (aff b v) :=
  c.keep ⟨by simp [aff,hab],he⟩ h₁ h₂

theorem inside {a u v : K} (hne : u ≠ v) (he : u+v = a*a) :
    c.old.Adj (aff a u) (aff a v) := by
  apply c.keep ⟨by simp [aff,hne],he⟩ <;>
    exact fun i ha _ e => c.nz i (e.symm.trans ha)

theorem keep_slot {a : K} (ha : ∀ i, c.b i ≠ a) (v : K) {x}
    (hx : (graph K).Adj (aff a v) x) (ha₀ : a ≠ 0) :
    c.old.Adj (aff a v) x := by
  refine ⟨hx,?_,?_⟩
  · rintro ⟨i,he,_⟩
    simp [left,aff,ha₀] at he
  · rintro ⟨i,_,he⟩
    simp [right,aff,Ne.symm (ha i)] at he

variable [Fintype D] [Fintype K]
omit [Fintype K] in
theorem count_cut (x y : Pt K) :
    (∑ i, bit (x = c.left i ∧ y = c.right i)) = bit (c.cut x y) := by
  rw [bit_sum]
  by_cases he : c.cut x y
  · rw [show bit (c.cut x y) = 1 by simp [bit,he]]
    obtain ⟨i,rfl,rfl⟩ := he
    have heq : univ.filter (fun j => c.left i = c.left j ∧ c.right i = c.right j) = {i} := by
      ext j
      simp [left,right,aff,EmbeddingLike.apply_eq_iff_eq,eq_comm]
    rw [heq,card_singleton]
  · have heq : univ.filter (fun j => x = c.left j ∧ y = c.right j) = ∅ := by
      ext j
      simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      exact fun hh => he ⟨j,hh⟩
    rw [heq]
    simp [bit,he]

theorem old_size : Nat.card c.old.edgeSet + Fintype.card D =
    Fintype.card K * (Fintype.card K + 1)^2 / 2 := by
  have part (x y : Pt K) : bit (c.old.Adj x y) + bit (c.cut x y) + bit (c.cut y x) =
      bit ((graph K).Adj x y) := by
    by_cases he : c.cut x y
    · obtain ⟨i,rfl,rfl⟩ := he
      have hn : ¬c.cut (c.right i) (c.left i) := by
        rintro ⟨j,hh,_⟩
        simp [left,right,aff,c.nz i] at hh
      have yes : c.cut (c.left i) (c.right i) := ⟨i,rfl,rfl⟩
      simp [old,yes,hn,c.link i]
    · by_cases hf : c.cut y x
      · have h : (graph K).Adj x y := by
          obtain ⟨i,rfl,rfl⟩ := hf
          exact (c.link i).symm
        simp [old,hf,he,h]
      · simp [old,hf,he]
  have total : ∑ x, ∑ y, bit (c.cut x y) = Fintype.card D := by
    simp_rw [← c.count_cut]
    have hs (i : D) : (∑ x, ∑ y, bit (x = c.left i ∧ y = c.right i)) = 1 := by
      rw [← Fintype.sum_prod_type' (fun x y => bit (x = c.left i ∧ y = c.right i)),bit_sum]
      have he : univ.filter (fun a : Pt K × Pt K => a.1 = c.left i ∧ a.2 = c.right i) =
          {(c.left i,c.right i)} := by ext ⟨x,y⟩; simp
      rw [he,card_singleton]
    simp_rw [show ∀ x, (∑ y, ∑ i, bit (x = c.left i ∧ y = c.right i)) =
      ∑ i, ∑ y, bit (x = c.left i ∧ y = c.right i) from fun _ => sum_comm]
    rw [sum_comm]
    simp only [hs,sum_const,card_univ,smul_eq_mul,mul_one]
  have rev : ∑ x, ∑ y, bit (c.cut y x) = Fintype.card D := by rw [sum_comm,total]
  have eq := sum_congr (s₁ := univ) rfl fun x _ =>
    sum_congr (s₁ := univ) rfl fun y _ => part x y
  simp only [sum_add_distrib,total,rev] at eq
  change arcs c.old + _ + _ = arcs (graph K) at eq
  rw [arcs_eq,arcs_eq,size] at eq
  omega

def good : Finset K := univ \ insert 0 (univ.image c.b)

theorem good_props {a : K} (h : a ∈ c.good) : a ≠ 0 ∧ ∀ i, c.b i ≠ a := by
  simpa [good] using h

theorem many (hq : 2*Fintype.card D+9 ≤ Fintype.card K) :
    Fintype.card K + 7 ≤ 2*c.good.card := by
  have h₁ := card_image_le (s := univ) (f := c.b)
  have h₂ := card_insert_le 0 (univ.image c.b)
  unfold good
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  rw [card_univ] at h₁
  omega

theorem survive (hq : 2*Fintype.card D+9 ≤ Fintype.card K)
    (x y : Pt K) (hne : x ≠ y) (hn : ¬(graph K).Adj x y) : Three c.old x y := by
  have hc := c.many hq
  have ha (b v : K) : Three c.old z (aff b v) := by
    obtain ⟨a,ham,hab⟩ : ∃ a ∈ c.good, a ≠ b := by
      by_contra! hall
      have hl : c.good.card ≤ 1 := card_le_one.mpr (fun i hi j hj => (hall i hi).trans (hall j hj).symm)
      omega
    obtain ⟨h₀,hout⟩ := c.good_props ham
    exact ⟨pole a,aff a (a*b-v),c.zp _,c.pa _ _,
      c.keep_diff hab (by ring) (fun _ h => (h₀ h).elim) (fun i _ _ => Ne.symm (hout i))⟩
  have hp (a b : K) (hab : a ≠ b) : Three c.old (pole a) (pole b) := by
    obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card
      (show (univ.image c.u).card < (univ : Finset K).card by
        rw [card_image_of_injective _ c.u.injective,card_univ,card_univ]; omega)
    have hnu (i : D) : u ≠ c.u i := fun e => hu (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
    by_cases hb : b = 0
    · exact ⟨aff a (a*b-u),aff b u,c.pa _ _,
        c.keep_diff hab (by ring) (fun _ h => (hab (h.trans hb.symm)).elim)
          (fun i _ he => (hnu i he).elim),(c.pa _ _).symm⟩
    · exact ⟨aff a u,aff b (a*b-u),c.pa _ _,
        c.keep_diff hab (by ring) (fun i _ he => (hnu i he).elim)
          (fun _ h => (hb h).elim),(c.pa _ _).symm⟩
  have hpa (a b v : K) : Three c.old (pole a) (aff b v) :=
    ⟨z,pole b,(c.zp _).symm,c.zp _,c.pa _ _⟩
  rcases x with _|a|⟨a,u⟩ <;> rcases y with _|b|⟨b,v⟩
  · exact (hne rfl).elim
  · exact (hn (c.below (c.zp _))).elim
  · exact ha b v
  · exact (hn (c.below (c.zp _).symm)).elim
  · exact hp _ _ (fun e => hne (congrArg pole e))
  · exact hpa a b v
  · exact (ha a u).symm
  · exact (hpa b a u).symm
  · have h : a*b-u-v ≠ 0 := fun e => hn ⟨hne,show u+v = a*b by linear_combination -e⟩
    obtain ⟨j,hj,k,hk,hja,hkb,hjk,he⟩ := path_columns hc a b _ h
    obtain ⟨h₁,h₂⟩ := c.good_props hj
    obtain ⟨h₃,h₄⟩ := c.good_props hk
    refine ⟨aff j (a*j-u),aff k (b*k-v),?_,?_,?_⟩
    · exact c.keep_diff hja.symm (by ring) (fun i _ _ => Ne.symm (h₂ i)) (fun _ e => (h₁ e).elim)
    · exact c.keep_diff hjk (by linear_combination -he)
        (fun _ e => (h₁ e).elim) (fun _ e => (h₃ e).elim)
    · exact c.keep_diff hkb (by ring) (fun _ e => (h₃ e).elim) (fun i _ _ => Ne.symm (h₄ i))

end Cuts
end
end C4Spectrum.Polarity
