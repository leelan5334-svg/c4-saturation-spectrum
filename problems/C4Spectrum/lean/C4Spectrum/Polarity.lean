import C4Spectrum.Count

/-! Coordinates for the full orthogonal polarity graph, in both characteristics.
The relation inc includes the loops. Two different polar lines have one
point in common. This gives distance, saturation and triangle-free edges. -/

namespace C4Spectrum.Polarity
open SimpleGraph Finset
open scoped Classical
noncomputable section

abbrev Pt (K : Type) := Option (K ⊕ K × K)
variable {K : Type} [Field K]

abbrev z : Pt K := none
abbrev pole (a : K) : Pt K := some (.inl a)
abbrev aff (a u : K) : Pt K := some (.inr (a,u))

def inc : Pt K → Pt K → Prop
  | none, none => True
  | none, some (.inl _) => True
  | some (.inl _), none => True
  | some (.inl a), some (.inr y) => y.1 = a
  | some (.inr x), some (.inl b) => x.1 = b
  | some (.inr x), some (.inr y) => x.2 + y.2 = x.1*y.1
  | _, _ => False

theorem flip (x y : Pt K) : inc x y ↔ inc y x := by
  rcases x with _|a|⟨a,u⟩ <;> rcases y with _|b|⟨b,v⟩ <;>
    simp only [inc]
  rw [add_comm,mul_comm]

def graph (K : Type) [Field K] : SimpleGraph (Pt K) where
  Adj x y := x ≠ y ∧ inc x y
  symm.symm x y h := ⟨h.1.symm, (flip x y).mp h.2⟩
  loopless.irrefl _ h := h.1 rfl

theorem meets {x y : Pt K} (h : x ≠ y) : ∃! u, inc x u ∧ inc y u := by
  have hz (a : K) : ∃! v : Pt K, inc z v ∧ inc (pole a) v := by
    refine ⟨z,⟨trivial,trivial⟩,?_⟩
    rintro (_|b|p) ht <;> simp [z,inc] at *
  have hw (a u : K) : ∃! v : Pt K, inc z v ∧ inc (aff a u) v := by
    refine ⟨pole a,⟨trivial,rfl⟩,?_⟩
    rintro (_|b|p) ht <;> simp [z,pole,inc] at *
    exact ht.symm
  have hp (a b v : K) : ∃! w : Pt K, inc (pole a) w ∧ inc (aff b v) w := by
    refine ⟨aff a (b*a-v),⟨rfl,?_⟩,?_⟩
    · change v + (b*a-v) = b*a
      ring
    · rintro (_|c|⟨c,w⟩) ht <;> simp [aff,inc] at ht ⊢
      obtain ⟨rfl,he⟩ := ht
      exact ⟨rfl,by linear_combination he⟩
  rcases x with _|a|⟨a,u⟩ <;> rcases y with _|b|⟨b,v⟩
  · exact (h rfl).elim
  · exact hz b
  · exact hw b v
  · simpa only [and_comm] using hz a
  · have hab : a ≠ b := fun e => h (congrArg pole e)
    refine ⟨z,⟨trivial,trivial⟩,?_⟩
    rintro (_|c|⟨c,w⟩) ht <;> simp [z,inc] at ht ⊢
    exact hab (ht.1.symm.trans ht.2)
  · exact hp a b v
  · simpa only [and_comm] using hw a u
  · simpa only [and_comm] using hp b a u
  · by_cases hab : a = b
    · subst b
      refine ⟨pole a,⟨rfl,rfl⟩,?_⟩
      rintro (_|c|⟨c,w⟩) ht <;> simp [pole,inc] at ht ⊢
      · exact ht.symm
      · exact (h (congrArg (aff a) (add_right_cancel (ht.1.trans ht.2.symm)))).elim
    · let d := (u-v)/(a-b)
      have he : d*(a-b) = u-v := div_mul_cancel₀ _ (sub_ne_zero.mpr hab)
      refine ⟨aff d (a*d-u),⟨?_,?_⟩,?_⟩
      · change u+(a*d-u) = a*d
        ring
      · change v+(a*d-u) = b*d
        linear_combination he
      · rintro (_|c|⟨c,w⟩) ht <;> simp [aff,inc] at ht ⊢
        · exact (hab (ht.1.trans ht.2.symm)).elim
        · have hc : c = d := by
            apply mul_right_cancel₀ (sub_ne_zero.mpr hab)
            linear_combination -ht.1 + ht.2 - he
          subst c
          exact ⟨rfl,by linear_combination ht.1⟩

theorem free (K : Type) [Field K] : Free (graph K) := by
  intro x y u v hxy hxu hyu hxv hyv
  exact (meets hxy).unique ⟨hxu.2,hyu.2⟩ ⟨hxv.2,hyv.2⟩

theorem close (x y : Pt K) :
    x = y ∨ (graph K).Adj x y ∨ ∃ w, (graph K).Adj x w ∧ (graph K).Adj w y := by
  by_cases he : x = y
  · exact Or.inl he
  by_cases ha : inc x y
  · exact Or.inr (Or.inl ⟨he,ha⟩)
  obtain ⟨w,⟨hw,hw'⟩,_⟩ := meets he
  exact Or.inr (Or.inr ⟨w,⟨by rintro rfl; exact ha ((flip _ _).mp hw'),hw⟩,
    ⟨by rintro rfl; exact ha hw,(flip _ _).mp hw'⟩⟩)

theorem absolute {x y w : Pt K} (hx : inc x x) (hy : (graph K).Adj x y)
    (hu : (graph K).Adj x w) (hv : (graph K).Adj y w) : False := by
  have e := (meets hy.1).unique ⟨hx,(flip _ _).mp hy.2⟩ ⟨hu.2,hv.2⟩
  exact hu.1 e

variable [Fintype K]

private theorem single {X : Type} [Fintype X] (x : X) : (∑ y, bit (y = x)) = 1 := by
  rw [bit_sum]
  have he : (univ.filter fun y => y = x) = {x} := by ext; simp
  rw [he,card_singleton]

theorem line_size (x : Pt K) : ∑ y, bit (inc x y) = Fintype.card K + 1 := by
  rcases x with _|a|⟨a,u⟩
  · simp [Fintype.sum_option,Fintype.sum_sum_type,inc,add_comm]
  · simp [Fintype.sum_option,Fintype.sum_sum_type,inc,Fintype.sum_prod_type,
      ← Finset.mul_sum,single,add_comm]
  · have ht : ∑ b, bit (a = b) = 1 := by simpa only [eq_comm] using single a
    have hs (b : K) : ∑ v, bit (u+v = a*b) = 1 := by
      simp only [← eq_sub_iff_add_eq',single]
    simp only [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_prod_type,inc,bit_false,
      ht,hs,sum_const,card_univ,smul_eq_mul,mul_one,zero_add,add_comm]

theorem loops : ∑ x : Pt K, bit (inc x x) = Fintype.card K + 1 := by
  have hd : (∑ a : K, ∑ u : K, bit (u+u = a*a)) = Fintype.card K := by
    by_cases h : (2:K) = 0
    · have e (a u : K) : (u+u = a*a) ↔ a = 0 := by
        simp [← two_mul,h,eq_comm]
      simp only [e,sum_const,card_univ,smul_eq_mul,← Finset.mul_sum,single,mul_one]
    · have e (a u : K) : (u+u = a*a) ↔ u = a*a/2 := by
        rw [eq_div_iff h,mul_two]
      simp [e,single]
  simp [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_prod_type,inc,hd,add_comm]

theorem order (K : Type) [Fintype K] : Fintype.card (Pt K) =
    Fintype.card K ^ 2 + Fintype.card K + 1 := by
  simp [Pt,pow_two,add_comm]

theorem size : Nat.card (graph K).edgeSet = Fintype.card K * (Fintype.card K + 1)^2 / 2 := by
  have he (x y : Pt K) : bit ((graph K).Adj x y) +
      (if y = x then bit (inc x x) else 0) = bit (inc x y) := by
    by_cases h : x = y
    · subst y
      simp
    · simp [graph,h,Ne.symm h]
  have hr (x : Pt K) : (∑ y, bit ((graph K).Adj x y)) + bit (inc x x) = Fintype.card K + 1 := by
    have hs := sum_congr (s₁ := univ) rfl (fun y _ => he x y)
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), line_size] at hs
    exact hs
  have ht := sum_congr (s₁ := univ) rfl (fun x _ => hr x)
  rw [sum_add_distrib,loops,sum_const,card_univ,order,smul_eq_mul] at ht
  change arcs (graph K) + _ = _ at ht
  rw [arcs_eq] at ht
  have heq : 2*Nat.card (graph K).edgeSet = Fintype.card K * (Fintype.card K + 1)^2 := by
    linear_combination ht
  omega

theorem rooted (hq : 3 ≤ Fintype.card K) (o : Pt K) : Rooted (graph K) o := by
  refine ⟨free K,?_,fun v => (close o v).imp_left Eq.symm⟩
  intro x y hxy hn
  obtain ⟨u,_,hu⟩ := meets hxy
  have hmany : 2 < (univ.filter (inc x)).card := by
    have h := line_size x
    rw [bit_sum] at h
    omega
  have hs : ¬univ.filter (inc x) ⊆ ({x,u} : Finset _) := by
    intro h
    have hc := card_le_card h
    have : (insert x {u} : Finset _).card ≤ 2 := card_le_two
    omega
  obtain ⟨w,hw,hnw⟩ := not_subset.mp hs
  simp only [mem_filter,mem_insert,mem_singleton,not_or] at hw hnw
  have hwx : (graph K).Adj x w := ⟨Ne.symm hnw.1,hw.2⟩
  rcases close w y with rfl|h|⟨a,ha,hb⟩
  · exact (hn hwx).elim
  · exact (hnw.2 (hu _ ⟨hw.2,h.symm.2⟩)).elim
  · exact ⟨w,a,hwx,ha,hb⟩

end
end C4Spectrum.Polarity
