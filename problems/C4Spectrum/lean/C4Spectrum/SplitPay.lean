import C4Spectrum.SplitPaths

/-! Charge two units for each internal edge and for each
pole incidence after the first. Possible shortage at one isolated
vertex is recovered at a neighbour of the centre. -/
namespace C4Spectrum.Replace.Floor
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {I K : Type} {H : SimpleGraph I} {B : I → K → Prop} {x y z c : I} {a b : K}

def rank (H : SimpleGraph I) (c x : I) : ℕ :=
  if x = c then 0 else if H.Adj x c then 1 else 2

def fee (H : SimpleGraph I) (c x y : I) : ℕ :=
  if H.Adj x y then
    if rank H c y < rank H c x then 2 else if rank H c x < rank H c y then 0 else 1
  else 0

theorem opposite (H : SimpleGraph I) (c x y : I) :
    fee H c x y + fee H c y x = bit (H.Adj x y) + bit (H.Adj y x) := by
  simp only [fee,bit,H.adj_comm y x]
  split_ifs <;> omega

theorem from_centre (he : H.Adj x c) : fee H c x c = 2 := by
  simp [fee,he,rank,he.ne]

theorem into_outer (hx : x ≠ c) (ho : ¬H.Adj x c) (he : H.Adj x y)
    (hy : H.Adj y c) : fee H c x y = 2 := by
  simp [fee,he,rank,hx,ho,hy.ne,hy]

theorem side (hx : x ≠ c) (hy : y ≠ c) (hl : H.Adj x c ↔ H.Adj y c)
    (he : H.Adj x y) : fee H c x y = 1 := by
  simp [fee,rank,hx,hy,hl,he]

variable [Fintype I]
def red (H : SimpleGraph I) (c x : I) := ∑ y, fee H c x y

theorem reds (H : SimpleGraph I) (c : I) : ∑ x, red H c x = 2*Nat.card H.edgeSet := by
  have hs := sum_congr (s₁ := univ) rfl fun x _ =>
    sum_congr (s₁ := univ) rfl fun y _ => opposite H c x y
  simp only [sum_add_distrib] at hs
  have swap (f : I → I → ℕ) : (∑ x, ∑ y, f y x) = ∑ x, ∑ y, f x y := sum_comm
  rw [swap (fee H c),swap (fun x y => bit (H.Adj x y))] at hs
  unfold red
  rw [← arcs_eq]
  unfold arcs
  omega

theorem red_one (H : SimpleGraph I) (c x y : I) : fee H c x y ≤ red H c x :=
  single_le_sum (f := fee H c x) (fun _ _ => Nat.zero_le _) (mem_univ _)

theorem red_two (H : SimpleGraph I) (c x : I) (hn : y ≠ z) :
    fee H c x y + fee H c x z ≤ red H c x := by
  rw [← sum_pair hn]
  exact sum_le_sum_of_subset (subset_univ _)

def toll (B : I → K → Prop) (c x : I) (a : K) :=
  if B c a then (if x = c then 0 else 2*bit (B x a))
  else (if 2 ≤ load B a then bit (B x a) else 0)

theorem double (hc : B c a) (hx : B x a) (hn : x ≠ c) : toll B c x a = 2 := by
  simp [toll,hc,hn,bit,hx]

theorem twice_seen (hx : B x a) (hy : B y a) (hn : x ≠ y) : 2 ≤ load B a := by
  have ht : bit (B x a)+bit (B y a) ≤ load B a := by
    rw [← sum_pair hn (f := fun i => bit (B i a))]
    exact sum_le_sum_of_subset (subset_univ _)
  simpa [bit,hx,hy] using ht

theorem positive (h : ∃ x, B x a) : 1 ≤ load B a := by
  obtain ⟨i,hi⟩ := h
  have ht : bit (B i a) ≤ load B a :=
    single_le_sum (f := fun i => bit (B i a)) (fun _ _ => Nat.zero_le _) (mem_univ _)
  simpa [bit,hi] using ht

theorem toll_bound (c : I) (h : ∃ x, B x a) : (∑ i, toll B c i a) + 2 ≤ 2*load B a := by
  by_cases hc : B c a
  · have e (i : I) : toll B c i a + 2*bit (i = c) = 2*bit (B i a) := by
      by_cases hi : i = c <;> simp [toll,hc,hi,bit]
    have he := sum_congr (s₁ := univ) rfl fun i _ => e i
    have ht : ∑ i, bit (i = c) = 1 := by
      rw [bit_sum,show univ.filter (fun i => i=c) = {c} by ext; simp,card_singleton]
    rw [sum_add_distrib,← mul_sum,ht,mul_one,← mul_sum] at he
    exact he.le
  · have h₁ := positive h
    by_cases hl : 2 ≤ load B a
    · simp only [toll,ite_eq_right hc,ite_eq_left hl]
      change load B a+2 ≤ _
      omega
    · simp only [toll,ite_eq_right hc,ite_eq_right hl,sum_const_zero,zero_add]
      omega

variable [Fintype K]
def blue (B : I → K → Prop) (c x : I) := ∑ a, toll B c x a
def pay (H : SimpleGraph I) (B : I → K → Prop) (c x : I) := red H c x + blue B c x

theorem blue_one (B : I → K → Prop) (c x : I) (a : K) : toll B c x a ≤ blue B c x :=
  single_le_sum (f := toll B c x) (fun _ _ => Nat.zero_le _) (mem_univ _)

theorem blue_two (B : I → K → Prop) (c x : I) (hn : a ≠ b) :
    toll B c x a + toll B c x b ≤ blue B c x := by
  rw [← sum_pair hn]
  exact sum_le_sum_of_subset (subset_univ _)

theorem budget (H : SimpleGraph I) (c : I) (h : ∀ a, ∃ i, B i a) :
    (∑ i, pay H B c i) + 2*Fintype.card K ≤ 2*Nat.card H.edgeSet + 2*wires B := by
  have ht := sum_le_sum (s := univ) fun a _ => toll_bound c (h a)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_comm _ 2,← mul_sum] at ht
  change (∑ a, ∑ i, toll B c i a) + _ ≤ 2*wires B at ht
  simp only [pay,blue,sum_add_distrib,reds]
  rw [sum_comm (f := fun i a => toll B c i a)]
  omega

end
end C4Spectrum.Replace.Floor
