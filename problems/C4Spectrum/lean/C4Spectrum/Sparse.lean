import C4Spectrum.Field
import Mathlib.Combinatorics.Pigeonhole

/-! A finite counting argument for a smaller set of complete columns.
No assumption on prime gaps is needed beyond Bertrand's postulate. -/

namespace C4Spectrum.Sparse
open Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K]

abbrev Paint (K : Type) := K → Fin 4

def bad (T : Finset K) (a b h : K) (i : Fin 4) : Finset (Paint K) :=
  univ.filter fun χ => h ≠ 0 ∧ ∀ c ∈ T, ∀ d ∈ T,
    c ≠ a → d ≠ b → c ≠ d → (c-b)*(d-a) = h → χ c = i → χ d ≠ i

theorem bad_mem {T : Finset K} {a b h : K} {i : Fin 4} {χ : Paint K} :
    χ ∈ bad T a b h i ↔ h ≠ 0 ∧ ∀ c ∈ T, ∀ d ∈ T,
      c ≠ a → d ≠ b → c ≠ d → (c-b)*(d-a) = h → χ c = i → χ d ≠ i := by
  simp only [bad,mem_filter,mem_univ,true_and]

/-- Expose one admissible pair of columns. Of the sixteen assignments
of their colours, at least one provides a witness in the chosen colour. -/
theorem expose (T : Finset K) (a b h : K) (i : Fin 4) {c d : K}
    (hc : c ∈ T) (hd : d ∈ T) (hca : c ≠ a) (hdb : d ≠ b) (hne : c ≠ d)
    (he : (c-b)*(d-a) = h) :
    16*(bad T a b h i).card ≤ 15*(bad ((T.erase c).erase d) a b h i).card := by
  let U := (T.erase c).erase d
  let A := bad T a b h i
  let B := bad U a b h i
  have sub : U ⊆ T := (erase_subset _ _).trans (erase_subset _ _)
  have small : A ⊆ B := by
    intro χ hχ
    obtain ⟨hn,hw⟩ := bad_mem.mp hχ
    exact bad_mem.mpr ⟨hn,fun x hx y hy => hw _ (sub hx) _ (sub hy)⟩
  let reset := fun (χ : Paint K) (x : K) => if x = c ∨ x = d then i else χ x
  have unchanged (χ : Paint K) {x : K} (hx : x ∈ U) : reset χ x = χ x := by
    simp only [U,mem_erase] at hx
    simp [reset,hx.1,hx.2.1]
  let f := fun χ : Paint K => (reset χ,χ c,χ d)
  have hi : Function.Injective f := by
    intro χ ψ hf
    obtain ⟨heq,h₁,h₂⟩ : reset χ = reset ψ ∧ χ c = ψ c ∧ χ d = ψ d := by
      simpa only [f,Prod.mk.injEq] using hf
    funext x
    by_cases hx : x = c ∨ x = d
    · rcases hx with rfl|rfl <;> assumption
    · simpa only [reset,ite_eq_right hx] using congrFun heq x
  have hh : B.card ≤ ((B \ A) ×ˢ (univ : Finset (Fin 4 × Fin 4))).card := by
    apply card_le_card_of_injOn f _ hi.injOn
    intro χ hχ
    obtain ⟨hn,hw⟩ := bad_mem.mp hχ
    refine mem_product.mpr ⟨mem_sdiff.mpr ⟨bad_mem.mpr ⟨hn,?_⟩,?_⟩,mem_univ _⟩
    · intro x hx y hy hxa hyb hxy heq
      change reset χ x = i → reset χ y ≠ i
      rw [unchanged χ hx,unchanged χ hy]
      exact hw x hx y hy hxa hyb hxy heq
    · intro h'
      exact (bad_mem.mp h').2 c hc d hd hca hdb hne he
        (by simp [f,reset]) (by simp [f,reset])
  simp only [card_product,card_univ,Fintype.card_prod,Fintype.card_fin] at hh
  have := card_sdiff_add_card_eq_card small
  change 16*A.card ≤ 15*B.card
  omega

/-- The bound is uniform in the two endpoint columns and the right side. -/
theorem decay (T : Finset K) (a b h : K) (i : Fin 4) (j : ℕ)
    (ht : Fintype.card K + 7 + 4*j ≤ 2*T.card) :
    16^j*(bad T a b h i).card ≤ 15^j*Fintype.card (Paint K) := by
  induction j generalizing T with
  | zero => simpa using card_le_univ (bad T a b h i)
  | succ j ih =>
    by_cases hh : h = 0
    · simp [bad,hh]
    obtain ⟨c,hc,d,hd,hca,hdb,hne,he⟩ :=
      path_columns (show Fintype.card K+7 ≤ 2*T.card by omega) a b h hh
    let U := (T.erase c).erase d
    have hu : Fintype.card K + 7 + 4*j ≤ 2*U.card := by
      have h₁ := card_erase_add_one hc
      have h₂ := card_erase_add_one (mem_erase.mpr ⟨hne.symm,hd⟩)
      unfold U
      omega
    calc
      _ = 16^j*(16*(bad T a b h i).card) := by rw [pow_succ,mul_assoc]
      _ ≤ 16^j*(15*(bad U a b h i).card) :=
        Nat.mul_le_mul_left _ (expose T a b h i hc hd hca hdb hne he)
      _ = 15*(16^j*(bad U a b h i).card) := by ring
      _ ≤ 15*(15^j*Fintype.card (Paint K)) := Nat.mul_le_mul_left _ (ih U hu)
      _ = _ := by ring

private theorem growth (l : ℕ) (hl : 64 ≤ l) : 4*(256*l)^3 < 2^l := by
  induction l,hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have h := Nat.pow_le_pow_left (show 4*(l+1) ≤ 5*l by omega) 3
    rw [pow_succ 2]
    nlinarith only [ih,h,Nat.zero_le (l^3)]

theorem union_bound {p : ℕ} (hp : 65537 ≤ p) :
    4*p^3 * 15^(16*(p/128)) < 16^(16*(p/128)) := by
  let l := p/128
  have hl : 64 ≤ l := by unfold l; omega
  have h : 4*p^3 < 2^l := by
    apply lt_of_le_of_lt _ (growth l hl)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold l; omega) _)
  rw [pow_mul 15,pow_mul 16]
  calc
    _ < 2^l * (15^16)^l := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = (2*15^16)^l := (mul_pow _ _ _).symm
    _ ≤ (16^16)^l := Nat.pow_le_pow_left (by norm_num) _

/-- Colour the available columns in four colours so that each colour class
simultaneously supplies path witnesses for every possible pair of endpoints. -/
theorem paint (T : Finset K) (hp : 65537 ≤ Fintype.card K)
    (ht : Fintype.card K ≤ T.card + 16) :
    ∃ χ : Paint K, ∀ i : Fin 4, Covers (T.filter fun x => χ x = i) := by
  let p := Fintype.card K
  let j := 16*(p/128)
  let Z := K × K × K × Fin 4
  let fail := fun z : Z => bad T z.1 z.2.1 z.2.2.1 z.2.2.2
  let Ω := Fintype.card (Paint K)
  have hΩ : 0 < Ω := Fintype.card_pos
  have ht' : Fintype.card K + 7 + 4*j ≤ 2*T.card := by unfold j p; omega
  have hz : Fintype.card Z = 4*p^3 := by
    simp only [Z,p,Fintype.card_prod,Fintype.card_fin]
    ring
  have good : ∃ χ : Paint K, ∀ z, χ ∉ fail z := by
    by_contra! hf
    have sub : (univ : Finset (Paint K)) ⊆ univ.biUnion fail := by
      intro χ _
      obtain ⟨z,hz'⟩ := hf χ
      exact mem_biUnion.mpr ⟨z,mem_univ _,hz'⟩
    have hu : Ω ≤ ∑ z, (fail z).card := by
      simpa only [card_univ] using (card_le_card sub).trans card_biUnion_le
    have hlt : 4*p^3*15^j < 16^j := union_bound hp
    apply (Nat.mul_lt_mul_of_pos_right hlt hΩ).not_ge
    calc
      16^j*Ω ≤ 16^j*(∑ z, (fail z).card) := Nat.mul_le_mul_left _ hu
      _ = ∑ z, 16^j*(fail z).card := mul_sum _ _ _
      _ ≤ ∑ _z : Z, 15^j*Ω := sum_le_sum fun z _ => decay T _ _ _ _ _ ht'
      _ = _ := by rw [sum_const,card_univ,hz,smul_eq_mul]; ring
  obtain ⟨χ,hχ⟩ := good
  refine ⟨χ,fun i a b h hn => ?_⟩
  by_contra hw
  apply hχ (a,b,h,i)
  refine bad_mem.mpr ⟨hn,?_⟩
  intro c hc d hd hca hdb hne he hc' hd'
  exact hw ⟨c,mem_filter.mpr ⟨hc,hc'⟩,d,mem_filter.mpr ⟨hd,hd'⟩,hca,hdb,hne,he⟩

/-- At most a quarter of all columns suffice, even avoiding a prescribed
set of sixteen columns. -/
theorem small_cover (T : Finset K) (hp : 65537 ≤ Fintype.card K)
    (ht : Fintype.card K ≤ T.card + 16) :
    ∃ F ⊆ T, F.card ≤ Fintype.card K / 4 ∧ Covers F := by
  obtain ⟨χ,hχ⟩ := paint T hp ht
  have hlt : T.card < (univ : Finset (Fin 4)).card * (Fintype.card K/4 + 1) := by
    rw [card_univ,Fintype.card_fin]
    have := card_le_univ T
    omega
  obtain ⟨i,_,hi⟩ := exists_card_fiber_lt_of_card_lt_mul (f := χ) hlt
  exact ⟨_,filter_subset _ _,Nat.le_of_lt_succ hi,hχ i⟩

end
end C4Spectrum.Sparse
