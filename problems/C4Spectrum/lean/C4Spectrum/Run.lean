import C4Spectrum.SelectFrame
import Mathlib.FieldTheory.Finite.GaloisField

/-! Vary the column count. The elementary run starts around half the field,
and the four-colour variant around a quarter of the field. -/
namespace C4Spectrum
open Finset SimpleGraph Polarity Polarity.Frame
open scoped Classical
noncomputable section

def start (q : ℕ) : ℕ := (q+18)/2
def entry (q : ℕ) : ℤ := foot q (start q) 3 ((q-1)/2)
def narrow (q : ℕ) : ℤ := foot q (q/4+12) 8 (q/4)

variable {K : Type} [Field K] [Fintype K] {q n m s b t l : ℕ}

theorem prime_field (hp : IsPrimePow q) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = q := by
  obtain ⟨p,k,hprime,hk,rfl⟩ := (isPrimePow_nat_iff q).mp hp
  let _ : Fact p.Prime := ⟨hprime⟩
  let K := GaloisField p k
  let _ : Fintype K := Fintype.ofFinite K
  refine ⟨K,inferInstance,inferInstance,?_⟩
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card p k hk.ne'

theorem available_window (ha : Available K s b t) (hb : 0 < b*t)
    (hn : s*(Fintype.card K+1)+1 ≤ n)
    (hl : foot (Fintype.card K) s b t ≤ Q n m) (hu : Q n m ≤ peak (Fintype.card K) s)
    (h₁ : n = s*(Fintype.card K+1)+1 → Q n m ≤ peak (Fintype.card K) s - 2*(s:ℤ) + 1) :
    Realizes n m := by
  obtain ⟨f,rfl,rfl,rfl⟩ := ha
  by_cases he : n = f.C.card*(Fintype.card K+1)+1
  · exact first_deletion f hb hn hl (h₁ he)
  · exact column_window f (by unfold body; omega) hl hu

theorem chain_window (ha : ∀ u, l ≤ u → u ≤ s → Available K u b t)
    (step : ∀ u, l ≤ u → u < s → foot (Fintype.card K) (u+1) b t ≤ peak (Fintype.card K) u)
    (hb : 0 < b*t) (hs : l ≤ s) (hn : s*(Fintype.card K+1)+1 ≤ n)
    (hl : foot (Fintype.card K) l b t ≤ Q n m) (hu : Q n m ≤ peak (Fintype.card K) s)
    (h₁ : n = s*(Fintype.card K+1)+1 → Q n m ≤ peak (Fintype.card K) s - 2*(s:ℤ) + 1) :
    Realizes n m := by
  let A := (Icc l s).filter fun u => Q n m ≤ peak (Fintype.card K) u
  have hex : A.Nonempty := ⟨s,mem_filter.mpr ⟨mem_Icc.mpr ⟨hs,le_rfl⟩,hu⟩⟩
  let u := A.min' hex
  obtain ⟨hmem,hup⟩ := mem_filter.mp (min'_mem A hex)
  have hr : l ≤ u ∧ u ≤ s := mem_Icc.mp hmem
  have hn' : u*(Fintype.card K+1)+1 ≤ n :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hr.2) _).trans hn
  apply available_window (ha u hr.1 hr.2) hb hn' _ hup
  · intro he
    have h : u = s := by
      by_contra e
      have hlt := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hr.2 e)
        (show 0 < Fintype.card K+1 by omega)
      omega
    rw [h] at he ⊢
    exact h₁ he
  · by_cases e : u = l
    · rwa [e]
    have hh : u-1 ∉ A := fun h => (show u-1 < u by omega).not_ge (min'_le A _ h)
    have hd : peak (Fintype.card K) (u-1) < Q n m := lt_of_not_ge fun h =>
      hh (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h⟩)
    have he := step (u-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at he
    exact he.trans hd.le

theorem plain_join {u : ℕ} (hq : 17 ≤ q) (hl : start q ≤ u) :
    foot q (u+1) 3 ((q-1)/2) ≤ peak q u := by
  have ht : (q:ℤ)-2 ≤ 2*(((q-1)/2:ℕ):ℤ) := by omega
  have hu : (17:ℤ) ≤ u := by unfold start at hl; omega
  have he := mul_le_mul_of_nonneg_left ht (show 0 ≤ 3*((u:ℤ)-1) by omega)
  have hp := mul_nonneg (show 0 ≤ (u:ℤ)-2 by omega) (show 0 ≤ (q:ℤ)-17 by omega)
  unfold foot peak
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  linarith

theorem sparse_join {u : ℕ} (hq : 65537 ≤ q) (hl : q/4+12 ≤ u) :
    foot q (u+1) 8 (q/4) ≤ peak q u := by
  have ht : (q:ℤ)-3 ≤ 4*((q/4:ℕ):ℤ) := by omega
  have hu : (100:ℤ) ≤ u := by omega
  have he := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*(2*(u:ℤ)-7) by omega)
  have hp := mul_nonneg (show 0 ≤ (u:ℤ)-10 by omega) (show 0 ≤ (q:ℤ)-100 by omega)
  unfold foot peak
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  linarith

theorem plain_run (hp : IsPrimePow q) (hq : 17 ≤ q) (hs : start q ≤ s) (hs' : s ≤ q)
    (hn : s*(q+1)+1 ≤ n) (hl : entry q ≤ Q n m) (hu : Q n m ≤ peak q s)
    (h₁ : n = s*(q+1)+1 → Q n m ≤ peak q s - 2*(s:ℤ) + 1) : Realizes n m := by
  obtain ⟨K,inst,ft,rfl⟩ := prime_field hp
  apply chain_window (K := K) (l := start (Fintype.card K)) (b := 3) (t := (Fintype.card K-1)/2)
    _ (fun _ h _ => plain_join hq h) (by omega) hs hn hl hu h₁
  intro u h h'
  unfold start at h
  exact plain (h'.trans hs') (by omega) (by omega) (by omega)

theorem sparse_run (hp : IsPrimePow q) (hq : 65537 ≤ q) (hs : q/4+12 ≤ s) (hs' : s ≤ q)
    (hn : s*(q+1)+1 ≤ n) (hl : narrow q ≤ Q n m) (hu : Q n m ≤ peak q s)
    (h₁ : n = s*(q+1)+1 → Q n m ≤ peak q s - 2*(s:ℤ) + 1) : Realizes n m := by
  obtain ⟨K,inst,ft,rfl⟩ := prime_field hp
  exact chain_window (fun _ h h' => sparse hq (h'.trans hs') h)
    (fun _ h _ => sparse_join hq h) (by omega) hs hn hl hu h₁

end
end C4Spectrum
