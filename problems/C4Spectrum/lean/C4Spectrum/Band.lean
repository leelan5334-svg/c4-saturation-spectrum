import C4Spectrum.SlicePaths
import C4Spectrum.Filled

/-! A two-sided interval extending the projective-plane order. -/
namespace C4Spectrum
namespace Polarity
open Finset SimpleGraph Lift
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K]

theorem baseline {h : ℕ} (hq : 3 ≤ Fintype.card K) (hh : h ≤ Fintype.card K) :
    Realizes (Fintype.card K^2 + Fintype.card K + 1 + h)
      (Fintype.card K * (Fintype.card K+1)^2/2 + 2*h) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin h) ≤ Fintype.card K by rwa [Fintype.card_fin])
  let a : Fin h ↪ Pt K := ⟨fun i => pole (e i),by intro i j he; simpa [pole] using he⟩
  have hb (i) : Bare (graph K) z (a i) := by
    have he : (graph K).Adj z (a i) := ⟨by simp [z,a,pole],trivial⟩
    exact ⟨he,fun _ hx hy => absolute (x := z) trivial he hx hy⟩
  have ht := pad (free K) (rooted hq z).maximal z a hb
    (fun i => Cuts.reach_near (hb i).1 (Or.inl (close z)))
  rwa [order,size,Fintype.card_fin] at ht

theorem slice_field {k h : ℕ} (hq : 11 ≤ Fintype.card K) (hh : h ≤ Fintype.card K)
    (hh' : 1 ≤ h) (hk : k ≤ Fintype.card K) :
    Realizes (Fintype.card K^2 + Fintype.card K + 1 + h)
      (Fintype.card K * (Fintype.card K+1)^2/2 + 2*h - k) := by
  by_cases hz : k = 0
  · rw [hz,Nat.sub_zero]
    exact baseline (by omega) hh
  let B := (univ : Finset K).erase 0
  have hb : B.card = Fintype.card K-1 := by unfold B; rw [card_erase_of_mem (mem_univ _),card_univ]
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq (s := B) (n := k-1) (by omega)
  let c : Slice K := ⟨insert 0 U,mem_insert_self _ _⟩
  have hc : c.U.card = k := by
    change (insert 0 U).card = k
    rw [card_insert_of_notMem (fun h => (mem_erase.mp (hU h)).1 rfl)]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (h-1)) ≤ Fintype.card ↥B by
      rw [Fintype.card_fin,Fintype.card_coe]; omega)
  let a : Fin (h-1) ↪ Option (Pt K) := ⟨fun i => some (pole (e i).val),by
    intro i j he
    apply e.injective
    exact Subtype.ext (by simpa [pole] using he)⟩
  have ht := pad c.enlarged_free (c.full hq) (some z) a
    (fun i => c.bare (e i).val) (fun i => c.reach _ (mem_erase.mp (e i).property).1)
  rw [Fintype.card_option,order,Fintype.card_fin] at ht
  have hs := c.enlarged_size
  convert ht using 1 <;> omega

end
end Polarity

/-- On q²+q+1+h vertices the entire interval from E_q+2h−q to E_q+2h
is available for 1 ≤ h ≤ q and prime powers q ≥ 11. -/
theorem lower_band {q h m : ℕ} (hp : IsPrimePow q) (hq : 11 ≤ q)
    (hh : 1 ≤ h) (hh' : h ≤ q)
    (hl : q*(q+1)^2/2 + 2*h - q ≤ m) (hu : m ≤ q*(q+1)^2/2 + 2*h) :
    Realizes (q^2+q+1+h) m := by
  obtain ⟨p,k,hprime,hk,rfl⟩ := (isPrimePow_nat_iff q).mp hp
  let _ : Fact p.Prime := ⟨hprime⟩
  let K := GaloisField p k
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = p^k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk.ne'
  rw [← hc] at hq hh' hl hu ⊢
  have ht := Polarity.slice_field (k := Fintype.card K*(Fintype.card K+1)^2/2+2*h-m)
    hq hh' hh (by omega)
  convert ht using 1
  omega

/-- Every integer in the two-sided band is attained. No optimality or
saturation hypothesis on the input graph G is needed. -/
theorem two_sided {V : Type} [Fintype V] {G : SimpleGraph V} {q h m : ℕ}
    (hp : IsPrimePow q) (hq : 64 ≤ q) (hh : 1 ≤ h) (hh' : h ≤ q)
    (hv : Fintype.card V = h) (hf : Free G)
    (hl : q*(q+1)^2/2 + 2*h - q ≤ m)
    (hu : m ≤ q*(q+1)^2/2 + 2*h + Nat.card G.edgeSet) :
    Realizes (q^2+q+1+h) m := by
  by_cases he : m ≤ q*(q+1)^2/2+2*h
  · exact lower_band hp (by omega) hh hh' hl he
  · have ht := recursion_interval (r := m-(q*(q+1)^2/2+2*h)) hp hq hh' hv hf (by omega)
    rwa [Nat.add_sub_of_le (le_of_not_ge he)] at ht

end C4Spectrum
