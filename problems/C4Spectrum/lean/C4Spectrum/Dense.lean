import C4Spectrum.Parameters
import C4Spectrum.Removal

/-! Realize the entire dense interval for a given prime. The conclusion is
an existence statement about actual finite simple graphs, with no assumptions
about constructions or gaps between consecutive primes. -/

namespace C4Spectrum
open Finset Blocks
open scoped Classical
noncomputable section

variable {p s n m : ℕ}

theorem zero_off (hp : 65537 ≤ p) : 0 ∉ columns p := by
  intro h
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  have := active_range hi
  have hi0 := (lift_eq (show i < p by omega) (show 0 < p by omega)).mp
    (he.trans Nat.cast_zero.symm)
  omega

private theorem choose_columns (hp : 65537 ≤ p) (hs : p+39 ≤ 2*s) (hs' : s ≤ p) :
    ∃ S F : Finset (ZMod p), S.card = s ∧ columns p ⊆ S ∧ 0 ∈ F ∧
      p+7 ≤ 2*F.card ∧ F ⊆ S ∧ Disjoint F (columns p) := by
  let S := (range s).image (fun i : ℕ => (i : ZMod p))
  have hinj : Set.InjOn (fun i : ℕ => (i : ZMod p)) ↑(range s) := by
    intro i hi j hj h
    exact (lift_eq (lt_of_lt_of_le (mem_range.mp hi) hs')
      (lt_of_lt_of_le (mem_range.mp hj) hs')).mp h
  have hc : S.card = s := by rw [card_image_of_injOn hinj,card_range]
  have ha : columns p ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := active_range hi
    exact mem_image_of_mem _ (mem_range.mpr (by omega : i < s))
  have hz : 0 ∈ S := mem_image.mpr ⟨0,mem_range.mpr (by omega),Nat.cast_zero⟩
  have hn := zero_off hp
  have ha' : (columns p).card ≤ 16 := card_image_le.trans_eq active_card
  have hfc := card_sdiff_add_card_eq_card ha
  exact ⟨S,S \ columns p,hc,ha,mem_sdiff.mpr ⟨hz,hn⟩,by omega,sdiff_subset,
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 hy⟩

/-- A graph with s columns, k deletions, e induced edges, and t triangles added. -/
theorem realize_cover [Fact p.Prime] (hp : 65537 ≤ p) {k e t : ℕ}
    {S F : Finset (ZMod p)} (hS : S.card = s) (hA : columns p ⊆ S) (h₀ : 0 ∈ F)
    (hF : Covers F) (hFS : F ⊆ S) (hFA : Disjoint F (columns p))
    (hk : p ≤ k) (hk' : k ≤ 2*p+1)
    (he : e ≤ 2*p) (hsize : p*s+1+2*t = n+k)
    (hedge : p*s^2+2*p+2*e+6*t = 2*m+s+2*(k*s)) : Realizes n m := by
  obtain ⟨R,hR,hm,ho,hcol⟩ := exists_removal hp hk hk' he
  have sub : R ⊆ box S :=
    fun x hx => mem_product.mpr ⟨hA (hcol x hx),mem_univ _⟩
  have full (a : ZMod p) (ha : a ∈ F) (w : ZMod p) : (a,w) ∈ box S \ R :=
    mem_sdiff.mpr ⟨mem_product.mpr ⟨hFS ha,mem_univ _⟩,
      fun h => disjoint_left.mp hFA ha (hcol _ h)⟩
  have hroot := core_via_cover hF h₀ full
  apply hroot.realizes (t := t)
  · rw [Fintype.card_option,Fintype.card_coe]
    have hc := card_sdiff_add_card_eq_card sub
    rw [hR,box_card,ZMod.card,hS,mul_comm s p] at hc
    omega
  · have h₂ : (2 : ZMod p) ≠ 0 := by
      have h := (lift_eq (show 2 < p by omega) (show 0 < p by omega)).not.mpr
        (by decide : (2:ℕ) ≠ 0)
      simpa using h
    have h := deletion_formula sub ho (full _ h₀) h₂
    rw [hS,hR,ZMod.card,hm] at h
    omega

theorem from_parameters [Fact p.Prime] (hp : 65537 ≤ p) {k e t : ℕ}
    (hs : p+39 ≤ 2*s) (hs' : s ≤ p) (hk : p ≤ k) (hk' : k ≤ 2*p+1)
    (he : e ≤ 2*p) (hsize : p*s+1+2*t = n+k)
    (hedge : p*s^2+2*p+2*e+6*t = 2*m+s+2*(k*s)) : Realizes n m := by
  obtain ⟨S,F,hS,hA,h₀,hF,hFS,hFA⟩ := choose_columns hp hs hs'
  have hf : Covers F := path_columns (by rw [ZMod.card]; exact hF)
  exact realize_cover hp hS hA h₀ hf hFS hFA hk hk' he hsize hedge

/-- Every integer edge count throughout this prime's interval occurs. -/
theorem prime_window (hp : 65537 ≤ p) (hp' : p.Prime) (hn : p^2 ≤ n)
    (low : (p:ℤ)^3 ≤ 3*Q n m) (high : Q n m ≤ (p:ℤ)^3-5*(p:ℤ)^2) :
    Realizes n m := by
  let _ : Fact p.Prime := ⟨hp'⟩
  obtain ⟨_,_,_,_,hs,hs',hk,hk',he,hsize,hedge⟩ := parameters hp hp' hn low high
  exact from_parameters hp hs hs' hk hk' he hsize hedge

/-- An unconditional interval of length at least floor(n/3), starting at
2n-5, for arbitrarily large orders. -/
theorem long_intervals (N : ℕ) : ∃ n ≥ N, ∀ m : ℕ,
    2*n-5 ≤ m → m ≤ 2*n-5+n/3 → Realizes n m := by
  obtain ⟨p,hl,hp'⟩ := Nat.exists_infinite_primes (max N 65537)
  obtain ⟨hN,hp⟩ := max_le_iff.mp hl
  let n := (p^3+1)/2
  have hp₂ : p ≤ p^2 := by nlinarith
  have hp₃ : 65537*p^2 ≤ p^3 := by
    rw [show p^3 = p*p^2 by ring]
    exact Nat.mul_le_mul_right _ hp
  have hn : p^2 ≤ n := by unfold n; omega
  refine ⟨n,by omega,fun m hm hm' => prime_window hp hp' hn ?_ ?_⟩
  · unfold Q n at *
    simp only [← Nat.cast_pow]
    omega
  · unfold Q n at *
    simp only [← Nat.cast_pow]
    omega

end
end C4Spectrum
