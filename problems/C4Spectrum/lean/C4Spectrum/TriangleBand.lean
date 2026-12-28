import C4Spectrum.TriangleFan

/-! Interpolating between successive star sizes. When the pair scheme
runs out of poles, merge the three pairs of each selected triangle.
A merge costs one edge and saves two poles. -/
namespace C4Spectrum.Replace.Triple
open Finset SimpleGraph Fan
open scoped Classical
noncomputable section
variable {k t g : ℕ} {K : Type} [Field K] [Fintype K]

theorem count_pairs (k t : ℕ) :
    (eligible (leaves k t)).card + (k+t/2) = layer k t := by
  have he := card_eligible (leaves k t)
  rw [nleaves,Fintype.card_option,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at he
  have ha := twice (k+t+1)
  have hb := twice k
  have ht := parity t
  rw [show (k+t+1)^2 = k^2+t^2+1+2*k*t+2*k+2*t by ring,
    mul_assoc 2 k t] at ha
  unfold layer
  omega

theorem triangles (hq : 4 ≤ Fintype.card K) (hk : 1 ≤ k) (ht : 2 ≤ k ∨ t%2 = 0)
    (hw : ((k+t+1)^2+5*(k+t+1))/6 ≤ Fintype.card K)
    (hu : g ≤ layer k t)
    (ha : 2*g ≤ layer k t + (k+t/2) + Fintype.card K)
    (hb : layer k t + (k+t/2) + Fintype.card K ≤ 2*g+k) :
    SplitAt K (k+t) g := by
  have hn : (leaves k t).Nonempty := card_pos.mp (by rw [nleaves]; omega)
  obtain ⟨T,hT,he⟩ := packing (subset_univ _) hn
  have h₁ := he.bound
  have h₂ := card_eligible (leaves k t)
  rw [card_univ,nleaves,Fintype.card_option,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h₁
  rw [nleaves,Fintype.card_option,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h₂
  have hc := count_pairs k t
  obtain ⟨S,hs,hc'⟩ := exists_subset_card_eq (show layer k t-g ≤ T.card by omega)
  exact realize (hT.reduce hs) hq hk ht (by omega) (by omega)

theorem cut_pairs (hq : 4 ≤ Fintype.card K) (_hk : 1 ≤ k)
    (hu : g ≤ layer k t) (hd : layer k t-g < k) (ht : layer k t-g = 0 ∨ 1 ≤ t)
    (hw : g ≤ Fintype.card K+(k+t/2)) : SplitAt K (k+t) g := by
  obtain ⟨u,he⟩ := choose_cuts hd ht
  have hc := Fan.count u
  have hr := red_count k t
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := (J u).edgeSet) (β := K)
    (by rw [← Nat.card_eq_fintype_card]; omega)
  have hs := (system u).scheme e
  refine ⟨V k t,inferInstance,H k t,assign e c,?_,hs.fits.free (old_free K) hs.free,?_,?_⟩
  · rw [Fintype.card_option,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  · intro G hG hf
    apply hG.not_ge
    rw [le_iff_adj]
    intro x y hxy
    by_contra hn
    exact Lift.force_path hG.le hf hxy hn (hs.paths hq x y hxy.ne hn)
  · have hsize := total_size (H k t) (assign e c)
    rw [wire_count] at hsize
    omega

theorem layer_drop (k t : ℕ) : layer k (t+1) ≤ layer (k+1) t+k := by
  unfold layer
  rw [Nat.add_mul,one_mul,Nat.mul_add,mul_one,show (t+1)^2 = t^2+2*t+1 by ring]
  omega

theorem interval (hq : 4 ≤ Fintype.card K) (hk : 1 ≤ k) (ht : 2 ≤ k ∨ t%2 = 0)
    (hw : ((k+t+1)^2+5*(k+t+1))/6 ≤ Fintype.card K)
    (hl : 2*(k+t) ≤ g) (hu : g ≤ layer k t)
    (ha : 2*g ≤ layer k t + (k+t/2) + Fintype.card K) :
    SplitAt K (k+t) g := by
  induction t generalizing k with
  | zero =>
    have he : layer k 0 = 2*k := by simp [layer]
    exact cut_pairs hq hk hu (by omega) (by omega) (by omega)
  | succ t ih =>
    have hd := layer_drop k t
    by_cases h : g ≤ layer (k+1) t ∧
        2*g ≤ layer (k+1) t + (k+1+t/2) + Fintype.card K
    · have he : k+(t+1) = k+1+t := by omega
      rw [he] at hw hl ⊢
      exact ih (k := k+1) (by omega) (Or.inl (by omega)) hw hl h.1 h.2
    by_cases hp : layer k (t+1)-g < k ∧ g ≤ Fintype.card K+(k+(t+1)/2)
    · exact cut_pairs hq hk hu hp.1 (Or.inr (by omega)) hp.2
    exact triangles hq hk ht hw hu ha (by omega)

theorem band {h : ℕ} (hq : 4 ≤ Fintype.card K) (hh : 1 ≤ h)
    (hw : ((h+1)^2+5*(h+1))/6 ≤ Fintype.card K)
    (hl : 2*h ≤ g) (hu : g ≤ (h+1)^2/2)
    (ha : 4*g ≤ (h+1)^2+(h+1)+2*Fintype.card K) :
    SplitAt K h g := by
  obtain ⟨k,t,hk,he,h₁,h₂⟩ := starting_layer hh
  subst h
  exact interval hq hk (by omega) hw hl (by omega) (by omega)

end
end C4Spectrum.Replace.Triple
