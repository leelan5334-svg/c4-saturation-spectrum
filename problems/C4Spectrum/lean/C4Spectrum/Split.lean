import C4Spectrum.PairCount

/-! Every integral gain from 2h up to floor((h+1)²/2) is available
when there are enough old poles. This endpoint is sharp for splits. -/
namespace C4Spectrum
open Finset SimpleGraph Replace
open scoped Classical
noncomputable section
namespace Replace.Fan
variable {k t d r : ℕ}

theorem choose_cuts (hd : d < k) (ht : d = 0 ∨ 1 ≤ t) :
    ∃ u : Cuts k t, lost u = d := by
  obtain ⟨R,hR,hc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (n := d)
    (by rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
    (show R.card < (univ : Finset (Fin k)).card by rw [card_univ,Fintype.card_fin]; omega)
  rcases ht with h|h
  · exact ⟨⟨R,∅,by simp,i,hi⟩,by simp [lost,h]⟩
  · exact ⟨⟨R,{⟨0,by omega⟩},by simp,i,hi⟩,by simp [lost,hc]⟩

theorem parameters (hk : 1 ≤ k) (hl : 2*(k+t) ≤ r) (hu : r ≤ layer k t) :
    ∃ (i j : ℕ) (u : Cuts i j), k ≤ i ∧ i+j = k+t ∧
      Nat.card (J u).edgeSet + Nat.card (H i j).edgeSet = r := by
  induction t generalizing k with
  | zero =>
    obtain ⟨u,h⟩ := choose_cuts (t := 0) (show 0 < k by omega) (Or.inl rfl)
    refine ⟨k,0,u,le_rfl,rfl,?_⟩
    have hc := count u
    rw [show layer k 0 = 2*k by simp [layer]] at hc hu
    omega
  | succ t ih =>
    by_cases he : r ≤ layer (k+1) t
    · obtain ⟨i,j,u,h,h',h''⟩ := ih (k := k+1) (by omega) (by omega) he
      exact ⟨i,j,u,by omega,by omega,h''⟩
    have hd : layer k (t+1)-r < k := by
      unfold layer at he hu ⊢
      rw [Nat.add_mul,one_mul] at he
      rw [Nat.mul_add,mul_one,show (t+1)^2 = t^2+2*t+1 by ring] at hu ⊢
      omega
    obtain ⟨u,h⟩ := choose_cuts (t := t+1) hd (Or.inr (by omega))
    have hc := count u
    exact ⟨k,t+1,u,le_rfl,rfl,by omega⟩

theorem initial_layer (t : ℕ) : layer 1 t = (t+2)^2/2 := by
  unfold layer
  rw [one_mul,show (t+2)^2 = t^2+4*t+4 by ring]
  omega

theorem at_gain {K : Type} [Field K] [Fintype K] {h : ℕ}
    (hq : 4 ≤ Fintype.card K) (hh : 1 ≤ h)
    (hl : 2*h ≤ r) (hu : r ≤ (h+1)^2/2) (hw : r ≤ Fintype.card K+(h+1)/2) :
    Realizes (Fintype.card K^2+Fintype.card K+1+h)
      (Fintype.card K*(Fintype.card K+1)^2/2 + r) := by
  obtain ⟨k,t,u,hk,ht,he⟩ := parameters (r := r) (k := 1) (t := h-1) le_rfl
    (by omega) (by rw [initial_layer,show h-1+2 = h+1 by omega]; exact hu)
  have hs := red_count k t
  have hb := (system u).realizes hq (by omega)
  rw [Fintype.card_option,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hb
  convert hb using 1 <;> omega

end Replace.Fan

variable {q h r m : ℕ}

theorem split_band (hp : IsPrimePow q) (hq : 4 ≤ q) (hh : 1 ≤ h)
    (hl : 2*h ≤ r) (hu : r ≤ (h+1)^2/2) (hw : r ≤ q+(h+1)/2) :
    Realizes (q^2+q+1+h) (q*(q+1)^2/2+r) := by
  obtain ⟨K,inst,ft,rfl⟩ := prime_field hp
  exact Replace.Fan.at_gain hq hh hl hu hw

/-- The whole interval from the classical minimum, including the part
requiring fewer poles than all unordered pairs. -/
theorem split_interval (hp : IsPrimePow q) (hq : 59 ≤ q) (hh : 1 ≤ h) (hh' : h ≤ q)
    (hl : (3*(q^2+q+1+h)-5)/2 ≤ m)
    (hu : m ≤ q*(q+1)^2/2 + (h+1)^2/2)
    (hw : m ≤ q*(q+1)^2/2 + q + (h+1)/2) :
    Realizes (q^2+q+1+h) m := by
  by_cases he : q*(q+1)^2/2 + 2*h ≤ m
  · have hr := split_band (r := m-q*(q+1)^2/2) hp (by omega) hh (by omega) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (by omega : q*(q+1)^2/2 ≤ m)] at hr
  by_cases ht : q*(q+1)^2/2 + 2*h - q ≤ m
  · exact lower_band hp (by omega) hh hh' ht (by omega)
  have hs : Q (q^2+q+1+h) m ≤ peak q q := by
    have hh₀ := normalized_projective q
    unfold Q at *
    omega
  exact flexible hp (by omega) (by nlinarith) (by omega) (s := q)
    (by unfold start; omega) le_rfl (by nlinarith) hl hs (by intro e; exfalso; nlinarith)

/-- Whenever q can label all pairs, the last edge count in this
interval is also best possible for the entire class of replacements. -/
theorem full_split (hp : IsPrimePow q) (hq : 59 ≤ q) (hh : 1 ≤ h)
    (hw : h*(h+1) ≤ 2*q) (hl : (3*(q^2+q+1+h)-5)/2 ≤ m)
    (hu : m ≤ q*(q+1)^2/2 + (h+1)^2/2) :
    Realizes (q^2+q+1+h) m := by
  apply split_interval hp hq hh (by nlinarith) hl hu
  have he : (h+1)^2 = h*(h+1)+(h+1) := by ring
  omega

end
end C4Spectrum
