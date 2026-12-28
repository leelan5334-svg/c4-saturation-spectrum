import C4Spectrum.Price

/-! The precise number of poles needed for the unrestricted optimum.
For an odd number of new points one pole can be saved. -/
namespace C4Spectrum
open SimpleGraph Replace
open scoped Classical
noncomputable section
namespace Replace
variable {K : Type} [Field K] [Fintype K] {h r : ℕ}

/-- The old graph minus the hub is left intact, and all cross edges lead
to its poles. Require both C4-freeness and saturation of the resulting graph. -/
def SplitAt (K : Type) [Field K] [Fintype K] (h r : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (H : SimpleGraph I) (B : I → K → Prop),
    Fintype.card I = h+1 ∧ Free (total H B) ∧ Lift.Full (total H B) ∧
    Nat.card (total H B).edgeSet = Fintype.card K*(Fintype.card K+1)^2/2+r

theorem SplitAt.realizes (h' : SplitAt K h r) :
    Realizes (Fintype.card K^2+Fintype.card K+1+h) (Fintype.card K*(Fintype.card K+1)^2/2+r) := by
  obtain ⟨I,inst,H,B,hc,hf,hm,hs⟩ := h'
  refine ⟨Base K ⊕ I,inferInstance,total H B,?_,hs,hf,hm⟩
  simp only [Base,Fintype.card_sum,Fintype.card_prod,hc,pow_two]
  omega

theorem starting_layer (hh : 1 ≤ h) :
    ∃ k t, 1 ≤ k ∧ k+t = h ∧ (h+1)^2/2 = Fan.layer k t ∧
      (h+2)/2 ≤ k+t/2 := by
  by_cases hp : h%2 = 1
  · exact ⟨1,h-1,le_rfl,by omega,by rw [Fan.initial_layer,show h-1+2 = h+1 by omega],
      by omega⟩
  · let t := h-2
    have he : t+2 = h := by unfold t; omega
    have ht := parity t
    refine ⟨2,t,by decide,by omega,?_,by omega⟩
    rw [← he,show (t+2+1)^2 = t^2+6*t+9 by ring]
    unfold Fan.layer
    omega

theorem attain (hq : 4 ≤ Fintype.card K) (hh : 1 ≤ h)
    (hl : 2*h ≤ r) (hu : r ≤ (h+1)^2/2) (hw : r ≤ Fintype.card K+(h+2)/2) :
    SplitAt K h r := by
  obtain ⟨k,t,hk,ht,hm,hb⟩ := starting_layer hh
  obtain ⟨i,j,u,hi,hj,he⟩ := Fan.parameters (r := r) (t := t) hk (by omega) (by omega : r ≤ Fan.layer k t)
  have hn : (h+2)/2 ≤ i+j/2 := by omega
  have hs := Fan.red_count i j
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := (Fan.J u).edgeSet) (β := K)
    (by rw [← Nat.card_eq_fintype_card]; omega)
  have sys := (Fan.system u).scheme e
  refine ⟨Fan.V i j,inferInstance,Fan.H i j,assign e Fan.c,?_,
    sys.fits.free (old_free K) sys.free,?_,?_⟩
  · rw [Fintype.card_option,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  · intro G hg hf
    apply hg.not_ge
    rw [le_iff_adj]
    intro x y hxy
    by_contra hm'
    exact Lift.force_path hg.le hf hxy hm' (sys.paths hq x y hxy.ne hm')
  · have hsize := total_size (Fan.H i j) (assign e Fan.c)
    rw [wire_count] at hsize
    omega

theorem top_iff (hq : 4 ≤ Fintype.card K) (hh : 1 ≤ h) :
    SplitAt K h ((h+1)^2/2) ↔ (h+1)^2/2 ≤ Fintype.card K+(h+2)/2 := by
  constructor
  · rintro ⟨I,inst,H,B,hc,hf,_,hs⟩
    have hn := necessary hf (by rw [hc,hs])
    rw [hc] at hn
    exact hn
  · intro hw
    apply attain hq hh _ le_rfl hw
    have he : 4*h ≤ (h+1)^2 := by nlinarith
    omega

end Replace

theorem sharp_interval {q h m : ℕ} (hp : IsPrimePow q) (hq : 59 ≤ q)
    (hh : 1 ≤ h) (hh' : h ≤ q) (hl : (3*(q^2+q+1+h)-5)/2 ≤ m)
    (hu : m ≤ q*(q+1)^2/2+(h+1)^2/2)
    (hw : m ≤ q*(q+1)^2/2+q+(h+2)/2) : Realizes (q^2+q+1+h) m := by
  by_cases hb : m ≤ q*(q+1)^2/2+q+(h+1)/2
  · exact split_interval hp hq hh hh' hl hu hb
  by_cases he : q*(q+1)^2/2 + 2*h ≤ m
  · obtain ⟨K,inst,ft,rfl⟩ := prime_field hp
    have hr := (attain (K := K) (r := m-Fintype.card K*(Fintype.card K+1)^2/2)
      (by omega) hh (by omega) (by omega) (by omega)).realizes
    rwa [Nat.add_sub_of_le (by omega : Fintype.card K*(Fintype.card K+1)^2/2 ≤ m)] at hr
  exact lower_band hp (by omega) hh hh' (by omega) (by omega)

end
end C4Spectrum
