import C4Spectrum.OddLayout
import C4Spectrum.Recursion

/-! A gapless interval above the two-edges-per-new-vertex baseline.
The witness on h points is allowed to be any C₄-free graph. -/
namespace C4Spectrum
namespace Polarity
open SimpleGraph Finset Lift
open scoped Classical
noncomputable section
variable {K I J : Type} [Field K] [Fintype K] [Fintype I] [Fintype J]

theorem adjusted {F : SimpleGraph I} (hf : Free F) (hm : Full F)
    (hq : 64 ≤ Fintype.card K) (h : Fintype.card I + Fintype.card J ≤ Fintype.card K)
    {r s : ℕ} (hr : Nat.card F.edgeSet = r+s) (hs : s^2 ≤ Fintype.card I) :
    Realizes (Fintype.card K^2 + Fintype.card K + 1 + (Fintype.card I + Fintype.card J))
      (Fintype.card K * (Fintype.card K+1)^2/2 + 2*(Fintype.card I + Fintype.card J) + r) := by
  have hi : Fintype.card I ≤ Fintype.card K := by omega
  have hh := room hq (hs.trans hi)
  suffices ∃ S : Finset I, S.card = s ∧
      ∃ (c : Cuts K ↥S) (p : I → Pt K → Prop) (o : Pt K) (y : J ↪ Pt K),
        c.Layout F p o y by
    obtain ⟨S,hS,c,p,o,y,hL⟩ := this
    apply hL.realize _ hf hm
    · rwa [Fintype.card_coe,hS]
    · rw [Fintype.card_coe,hS]
      omega
  by_cases h₂ : (2:K) = 0
  · obtain ⟨S,_,hS⟩ := exists_subset_card_eq (n := s) (s := (univ : Finset I))
      (by rw [card_univ]; nlinarith)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hi
    obtain ⟨a,ha⟩ := spare e h
    obtain ⟨f,hf',he,b,hb⟩ := two_columns_pair h₂ (by omega)
    obtain ⟨g,hg⟩ := ready_nonzero (D := ↥S) b (by rw [Fintype.card_coe,hS]; omega)
    refine ⟨S,hS,make_even F h₂ S e a ha f hf' he g (fun d => (hg d).1) ?_⟩
    intro d v hd
    rcases hb v with hv|hv
    · exact (hg d).2.1 (hd.trans hv)
    · exact (hg d).2.2 (hd.trans hv)
  · obtain ⟨e,S,hS,nz,far⟩ := odd_columns hf hi hq hs
    obtain ⟨a,_⟩ := spare e h
    let b : ↥S ↪ K := ⟨fun i => e i.val,fun _ _ he => Subtype.ext (e.injective he)⟩
    obtain ⟨u,opp,pos,neg⟩ := ordinates h₂ b (by rwa [Fintype.card_coe,hS])
    exact ⟨S,hS,make_odd F h₂ S e a nz far u opp pos neg⟩

theorem filled_field {V : Type} [Fintype V] {G : SimpleGraph V}
    (hq : 64 ≤ Fintype.card K) (hh : Fintype.card V ≤ Fintype.card K)
    (hf : Free G) {r : ℕ} (hr : r ≤ Nat.card G.edgeSet) :
    Realizes (Fintype.card K^2 + Fintype.card K + 1 + Fintype.card V)
      (Fintype.card K * (Fintype.card K+1)^2/2 + 2*Fintype.card V + r) := by
  obtain ⟨t,s,ht,hs,I,inst,F,hI,he,hf',hm⟩ := small_seed hf hr
  let J := Fin (Fintype.card V-t)
  have hJ : Fintype.card I + Fintype.card J = Fintype.card V := by
    rw [hI,Fintype.card_fin,Nat.add_sub_of_le ht]
  have ha := adjusted (J := J) hf' hm hq (hJ.le.trans hh) he (by rwa [hI])
  rwa [hJ] at ha

end
end Polarity

/-- Every integer between E_q + 2h and E_q + 2h + ex(h,C₄) occurs.
In fact a witness with at least r edges suffices, without any saturation
or optimality assumption on that witness. -/
theorem recursion_interval {V : Type} [Fintype V] {G : SimpleGraph V} {q h r : ℕ}
    (hp : IsPrimePow q) (hq : 64 ≤ q) (hh : h ≤ q)
    (hv : Fintype.card V = h) (hf : Free G) (hr : r ≤ Nat.card G.edgeSet) :
    Realizes (q^2+q+1+h) (q*(q+1)^2/2+2*h+r) := by
  obtain ⟨p,k,hprime,hk,rfl⟩ := (isPrimePow_nat_iff q).mp hp
  let _ : Fact p.Prime := ⟨hprime⟩
  let K := GaloisField p k
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = p^k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk.ne'
  rw [← hc] at hq hh ⊢
  rw [← hv] at hh ⊢
  exact Polarity.filled_field hq hh hf hr

theorem lift_interval {q h m r : ℕ} (hp : IsPrimePow q) (hq : 64 ≤ q)
    (hh : h ≤ q) (hg : Realizes h m) (hr : r ≤ m) :
    Realizes (q^2+q+1+h) (q*(q+1)^2/2+2*h+r) := by
  obtain ⟨V,inst,G,hv,he,hf,_⟩ := hg
  exact recursion_interval hp hq hh hv hf (hr.trans he.ge)

end C4Spectrum
