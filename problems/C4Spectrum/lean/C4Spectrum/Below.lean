import C4Spectrum.Projective

/-! On each of the q orders immediately below the projective order the
field of order q remains available. Start with d+1 holes instead of one. -/
namespace C4Spectrum
open Finset SimpleGraph Polarity Polarity.Frame
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] {q n m d : ℕ}

theorem deep_window (f : Frame K) (hs : f.C.card = Fintype.card K)
    (hsize : d+1 ≤ f.B.card*f.T.card) (hn : n+d = Fintype.card K^2+Fintype.card K+1)
    (hl : foot (Fintype.card K) (Fintype.card K) f.B.card f.T.card ≤ Q n m)
    (hu : Q n m ≤ peak (Fintype.card K) (Fintype.card K) -
      (2*(Fintype.card K:ℤ)-1)*d - 2*(Fintype.card K:ℤ)) : Realizes n m := by
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (s := f.holes) (n := d+1)
    (by rwa [holes,card_product])
  apply sweep ha _ (by rwa [hs])
  · rw [level_eq n ha,hs,hc]
    simp only [Nat.cast_add,Nat.cast_one]
    have hh := loops_le f.C
    zify at hh
    linarith [show (0:ℤ) ≤ ((f.spare n A % 2 : ℕ) : ℤ) by positivity,
      show (0:ℤ) ≤ edges A A by positivity]
  · rw [body,hs,hc]
    nlinarith

/-- An unbroken interval for every q²+1 ≤ n ≤ q²+q+1.
The distance of its upper endpoint from E_q−qd is at most 2q. -/
theorem below (hp : IsPrimePow q) (hq : 59 ≤ q) (hd : d ≤ q) (hn : n+d = q^2+q+1)
    (hl : (3*n-5)/2 ≤ m) (hu : m+(q+1)*d+q ≤ q*(q+1)^2/2) : Realizes n m := by
  by_cases he : Q n m ≤ peak q (q-1)
  · have hv : (q-1)*(q+1)+1 = q^2 := by
      rw [Nat.sub_mul,one_mul]
      have h : q*(q+1) = q^2+q := by ring
      have h' : 1 ≤ q^2 := by nlinarith
      omega
    exact flexible hp (by omega) (by nlinarith) (by omega) (s := q-1)
      (by unfold start; omega) (by omega) (by omega) hl he (by omega)
  have ht := plain_join (q := q) (u := q-1) (by omega) (by unfold start; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at ht
  have hm : Q n m ≤ peak q q - (2*(q:ℤ)-1)*d - 2*(q:ℤ) := by
    have hf := normalized_projective q
    unfold Q at *
    zify at hn hu
    push_cast at *
    linarith
  obtain ⟨K,inst,ft,rfl⟩ := prime_field hp
  obtain ⟨f,hs,hb,ht'⟩ := plain (K := K) (s := Fintype.card K) (b := 3)
    (t := (Fintype.card K-1)/2) le_rfl (by omega) (by omega) (by omega)
  apply deep_window f hs _ hn _ hm
  · rw [hb,ht']
    omega
  · rw [hb,ht']
    omega

end
end C4Spectrum
