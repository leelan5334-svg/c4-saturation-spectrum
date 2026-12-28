import C4Spectrum.Spots

/-! A long initial interval above the size of a projective polarity graph.
The second field has order a. The t pairs of leaves use at most d groups.
Neither the characteristic nor an upper bound on h is prescribed. -/
namespace C4Spectrum
open Finset SimpleGraph Replace Replace.Cluster
open scoped Classical
noncomputable section
namespace Replace.Pencil

def level (a h t : ℕ) : ℕ :=
  a*(1+2*t) + 3*t + 2 + (3*(h-(a+1+2*t))+1)/2

variable {K L : Type} [Field K] [Field L] [Fintype K] [Fintype L]
variable {q a h t d r m : ℕ}

theorem band (hK : Fintype.card K = q) (hL : Fintype.card L = a)
    (hq : 59 ≤ q) (ha : 5 ≤ a) (hs : a^2 ≤ q) (ht : 1 ≤ t)
    (hd : d ≤ a+1) (ht' : t ≤ d*((a-1)/2)) (hh : a+1+2*t ≤ h)
    (hl : level a h t ≤ r+2*a) (hu : r ≤ level a h t+(a+1-d)/2) :
    Realizes (q^2+q+1+h) (q*(q+1)^2/2+r) := by
  subst q a
  obtain ⟨e,he⟩ := labels hs
  obtain ⟨p,D,hD,hg⟩ := place hd ht'
  obtain ⟨M⟩ := matching p.g
  have hr := p.rich e M he ha ht
  have hb := upper M
  have hb' := lower M D hg
  rw [Fintype.card_option] at hb hb'
  have hac : 3*Fintype.card L+13 ≤ Fintype.card K := by
    by_cases hx : Fintype.card L ≤ 10
    · omega
    nlinarith
  let cost := level (Fintype.card L) h t + Nat.card M.G.edgeSet - r
  have hc : cost + 13 ≤ Fintype.card K := by unfold cost; omega
  let u := h-(Fintype.card L+1+2*t)
  have hv : Fintype.card (V (Option L) t) = Fintype.card L+1+2*t := by
    simp [V,Leaves,mul_comm]
  apply hr.realizes (u := u) hc (by rw [hv]; unfold u; omega)
  rw [count]
  have hw := wires_eq e p.code (Plan.anyCentre (L := L) (t := t))
  rw [hv,show (Fintype.card L+1+2*t)*Fintype.card L =
    Fintype.card L^2+Fintype.card L*(1+2*t) by ring] at hw
  unfold Plan.B cost u
  unfold level at *
  omega

theorem gap (hh : a+1+2*(t+1) ≤ h) :
    level a h (t+1) = level a h t + 2*a := by
  unfold level
  rw [show a*(1+2*(t+1)) = a*(1+2*t)+2*a by ring]
  omega

theorem first (ha : 5 ≤ a) (hh : a+3 ≤ h) : level a h 1 ≤ 3*h/2 + 2*a := by
  unfold level
  norm_num
  omega

theorem descend (hK : Fintype.card K = q) (hL : Fintype.card L = a)
    (hq : 59 ≤ q) (ha : 5 ≤ a) (hs : a^2 ≤ q) (ht : 1 ≤ t)
    (hd : d ≤ a+1) (ht' : t ≤ d*((a-1)/2)) (hh : a+1+2*t ≤ h)
    (hl : 3*h/2 ≤ r) (hu : r ≤ level a h t+(a+1-d)/2) :
    Realizes (q^2+q+1+h) (q*(q+1)^2/2+r) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hx : level a h (t+1) ≤ r+2*a
    · exact band hK hL hq ha hs ht hd ht' hh hx hu
    have hn : 1 ≤ t := by
      by_contra! he
      obtain rfl : t = 0 := by omega
      have hf := first ha (show a+3 ≤ h by omega)
      exact hx (hf.trans (Nat.add_le_add_right hl _))
    have hg := gap hh
    exact ih hn (by omega) (by omega) (by omega)

end Replace.Pencil

variable {q a h t d m : ℕ}

/-- The extra matching term is available whenever t pairs can be placed
in d groups. In particular one may always use d = a+1. -/
theorem pencil_interval (hp : IsPrimePow q) (hap : IsPrimePow a)
    (hq : 59 ≤ q) (ha : 5 ≤ a) (hs : a^2 ≤ q) (ht : 1 ≤ t)
    (hd : d ≤ a+1) (ht' : t ≤ d*((a-1)/2)) (hh : a+1+2*t ≤ h)
    (hl : (3*(q^2+q+1+h)-5)/2 ≤ m)
    (hu : m ≤ q*(q+1)^2/2 + Pencil.level a h t + (a+1-d)/2) :
    Realizes (q^2+q+1+h) m := by
  by_cases he : q*(q+1)^2/2 + 3*h/2 ≤ m
  · obtain ⟨K,inst,ft,hK⟩ := prime_field hp
    obtain ⟨L,inst',ft',hL⟩ := prime_field hap
    have hr := Pencil.descend (r := m-q*(q+1)^2/2) hK hL hq ha hs ht hd ht' hh
      (by omega) (by omega)
    rwa [Nat.add_sub_of_le (by omega : q*(q+1)^2/2 ≤ m)] at hr
  have hw : Q (q^2+q+1+h) m ≤ peak q q := by
    have ht' := normalized_projective q
    unfold Q at *
    omega
  exact flexible hp (by omega) (by nlinarith) (by omega) (s := q)
    (by unfold start; omega) le_rfl (by nlinarith) hl hw (by intro e; exfalso; nlinarith)

theorem stronger_4218 (hl : 6324 ≤ m) (hu : m ≤ 135666) : Realizes 4218 m :=
  pencil_interval (q := 64) (a := 8) (h := 57) (t := 24) (d := 8)
    ((isPrimePow_nat_iff _).mpr ⟨2,6,by norm_num,by decide,by decide⟩)
    ((isPrimePow_nat_iff _).mpr ⟨2,3,by norm_num,by decide,by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hl hu

theorem explicit_4225 (hl : 6335 ≤ m) (hu : m ≤ 135725) : Realizes 4225 m :=
  pencil_interval (q := 64) (a := 8) (h := 64) (t := 27) (d := 9)
    ((isPrimePow_nat_iff _).mpr ⟨2,6,by norm_num,by decide,by decide⟩)
    ((isPrimePow_nat_iff _).mpr ⟨2,3,by norm_num,by decide,by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hl hu

end
end C4Spectrum
