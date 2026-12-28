import C4Spectrum.Core

/-! Choose the number of columns and the number of deletions, then adjust
the induced edges. The extremal choice avoids any appeal to a picture of
overlapping intervals. All inequalities include their endpoints. -/

namespace C4Spectrum
open Finset
open scoped Classical

def Q (n m : ℕ) : ℤ := 2*(m:ℤ)-3*((n:ℤ)-1)
def base (p s k : ℕ) : ℤ :=
  (p:ℤ)*s^2 - (3*(p:ℤ)+1)*s + 2*p - (2*(s:ℤ)-3)*k

private def Good (n p l : ℕ) (q : ℤ) (s k : ℕ) : Prop :=
  l ≤ s ∧ s ≤ p ∧ p ≤ k ∧ k ≤ 2*p+1 ∧
  (n+k)%2 = (p*s+1)%2 ∧ base p s k ≤ q

variable {n m p s k l : ℕ} {q : ℤ}

private theorem start_le (hp : 65537 ≤ p) (hs : s = (p+40)/2) (k : ℕ) :
    3 * base p s k ≤ (p:ℤ)^3 := by
  have hz : 65537 ≤ (p:ℤ) := by omega
  have hs₁ : 2 ≤ (s:ℤ) := by omega
  have hs₂ : 7*(s:ℤ) ≤ 4*p := by omega
  have hsq : 3*(s:ℤ)^2+6 ≤ (p:ℤ)^2 := by
    nlinarith [sq_nonneg ((p:ℤ)-100),
      mul_nonneg (sub_nonneg.mpr hs₂) (show 0 ≤ 4*(p:ℤ)+7*s by omega)]
  unfold base
  nlinarith [mul_le_mul_of_nonneg_left hsq (show (0:ℤ) ≤ p by omega),
    mul_nonneg (show 0 ≤ 2*(s:ℤ)-3 by omega) (show (0:ℤ) ≤ k by omega)]

private theorem sparse_start_le (hp : 65537 ≤ p) (hs : s = p/4+17) (k : ℕ) :
    12 * base p s k ≤ (p:ℤ)^3 := by
  have hz : 65537 ≤ (p:ℤ) := by omega
  have hs₁ : 2 ≤ (s:ℤ) := by omega
  have hs₂ : 15*(s:ℤ) ≤ 4*p := by omega
  have hsq : 12*(s:ℤ)^2+24 ≤ (p:ℤ)^2 := by
    nlinarith [sq_nonneg ((p:ℤ)-100),
      mul_nonneg (sub_nonneg.mpr hs₂) (show 0 ≤ 4*(p:ℤ)+15*s by omega)]
  unfold base
  nlinarith [mul_le_mul_of_nonneg_left hsq (show (0:ℤ) ≤ p by omega),
    mul_nonneg (show 0 ≤ 2*(s:ℤ)-3 by omega) (show (0:ℤ) ≤ k by omega)]

private theorem good_exists (n : ℕ) (hl : l ≤ p) (start : ∀ k, base p l k ≤ q) :
    ∃ s k, Good n p l q s k := by
  let s := l
  obtain ⟨k,hk,hk',he⟩ : ∃ k, p ≤ k ∧ k ≤ p+1 ∧ (n+k)%2 = (p*s+1)%2 := by
    by_cases h : (n+p)%2 = (p*s+1)%2
    · exact ⟨p,le_rfl,by omega,h⟩
    · exact ⟨p+1,by omega,le_rfl,by omega⟩
  exact ⟨s,k,le_rfl,hl,hk,by omega,he,start k⟩

private theorem extremal (n : ℕ) (hl : l ≤ p) (start : ∀ k, base p l k ≤ q) :
    ∃ s k, Good n p l q s k ∧ (∀ s' k', Good n p l q s' k' → s' ≤ s) ∧
      ∀ k', Good n p l q s k' → k ≤ k' := by
  let A := (range (p+1)).filter fun s => ∃ k, Good n p l q s k
  have memA {s k : ℕ} (h : Good n p l q s k) : s ∈ A :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.2.1),k,h⟩
  obtain ⟨s₀,k₀,h₀⟩ := good_exists n hl start
  have hA : A.Nonempty := ⟨s₀,memA h₀⟩
  let s := A.max' hA
  obtain ⟨k₁,h₁⟩ := (mem_filter.mp (max'_mem A hA)).2
  let B := (range (2*p+2)).filter fun k => Good n p l q s k
  have memB {k : ℕ} (h : Good n p l q s k) : k ∈ B :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.2.2.2.1),h⟩
  have hB : B.Nonempty := ⟨k₁,memB h₁⟩
  exact ⟨s,B.min' hB,(mem_filter.mp (min'_mem B hB)).2,
    fun _ _ h => le_max' A _ (memA h),fun _ h => min'_le B _ (memB h)⟩

theorem cover (n : ℕ) (hp : 65537 ≤ p)
    (hl : l ≤ p) (start : ∀ k, base p l k ≤ q) (high : q ≤ (p:ℤ)^3-5*(p:ℤ)^2) :
    ∃ s k, l ≤ s ∧ s ≤ p ∧ p ≤ k ∧ k ≤ 2*p+1 ∧
      (n+k)%2 = (p*s+1)%2 ∧ base p s k ≤ q ∧ q < base p s k + 4*p := by
  obtain ⟨s,k,⟨hs,hs',hk,hk',he,hb⟩,hmax,hmin⟩ := extremal n hl start
  have hk₂ : p+2 ≤ k := by
    by_contra! h
    by_cases hs₁ : s = p
    · subst s
      have hf : base p p k =
          (p:ℤ)^3-5*(p:ℤ)^2+2*p+3+(2*(p:ℤ)-3)*(p+1-(k:ℤ)) := by
        unfold base
        ring
      have := mul_nonneg (show 0 ≤ 2*(p:ℤ)-3 by omega)
        (show 0 ≤ (p:ℤ)+1-k by omega)
      omega
    · have hf : base p (s+1) (k+p) = base p s k - p - 1 - 2*k := by
        unfold base
        push_cast
        ring
      have hh : Good n p l q (s+1) (k+p) := by
        refine ⟨by omega,by omega,by omega,by omega,?_,by omega⟩
        rw [Nat.mul_succ]
        omega
      have := hmax _ _ hh
      omega
  refine ⟨s,k,hs,hs',hk,hk',he,hb,?_⟩
  by_contra! h
  have hf : base p s (k-2) = base p s k + 4*s-6 := by
    unfold base
    rw [Nat.cast_sub (by omega : 2 ≤ k)]
    push_cast
    ring
  have hh : Good n p l q s (k-2) := ⟨hs,hs',by omega,by omega,by omega,by omega⟩
  have := hmin _ hh
  omega

private theorem parity (hp : p%2 = 1) (s : ℕ) :
    (p*s^2)%2 = s%2 := by
  rw [Nat.mul_mod,hp,one_mul,Nat.mod_mod,pow_two,Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one s with h | h <;> rw [h]

/-- Realization parameters. The last two equations are vertex count
and twice the edge count, with no truncated differences. -/
theorem parameters_from (hp : 65537 ≤ p) (hp' : p.Prime) (hn : p^2 ≤ n)
    (hl : l ≤ p) (start : ∀ k, base p l k ≤ Q n m)
    (high : Q n m ≤ (p:ℤ)^3-5*(p:ℤ)^2) :
    ∃ s k e t : ℕ, l ≤ s ∧ s ≤ p ∧ p ≤ k ∧ k ≤ 2*p+1 ∧ e ≤ 2*p ∧
      p*s+1+2*t = n+k ∧ p*s^2+2*p+2*e+6*t = 2*m+s+2*(k*s) := by
  obtain ⟨s,k,hs,hs',hk,hk',he,hb,hb'⟩ := cover n hp hl start high
  have hps : p*s ≤ n := (Nat.mul_le_mul_left p hs').trans (by rwa [← pow_two])
  let t := (n+k-(p*s+1))/2
  have ht : p*s+1+2*t = n+k := by unfold t; omega
  let d := Q n m - base p s k
  have hd : 0 ≤ d ∧ d < 4*(p:ℤ) := by unfold d; omega
  have heq : d + ↑(p*s^2) + 2*p + 6*t = 2*(m:ℤ)+s+2*↑(k*s) := by
    unfold d Q base
    zify at ht
    push_cast
    linear_combination 3*ht
  have hpar := parity (hp'.eq_two_or_odd.resolve_left (by omega)) s
  let e := d.toNat/2
  have he' : d = 2*(e:ℤ) := by unfold e; omega
  exact ⟨s,k,e,t,hs,hs',hk,hk',by omega,ht,by omega⟩

theorem parameters (hp : 65537 ≤ p) (hp' : p.Prime) (hn : p^2 ≤ n)
    (low : (p:ℤ)^3 ≤ 3*Q n m) (high : Q n m ≤ (p:ℤ)^3-5*(p:ℤ)^2) :
    ∃ s k e t : ℕ, p+39 ≤ 2*s ∧ s ≤ p ∧ p ≤ k ∧ k ≤ 2*p+1 ∧ e ≤ 2*p ∧
      p*s+1+2*t = n+k ∧ p*s^2+2*p+2*e+6*t = 2*m+s+2*(k*s) := by
  have start (k : ℕ) : base p ((p+40)/2) k ≤ Q n m := by
    have := start_le hp rfl k
    omega
  obtain ⟨s,k,e,t,hs,h⟩ := parameters_from hp hp' hn (by omega) start high
  exact ⟨s,k,e,t,by omega,h⟩

theorem sparse_parameters (hp : 65537 ≤ p) (hp' : p.Prime) (hn : p^2 ≤ n)
    (low : (p:ℤ)^3 ≤ 12*Q n m) (high : Q n m ≤ (p:ℤ)^3-5*(p:ℤ)^2) :
    ∃ s k e t : ℕ, p/4+17 ≤ s ∧ s ≤ p ∧ p ≤ k ∧ k ≤ 2*p+1 ∧ e ≤ 2*p ∧
      p*s+1+2*t = n+k ∧ p*s^2+2*p+2*e+6*t = 2*m+s+2*(k*s) := by
  have start (k : ℕ) : base p (p/4+17) k ≤ Q n m := by
    have := sparse_start_le hp rfl k
    omega
  exact parameters_from hp hp' hn (by omega) start high

end C4Spectrum
