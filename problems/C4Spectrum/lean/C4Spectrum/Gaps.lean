import C4Spectrum.Replant
import C4Spectrum.Low

/-! No gap in the spectrum can be longer than order √n, at any order.
The lower end is handled by the explicit sparse construction. -/
namespace C4Spectrum
open Finset SimpleGraph Lift
open scoped Classical
noncomputable section
namespace Gap
variable {V : Type} [Fintype V] {G : SimpleGraph V} {r : ℕ}

theorem witness [Nonempty V] (hf : Free G) (hm : Full G) (hr : r < Nat.card G.edgeSet) :
    ∃ (H : SimpleGraph V) (v : V), Free H ∧ Full H ∧ r < Nat.card H.edgeSet ∧
      ∀ (J : SimpleGraph V) (w : V), Free J → Full J → r < Nat.card J.edgeSet →
        deg J w ≤ deg H v := by
  let S := (univ : Finset (SimpleGraph V × V)).filter fun z =>
    Free z.1 ∧ Full z.1 ∧ r < Nat.card z.1.edgeSet
  obtain ⟨x⟩ := ‹Nonempty V›
  have hn : S.Nonempty := ⟨(G,x),mem_filter.mpr ⟨mem_univ _,hf,hm,hr⟩⟩
  obtain ⟨⟨H,v⟩,hv,hmax⟩ := exists_max_image S (fun z => deg z.1 z.2) hn
  obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp hv).2
  exact ⟨H,v,h₁,h₂,h₃,fun J w hj hj' hj'' =>
    hmax (J,w) (mem_filter.mpr ⟨mem_univ _,hj,hj',hj''⟩)⟩

theorem local_bound (hf : Free G) (hm : Full G) (hr : r < Nat.card G.edgeSet)
    (v : V) (high : 3*(Fintype.card V-1)/2 ≤ r)
    (hmax : ∀ (J : SimpleGraph V) (w : V), Free J → Full J → r < Nat.card J.edgeSet →
        deg J w ≤ deg G v) :
    (Nat.card G.edgeSet-r)^2+3 ≤ Fintype.card V ∧
    (Nat.card G.edgeSet-r)^2+deg G v+2 ≤ Fintype.card V+(Nat.card G.edgeSet-r) := by
  let B := outer G v
  have hn : B.Nonempty := nonempty_iff_ne_empty.mpr (fun e =>
    hr.not_ge ((fan hf v e).trans high))
  have inst : Nonempty ↥B := hn.to_subtype
  let F := G.comap (fun x : ↥B => x.val)
  have hfree : Free F := fun _ _ _ _ h h₁ h₂ h₃ h₄ =>
    Subtype.ext (hf (fun e => h (Subtype.ext e)) h₁ h₂ h₃ h₄)
  obtain ⟨u,hu⟩ := small_degree hfree
  rw [Fintype.card_coe] at hu
  have he : u.val ≠ v := (mem_erase.mp (mem_filter.mp u.property).1).1
  have hne : ¬G.Adj v u.val := (mem_filter.mp u.property).2
  obtain ⟨H,hle,hf',hm'⟩ := extend (leaf_free hf he)
  have hl : Nat.card H.edgeSet ≤ r := le_of_not_gt fun e =>
    (grow he hne hle).not_ge (hmax H v hf' hm' e)
  have hs := size_mono hle
  have hh := leaf_size G he
  have hd := hmax G u.val hf hm hr
  have ho := outside_degree hf he
  have hzero : bit (G.Adj u.val v) = 0 := by simp [G.adj_comm u.val v,hne]
  rw [hzero,add_zero] at ho
  have hdeg : deg F u = (B.filter (G.Adj u.val)).card := by
    simp only [deg,F,SimpleGraph.comap,univ_eq_attach]
    rw [sum_attach B (fun w => bit (G.Adj u.val w)),bit_sum]
  change deg G u.val ≤ (B.filter (G.Adj u.val)).card + 1 at ho
  rw [← hdeg] at ho
  have hp : B.card + deg G v + 1 = Fintype.card V := partition G v
  have h₁ : Nat.card G.edgeSet-r ≤ deg F u := by omega
  have h₂ : Nat.card G.edgeSet-r+1 ≤ deg G v := by omega
  have h₃ : (Nat.card G.edgeSet-r)^2+1 ≤ B.card + (Nat.card G.edgeSet-r) := by
    nlinarith [Nat.mul_le_mul h₁ (show Nat.card G.edgeSet-r-1 ≤ deg F u-1 by omega),
      Nat.mul_sub_left_distrib (Nat.card G.edgeSet-r) (Nat.card G.edgeSet-r) 1]
  omega

theorem five : Realizes 5 6 := by
  have h : Rooted (⊥ : SimpleGraph Unit) () := by
    refine ⟨fun _ _ _ _ _ he => False.elim he,?_,fun x => Or.inl (Subsingleton.elim _ _)⟩
    exact fun x y e => (e (Subsingleton.elim x y)).elim
  apply h.realizes (t := 2)
  · simp
  · simp [arcs]

end Gap

/-- Above any threshold at or above the usual lower bound, if a larger
size is attainable at all, one is attainable within floor(√(n−3)) steps. -/
theorem short_step {n r M : ℕ} (hn : 5 ≤ n) (hl : (3*n-5)/2 ≤ r)
    (hm : Realizes n M) (hr : r < M) :
    ∃ m, Realizes n m ∧ r < m ∧ (m-r)^2+3 ≤ n := by
  by_cases h : 3*(n-1)/2 ≤ r
  · obtain ⟨V,inst,G,rfl,rfl,hf,hs⟩ := hm
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨H,v,h₁,h₂,h₃,h₄⟩ := Gap.witness hf hs hr
    exact ⟨_,⟨V,inst,H,rfl,rfl,h₁,h₂⟩,h₃,(Gap.local_bound h₁ h₂ h₃ v h h₄).1⟩
  · refine ⟨r+1,?_,by omega,by rw [Nat.add_sub_cancel_left]; norm_num; omega⟩
    by_cases e : n = 5
    · have hr' : r+1 = 6 := by omega
      rw [e,hr']
      exact Gap.five
    · exact low_range hn (by omega) (by omega)

/-- In particular, successive attainable sizes a < b differ by at most
floor(√(n−3)). The lower bound on a is the classical saturation number. -/
theorem consecutive {n a b : ℕ} (hn : 5 ≤ n) (ha : (3*n-5)/2 ≤ a)
    (hb : Realizes n b) (hab : a < b)
    (gap : ∀ m, a < m → m < b → ¬Realizes n m) :
    (b-a)^2+3 ≤ n := by
  obtain ⟨m,hm,hl,hu⟩ := short_step hn ha hb hab
  have he : b ≤ m := le_of_not_gt (fun e => gap m hl e hm)
  exact (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.sub_le_sub_right he a) 2) _).trans hu

end
end C4Spectrum
