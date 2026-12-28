import C4Spectrum.PencilBase

/-! A switch followed by a cap and triangles gives arbitrary extra
order and a consecutive range of sizes. -/
namespace C4Spectrum.Replace
open SimpleGraph Finset Lift
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [Fintype K] [Fintype I]
variable {H : SimpleGraph I} {B : I → K → Prop}

theorem assembly_size (c : Switch K) (H : SimpleGraph I) (B : I → K → Prop) :
    Nat.card (assembly c H B).edgeSet + Fintype.card K + c.drop =
      Fintype.card K*(Fintype.card K+1)^2/2 + 2 + wires B + Nat.card H.edgeSet := by
  have he : arcs (assembly c H B) = arcs c.plus + arcs H + 2*wires B := by
    have hs : (∑ x : Option (Base K), ∑ i, bit (line B i x)) = wires B := by
      simp [Fintype.sum_option,Fintype.sum_sum_type,line,port,wires]
    have hr : (∑ i, ∑ x : Option (Base K), bit (line B i x)) = wires B := by
      rw [sum_comm,hs]
    simp only [arcs,assembly,glue,Fintype.sum_sum_type,sum_add_distrib,hs,hr]
    omega
  rw [arcs_eq,arcs_eq,arcs_eq] at he
  have hs := c.size
  omega

theorem put_spare {V : Type} [Fintype V] {G : SimpleGraph V} {r w : V} {u n m : ℕ}
    (h : Rooted G r) (e : Bare G r w) (hn : Fintype.card V + u = n)
    (hm : Nat.card G.edgeSet + (3*u+1)/2 = m) : Realizes n m := by
  by_cases hp : u%2 = 0
  · exact h.realizes (t := u/2) (by omega) (by rw [arcs_eq]; omega)
  · exact (h.cap e).realizes (t := u/2) (by rw [Fintype.card_option]; omega)
      (by rw [arcs_cap e,arcs_eq]; omega)

theorem Rich.realizes {d u h m : ℕ} (hr : Rich H B)
    (hd : d+13 ≤ Fintype.card K) (hn : Fintype.card I+u = h)
    (hm : Fintype.card K*(Fintype.card K+1)^2/2+2+wires B+Nat.card H.edgeSet+(3*u+1)/2 =
      m + Fintype.card K + d) :
    Realizes (Fintype.card K^2+Fintype.card K+1+h) m := by
  obtain ⟨c,hc,hc'⟩ := Switch.choose hd
  obtain ⟨i,he⟩ := hr.canCap c
  apply put_spare (u := u) (hr.rooted c hc) he
  · simp only [Fintype.card_sum,Fintype.card_option,Base,Fintype.card_prod,pow_two]
    omega
  · have hs := assembly_size c H B
    omega

end
end C4Spectrum.Replace
