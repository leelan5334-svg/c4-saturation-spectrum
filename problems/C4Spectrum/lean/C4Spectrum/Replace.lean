import C4Spectrum.Below

/-! Replace the absolute point z by an arbitrary family of new vertices
which attach only to its former neighbours. The verification of all mixed
paths uses only the incidence relation, independently of field coordinates. -/
namespace C4Spectrum.Replace
open Finset SimpleGraph Lift Polarity
open scoped Classical
noncomputable section

abbrev Base (K : Type) := K ⊕ K × K
abbrev P {K : Type} (a : K) : Base K := .inl a
abbrev A {K : Type} (a u : K) : Base K := .inr (a,u)

variable {K I : Type} [Field K] {H : SimpleGraph I} {B : I → K → Prop}

def old (K : Type) [Field K] : SimpleGraph (Base K) := (graph K).comap some

theorem old_free (K : Type) [Field K] : Free (old K) := by
  intro x y a b h he hf hg hh
  exact Option.some.inj (free K (fun e => h (Option.some.inj e)) he hf hg hh)

theorem old_paths [Fintype K] (hq : 4 ≤ Fintype.card K) :
    ∀ x y : Base K, x ≠ y → ¬(old K).Adj x y → Three (old K) x y := by
  intro x y hn he
  let Z : Finset (Pt K) := @Finset.erase _ (fun a b => Classical.propDecidable (a=b)) univ z
  have hx (a : Base K) : some a ∈ Z := by
    unfold Z
    simp [z]
  let emb (a : Base K) : ↥Z := ⟨some a,hx a⟩
  have hxy : emb x ≠ emb y := fun h => hn (Option.some.inj (congrArg Subtype.val h))
  obtain ⟨a,b,h₁,h₂,h₃⟩ := avoid_one hq z (emb x) (emb y) hxy he
  have lift (v : ↥Z) : ∃ a, v = emb a := by
    rcases v with ⟨(_|v),hv⟩
    · have : z ∉ Z := by unfold Z; simp
      exact (this hv).elim
    · exact ⟨v,rfl⟩
  obtain ⟨u,rfl⟩ := lift a
  obtain ⟨v,rfl⟩ := lift b
  exact ⟨u,v,h₁,h₂,h₃⟩

theorem old_size [Fintype K] :
    Nat.card (old K).edgeSet + Fintype.card K = Fintype.card K*(Fintype.card K+1)^2/2 := by
  let p := fun x : Base K => (graph K).Adj z (some x)
  have he : graph K = addNode (old K) p := by
    ext (_|x) (_|y)
    · simp
    · exact Iff.rfl
    · exact (graph K).adj_comm _ _
    · exact Iff.rfl
  have hp : ∑ x, bit (p x) = Fintype.card K := by
    simp [p,z,graph,Fintype.sum_sum_type,inc]
  have ht := arcs_node (old K) p
  rw [← he,arcs_eq,arcs_eq,size,hp] at ht
  omega

omit [Field K] in
def port (B : I → K → Prop) (i : I) : Base K → Prop
  | .inl a => B i a
  | .inr _ => False

def total (H : SimpleGraph I) (B : I → K → Prop) := glue (old K) H (port B)

omit [Field K] in
def Meet (B : I → K → Prop) (i j : I) : Prop := ∃ a, B i a ∧ B j a

omit [Field K] in
def Near (H : SimpleGraph I) (B : I → K → Prop) (i j : I) : Prop :=
  Meet B i j ∨ ∃ k, H.Adj i k ∧ H.Adj j k

structure Scheme (H : SimpleGraph I) (B : I → K → Prop) : Prop where
  free : Free H
  shared : ∀ i j a b, i ≠ j → B i a → B j a → B i b → B j b → a = b
  fork : ∀ i j k a, H.Adj i k → H.Adj j k → B i a → B j a → i = j
  across : ∀ i a, ¬B i a → ∃ j, B j a ∧ Near H B i j
  inside : ∀ i j, i ≠ j → ¬H.Adj i j →
    (∃ k, H.Adj i k ∧ Near H B k j) ∨ (∃ k, H.Adj j k ∧ Near H B k i)
  front : ∀ i a, (∃ b, b ≠ a ∧ B i b) ∨ (∃ j, H.Adj i j ∧ B j a)

theorem Scheme.fits (h : Scheme H B) : Fits (old K) H (port B) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro i (a|x) (b|y) (c|⟨c,u⟩) hx hy h₁ h₂ <;>
      simp [port,old,SimpleGraph.comap,graph,inc] at *
    exact h₁.symm.trans h₂
  · rintro i j (a|x) (b|y) hn h₁ h₂ h₃ h₄ <;> simp only [port,Sum.inl.injEq] at *
    · exact h.shared i j a b hn h₁ h₂ h₃ h₄
  · rintro i j (a|x) (b|y) he hx hy hn <;>
      simp [port,old,SimpleGraph.comap,graph,inc] at *
  · rintro i j k (a|x) he he' hi hj
    · exact h.fork i j k a he he' hi hj
    · exact False.elim hi

theorem Near.walk {i j : I} (h : Near H B i j) :
    ∃ x, (total H B).Adj (.inr i) x ∧ (total H B).Adj x (.inr j) := by
  rcases h with ⟨a,hi,hj⟩|⟨k,hi,hj⟩
  · exact ⟨.inl (P a),hi,hj⟩
  · exact ⟨.inr k,hi,hj.symm⟩

theorem Scheme.paths [Fintype K] (h : Scheme H B) (hq : 4 ≤ Fintype.card K) :
    ∀ x y, x ≠ y → ¬(total H B).Adj x y → Three (total H B) x y := by
  have cross (i : I) (x : Base K) (hn : ¬port B i x) :
      Three (total H B) (.inr i) (.inl x) := by
    rcases x with a|⟨a,u⟩
    · obtain ⟨j,hj,hd⟩ := h.across i a hn
      obtain ⟨v,hv,hv'⟩ := hd.walk
      exact ⟨v,.inr j,hv,hv',hj⟩
    · rcases h.front i a with ⟨b,hb,hi⟩|⟨j,he,hj⟩
      · refine ⟨.inl (P b),.inl (A b (b*a-u)),hi,?_,?_⟩
        · exact (show (graph K).Adj (pole b) (aff b (b*a-u)) from ⟨by simp [pole,aff],rfl⟩)
        · exact (show (graph K).Adj (aff b (b*a-u)) (aff a u) from
            ⟨by simp [aff,hb],show b*a-u+u=b*a by ring⟩)
      · exact ⟨.inr j,.inl (P a),he,hj,
          show (graph K).Adj (pole a) (aff a u) from ⟨by simp [pole,aff],rfl⟩⟩
  have inter (i j k : I) (ha : H.Adj i k) (hb : Near H B k j) :
      Three (total H B) (.inr i) (.inr j) := by
    obtain ⟨v,hv,hv'⟩ := hb.walk
    exact ⟨.inr k,v,ha,hv,hv'⟩
  rintro (x|i) (y|j) hn he
  · obtain ⟨a,b,h₁,h₂,h₃⟩ := old_paths hq x y (fun e => hn (congrArg Sum.inl e)) he
    exact ⟨.inl a,.inl b,h₁,h₂,h₃⟩
  · exact (cross j x he).symm
  · exact cross i y he
  · rcases h.inside i j (fun e => hn (congrArg Sum.inr e)) he with ⟨k,ha,hb⟩|⟨k,ha,hb⟩
    · exact inter i j k ha hb
    · exact (inter j i k ha hb).symm

variable [Fintype I] [Fintype K]

def wires (B : I → K → Prop) := ∑ a, ∑ i, bit (B i a)

theorem total_size (H : SimpleGraph I) (B : I → K → Prop) :
    Nat.card (total H B).edgeSet + Fintype.card K =
    Fintype.card K*(Fintype.card K+1)^2/2 + wires B + Nat.card H.edgeSet := by
  have ht : (∑ i, ∑ a, bit (B i a)) = wires B := sum_comm
  have he : arcs (total H B) = arcs (old K) + arcs H + 2*wires B := by
    simp only [arcs,total,glue,Fintype.sum_sum_type,port,sum_add_distrib,bit_false,
      sum_const_zero,add_zero]
    unfold wires at *
    omega
  rw [arcs_eq,arcs_eq,arcs_eq] at he
  have hs := old_size (K := K)
  omega

theorem Scheme.realizes (h : Scheme H B) (hq : 4 ≤ Fintype.card K) {m : ℕ}
    (hm : Fintype.card K*(Fintype.card K+1)^2/2 + wires B + Nat.card H.edgeSet =
      m+Fintype.card K) :
    Realizes (Fintype.card K^2+Fintype.card K+Fintype.card I) m := by
  refine ⟨Base K ⊕ I,inferInstance,total H B,?_,?_,h.fits.free (old_free K) h.free,?_⟩
  · simp [Base,pow_two,add_comm]
  · have := total_size H B
    omega
  · intro G hg hf
    apply hg.not_ge
    rw [le_iff_adj]
    intro x y he
    by_contra hn
    exact force_path hg.le hf he hn (h.paths hq x y he.ne hn)

end
end C4Spectrum.Replace
