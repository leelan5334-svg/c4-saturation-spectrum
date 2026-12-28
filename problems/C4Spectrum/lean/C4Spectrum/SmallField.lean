import C4Spectrum.PencilSize

/-! A second finite field supplies the transversal design. Its order
need not be related to the characteristic of the original plane. -/
namespace C4Spectrum.Replace.Pencil
open Finset
open scoped Classical
noncomputable section
variable {L K I : Type} [Field L]

abbrev Point (L : Type) := Option L × L
abbrev Label (L : Type) := L × L

def val (w : Label L) : Option L → L
  | none => w.1
  | some i => w.1*i + w.2

def lies (x : Point L) (w : Label L) : Prop := val w x.1 = x.2

theorem same {x y : Point L} {w : Label L} (hg : x.1 = y.1)
    (hx : lies x w) (hy : lies y w) : x = y :=
  Prod.ext hg (hx.symm.trans ((congrArg (val w) hg).trans hy))

theorem through {x y : Point L} (hne : x.1 ≠ y.1) :
    ∃! w, lies x w ∧ lies y w := by
  rcases x with ⟨_|a,u⟩ <;> rcases y with ⟨_|b,v⟩
  · exact (hne rfl).elim
  · refine ⟨(u,v-u*b),⟨rfl,show u*b+(v-u*b)=v by ring⟩,?_⟩
    rintro ⟨m,s⟩ ⟨h,h'⟩
    simp only [lies,val] at h h'
    exact Prod.ext h (by dsimp; linear_combination h' - b*h)
  · refine ⟨(v,u-v*a),⟨show v*a+(u-v*a)=u by ring,rfl⟩,?_⟩
    rintro ⟨m,s⟩ ⟨h,h'⟩
    simp only [lies,val] at h h'
    exact Prod.ext h' (by dsimp; linear_combination h - a*h')
  · have hab : a-b ≠ 0 := sub_ne_zero.mpr (fun e => hne (congrArg some e))
    let m := (u-v)/(a-b)
    have hm : m*(a-b) = u-v := div_mul_cancel₀ _ hab
    refine ⟨(m,u-m*a),⟨show m*a+(u-m*a)=u by ring,
      show m*b+(u-m*a)=v by linear_combination -hm⟩,?_⟩
    rintro ⟨n,s⟩ ⟨h,h'⟩
    simp only [lies,val] at h h'
    have he : n = m := mul_right_cancel₀ hab (by linear_combination h - h' - hm)
    exact Prod.ext he (by dsimp only; linear_combination h - a*he)

theorem centre (w : Label L) : ∃ y, lies (y,0) w := by
  rcases w with ⟨m,b⟩
  by_cases hm : m = 0
  · exact ⟨none,hm⟩
  · exact ⟨some (-b/m),show m*(-b/m)+b=0 by rw [mul_div_cancel₀ _ hm]; ring⟩

def beam (x : Point L) (u : L) : Label L :=
  match x.1 with
  | none => (x.2,u)
  | some a => (u,x.2-u*a)

theorem beam_inj (x : Point L) : Function.Injective (beam x) := by
  rintro u v h
  rcases x with ⟨_|a,s⟩
  · exact congrArg Prod.snd h
  · exact congrArg Prod.fst h

theorem incidence (x : Point L) (w : Label L) :
    lies x w ↔ ∃ u, beam x u = w := by
  rcases x with ⟨_|a,s⟩ <;> rcases w with ⟨m,b⟩ <;> simp [lies,val,beam]
  · exact eq_comm
  · constructor <;> intro h <;> linear_combination -h

variable (e : Label L ↪ K) (f : I → Point L) (o : I)

def attach (i : I) (a : K) : Prop :=
  Function.extend e (lies (f i)) (fun _ => i = o) a

theorem at_label (i : I) (w : Label L) : attach e f o i (e w) ↔ lies (f i) w :=
  Iff.of_eq (e.injective.extend_apply _ _ _)

theorem extra (i : I) {a : K} (h : a ∉ Set.range e) : attach e f o i a ↔ i = o := by
  simp only [attach,Function.extend]
  exact Iff.of_eq (dite_eq_right h)

theorem together (i j : I) (hne : (f i).1 ≠ (f j).1) :
    Meet (attach e f o) i j := by
  obtain ⟨w,⟨h,h'⟩,_⟩ := through hne
  exact ⟨e w,(at_label e f o _ _).mpr h,(at_label e f o _ _).mpr h'⟩

theorem identify (hf : Function.Injective f) {i j : I} {a : K}
    (hn : i ≠ j) (hi : attach e f o i a) (hj : attach e f o j a) :
    (f i).1 ≠ (f j).1 ∧ ∃ w, a = e w ∧ lies (f i) w ∧ lies (f j) w := by
  by_cases ha : a ∈ Set.range e
  · obtain ⟨w,rfl⟩ := ha
    rw [at_label] at hi hj
    exact ⟨fun h => hn (hf (same h hi hj)),w,rfl,hi,hj⟩
  · exact (hn (((extra e f o _ ha).mp hi).trans ((extra e f o _ ha).mp hj).symm)).elim

theorem shared (hf : Function.Injective f) (i j : I) (a b : K)
    (hn : i ≠ j) (hi : attach e f o i a) (hj : attach e f o j a)
    (hi' : attach e f o i b) (hj' : attach e f o j b) : a = b := by
  obtain ⟨hg,x,rfl,hx⟩ := identify e f o hf hn hi hj
  obtain ⟨_,y,rfl,hy⟩ := identify e f o hf hn hi' hj'
  exact congrArg e ((through hg).unique hx hy)

end
end C4Spectrum.Replace.Pencil
