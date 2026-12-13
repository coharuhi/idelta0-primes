import BoundedPrimes.RivalAverage

/-! Count anchor failures using the two events on ordinary curves and the bijective anchor graph. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

theorem failure_union (hp : Exponential w p) (hP : Exponential (w*m) P)
    (l : Brief (P*P)) (f : V → V) (G H : V → V → Prop)
    (dm : 𝚺ᴬ₀.DefinablePred (F.Miss f (G j) (H j) w m P K n D y))
    (dr : 𝚺ᴬ₀.DefinableRel (F.Rival f (G j) (H j) w m P K n D y)) :
    tally (P*P) (F.Failure f G H w m P K n D j y) ≤
      tally (P*P) (F.Miss f (G j) (H j) w m P K n D y) +
      tally (P*P) (fun q => F.Rival f (G j) (H j) w m P K n D y q 1) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have perm := F.anchor_permutation hp hP F.closed.size one_ne_zero y
  have de : 𝚺ᴬ₀.DefinablePred (fun q => F.Rival f (G j) (H j) w m P K n D y q 1) := by definability
  apply le_trans _ (l.union_bound dm de)
  apply le_of_eq
  symm
  apply l.transport perm (by definability)
  intro q hq z hz eq
  constructor
  · rintro (⟨a,ha,e,miss⟩ | ⟨a,ha,e,rival⟩)
    · exact ⟨q,hq,eq,a,ha,e,.inl miss⟩
    · exact ⟨q,hq,eq,a,ha,e,.inr rival⟩
  · rintro ⟨v,hv,map,a,ha,e,h⟩
    have := (perm.backward z hz).unique ⟨hv,map⟩ ⟨hq,eq⟩
    subst v
    exact h.imp (fun miss => ⟨a,ha,e,miss⟩) (fun rival => ⟨a,ha,e,rival⟩)

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
