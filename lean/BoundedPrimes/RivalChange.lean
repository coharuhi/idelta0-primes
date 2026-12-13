import BoundedPrimes.FailureParts

/-! Parameter symmetry carries the entire rival event, including its quantified true restriction. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

theorem restriction_change (hp : Exponential w p) (hK : Exponential (w*n) K)
    (hc : c < p) (nc : c ≠ 0) (h : F.Weights w n c r)
    (sub : F.Substitute w n r a b) (scale : F.Rescale w m P c q z) (f : V → V) (y : V) :
    F.Restriction f w m P K n y z b ↔ F.Restriction f w m P K n y q a := by
  constructor
  · intro test u hu
    obtain ⟨t, ⟨ht, rfl⟩, _⟩ := F.solve_mul hc nc hu
    obtain ⟨x,hx,e,v⟩ := test t ht
    exact ⟨x,hx,(F.rescale_on_curve hp ht hc scale y x).mp e,
      (F.substitute_evaluation hp hK hc ht h sub _).mp v⟩
  · intro test t ht
    obtain ⟨x,hx,e,v⟩ := test _ (F.closed.mul_lt _ hc _ ht)
    exact ⟨x,hx,(F.rescale_on_curve hp ht hc scale y x).mpr e,
      (F.substitute_evaluation hp hK hc ht h sub _).mpr v⟩

theorem rival_change (hp : Exponential w p) (hK : Exponential (w*n) K)
    (room : CountRoom X d) (short : testSize p ≤ (log X)^d)
    (hc : c < p) (nc : c ≠ 0) (scale : F.Rescale w m P c q z) (f : V → V)
    (G H : V → Prop) [𝚺ᴬ₀.DefinablePred G] [𝚺ᴬ₀.DefinablePred H] (y D : V) :
    F.Rival f G H w m P K n D y q c ↔ F.Rival f G H w m P K n D y z 1 := by
  obtain ⟨r,_,h⟩ := F.weights_exist hp hK hc
  have perm := F.substitution_permutation hp hK hc nc h
  constructor
  · rintro ⟨a,ha,good,bad⟩
    obtain ⟨b,⟨hb,sub⟩,_⟩ := perm.forward a ha
    exact ⟨b,hb,(F.restriction_change hp hK hc nc h sub scale f y).mpr good,
      (F.competitor_change hp hK room short hc nc h ha hb sub scale G H y D).mpr bad⟩
  · rintro ⟨b,hb,good,bad⟩
    obtain ⟨a,⟨ha,sub⟩,_⟩ := perm.backward b hb
    exact ⟨a,ha,(F.restriction_change hp hK hc nc h sub scale f y).mp good,
      (F.competitor_change hp hK room short hc nc h ha hb sub scale G H y D).mp bad⟩

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
