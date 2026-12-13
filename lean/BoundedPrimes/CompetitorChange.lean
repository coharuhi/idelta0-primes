import BoundedPrimes.CurveScore

/-! The bad-parameter event at c is the bad-anchor event at one on the
rescaled curve, with the corresponding substitution of the true polynomial. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P K n a b y q z r c X D : V} {d : ℕ}
variable {G H : V → Prop}

namespace WordField

variable (F : WordField p)

def Competitor (G H : V → Prop) (w m P K n D y q a t : V) : Prop :=
  ∃ e < K, e ≠ a ∧ F.Score G H w m P K n D y q e ∧ F.Common w K n a e t

theorem competitor_change (hp : Exponential w p) (hK : Exponential (w*n) K)
    (room : CountRoom X d) (short : testSize p ≤ (log X)^d)
    (hc : c < p) (nc : c ≠ 0) (h : F.Weights w n c r)
    (ha : a < K) (hb : b < K) (sub : F.Substitute w n r a b)
    (scale : F.Rescale w m P c q z)
    (G H : V → Prop) [𝚺ᴬ₀.DefinablePred G] [𝚺ᴬ₀.DefinablePred H] (y D : V) :
    F.Competitor G H w m P K n D y z b 1 ↔ F.Competitor G H w m P K n D y q a c := by
  have perm := F.substitution_permutation hp hK hc nc h
  have one : F.mul c 1 = c := congrArg Subtype.val (F.algebra.mi ⟨c,hc⟩)
  have change {u v : V} (e : F.Substitute w n r u v) :
      F.Common w K n b v 1 ↔ F.Common w K n a u c := by
    unfold Common
    simp only [F.substitute_evaluation hp hK hc F.closed.size h sub,
      F.substitute_evaluation hp hK hc F.closed.size h e, one]
  constructor
  · rintro ⟨v, hv, ne, pass, hit⟩
    obtain ⟨u, ⟨hu, e⟩, _⟩ := perm.backward v hv
    refine ⟨u, hu, ?_, (F.score_change hp hK room short hc nc h e scale G H y D).mp pass,
      (change e).mp hit⟩
    rintro rfl
    exact ne ((perm.forward u hu).unique ⟨hv,e⟩ ⟨hb,sub⟩)
  · rintro ⟨u, hu, ne, pass, hit⟩
    obtain ⟨v, ⟨hv, e⟩, _⟩ := perm.forward u hu
    refine ⟨v, hv, ?_, (F.score_change hp hK room short hc nc h e scale G H y D).mpr pass,
      (change e).mpr hit⟩
    rintro rfl
    exact ne ((perm.backward v hv).unique ⟨hu,e⟩ ⟨ha,sub⟩)

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
