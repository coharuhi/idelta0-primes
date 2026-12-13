import BoundedPrimes.RivalChange
import BoundedPrimes.ShortMass

/-! Turn a per-curve bound into a count of competitors at parameter one by exact double counting. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)

include F in
lemma nonzero_point {t : V} (ht : t < p-1) : 1+t < p ∧ 1+t ≠ 0 := by
  constructor
  · rw [add_comm]
    exact (add_lt_add_left ht 1).trans_eq (sub_add_self_of_le F.closed.size.le)
  · exact (pos_iff_one_le.mpr le_self_add).ne'

theorem rival_average (hp : Exponential w p) (hP : Exponential (w*m) P)
    (hK : Exponential (w*n) K) (room : CountRoom X d) (short : testSize p ≤ (log X)^d)
    (l : Brief (P*P)) (r : Brief (p-1)) (f : V → V) (G H : V → Prop)
    [𝚺ᴬ₀.DefinablePred G] [𝚺ᴬ₀.DefinablePred H]
    (dr : 𝚺ᴬ₀.DefinableRel (F.Rival f G H w m P K n D y))
    (cap : ∀ q < P*P, tally (p-1) (fun t => F.Rival f G H w m P K n D y q (1+t)) ≤ b) :
    (p-1)*tally (P*P) (fun q => F.Rival f G H w m P K n D y q 1) ≤ P*P*b := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have de : 𝚺ᴬ₀.DefinableRel (fun q t => F.Rival f G H w m P K n D y q (1+t)) := by definability
  apply l.symmetry r (fun q t => F.Rival f G H w m P K n D y q (1+t)) _ _ cap
  intro t ht
  obtain ⟨hc,nc⟩ := F.nonzero_point ht
  apply l.transport (F.rescale_permutation hp hP hc nc) (by definability)
  exact fun _ _ _ _ scale => F.rival_change hp hK room short hc nc scale f G H y D

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
