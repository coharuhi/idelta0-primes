import BoundedPrimes.Character
import BoundedPrimes.Counting
import BoundedPrimes.DivisionIdentity

/-! Two distinct field elements yield matching character bits for exactly half
the multipliers. The proof explicitly parametrizes the even products. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p u u' X : V} {d : ℕ}

namespace WordField

variable (F : WordField p)

theorem character_balance (room : CountRoom X d) (short : p ≤ (log X)^d)
    (hu : u < p) (hu' : u' < p) (ne : u ≠ u') :
    CountOf p (fun v => F.charBit u v = F.charBit u' v) (p/2) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let a := fieldAdd p u u'
  have ha := F.closed.add_lt u hu u' hu'
  have nz : a ≠ 0 := fun h =>
    F.algebra.sum_ne (a := ⟨u,hu⟩) (b := ⟨u',hu'⟩)
      (fun e => ne (congrArg Subtype.val e)) (Subtype.ext h)
  let G := fun i v => F.mul a v = 2*i
  have dg : 𝚺ᴬ₀.DefinableRel G := by unfold G; definability
  have half := F.pow.two_mul_div_two F.closed.size.ne'
  apply count_image (G := G) room ((div_le p 2).trans short) short
  · intro i hi
    exact F.solve_mul ha nz ((mul_lt_mul_of_pos_left hi zero_lt_two).trans_eq half)
  · intro i _ v hv h
    apply (F.char_equal hu hu' hv).mpr
    change F.mul a v % 2 = 0
    rw [show F.mul a v = 2*i from h, mod_mul_self_right]
  · intro v hv e
    have z : F.mul a v % 2 = 0 := (F.char_equal hu hu' hv).mp e
    have eq := div_add_mod (F.mul a v) 2
    rw [z, add_zero] at eq
    refine ⟨F.mul a v/2, ⟨?_, eq.symm⟩, ?_⟩
    · apply (mul_lt_mul_iff_right₀ zero_lt_two).mp
      rw [eq, half]
      exact F.closed.mul_lt _ ha _ hv
    · rintro i ⟨_, hi⟩
      change F.mul a v = 2*i at hi
      rw [hi, div_mul_right _ zero_lt_two]

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
