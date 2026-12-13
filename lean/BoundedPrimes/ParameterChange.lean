import BoundedPrimes.CurveScale

/-! Packed pairs of a nonzero parameter and a character word. Multiplication
by c on the parameter is a definable permutation on this interval. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p t v i c : V}

noncomputable def testSize (p : V) := p*(p-1)
noncomputable def testPoint (p i : V) := i/p + 1

lemma test_point_lt (hp : 1 < p) (hi : i < testSize p) : testPoint p i < p := by
  have lt : i/p < p-1 := div_lt_of_lt_mul (by rwa [mul_comm])
  exact (add_lt_add_left lt 1).trans_eq (sub_add_self_of_le hp.le)

lemma test_point_pos (p i : V) : 0 < testPoint p i := pos_iff_one_le.mpr le_add_self

lemma test_pair (hp : 1 < p) (ht : t < p) (nt : t ≠ 0) (hv : v < p) :
    ∃! j, j < testSize p ∧ testPoint p j = t ∧ j%p = v := by
  have pos := zero_lt_one.trans hp
  have one := pos_iff_one_le.mp (lt_of_le_of_ne (Arithmetic.zero_le t) nt.symm)
  have e := sub_add_self_of_le one
  have lt : t-1 < p-1 := (add_lt_add_iff_right (1 : V)).mp
    (by rwa [e, sub_add_self_of_le hp.le])
  refine ⟨v+p*(t-1), ⟨pack_lt hv lt, ?_, ?_⟩, ?_⟩
  · rw [testPoint, div_add_mul_self' _ _ pos, div_eq_zero_of_lt _ hv, zero_add, e]
  · rw [add_comm, mul_comm p, mod_mul_add_of_lt _ _ hv]
  · rintro j ⟨_, eq, rfl⟩
    have d : j/p = t-1 := add_right_cancel (eq.trans e.symm)
    rw [← d, add_comm, div_add_mod]

namespace WordField

variable (F : WordField p)

def Change (c i j : V) : Prop :=
  testPoint p j = F.mul c (testPoint p i) ∧ j%p = i%p

theorem change_permutation (hc : c < p) (nc : c ≠ 0) :
    PermutationGraph (testSize p) (F.Change c) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have hp := F.closed.size
  constructor
  · unfold Change testPoint
    definability
  · intro i hi
    have ht := test_point_lt hp hi
    exact test_pair hp (F.closed.mul_lt _ hc _ ht)
      (F.mul_ne_zero hc ht nc (test_point_pos p i).ne') (mod_lt i F.pow.pos)
  · intro j hj
    obtain ⟨t, ⟨ht, et⟩, ut⟩ := F.solve_mul hc nc (test_point_lt hp hj)
    have nt : t ≠ 0 := by
      intro h
      rw [h] at et
      exact (test_point_pos p j).ne' (et.symm.trans (congrArg Subtype.val
        (F.algebra.mz ⟨c,hc⟩)))
    obtain ⟨i, ⟨hi, ei, vi⟩, ui⟩ := test_pair hp ht nt (mod_lt j F.pow.pos)
    refine ⟨i, ⟨hi, by rw [ei, et], vi.symm⟩, ?_⟩
    rintro u ⟨hu, eu, vu⟩
    exact ui u ⟨hu, ut _ ⟨test_point_lt hp hu, eu.symm⟩, vu.symm⟩

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
