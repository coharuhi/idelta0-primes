import BoundedPrimes.SectionAverage

/-! Compare approximate estimates with an exact running sum when a separate formula for that sum is available. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


lemma AverageTree.times (h : AverageTree N E f) (a : V) :
    AverageTree N (a*E) (fun z => a*f z) := by
  constructor
  · intro z hz lz
    have le := Arithmetic.mul_le_mul_left (a := a) (h.1 z hz lz)
    simpa only [mul_add,mul_zero,add_zero,zero_add,mul_left_comm] using le
  · intro z hz lz
    have le := Arithmetic.mul_le_mul_left (a := a) (h.2 z hz lz)
    simpa only [mul_add,mul_zero,add_zero,zero_add,mul_left_comm] using le

lemma AverageTree.gap (h : AverageTree N E f) (k : AverageTree N F g) :
    GapTree N (E+F) f g := by
  have t := h.1.add k.2
  simpa only [add_zero,zero_add] using t

lemma AverageTree.bound (hn : Exponential n N)
    (df : DefinableBoundedFunction₁ f) (dg : DefinableBoundedFunction₁ g)
    (h : AverageTree N E f) (k : AverageTree N F g)
    (eq : ∀ i < N, f (N+i) = g (N+i)) : ¬ Apart (n*(E+F)) (f 1) (g 1) := by
  have := df.1
  have := df.2
  have := dg.1
  have := dg.2
  have leaf (z : V) (hz : N ≤ z) (lt : z < 2*N) : f z = g z := by
    have e : N+(z-N) = z := by rw [add_comm,sub_add_self_of_le hz]
    have hi : z-N < N := (add_lt_add_iff_left N).mp (by rwa [e,← two_mul])
    simpa only [e] using eq (z-N) hi
  have left := (h.gap k).root hn (d := 0) (fun i hi l => (leaf i hi l).le.trans le_self_add)
  have right := (k.gap h).root hn (d := 0) (fun i hi l => (leaf i hi l).ge.trans le_self_add)
  rw [zero_add] at left
  rw [zero_add,add_comm F E] at right
  exact fun bad => bad.elim left.not_gt right.not_gt

end FFL.FirstOrder.Arithmetic.BoundedPrimes
