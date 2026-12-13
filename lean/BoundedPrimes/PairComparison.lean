import BoundedPrimes.XorTree

/-! A two-point symmetrization. A test and its translate give a comparison for any operation preserving the sum on each XOR pair. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


lemma SuffixOnly.root (hr : SuffixOnly n N r) (hy : y < N) (hz : z < N) : r n y = r n z :=
  hr n le_rfl _ hy _ hz (fun _ hi he => (hi.not_ge he).elim)

def PairEqual (n N a : V) (f g : V → V) : Prop :=
  ∀ y < N, f y+f (xorWord n N y a) = g y+g (xorWord n N y a)

theorem MeanTree.pair_le (h : MeanTree n N E f r) (k : MeanTree n N F g s)
    (hr : SuffixOnly n N r) (hs : SuffixOnly n N s)
    (hn : Exponential n N) (eq : PairEqual n N a f g) : r n 0 ≤ s n 0+n*(E+F) := by
  have cmp := (h.add (h.translate hn a)).compare (k.add (k.translate hn a)) hn
    (a := 0) (fun y hy => by rw [add_zero]; exact (eq y hy).le) le_rfl 0 hn.range_pos
  have ha := (xor_bits hn hn.range_pos a).1
  change r n 0+r n (xorWord n N 0 a) ≤ s n 0+s n (xorWord n N 0 a) + _ at cmp
  rw [hr.root ha hn.range_pos,hs.root ha hn.range_pos,zero_add] at cmp
  apply (mul_le_mul_iff_right₀ zero_lt_two).mp
  rw [two_mul]
  exact cmp.trans_eq (by grind)

theorem MeanTree.pair_compare (h : MeanTree n N E f r) (k : MeanTree n N F g s)
    (hr : SuffixOnly n N r) (hs : SuffixOnly n N s)
    (hn : Exponential n N) (eq : PairEqual n N a f g) : ¬ Apart (n*(E+F)) (r n 0) (s n 0) := by
  have x := h.pair_le k hr hs hn eq
  have y := k.pair_le h hs hr hn (a := a) (fun i hi => (eq i hi).symm)
  rw [add_comm F E] at y
  exact fun e => e.elim x.not_gt y.not_gt

def PairAction (n N a : V) (T : V → V) : Prop :=
  ∀ y < N, (T y = y ∧ T (xorWord n N y a) = xorWord n N y a) ∨
    (T y = xorWord n N y a ∧ T (xorWord n N y a) = y)

theorem PairAction.equal {T : V → V} (act : PairAction n N a T)
    (relation : ∀ y < N, g y = f (T y)) (hn : Exponential n N) : PairEqual n N a f g := by
  intro y hy
  rw [relation y hy,relation _ (xor_bits hn hy a).1]
  rcases act y hy with ⟨e,h⟩ | ⟨e,h⟩
  · rw [e,h]
  · rw [e,h,add_comm]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
