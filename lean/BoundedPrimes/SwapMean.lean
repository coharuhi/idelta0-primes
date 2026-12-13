import BoundedPrimes.Reorder

/-! Swap any two bit positions for the ordinary tree comparison error. No induction on their separation is needed. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {i u v : V} {T : V → V}

lemma exchange_lt (hu : u < n) (hv : v < n) (hi : i < n) : exchange u v i < n := by
  unfold exchange
  split_ifs <;> assumption

lemma read_digit {σ : V → V} (h : ReadBits n N σ y z) (hi : i < n) :
    digit i z = digit (σ i) y := by
  have e := h.2 i hi
  rcases le_one_iff_eq_zero_or_one.mp (digit_le_one i z) with f | f <;>
    rcases le_one_iff_eq_zero_or_one.mp (digit_le_one (σ i) y) with g | g <;> simp [f,g] at e ⊢

theorem exchange_action (hn : Exponential n N) (hu : u < n) (hv : v < n)
    (ht : ∀ y < N, ReadBits n N (exchange u v) y (T y)) :
    ∃ a < N, PairAction n N a T := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinablePred (fun i => i = u ∨ i = v) := by definability
  obtain ⟨a,⟨ha,bits⟩,_⟩ := bit_comprehension (P := fun i => i=u ∨ i=v) hn
  refine ⟨a,ha,pair_of_involution hn ?_ ?_⟩
  · intro y hy
    have e := ht y hy
    have f := ht _ e.1
    apply word_ext hn f.1 hy
    intro i hi
    rw [read_digit f hi,read_digit e (exchange_lt hu hv hi),exchange_spec]
  · intro y hy
    have e := ht y hy
    by_cases same : digit u y = digit v y
    · left
      apply word_ext hn e.1 hy
      intro i hi
      rw [read_digit e hi]
      unfold exchange
      split_ifs <;> grind
    · right
      symm
      apply (xor_difference hn hy e.1 a).mpr
      intro i hi
      rw [bits i hi,read_digit e hi]
      unfold exchange
      split_ifs <;> grind

theorem transposition_mean (hn : Exponential n N) (hu : u < n) (hv : v < n)
    (h : MeanTree n N E f r) (k : MeanTree n N F g s)
    (hr : SuffixOnly n N r) (hs : SuffixOnly n N s)
    (matchval : ∀ y < N, ∀ z, ReadBits n N (exchange u v) y z → g y = f z) :
    ¬ Apart (n*(E+F)) (r n 0) (s n 0) := by
  obtain ⟨T,_,spec⟩ := reorder_map hn (exchange_defined u v)
  obtain ⟨a,_,action⟩ := exchange_action hn hu hv (T := T) (fun y _ => spec y)
  exact h.pair_compare k hr hs hn (action.equal (fun y hy => matchval y hy _ (spec y)) hn)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
