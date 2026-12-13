import BoundedPrimes.InitialDensity

/-! Orthogonality by flipping a single coordinate. Keep a signed function as two nonnegative components. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {i l u v : V} {F₀ F₁ G₀ G₁ : V → V}


def AxisFlip (n j y z : V) : Prop := DiffersOnly n j y z ∧ digit j y ≠ digit j z

def OddAt (n N j : V) (f g : V → V) : Prop :=
  ∀ y < N, ∀ z < N, AxisFlip n j y z → f y = g z ∧ g y = f z

def EvenAt (n N j : V) (f g : V → V) : Prop :=
  ∀ y < N, ∀ z < N, AxisFlip n j y z → f y = f z ∧ g y = g z

lemma axis_mask (hn : Exponential n N) (hj : j < n) :
    ∃ a < N, ∀ y < N, AxisFlip n j y (xorWord n N y a) := by
  obtain ⟨a,ha,flip⟩ := one_flip hn hj
  refine ⟨a,ha,fun y hy => ⟨(flip y hy).1,?_⟩⟩
  have e := (flip y hy).2
  intro eq
  rw [← eq] at e
  exact iff_not_self e

lemma odd_even_pair (hn : Exponential n N) (hj : j < n)
    (odd : OddAt n N j F₀ F₁) (even : EvenAt n N j G₀ G₁) :
    ∃ a, PairEqual n N a (fun y => F₀ y*G₀ y+F₁ y*G₁ y)
      (fun y => F₀ y*G₁ y+F₁ y*G₀ y) := by
  obtain ⟨a,_,flip⟩ := axis_mask hn hj
  refine ⟨a,?_⟩
  intro y hy
  obtain ⟨e,h⟩ := odd y hy _ (xor_bits hn hy a).1 (flip y hy)
  obtain ⟨p,q⟩ := even y hy _ (xor_bits hn hy a).1 (flip y hy)
  dsimp only
  rw [p,q,e,h]
  ac_rfl

theorem flip_orthogonal (hn : Exponential n N) (hj : j < n)
    (cancel : (OddAt n N j F₀ F₁ ∧ EvenAt n N j G₀ G₁) ∨
      (OddAt n N j G₀ G₁ ∧ EvenAt n N j F₀ F₁))
    (h : MeanTree n N E (fun y => F₀ y*G₀ y+F₁ y*G₁ y) r)
    (k : MeanTree n N F (fun y => F₀ y*G₁ y+F₁ y*G₀ y) s)
    (hr : SuffixOnly n N r) (hs : SuffixOnly n N s) :
    ¬ Apart (n*(E+F)) (r n 0) (s n 0) := by
  rcases cancel with ⟨o,e⟩ | ⟨o,e⟩
  · obtain ⟨a,t⟩ := odd_even_pair hn hj o e
    exact h.pair_compare k hr hs hn t
  · obtain ⟨a,t⟩ := odd_even_pair hn hj o e
    apply h.pair_compare k hr hs hn (a := a)
    intro y hy
    exact (Eq.trans (by dsimp only; ac_rfl) ((t y hy).trans (by dsimp only; ac_rfl)))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
