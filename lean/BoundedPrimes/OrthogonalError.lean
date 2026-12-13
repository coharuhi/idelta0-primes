import BoundedPrimes.SignedProduct

/-! Combine flip cancellations at all ordered pairs of distinct indices and keep the diagonal terms. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {P Q : V → V → V} {U T : V → V → V → V}


def FlipSeparated (n N k : V) (P Q : V → V → V) : Prop :=
  ∀ i < k, ∀ j < k, i ≠ j → CancelAxis n N (P i) (Q i) (P j) (Q j)

theorem CancelAxis.scale {u v : V → V} (h : CancelAxis n N f g u v) (a : V) :
    CancelAxis n N (fun y => a*f y) (fun y => a*g y) u v := by
  obtain ⟨i,hi,e⟩ := h
  refine ⟨i,hi,?_⟩
  rcases e with ⟨o,w⟩ | ⟨o,w⟩
  · exact .inl ⟨fun y hy z hz x => ⟨congrArg (a*·) (o y hy z hz x).1,
      congrArg (a*·) (o y hy z hz x).2⟩,w⟩
  · exact .inr ⟨o,fun y hy z hz x => ⟨congrArg (a*·) (w y hy z hz x).1,
      congrArg (a*·) (w y hy z hz x).2⟩⟩

theorem orthogonal_error (hn : Exponential n N) (l : Brief k) (sep : FlipSeparated n N k P Q)
    (pos : GridFamily (plusGram k P Q) (k*k) n N b D W U)
    (neg : GridFamily (minusGram k P Q) (k*k) n N b D W T) :
    ¬ Apart (k*(k*(n*(b*D+b*D))))
      (total (k*k) (fun z => U z n 0) + total k (fun j => T (j+k*j) n 0))
      (total (k*k) (fun z => T z n 0) + total k (fun j => U (j+k*j) n 0)) := by
  apply l.diagonal_error (family_column pos.1 n 0) (family_column neg.1 n 0)
  intro i hi j hj ne
  obtain ⟨a,hr,_⟩ := pos.2 _ (pack_lt hi hj)
  obtain ⟨w,hs,_⟩ := neg.2 _ (pack_lt hi hj)
  apply ((sep i hi j hj ne).scale (W*D)).orthogonal hn _ _ hr hs
  · simpa only [plusGram,low_pack hi,high_pack hi,mul_add,mul_assoc] using a
  · simpa only [minusGram,low_pack hi,high_pack hi,mul_add,mul_assoc] using w

end FFL.FirstOrder.Arithmetic.BoundedPrimes
