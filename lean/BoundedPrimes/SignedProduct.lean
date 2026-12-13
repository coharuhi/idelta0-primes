import BoundedPrimes.DiagonalError

/-! Positive components of the formal inner product. Both total identities are equalities in the ordered semiring. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {P Q : V → V → V} {U T : V → V → V → V}


noncomputable def plusGram (k : V) (P Q : V → V → V) (z y : V) :=
  P (z%k) y * P (z/k) y + Q (z%k) y * Q (z/k) y

noncomputable def minusGram (k : V) (P Q : V → V → V) (z y : V) :=
  P (z%k) y * Q (z/k) y + Q (z%k) y * P (z/k) y

noncomputable def vectorSum (k : V) (P : V → V → V) (y : V) := total k (fun i => P i y)

theorem gram_graphs (dp : DefinableBoundedFunction₂ P) (dq : DefinableBoundedFunction₂ Q) (k : V) :
    DefinableBoundedFunction₂ (plusGram k P Q) ∧ DefinableBoundedFunction₂ (minusGram k P Q) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dp.1
  have := dp.2
  have := dq.1
  have := dq.2
  unfold plusGram minusGram
  constructor <;> definability

lemma packed_product_column (df : DefinableBoundedFunction₁ f)
    (dg : DefinableBoundedFunction₁ g) (k : V) :
    DefinableBoundedFunction₁ (fun z => f (z%k)*g (z/k)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have := dg.1
  have := dg.2
  definability

theorem gram_totals (l : Brief k) (dp : DefinableBoundedFunction₂ P)
    (dq : DefinableBoundedFunction₂ Q) (y : V) :
    total (k*k) (fun z => plusGram k P Q z y) = (vectorSum k P y)^2 + (vectorSum k Q y)^2 ∧
    total (k*k) (fun z => minusGram k P Q z y) = 2*vectorSum k P y*vectorSum k Q y := by
  have f := matrix_row (matrix_flip dp) y
  have g := matrix_row (matrix_flip dq) y
  unfold plusGram minusGram vectorSum
  constructor
  · rw [(l.mul l).plus (packed_product_column f f k) (packed_product_column g g k),
      l.product l f f,l.product l g g,sq,sq]
  · rw [(l.mul l).plus (packed_product_column f g k) (packed_product_column g f k),
      l.product l f g,l.product l g f,two_mul,add_mul,mul_comm (total k (fun i => Q i y))]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
