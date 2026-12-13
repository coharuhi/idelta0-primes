import BoundedPrimes.InteriorEnergy

/-! Two nonnegative trees express the signed square identity. Restrict a reveal family along any definable injection. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {R : V}

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


variable {P Q : V → V → V} {U T : V → V → V → V}


noncomputable def posNorm (u v : V) := u^2+v^2
noncomputable def negNorm (u v : V) := 2*u*v

def NormIdentity (n N E c w : V) (p q d e : V → V) : Prop :=
  Compared n N E c (fun y => w*(posNorm (p y) (q y)+e y))
    (fun y => w*(negNorm (p y) (q y)+d y))

theorem vector_energy (hn : Exponential n N) (fam : TestSupply n N R D W)
    (l : Brief k) (lb : Brief (b*b+b*b)) (room : (b*b+b*b)*(k*k) ≤ R)
    (dp : DefinableBoundedFunction₂ P) (dq : DefinableBoundedFunction₂ Q)
    (hp : ∀ i < k, ∀ y < N, P i y ≤ b) (hq : ∀ i < k, ∀ y < N, Q i y ≤ b)
    (sep : FlipSeparated n N k P Q) :
    let E := (b*b+b*b)*D
    NormIdentity n N (k*k*E+k*E) (k*(k*(n*(E+E)))) (W*D) (vectorSum k P) (vectorSum k Q)
      (vectorSum k (plusSq P Q)) (vectorSum k (minusSq P Q)) := by
  obtain ⟨_,_,_,_,ha,hs,ht,hu,sa,ss,st,su,eq⟩ := orthogonal_sum hn fam l lb room dp dq hp hq sep
  obtain ⟨dp',dq'⟩ := square_graphs dp dq
  have t : ∀ y, diagonalSum k (plusGram k P Q) y = vectorSum k (plusSq P Q) y := by
    intro y
    apply l.identify (matrix_row (matrix_flip dp') y)
    intro i hi
    rw [plusGram,low_pack hi,high_pack hi]
    rfl
  have u : ∀ y, diagonalSum k (minusGram k P Q) y = vectorSum k (minusSq P Q) y := by
    intro y
    apply l.identify (matrix_row (matrix_flip dq') y)
    intro i hi
    rw [minusGram,low_pack hi,high_pack hi]
    rfl
  exact Compared.congr ⟨_,_,ha.add hu,hs.add ht,sa.add su,ss.add st,eq⟩
    (fun y _ => by rw [u,mul_add (W*D) (posNorm _ _)]; rfl)
    (fun y _ => by rw [t,mul_add (W*D) (negNorm _ _)]; rfl)

theorem subfamily_energy (hn : Exponential n N) (fam : TestSupply n N R D W)
    (l : Brief k) (lb : Brief (b*b+b*b)) (room : (b*b+b*b)*(k*k) ≤ R)
    (dr : DefinableBoundedFunction₂ r) (hr : SuffixOnly n N r)
    (cap : ∀ i < n, ∀ y < N, r i y ≤ b)
    (df : DefinableBoundedFunction₁ f) (into : ∀ i < k, f i < n)
    (inj : ∀ i < k, ∀ j < k, f i = f j → i = j) :
    let E := (b*b+b*b)*D
    let q := siblingValues hn r
    let sum := fun (R : V → V → V) => vectorSum k (fun i => R (f i))
    NormIdentity n N (k*k*E+k*E) (k*(k*(n*(E+E)))) (W*D) (sum r) (sum q)
      (sum (plusSq r q)) (sum (minusSq r q)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have idx (R : V → V → V) (d : DefinableBoundedFunction₂ R) :
      DefinableBoundedFunction₂ (fun i y => R (f i) y) := by
    have := d.1
    have := d.2
    definability
  exact vector_energy hn fam l lb room (idx r dr) (idx _ (sibling_graph hn dr))
    (fun i hi => cap _ (into i hi))
    (fun i hi y _ => cap _ (into i hi) _ (flipAt_spec hn _ y).1)
    (fun i hi j hj ne => reveal_separated hn hr _ (into i hi) _ (into j hj)
      (fun e => ne (inj i hi j hj e)))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
