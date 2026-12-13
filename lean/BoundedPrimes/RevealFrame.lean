import BoundedPrimes.ReverseInterior

/-! All unshifted square identities from one uniform bound on the test family. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {R : V}

variable {l N D W b z i j a y : V} {r T : V → V → V} {f : V → V}


variable {k n : V}

noncomputable def squareLoss (k E : V) := k*k*E+k*E
noncomputable def crossLoss (n k E : V) := k*(k*(n*(E+E)))

structure RevealFrame (n N R D W b : V) (r : V → V → V) : Prop where
  power : Exponential n N
  family : TestSupply n N R D W
  small : Brief (b*b+b*b)
  room : (b*b+b*b)*(n*n) ≤ R
  graph : DefinableBoundedFunction₂ r
  suffix : SuffixOnly n N r
  bound : ∀ i < n, ∀ y < N, r i y ≤ b

lemma RevealFrame.subset (h : RevealFrame n N R D W b r) (hk : k ≤ n)
    (df : DefinableBoundedFunction₁ f) (into : ∀ i < k, f i < n)
    (inj : ∀ i < k, ∀ j < k, f i = f j → i = j) :
    let E := (b*b+b*b)*D
    let q := siblingValues h.power r
    let sum := fun (R : V → V → V) => vectorSum k (fun i => R (f i))
    NormIdentity n N (squareLoss k E) (crossLoss n k E) (W*D) (sum r) (sum q)
      (sum (plusSq r q)) (sum (minusSq r q)) :=
  subfamily_energy h.power h.family
    ((tree_height_short h.power).mono (hk.trans le_self_add)) h.small
    ((Arithmetic.mul_le_mul_left (times_le hk hk)).trans h.room) h.graph h.suffix h.bound df into inj

theorem RevealFrame.initial (h : RevealFrame n N R D W b r) (hk : k ≤ n) :
    let E := (b*b+b*b)*D
    let q := siblingValues h.power r
    NormIdentity n N (squareLoss k E) (crossLoss n k E) (W*D) (vectorSum k r) (vectorSum k q)
      (vectorSum k (plusSq r q)) (vectorSum k (minusSq r q)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  exact h.subset hk (f := fun i => i) (by definability) (fun _ hi => hi.trans_le hk)
    (fun _ _ _ _ e => e)

theorem RevealFrame.lane_norm (h : RevealFrame (2*l) N R D W b r) (ha : a < 2) :
    let E := (b*b+b*b)*D
    let q := siblingValues h.power r
    let sum := fun (R : V → V → V) => laneSum l R a
    NormIdentity (2*l) N (squareLoss (l-2) E) (crossLoss (2*l) (l-2) E) (W*D)
      (sum r) (sum q) (sum (plusSq r q)) (sum (minusSq r q)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have lt : l-2 ≤ l := sub_le_self _ _
  have small : l-2 ≤ 2*l := by rw [two_mul]; exact lt.trans le_self_add
  exact h.subset small (f := axis (2*l) a) (by unfold axis; definability)
    (fun _ hi => axis_lt ha (hi.trans_le lt))
    (fun _ hi _ hj e => (axis_inj ha ha (hi.trans_le lt) (hj.trans_le lt) e).2)

theorem RevealFrame.interior_norm (h : RevealFrame (2*l) N R D W b r) (hl : 2 ≤ l) :
    let E := (b*b+b*b)*D
    let k := 2*(l-2)
    let q := siblingValues h.power r
    NormIdentity (2*l) N (squareLoss k E) (crossLoss (2*l) k E) (W*D)
      (interior l r) (interior l q) (interior l (plusSq r q)) (interior l (minusSq r q)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have hk : 2*(l-2) ≤ 2*l := Arithmetic.mul_le_mul_left (sub_le_self _ _)
  have e := h.subset hk (f := fun i => 2*l-(i+1)) (by definability)
    (fun _ hi => reversed_in (hi.trans_le hk))
    (fun _ hi _ hj => reversed_inj (hi.trans_le hk) (hj.trans_le hk))
  have g := sibling_graph h.power h.graph
  obtain ⟨p,q⟩ := square_graphs h.graph g
  apply Compared.congr e
  · intro y _
    dsimp only
    rw [interior_order h.power hl h.graph,interior_order h.power hl g,interior_order h.power hl q]
  · intro y _
    dsimp only
    rw [interior_order h.power hl h.graph,interior_order h.power hl g,interior_order h.power hl p]

end FFL.FirstOrder.Arithmetic.BoundedPrimes
