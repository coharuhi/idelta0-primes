import BoundedPrimes.TotalFamily

/-! Uniform sums with two free parameters, and the distributive rules used for second moments. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}


lemma definable_pair_lift {z : V → V} (dz : DefinableBoundedFunction₁ z) :
    DefinableBoundedFunction₂ (fun i j => z ⟪i,j⟫) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dz.1
  have := dz.2
  definability

theorem Brief.family₂ (l : Brief n) {q : V → V → V → V} (dq : DefinableBoundedFunction₃ q) :
    DefinableBoundedFunction₂ (fun i j => total n (q i j)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dq.1
  have := dq.2
  let g := fun t k => q (π₁ t) (π₂ t) k
  have dg : DefinableBoundedFunction₂ g := by unfold g; definability
  let s := fun t => total n (g t)
  have ds : DefinableBoundedFunction₁ s := l.family dg
  have d := definable_pair_lift ds
  apply d.of_iff
  intro v
  have e : g ⟪v 0,v 1⟫ = q (v 0) (v 1) := by funext i; simp [g]
  exact congrArg (total n) e

lemma Brief.compare (l : Brief n) (df : DefinableBoundedFunction₁ f)
    (dg : DefinableBoundedFunction₁ g) (e : ∀ i < n, f i ≤ g i) :
    total n f ≤ total n g := (l.tot df).mono (l.tot dg) e

lemma Brief.identify (l : Brief n) (df : DefinableBoundedFunction₁ f)
    (e : ∀ i < n, f i = g i) : total n g = total n f := ((l.tot df).congr e).total_eq

lemma Brief.plus (l : Brief n) (df : DefinableBoundedFunction₁ f)
    (dg : DefinableBoundedFunction₁ g) :
    total n (fun i => f i + g i) = total n f + total n g := ((l.tot df).add (l.tot dg)).total_eq

lemma Brief.times (l : Brief n) (df : DefinableBoundedFunction₁ f) (c : V) :
    total n (fun i => c * f i) = c * total n f := ((l.tot df).scale c).total_eq

lemma Brief.right_times (l : Brief n) (df : DefinableBoundedFunction₁ f) (c : V) :
    total n (fun i => f i * c) = total n f * c := by
  rw [mul_comm _ c]
  exact (((l.tot df).scale c).congr (fun _ _ => mul_comm _ _)).total_eq

lemma Brief.spatial_sum (l : Brief m) (r : Brief n) {q : V → V → V}
    (dq : DefinableBoundedFunction₂ q) :
    DoubleSum m n q (total m (fun i => total n (q i))) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dq.1
  have := dq.2
  exact ⟨_,fun i _ => r.tot (f := fun j => q i j) (by definability),l.tot (r.family dq)⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
