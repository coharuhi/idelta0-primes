import BoundedPrimes.TestSign

/-! Each predictor row preserves both signs, interchanges them or gives two equal event counts. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w m P K n X D j y q z a b c r s : V} {d C : ℕ}

namespace WordField

variable (F : WordField p)


lemma event_iff (hp : Exponential w p) (hP : Exponential (w*m) P) (hK : Exponential (w*n) K)
    {i x : V} (hi : i < testSize p) (hx : x < P)
    (cx : F.OnCurve w m y (testPoint p i) (q%P) (q/P) x)
    (G H : V → Prop) (a : V) :
    F.Event G H w m P K n y q a i ↔
      (¬ F.Minus w K n a i ∧ G (x+P*(i%p))) ∨ (F.Minus w K n a i ∧ H (x+P*(i%p))) := by
  have ht := test_point_lt F.closed.size hi
  obtain ⟨u,⟨hu,eu⟩,uu⟩ := F.evaluate_unique hp hK le_rfl ht a
  rw [F.minus_iff hp hK hi hu eu]
  constructor
  · rintro ⟨z,hz,v,hv,cz,ev,e⟩
    rwa [(F.curve_value hp hP ht y (q%P) (q/P)).unique ⟨hz,cz⟩ ⟨hx,cx⟩,uu _ ⟨hv,ev⟩] at e
  · exact fun h => ⟨x,hx,u,hu,cx,eu,h⟩

theorem score_alignment (hp : Exponential w p) (hP : Exponential (w*m) P)
    (hK : Exponential (w*n) K) (r : Brief (p-1)) {L : V → Prop} {N : V}
    (dL : 𝚺ᴬ₀.DefinablePred L) (active : CountOf (p-1) L N)
    (Q : V → V) (dq : DefinableBoundedFunction₁ Q) (G H : V → Prop) (y q : V) :
    Aligned (testSize p) (p-1) N
      (activeBit L (fun i j => F.Minus w K n (Q j) i))
      (activeBit L (fun i j => ¬ F.Minus w K n (Q j) i))
      (activeBit L (fun i j => F.Event G H w m P K n y q (Q j) i))
      (activeBit L (fun i j => F.Event H G w m P K n y q (Q j) i)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dq.1
  have := dq.2
  apply active_aligned active _ r dL (by definability)
  intro i hi
  obtain ⟨x,⟨hx,cx⟩,_⟩ := F.curve_value hp hP (test_point_lt F.closed.size hi) y (q%P) (q/P)
  by_cases g : G (x+P*(i%p)) <;> by_cases h : H (x+P*(i%p)) <;>
    simp [F.event_iff hp hP hK hi hx cx,g,h]

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
