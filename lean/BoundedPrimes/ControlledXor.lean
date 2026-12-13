import BoundedPrimes.PairComparison

/-! A controlled XOR and a word permutation confined to fixed XOR pairs preserve the pair sum. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k K y z a b c D W E F X : V} {A : V → Prop} {r s : V → V → V}
  {f g : V → V}


lemma pair_of_involution (hn : Exponential n N) {T : V → V}
    (inv : ∀ y < N, T (T y) = y) (step : ∀ y < N, T y = y ∨ T y = xorWord n N y a) :
    PairAction n N a T := by
  intro y hy
  rcases step y hy with e | e
  · rcases step _ (xor_bits hn hy a).1 with u | u
    · exact .inl ⟨e,u⟩
    · rw [xor_involution hn hy] at u
      have h := inv _ (xor_bits hn hy a).1
      rw [u,e] at h
      exact .inl ⟨e,u.trans h⟩
  · exact .inr ⟨e,by rw [← e,inv y hy]⟩

open Classical in
noncomputable def toggleBy (n N a : V) (P : V → Prop) (y : V) :=
  if P y then xorWord n N y a else y

lemma toggle_defined (n N a : V) (dA : 𝚺ᴬ₀.DefinablePred A) :
    DefinableBoundedFunction₁ (toggleBy n N a A) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have db : DefinableBoundedFunction₁ (fun y => xorWord n N y a+y) := by
    unfold xorWord
    definability
  have dg : 𝚺ᴬ₀.DefinableRel (fun z y => (A y ∧ z = xorWord n N y a) ∨ (¬ A y ∧ z = y)) := by
    unfold xorWord
    definability
  obtain ⟨t,ht⟩ := db.1
  refine ⟨⟨t,fun v => le_trans ?_ (ht v)⟩,dg.of_iff ?_⟩
  · by_cases e : A (v 0) <;> simp [toggleBy,e]
  · intro v
    by_cases e : A (v 1) <;> simp [toggleBy,e]

theorem toggle_action (hn : Exponential n N)
    (control : ∀ y < N, A (xorWord n N y a) ↔ A y) :
    PairAction n N a (toggleBy n N a A) := by
  intro y hy
  by_cases e : A y
  · right; simp [toggleBy,control y hy,e,xor_involution hn hy]
  · left; simp [toggleBy,control y hy,e]

lemma pair_toggle (hn : Exponential n N)
    (control : ∀ y < N, A (xorWord n N y a) ↔ A y) (f : V → V) :
    PairEqual n N a f (fun y => f (toggleBy n N a A y)) :=
  (toggle_action hn control).equal (fun _ _ => rfl) hn

end FFL.FirstOrder.Arithmetic.BoundedPrimes
