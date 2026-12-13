import BoundedPrimes.TensorStep
import BoundedPrimes.CurveFailure

/-! Assemble the interpolating function and obtain canonical polynomial restrictions along every packed curve. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K h s i j l x u y a b d n m P : V} {F : WordField p}

variable {k r : V} {g U S : V → V → V}


variable {msg : V → V}

theorem tensor_exists (R : GridRoom p w K h s) (F : WordField p)
    [Bounded₁ msg] [𝚺ᴬ₀.DefinableFunction₁ msg] (small : ∀ i, msg i < p)
    (k : ℕ) (km : (k : V) ≤ m) (cap : tensorDegree s k ≤ h) :
    ∃ G, Tensor F w K h s m msg k G := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  induction k with
  | zero =>
    have dg : DefinableBoundedFunction₂ (fun i (_ : V) => msg i) := by definability
    refine ⟨_,dg.1,dg.2,fun j _ => small j,?_,?_⟩
    · intro j i _ hi _
      rw [pow_zero] at hi
      rw [pow_zero,mul_one]
      have z : i = 0 := le_antisymm (lt_succ_iff_le.mp (by simpa using hi)) (Arithmetic.zero_le i)
      rw [z,add_zero]
    · intro path _ _ _ _ _ _ j
      exact PolyRep.constant R.toPolySpace F _ (small j)
  | succ k ih =>
    rw [Nat.cast_succ] at km
    have lt := succ_le_iff_lt.mp km
    have le : tensorDegree s k ≤ h := le_trans le_self_add
      (show tensorDegree s k + 2*(s-1) ≤ h by rwa [← tensor_degree_succ])
    obtain ⟨_,T⟩ := ih lt.le le
    exact tensor_step R T lt cap

theorem curve_path (F : WordField p) (hp : Exponential w p) (hP : Exponential (w*m) P)
    (y a b : V) : ∃ path : V → V, Bounded₁ path ∧ 𝚺ᴬ₀.DefinableFunction₁ path ∧
      (∀ t, path t < P) ∧ ∀ t < p, F.OnCurve w m y t a b (path t) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let D := fun t (_ : V) z => (t < p ∧ F.OnCurve w m y t a b z) ∨ (¬ t < p ∧ z = 0)
  have dd : 𝚺ᴬ₀.DefinableRel₃ D := by unfold D; definability
  have ex (t i : V) : ∃! z, z < P ∧ D t i z := by
    by_cases h : t < p
    · simpa only [D,h,true_and,not_true_eq_false,false_and,or_false] using
        F.curve_value hp hP h y a b
    · exact ⟨0,⟨hP.range_pos, Or.inr ⟨h,rfl⟩⟩,
        fun _ e => (e.2.resolve_left (fun k => h k.1)).2⟩
  obtain ⟨U,bu,du,spec⟩ := choose_table ex
  have d : DefinableBoundedFunction₁ (fun t => U t 0) := by definability
  exact ⟨_,d.1,d.2,fun t => (spec t 0).1,fun t ht =>
    ((spec t 0).2.resolve_right (fun k => k.1 ht)).2⟩

theorem Tensor.restriction {k : ℕ} (T : Tensor F w K h s m msg k g)
    (hp : Exponential w p) (hP : Exponential (w*m) P) (y q : V) :
    ∃ a < K, F.Restriction (g 0) w m P K (h+1) y q a := by
  obtain ⟨path,bp,dp,range,curve⟩ := curve_path F hp hP y (q%P) (q/P)
  obtain ⟨a,la,_,val⟩ := T.degree path bp dp y (q%P) (q/P) curve 0
  exact ⟨a,la,fun t ht => ⟨_,range t,curve t ht,val t ht⟩⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
