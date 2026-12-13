import BoundedPrimes.Tower

/-! The externally bundled field operations. All arithmetic functions work
on model elements and their laws are restricted to the indicated interval. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

structure WordField (p : V) where
  pow : Pow2 p
  mul : V → V → V
  bounded : Bounded₂ mul
  formula : 𝚺ᴬ₀.DefinableFunction₂ mul
  closed : WordRange p (fieldAdd p) mul
  laws : WordEquations p (fieldAdd p) mul

variable {p w A : V}

theorem binary_field (pw : Pow2 w) (hp : Exponential w p) (ha : Exponential (certBits w) A) :
    Nonempty (WordField p) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  obtain ⟨cl, laws⟩ := tower_at pw hp ha
  have d : DefinableBoundedFunction₂ (fun x y =>
    fieldMul (recordBits w) ((2*p)^4) A (w^3) p x y) := by definability
  exact ⟨⟨hp.range_pow2, _, d.1, d.2, cl, laws⟩⟩

namespace WordField

variable (F : WordField p)

attribute [instance] bounded formula

theorem algebra : BinaryLaws F.closed.plus F.closed.times F.closed.origin
    F.closed.unit F.closed.mark := F.closed.equations_iff.mp F.laws

lemma cancel {a b d : V} (ha : a < p) (hb : b < p) (hd : d < p) (ne : a ≠ 0)
    (eq : F.mul a b = F.mul a d) : b = d :=
  congrArg Subtype.val (F.algebra.cancel (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) (d := ⟨d,hd⟩)
    (fun h => ne (congrArg Subtype.val h)) (Subtype.ext eq))

def Inverse (y x : V) : Prop :=
  (x < p ∧ x ≠ 0 ∧ y < p ∧ F.mul x y = 1) ∨ (¬(x < p ∧ x ≠ 0) ∧ y = 0)

lemma inverse_unique (x : V) : ∃! y, F.Inverse y x := by
  by_cases h : x < p ∧ x ≠ 0
  · obtain ⟨y, eq⟩ := F.algebra.inverse ⟨x,h.1⟩ (fun e => h.2 (congrArg Subtype.val e))
    have inv : F.mul x y = 1 := congrArg Subtype.val eq
    refine ⟨_, Or.inl ⟨h.1, h.2, y.2, inv⟩, ?_⟩
    rintro z (⟨_, _, hz, e⟩ | ⟨no, _⟩)
    · exact F.cancel h.1 hz y.2 h.2 (e.trans inv.symm)
    · exact (no h).elim
  · refine ⟨0, Or.inr ⟨h, rfl⟩, ?_⟩
    rintro z (⟨lt, ne, _⟩ | ⟨_, eq⟩)
    · exact (h ⟨lt, ne⟩).elim
    · exact eq

noncomputable def inv (x : V) := Classical.choose! (F.inverse_unique x)

lemma inv_iff (y x : V) : y = F.inv x ↔ F.Inverse y x := Classical.choose!_eq_iff_right _

lemma inv_lt (x : V) : F.inv x < p := by
  rcases (F.inv_iff _ x).mp rfl with ⟨_, _, lt, _⟩ | ⟨_, eq⟩
  · exact lt
  · rw [eq]; exact F.pow.pos

lemma mul_inv {x : V} (hx : x < p) (ne : x ≠ 0) : F.mul x (F.inv x) = 1 :=
  (((F.inv_iff _ x).mp rfl).resolve_right (fun h => h.1 ⟨hx, ne⟩)).2.2.2

instance inv_bounded : Bounded₁ F.inv :=
  ⟨&p, fun v => by simpa using (F.inv_lt (v 0)).le⟩

instance inv_defined : 𝚺ᴬ₀.DefinableFunction₁ F.inv := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinableRel F.Inverse := by unfold Inverse; definability
  exact d.of_iff (fun _ => F.inv_iff _ _)

end WordField

end FFL.FirstOrder.Arithmetic.BoundedPrimes
