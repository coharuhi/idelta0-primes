import BoundedPrimes.RevealOrder

/-! The four shift shears on the interleaved layout. The shift can be any positive model element. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n N j k i l b c u v d e y z E F : V} {T U : V → V} {r s : V → V → V}
  {f g f' g' : V → V}


def InWord (l b x : V) : Prop := ∃ i < l, x = axis (2*l) b i

def ShiftControl (l b c d x y : V) : Prop :=
  ∃ i < l, x = axis (2*l) b i ∧ i+d < l ∧ digit (axis (2*l) c (i+d)) y = 1

instance shift_defined (l b c d : V) : 𝚺ᴬ₀.DefinableRel (ShiftControl l b c d) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold ShiftControl axis
  definability

theorem shift_block (hb : b < 2) (hc : c < 2) (ne : b ≠ c) (l d N : V) :
    BlockControl (2*l) N (InWord l b) (ShiftControl l b c d) := by
  constructor
  · rintro _ _ _ _ ⟨i,hi,e,_⟩
    exact ⟨i,hi,e⟩
  intro y _ z _ same x _
  have unchanged {t : V} (ht : t < l) :
      digit (axis (2*l) c t) y = digit (axis (2*l) c t) z := by
    apply same _ (axis_lt hc ht)
    rintro ⟨i,hi,e⟩
    exact axis_ne hc hb ht hi ne.symm e
  constructor
  · rintro ⟨i,hi,e,lt,on⟩
    exact ⟨i,hi,e,lt,(unchanged lt).symm.trans on⟩
  · rintro ⟨i,hi,e,lt,on⟩
    exact ⟨i,hi,e,lt,(unchanged lt).trans on⟩

theorem shift_shear (hn : Exponential (2*l) N) (hb : b < 2) (hc : c < 2)
    (ne : b ≠ c) (d : V) :
    ∃ T, DefinableBoundedFunction₁ T ∧ BlockShear (2*l) N (ShiftControl l b c d) T ∧
      ∀ y < N, T (T y) = y :=
  block_shear_exists hn inferInstance (shift_block hb hc ne l d N)

theorem shift_control_iff (hb : b < 2) (hi : i < l) (c d y : V) :
    ShiftControl l b c d (axis (2*l) b i) y ↔
      i+d < l ∧ digit (axis (2*l) c (i+d)) y = 1 := by
  constructor
  · rintro ⟨j,hj,e,v⟩
    rwa [← (axis_inj hb hb hi hj e).2] at v
  · exact fun h => ⟨i,hi,rfl,h⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
